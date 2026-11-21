/-!
# Lemma core: a mechanized fragment of `CORE.md`

This file formalizes the expression fragment of the core: numbers and booleans,
open parameters, strict operators, `and` / `or`, `choose`, `is_veto` and `veto`,
with outcomes, open keys and asked keys (`CORE.md` sections 3.2, 7 and 10).
It mirrors `engine/src/core_ir/eval.rs` for these constructs.

`choose` is binary: `choose d c b` is "`d` unless `c` then `b`". A chain of
`unless` branches is a nesting of binary `choose`s, scanned from the last
branch, and `and` / `or` over several operands are nestings of the binary forms.
Both encodings give the same outcome, open keys and asked keys as the n-ary
forms of `CORE.md`.

Numbers are an abstract type `N` with abstract primitives, as `CORE.md`
section 8 requires: the theorems hold for every implementation of them.

Proven here:
- termination and determinism: `eval` is a total function, by structural recursion;
- theorem 7 of `CORE.md`, stability and intake (`eval_stable`).

Build with `nix develop -c lake build` in this directory.
-/

namespace LemmaCore

inductive Ty where
  | num
  | bool
  deriving DecidableEq

@[reducible] def Val (N : Type) : Ty → Type
  | .num => N
  | .bool => Bool

inductive Reason where
  | missing (keys : List String)
  | computation
  | user (message : String)

def Reason.isMissing : Reason → Bool
  | .missing _ => true
  | _ => false

def Reason.keys : Reason → List String
  | .missing keys => keys
  | _ => []

inductive Outcome (N : Type) (t : Ty) where
  | val (v : Val N t)
  | veto (reason : Reason)

namespace Outcome

variable {N : Type} {t : Ty}

def isVal : Outcome N t → Bool
  | .val _ => true
  | .veto _ => false

/-- A veto whose reason is not missing data. -/
def definitive : Outcome N t → Bool
  | .veto r => !r.isMissing
  | .val _ => false

theorem not_isVal_of_definitive {o : Outcome N t} (h : o.definitive = true) :
    o.isVal = false := by
  cases o <;> simp_all [definitive, isVal]

end Outcome

def Outcome.isBool {N : Type} (b : Bool) : Outcome N .bool → Bool
  | .val v => v == b
  | .veto _ => false

theorem Outcome.isVal_of_isBool {N : Type} {b : Bool} {o : Outcome N .bool}
    (h : o.isBool b = true) : o.isVal = true := by
  cases o <;> simp_all [Outcome.isBool, Outcome.isVal]

structure Analysis (N : Type) (t : Ty) where
  outcome : Outcome N t
  opn : List String
  ask : List String

namespace Analysis

variable {N : Type} {t : Ty}

def canYield (a : Analysis N t) : Bool := a.outcome.isVal || !a.ask.isEmpty

def askOrOpen (a : Analysis N t) : List String := if a.outcome.isVal then a.opn else a.ask

end Analysis

/-- Builds an analysis; a value asks for nothing (`CORE.md` 10.3). -/
def mk {N : Type} {t : Ty} (o : Outcome N t) (opn ask : List String) : Analysis N t :=
  { outcome := o, opn := opn, ask := if o.isVal then [] else ask }

section Combinators

variable {N : Type} {s s' t : Ty}

/-- Strict combination of two independent operands (`CORE.md` 7.4). -/
def combine2 (x : Outcome N s) (y : Outcome N s') (f : Val N s → Val N s' → Outcome N t) :
    Outcome N t :=
  match x, y with
  | .val v, .val w => f v w
  | .val _, .veto r => .veto r
  | .veto r, .val _ => .veto r
  | .veto r, .veto r' =>
    if r.isMissing then
      (if r'.isMissing then .veto (.missing (r.keys ++ r'.keys)) else .veto r')
    else .veto r

/-- Open keys of a strict operator (`CORE.md` 10.2). -/
def strictOpen (a : Analysis N s) (b : Analysis N s') : List String :=
  if a.outcome.definitive then (if a.opn = [] then [] else a.opn ++ b.opn)
  else if b.outcome.definitive then (if b.opn = [] then a.opn else a.opn ++ b.opn)
  else a.opn ++ b.opn

/-- Asked keys of a strict operator (`CORE.md` 10.3). -/
def strictAsk (a : Analysis N s) (b : Analysis N s') : List String :=
  if (a.outcome.definitive && a.opn.isEmpty) || (b.outcome.definitive && b.opn.isEmpty) then []
  else a.askOrOpen ++ b.askOrOpen

def strict2 (a : Analysis N s) (b : Analysis N s') (f : Val N s → Val N s' → Outcome N t) :
    Analysis N t :=
  mk (combine2 a.outcome b.outcome f) (strictOpen a b) (strictAsk a b)

def apply1 (x : Outcome N s) (f : Val N s → Outcome N t) : Outcome N t :=
  match x with
  | .val v => f v
  | .veto r => .veto r

def strict1 (a : Analysis N s) (f : Val N s → Outcome N t) : Analysis N t :=
  mk (apply1 a.outcome f) a.opn a.askOrOpen

/-- `and` (absorbing `false`) and `or` (absorbing `true`) (`CORE.md` 7.5). -/
def junctionOutcome (absorbing : Bool) (x y : Outcome N .bool) : Outcome N .bool :=
  if x.isBool absorbing || y.isBool absorbing then .val absorbing
  else if x.isBool (!absorbing) then y else x

def settledAbsorbing (absorbing : Bool) (a b : Analysis N .bool) : Bool :=
  (a.opn.isEmpty && a.outcome.isBool absorbing) || (b.opn.isEmpty && b.outcome.isBool absorbing)

def junction (absorbing : Bool) (a b : Analysis N .bool) : Analysis N .bool :=
  let keys := if settledAbsorbing absorbing a b then [] else a.opn ++ b.opn
  mk (junctionOutcome absorbing a.outcome b.outcome) keys keys

/-- `d unless c then b` (`CORE.md` 7.6). -/
def chooseOutcome (c : Outcome N .bool) (b d : Outcome N t) : Outcome N t :=
  match c with
  | .val true => b
  | .val false => d
  | .veto r => .veto r

def chooseA (c : Analysis N .bool) (b d : Analysis N t) : Analysis N t :=
  if c.opn = [] then
    match c.outcome with
    | .val true => b
    | .val false => d
    | .veto r => mk (.veto r) [] []
  else
    mk (chooseOutcome c.outcome b.outcome d.outcome)
      (c.opn ++ b.opn ++ d.opn)
      (if b.canYield || d.canYield then
        c.opn ++ (if b.canYield then b.ask else []) ++ (if d.canYield then d.ask else [])
      else [])

theorem chooseA_outcome (c : Analysis N .bool) (b d : Analysis N t) :
    (chooseA c b d).outcome = chooseOutcome c.outcome b.outcome d.outcome := by
  unfold chooseA
  split
  · cases h : c.outcome with
    | val v => cases v <;> simp [chooseOutcome]
    | veto r => simp [chooseOutcome, mk]
  · simp [mk]

end Combinators

/-! ## Terms and evaluation -/

inductive ArithOp where
  | add | sub | mul | div

inductive RelOp where
  | gt | le | eq

inductive Term (N : Type) : Ty → Type where
  | lit {t : Ty} (v : Val N t) : Term N t
  | param (t : Ty) (key : String) : Term N t
  | arith (op : ArithOp) (a b : Term N .num) : Term N .num
  | rel (op : RelOp) (a b : Term N .num) : Term N .bool
  | not (a : Term N .bool) : Term N .bool
  | and (a b : Term N .bool) : Term N .bool
  | or (a b : Term N .bool) : Term N .bool
  | choose {t : Ty} (d : Term N t) (c : Term N .bool) (b : Term N t) : Term N t
  | isVeto {t : Ty} (e : Term N t) : Term N .bool
  | veto {t : Ty} (message : String) : Term N t

/-- A request: the value of each open parameter that was provided. -/
def Env (N : Type) := (t : Ty) → String → Option (Val N t)

section Eval

variable {N : Type} (arith : ArithOp → N → N → Option N) (rel : RelOp → N → N → Bool)

def eval (σ : Env N) : {t : Ty} → Term N t → Analysis N t
  | _, .lit v => mk (.val v) [] []
  | t, .param _ k =>
    match σ t k with
    | some v => mk (.val v) [] []
    | none => mk (.veto (.missing [k])) [k] [k]
  | _, .arith op a b =>
    strict2 (eval σ a) (eval σ b) fun x y =>
      match arith op x y with
      | some z => .val z
      | none => .veto .computation
  | _, .rel op a b => strict2 (eval σ a) (eval σ b) fun x y => .val (rel op x y)
  | _, .not a => strict1 (eval σ a) fun x => .val (!x)
  | _, .and a b => junction false (eval σ a) (eval σ b)
  | _, .or a b => junction true (eval σ a) (eval σ b)
  | _, .choose d c b => chooseA (eval σ c) (eval σ b) (eval σ d)
  | _, .isVeto e => mk (.val (!(eval σ e).outcome.isVal)) (eval σ e).opn []
  | _, .veto m => mk (.veto (.user m)) [] []

end Eval

/-! ## Theorem 7: stability and intake -/

/-- `σ'` extends `σ` with values for keys that `σ` left unprovided. -/
def Extends {N : Type} (σ σ' : Env N) : Prop :=
  ∀ t k v, σ t k = some v → σ' t k = some v

/-- What theorem 7 says about one term, between a request (`a`) and an extension (`a'`). -/
structure Stable {N : Type} {t : Ty} (a a' : Analysis N t) : Prop where
  /-- No open keys: the outcome does not change. -/
  stable : a.opn = [] → a'.outcome = a.outcome
  /-- A veto that asks for nothing stays a veto. -/
  intake : a.outcome.isVal = false → a.ask = [] → a'.outcome.isVal = false

section Lemmas

variable {N : Type} {s s' t : Ty}

theorem combine2_left_definitive {x : Outcome N s} (y y' : Outcome N s')
    (f : Val N s → Val N s' → Outcome N t) (h : x.definitive = true) :
    combine2 x y f = combine2 x y' f := by
  cases x with
  | val v => simp [Outcome.definitive] at h
  | veto r =>
    simp [Outcome.definitive] at h
    cases y <;> cases y' <;> simp [combine2, h]

theorem combine2_isVal {x : Outcome N s} {y : Outcome N s'}
    {f : Val N s → Val N s' → Outcome N t} (h : (combine2 x y f).isVal = true) :
    x.isVal = true ∧ y.isVal = true := by
  cases x with
  | val v =>
    cases y with
    | val w => simp [Outcome.isVal]
    | veto r => simp [combine2, Outcome.isVal] at h
  | veto r =>
    cases y with
    | val w => simp [combine2, Outcome.isVal] at h
    | veto r' =>
      simp only [combine2] at h
      split at h <;> (try split at h) <;> simp [Outcome.isVal] at h

theorem mk_isVal_false {o : Outcome N t} {opn ask : List String}
    (h : (mk o opn ask).outcome.isVal = false) : (mk o opn ask).ask = ask := by
  simp_all [mk]

theorem strict2_stable {a a' : Analysis N s} {b b' : Analysis N s'}
    (f : Val N s → Val N s' → Outcome N t) (ha : Stable a a') (hb : Stable b b') :
    Stable (strict2 a b f) (strict2 a' b' f) where
  stable h := by
    simp only [strict2, mk] at h ⊢
    unfold strictOpen at h
    by_cases hda : a.outcome.definitive = true
    · simp only [hda, ite_true] at h
      by_cases ho : a.opn = []
      · rw [ha.stable ho]
        exact combine2_left_definitive _ _ f hda
      · simp_all
    · simp only [hda] at h
      by_cases hdb : b.outcome.definitive = true
      · simp only [hdb, ite_true, Bool.false_eq_true, ite_false] at h
        by_cases ho : b.opn = []
        · simp only [ho, ite_true] at h
          rw [ha.stable h, hb.stable ho]
        · simp_all
      · simp only [hdb, Bool.false_eq_true, ite_false, List.append_eq_nil_iff] at h
        rw [ha.stable h.1, hb.stable h.2]
  intake hv hask := by
    have hask' : strictAsk a b = [] := by
      have := mk_isVal_false hv
      simp only [strict2] at this hask
      rw [this] at hask
      exact hask
    simp only [strict2, mk] at hv ⊢
    unfold strictAsk at hask'
    by_cases hs : ((a.outcome.definitive && a.opn.isEmpty) ||
        (b.outcome.definitive && b.opn.isEmpty)) = true
    · cases hc : (combine2 a'.outcome b'.outcome f).isVal
      · rfl
      · have ⟨hva, hvb⟩ := combine2_isVal hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at hs
        rcases hs with ⟨hd, ho⟩ | ⟨hd, ho⟩
        · rw [ha.stable ho, Outcome.not_isVal_of_definitive hd] at hva
          exact absurd hva (by simp)
        · rw [hb.stable ho, Outcome.not_isVal_of_definitive hd] at hvb
          exact absurd hvb (by simp)
    · simp only [hs, Bool.false_eq_true, ite_false, List.append_eq_nil_iff] at hask'
      obtain ⟨hka, hkb⟩ := hask'
      cases hc : (combine2 a'.outcome b'.outcome f).isVal
      · rfl
      · have ⟨hva, hvb⟩ := combine2_isVal hc
        have hsa : a'.outcome = a.outcome := by
          cases hia : a.outcome.isVal
          · have := ha.intake hia (by simpa [Analysis.askOrOpen, hia] using hka)
            simp_all
          · exact ha.stable (by simpa [Analysis.askOrOpen, hia] using hka)
        have hsb : b'.outcome = b.outcome := by
          cases hib : b.outcome.isVal
          · have := hb.intake hib (by simpa [Analysis.askOrOpen, hib] using hkb)
            simp_all
          · exact hb.stable (by simpa [Analysis.askOrOpen, hib] using hkb)
        rw [hsa, hsb] at hc
        simp_all

theorem apply1_isVal {x : Outcome N s} {f : Val N s → Outcome N t}
    (h : (apply1 x f).isVal = true) : x.isVal = true := by
  cases x <;> simp_all [apply1, Outcome.isVal]

theorem strict1_stable {a a' : Analysis N s} (f : Val N s → Outcome N t) (ha : Stable a a') :
    Stable (strict1 a f) (strict1 a' f) where
  stable h := by
    simp only [strict1, mk] at h ⊢
    rw [ha.stable h]
  intake hv hask := by
    have hask' : a.askOrOpen = [] := by
      have := mk_isVal_false hv
      simp only [strict1] at this hask
      rw [this] at hask
      exact hask
    simp only [strict1, mk] at hv ⊢
    cases hc : (apply1 a'.outcome f).isVal
    · rfl
    · have hva := apply1_isVal hc
      cases hia : a.outcome.isVal
      · have := ha.intake hia (by simpa [Analysis.askOrOpen, hia] using hask')
        simp_all
      · rw [ha.stable (by simpa [Analysis.askOrOpen, hia] using hask')] at hc
        simp_all

theorem junctionOutcome_absorbing {absorbing : Bool} {x y : Outcome N .bool}
    (h : x.isBool absorbing = true ∨ y.isBool absorbing = true) :
    junctionOutcome absorbing x y = .val absorbing := by
  rcases h with h | h <;> simp [junctionOutcome, h]

theorem junction_stable (absorbing : Bool) {a a' b b' : Analysis N .bool}
    (ha : Stable a a') (hb : Stable b b') :
    Stable (junction absorbing a b) (junction absorbing a' b') where
  stable h := by
    simp only [junction, mk] at h ⊢
    by_cases hs : settledAbsorbing absorbing a b = true
    · simp only [settledAbsorbing, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at hs
      rcases hs with ⟨ho, hab⟩ | ⟨ho, hab⟩
      · rw [junctionOutcome_absorbing (Or.inl hab)]
        exact junctionOutcome_absorbing (Or.inl (by rw [ha.stable ho]; exact hab))
      · rw [junctionOutcome_absorbing (Or.inr hab)]
        exact junctionOutcome_absorbing (Or.inr (by rw [hb.stable ho]; exact hab))
    · simp only [hs, Bool.false_eq_true, ite_false, List.append_eq_nil_iff] at h
      rw [ha.stable h.1, hb.stable h.2]
  intake hv hask := by
    simp only [junction, mk] at hv hask ⊢
    simp only [hv, Bool.false_eq_true, ite_false] at hask
    by_cases hs : settledAbsorbing absorbing a b = true
    · simp only [settledAbsorbing, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at hs
      have habs : a.outcome.isBool absorbing = true ∨ b.outcome.isBool absorbing = true := by
        rcases hs with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      rw [junctionOutcome_absorbing habs] at hv
      simp [Outcome.isVal] at hv
    · simp only [hs, Bool.false_eq_true, ite_false, List.append_eq_nil_iff] at hask
      rw [ha.stable hask.1, hb.stable hask.2]
      exact hv

theorem chooseOutcome_not_isVal {c : Outcome N .bool} {b d : Outcome N t}
    (hb : b.isVal = false) (hd : d.isVal = false) : (chooseOutcome c b d).isVal = false := by
  cases c with
  | val v => cases v <;> simp [chooseOutcome, hb, hd]
  | veto r => simp [chooseOutcome, Outcome.isVal]

theorem chooseA_stable {c c' : Analysis N .bool} {b b' d d' : Analysis N t}
    (hc : Stable c c') (hb : Stable b b') (hd : Stable d d') :
    Stable (chooseA c b d) (chooseA c' b' d') where
  stable h := by
    rw [chooseA_outcome, chooseA_outcome]
    unfold chooseA at h
    by_cases ho : c.opn = []
    · rw [hc.stable ho]
      simp only [ho, ite_true] at h
      cases hco : c.outcome with
      | val v =>
        cases v
        · simp only [hco] at h
          simp [chooseOutcome, hd.stable h]
        · simp only [hco] at h
          simp [chooseOutcome, hb.stable h]
      | veto r => simp [chooseOutcome]
    · simp_all [mk]
  intake hv hask := by
    rw [chooseA_outcome] at hv ⊢
    unfold chooseA at hask
    by_cases ho : c.opn = []
    · rw [hc.stable ho]
      simp only [ho, ite_true] at hask
      cases hco : c.outcome with
      | val v =>
        cases v
        · simp only [hco] at hask
          rw [hco] at hv
          simp only [chooseOutcome] at hv ⊢
          exact hd.intake hv hask
        · simp only [hco] at hask
          rw [hco] at hv
          simp only [chooseOutcome] at hv ⊢
          exact hb.intake hv hask
      | veto r => simp [chooseOutcome, Outcome.isVal]
    · simp only [ho, ite_false, mk] at hask
      simp only [hv, Bool.false_eq_true, ite_false] at hask
      by_cases hy : (b.canYield || d.canYield) = true
      · simp_all
      · simp only [Bool.or_eq_true, not_or, Analysis.canYield, Bool.not_eq_true,
          Bool.not_eq_false', List.isEmpty_iff] at hy
        exact chooseOutcome_not_isVal (hb.intake hy.1.1 hy.1.2) (hd.intake hy.2.1 hy.2.2)

end Lemmas

section Main

variable {N : Type} (arith : ArithOp → N → N → Option N) (rel : RelOp → N → N → Bool)

/-- Theorem 7 of `CORE.md` for the fragment: every term is stable between a
request and any extension of it. -/
theorem eval_stable {σ σ' : Env N} (hext : Extends σ σ') :
    ∀ {t : Ty} (e : Term N t), Stable (eval arith rel σ e) (eval arith rel σ' e) := by
  intro t e
  induction e with
  | lit v => exact ⟨fun _ => rfl, fun hv _ => hv⟩
  | param t k =>
    simp only [eval]
    cases hk : σ t k with
    | some v =>
      rw [hext t k v hk]
      exact ⟨fun _ => rfl, fun hv _ => hv⟩
    | none =>
      exact ⟨fun h => by simp [mk] at h, fun _ h => by simp [mk, Outcome.isVal] at h⟩
  | arith op a b iha ihb => exact strict2_stable _ iha ihb
  | rel op a b iha ihb => exact strict2_stable _ iha ihb
  | not a iha => exact strict1_stable _ iha
  | and a b iha ihb => exact junction_stable false iha ihb
  | or a b iha ihb => exact junction_stable true iha ihb
  | choose d c b ihd ihc ihb => exact chooseA_stable ihc ihb ihd
  | isVeto e ihe =>
    refine ⟨fun h => ?_, fun hv _ => by simp [eval, mk, Outcome.isVal] at hv⟩
    simp only [eval, mk] at h ⊢
    rw [ihe.stable h]
  | veto m => exact ⟨fun _ => rfl, fun hv _ => hv⟩

/-- Stability: a term with no open keys keeps its outcome under every extension. -/
theorem stability {σ σ' : Env N} (hext : Extends σ σ') {t : Ty} (e : Term N t)
    (h : (eval arith rel σ e).opn = []) :
    (eval arith rel σ' e).outcome = (eval arith rel σ e).outcome :=
  (eval_stable arith rel hext e).stable h

/-- Intake: a vetoed term that asks for no keys stays vetoed under every extension. -/
theorem intake {σ σ' : Env N} (hext : Extends σ σ') {t : Ty} (e : Term N t)
    (hv : (eval arith rel σ e).outcome.isVal = false) (h : (eval arith rel σ e).ask = []) :
    (eval arith rel σ' e).outcome.isVal = false :=
  (eval_stable arith rel hext e).intake hv h

end Main

end LemmaCore
