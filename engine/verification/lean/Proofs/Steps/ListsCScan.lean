module
public import Proofs.Defined
public import Proofs.Determinism

/-! Package S3 (part C): `find`, `any` and `all` read the conditions of the elements of a list in
order, from the first, up to the first that decides. `findScan` and `quantScan` are that reading as
a function of the memo: the places read and the outcome, or the first place that the memo has no
outcome of (`need`), or the point where the rule has no rule (`stuck`: a condition that is a value
and no boolean). The Rust loops are refinements of these functions (`ListsCLoops`); here the
functions are tied to the relations `Finds` and `GetJunction` of the Lean. -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir

/-- What reading the conditions of the elements gives. -/
inductive Scan where
  | need (π : Place)
  | done (rs : List Place) (o : Outcome)
  | stuck

/-- The places read before: a place `π` that was read and did not decide. -/
def Scan.prepend (π : Place) : Scan → Scan
  | .need q => .need q
  | .done rs o => .done (π :: rs) o
  | .stuck => .stuck

/-- The conditions of `find`, from the position `k` of the elements `ts` (`Finds`). -/
noncomputable def findScan (M : Memo) (c : Ctx) (op : Expr) (Φ : Frame) (cond : Expr) :
    Nat → List Thunk → Scan
  | _, [] => .done [] (c.raise Φ (.match_ []))
  | k, t :: rest =>
    match M ⟨Φ.extend op t k, cond⟩ with
    | none => .need ⟨Φ.extend op t k, cond⟩
    | some (.val (.bool true)) =>
      match t with
      | .ready v => .done [⟨Φ.extend op t k, cond⟩] (.val v)
      | .pending e Ψ =>
        match M ⟨Ψ, e⟩ with
        | none => .need ⟨Ψ, e⟩
        | some o2 => .done [⟨Φ.extend op t k, cond⟩, ⟨Ψ, e⟩] o2
    | some (.val (.bool false)) =>
      (findScan M c op Φ cond (k + 1) rest).prepend ⟨Φ.extend op t k, cond⟩
    | some (.val _) => .stuck
    | some (.violation ss hs) => .done [⟨Φ.extend op t k, cond⟩] (.violation ss hs)

theorem findScan_finds {M : Memo} {c : Ctx} {op : Expr} {Φ : Frame} {cond : Expr} :
    ∀ (ts : List Thunk) (k : Nat) (rs : List Place) (o : Outcome),
      findScan M c op Φ cond k ts = .done rs o → Finds c M op Φ cond k ts rs o := by
  intro ts
  induction ts with
  | nil =>
    intro k rs o h
    simp only [findScan, Scan.done.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Finds.nil
  | cons t rest ih =>
    intro k rs o h
    cases hm : M ⟨Φ.extend op t k, cond⟩ with
    | none => simp [findScan, hm] at h
    | some o0 =>
      cases o0 with
      | violation ss hs =>
        simp only [findScan, hm, Scan.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Finds.other hm (by intro v hv; cases hv)
      | val v =>
        cases v with
        | bool b =>
          cases b
          · cases hr : findScan M c op Φ cond (k + 1) rest with
            | need q => simp [findScan, hm, hr, Scan.prepend] at h
            | stuck => simp [findScan, hm, hr, Scan.prepend] at h
            | done rs1 o1 =>
              simp only [findScan, hm, hr, Scan.prepend, Scan.done.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact Finds.isFalse hm (ih _ _ _ hr)
          · cases t with
            | ready v =>
              simp only [findScan, hm, Scan.done.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact Finds.isTrue hm Forces.ready
            | pending e Ψ =>
              cases hm2 : M ⟨Ψ, e⟩ with
              | none => simp [findScan, hm, hm2] at h
              | some o2 =>
                simp only [findScan, hm, hm2, Scan.done.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact Finds.isTrue hm (Forces.pending hm2)
        | _ => simp [findScan, hm] at h

theorem findScan_complete {c : Ctx} {M M' : Memo} {op : Expr} {Φ : Frame} {cond : Expr}
    (hext : ∀ x v, M x = some v → M' x = some v) :
    ∀ (ts : List Thunk) (k : Nat) (rs : List Place) (o : Outcome),
      Finds c M' op Φ cond k ts rs o →
      findScan M c op Φ cond k ts = .done rs o ∨
        ∃ q pre post, findScan M c op Φ cond k ts = .need q ∧ rs = pre ++ q :: post ∧
          M q = none ∧ ∀ r ∈ pre, M r ≠ none := by
  intro ts
  induction ts with
  | nil =>
    intro k rs o h
    cases h
    left; simp [findScan]
  | cons t rest ih =>
    intro k rs o h
    cases hm : M ⟨Φ.extend op t k, cond⟩ with
    | none =>
      right
      cases h with
      | isTrue hc hf => exact ⟨_, [], _, by simp [findScan, hm], rfl, hm, by simp⟩
      | isFalse hc hr => exact ⟨_, [], _, by simp [findScan, hm], rfl, hm, by simp⟩
      | other hc hn => exact ⟨_, [], [], by simp [findScan, hm], rfl, hm, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm
      cases h with
      | isTrue hc hf =>
        rw [hc] at h1
        cases h1
        cases hf with
        | ready => left; simp [findScan, hm]
        | @pending e Ψ o2 hp =>
          cases hm2 : M ⟨Ψ, e⟩ with
          | none =>
            right
            refine ⟨⟨Ψ, e⟩, [⟨Φ.extend op (.pending e Ψ) k, cond⟩], [], ?_, by simp, hm2, ?_⟩
            · simp [findScan, hm, hm2]
            · intro r hr
              simp only [List.mem_singleton] at hr
              subst hr; rw [hm]; simp
          | some o3 =>
            have h2 := hext _ _ hm2
            rw [hp] at h2
            cases h2
            left; simp [findScan, hm, hm2]
      | isFalse hc hr =>
        rw [hc] at h1
        cases h1
        rcases ih (k + 1) _ _ hr with h2 | ⟨q, pre, post, h2, h3, h4, h5⟩
        · left
          simp [findScan, hm, h2, Scan.prepend]
        · right
          refine ⟨q, ⟨Φ.extend op t k, cond⟩ :: pre, post, ?_, by simp [h3], h4, ?_⟩
          · simp [findScan, hm, h2, Scan.prepend]
          · intro r hr'
            simp only [List.mem_cons] at hr'
            rcases hr' with rfl | hr'
            · rw [hm]; simp
            · exact h5 r hr'
      | other hc hn =>
        rw [hc] at h1
        cases h1
        cases o with
        | val v => exact absurd rfl (hn v)
        | violation ss hs => left; simp [findScan, hm]

/-- The place that `findScan` needs has no outcome in the memo. -/
theorem findScan_need {M : Memo} {c : Ctx} {op : Expr} {Φ : Frame} {cond : Expr} :
    ∀ (ts : List Thunk) (k : Nat) (q : Place), findScan M c op Φ cond k ts = .need q → M q = none := by
  intro ts
  induction ts with
  | nil => intro k q h; simp [findScan] at h
  | cons t rest ih =>
    intro k q h
    cases hm : M ⟨Φ.extend op t k, cond⟩ with
    | none => simp only [findScan, hm, Scan.need.injEq] at h; subst h; exact hm
    | some o0 =>
      cases o0 with
      | violation ss hs => simp [findScan, hm] at h
      | val v =>
        cases v with
        | bool b =>
          cases b
          · cases hr : findScan M c op Φ cond (k + 1) rest with
            | need q1 =>
              simp only [findScan, hm, hr, Scan.prepend, Scan.need.injEq] at h
              subst h; exact ih _ _ hr
            | stuck => simp [findScan, hm, hr, Scan.prepend] at h
            | done rs1 o1 => simp [findScan, hm, hr, Scan.prepend] at h
          · cases t with
            | ready v => simp [findScan, hm] at h
            | pending e Ψ =>
              cases hm2 : M ⟨Ψ, e⟩ with
              | none => simp only [findScan, hm, hm2, Scan.need.injEq] at h; subst h; exact hm2
              | some o2 => simp [findScan, hm, hm2] at h
        | _ => simp [findScan, hm] at h

/-- `find` never gets to a condition that is a value and no boolean when a rule of an extension of
the memo exists. -/
theorem findScan_ne_stuck {c : Ctx} {M M' : Memo} {op : Expr} {Φ : Frame} {cond : Expr}
    {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome}
    (hext : ∀ x v, M x = some v → M' x = some v) (h : Finds c M' op Φ cond k ts rs o) :
    findScan M c op Φ cond k ts ≠ .stuck := by
  rcases findScan_complete hext ts k rs o h with h1 | ⟨q, pre, post, h1, _⟩ <;> rw [h1] <;> intro h2 <;> cases h2

/-- The places of the elements `ts` from the position `k`, each in the frame of its element. -/
def elemPlaces (op : Expr) (Φ : Frame) (e : Expr) : Nat → List Thunk → List Place
  | _, [] => []
  | k, t :: rest => ⟨Φ.extend op t k, e⟩ :: elemPlaces op Φ e (k + 1) rest

theorem elementPlaces_eq (op : Expr) (Φ : Frame) (e : Expr) (ts : List Thunk) :
    elementPlaces op Φ ts e = elemPlaces op Φ e 1 ts := by
  have : ∀ (k : Nat) (ts : List Thunk),
      ts.mapIdx (fun j t => (⟨Φ.extend op t (j + k), e⟩ : Place)) = elemPlaces op Φ e k ts := by
    intro k ts
    induction ts generalizing k with
    | nil => simp [elemPlaces]
    | cons t rest ih =>
      simp only [List.mapIdx_cons, elemPlaces, Nat.zero_add]
      congr 1
      rw [← ih (k + 1)]
      congr 1
      funext i t'
      simp only [Nat.add_assoc, Nat.add_comm 1 k]
  unfold elementPlaces
  exact this 1 ts

/-- What reading the outcomes of places gives up to the first that decides. -/
inductive JScan where
  | need (π : Place)
  | done (rs : List Place) (os : List Outcome)

def JScan.prepend (π : Place) (o : Outcome) : JScan → JScan
  | .need q => .need q
  | .done rs os => .done (π :: rs) (o :: os)

/-- The conditions of `any` and `all` (`GetJunction`). -/
noncomputable def quantScan (M : Memo) (b : Bool) (op : Expr) (Φ : Frame) (cond : Expr) :
    Nat → List Thunk → JScan
  | _, [] => .done [] []
  | k, t :: rest =>
    match M ⟨Φ.extend op t k, cond⟩ with
    | none => .need ⟨Φ.extend op t k, cond⟩
    | some o =>
      if o.IsBool b = true then .done [⟨Φ.extend op t k, cond⟩] [o]
      else (quantScan M b op Φ cond (k + 1) rest).prepend ⟨Φ.extend op t k, cond⟩ o

theorem quantScan_gets {M : Memo} {b : Bool} {op : Expr} {Φ : Frame} {cond : Expr} :
    ∀ (ts : List Thunk) (k : Nat) (rs : List Place) (os : List Outcome),
      quantScan M b op Φ cond k ts = .done rs os →
        GetJunction M b (elemPlaces op Φ cond k ts) rs os := by
  intro ts
  induction ts with
  | nil =>
    intro k rs os h
    simp only [quantScan, JScan.done.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact GetJunction.nil
  | cons t rest ih =>
    intro k rs os h
    unfold quantScan at h
    split at h
    · cases h
    · rename_i o hm
      split at h
      · rename_i hb
        simp only [JScan.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact GetJunction.hit hm hb
      · rename_i hb
        cases hr : quantScan M b op Φ cond (k + 1) rest with
        | need q => rw [hr] at h; simp [JScan.prepend] at h
        | done rs1 os1 =>
          rw [hr] at h
          simp only [JScan.prepend, JScan.done.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact GetJunction.next hm (by simpa using hb) (ih _ _ _ hr)

theorem quantScan_complete {M M' : Memo} {b : Bool} {op : Expr} {Φ : Frame} {cond : Expr} :
    ∀ (ts : List Thunk) (k : Nat) (rs : List Place) (os : List Outcome),
      (∀ x v, M x = some v → M' x = some v) →
      GetJunction M' b (elemPlaces op Φ cond k ts) rs os →
      quantScan M b op Φ cond k ts = .done rs os ∨
        ∃ q pre post, quantScan M b op Φ cond k ts = .need q ∧ rs = pre ++ q :: post ∧
          M q = none ∧ ∀ r ∈ pre, M r ≠ none := by
  intro ts
  induction ts with
  | nil =>
    intro k rs os hext h
    simp only [elemPlaces] at h
    cases h
    left; simp [quantScan]
  | cons t rest ih =>
    intro k rs os hext h
    simp only [elemPlaces] at h
    cases hm : M ⟨Φ.extend op t k, cond⟩ with
    | none =>
      right
      cases h with
      | hit hm' hd => exact ⟨_, [], [], by simp [quantScan, hm], rfl, hm, by simp⟩
      | next hm' hd hr => exact ⟨_, [], _, by simp [quantScan, hm], rfl, hm, by simp⟩
    | some o0 =>
      have h1 := hext _ _ hm
      cases h with
      | @hit _ _ o hm' hd =>
        rw [hm'] at h1; cases h1
        left; simp [quantScan, hm, hd]
      | @next _ ps' rs1 o os1 hm' hd hr =>
        rw [hm'] at h1; cases h1
        rcases ih (k + 1) rs1 os1 hext hr with h2 | ⟨q, pre, post, h2, h3, h4, h5⟩
        · left; simp [quantScan, hm, hd, h2, JScan.prepend]
        · right
          refine ⟨q, ⟨Φ.extend op t k, cond⟩ :: pre, post, ?_, by simp [h3], h4, ?_⟩
          · simp [quantScan, hm, hd, h2, JScan.prepend]
          · intro r hr'
            simp only [List.mem_cons] at hr'
            rcases hr' with rfl | hr'
            · rw [hm]; simp
            · exact h5 r hr'

theorem quantScan_len {M : Memo} {b : Bool} {op : Expr} {Φ : Frame} {cond : Expr} :
    ∀ (ts : List Thunk) (k : Nat) (rs : List Place) (os : List Outcome),
      quantScan M b op Φ cond k ts = .done rs os → rs.length ≤ ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro k rs os h
    simp only [quantScan, JScan.done.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons t rest ih =>
    intro k rs os h
    unfold quantScan at h
    split at h
    · cases h
    · split at h
      · simp only [JScan.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · cases hr : quantScan M b op Φ cond (k + 1) rest with
        | need q => rw [hr] at h; simp [JScan.prepend] at h
        | done rs1 os1 =>
          rw [hr] at h
          simp only [JScan.prepend, JScan.done.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := ih _ _ _ hr
          simp
          omega

end Lemma.Link.Lists
