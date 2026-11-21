import Generated.LemmaIr
import LemmaCore.Analysis

/-!
# The combinators of `lemma-ir` refine `LemmaCore.Analysis` (`core/VERIFIED.md`, proof 1)

`Generated.LemmaIr` is the Aeneas translation of `core/ir/src/analysis.rs`. For each
combinator, the translated function returns `ok` and its result, mapped to the model,
is the `LemmaCore` combinator of the mapped inputs.

The mapping: a `Vec` is its list, a key maps through `absKey`, a value through `absVal`
(`absKeys`, `absReason`, `absOutcome`, `absA`). The theorems assume what Rust leaves to
the instances: `Clone` on keys returns the key (`LawfulClone`), and `Boolean` reads and
makes the model's booleans (`LawfulBoolean`). A `Vec` holds at most `Usize.max`
elements, so the theorems bound the keys of their inputs (`keyCount`, `total`); a Rust
`Vec` cannot grow past that length either.

Loops are folds: `slice_loop` and `vec_loop` turn the translated loops over a slice and
over an owned vector into `List.foldl`, which each proof relates to the recursive
definition of the model.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {V K S T σ β A : Type}

/-! ## Basics -/

def LawfulClone (inst : core.clone.Clone K) : Prop := ∀ k, inst.clone k = ok k

theorem list_clone_eq {inst : core.clone.Clone K} (hc : LawfulClone inst) (l : List K) :
    List.clone inst.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.clone] at ih ⊢
    simp [List.mapM_with_length, ih, hc k, pure]

theorem clone_vec_eq {inst : core.clone.Clone K} (hc : LawfulClone inst) (v : alloc.vec.Vec K) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  simp [alloc.vec.CloneVec.clone, Slice.clone, list_clone_eq hc]

theorem append_eq {inst : core.clone.Clone K} (hc : LawfulClone inst) (out more : alloc.vec.Vec K)
    (h : out.val.length + more.val.length ≤ Usize.max) :
    ∃ r, analysis.append inst out (alloc.vec.Vec.deref more) = ok r ∧ r.val = out.val ++ more.val := by
  simp [analysis.append, alloc.vec.Vec.extend_from_slice, alloc.vec.Vec.deref, list_clone_eq hc, h]

theorem next_lt (s : Slice T) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i], ⟨s, i + 1⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, h]
  rfl

theorem next_ge (s : Slice T) (i : Nat) (h : s.val.length ≤ i) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next]
  omega


/-- The elements an owned iterator has left. -/
def itList (it : alloc.vec.into_iter.IntoIter T) : List T := alloc.vec.Vec.val it

theorem into_next_cons (it : alloc.vec.into_iter.IntoIter T) (x : T) (l : List T)
    (h : itList it = x :: l) :
    ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧ itList it' = l := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i h'
    simp [itList] at h
    simp [h] at h'
  · rename_i hd tl h'
    simp only [itList] at h
    rw [h] at h'
    simp only [List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨_, rfl, by simp [itList]⟩

theorem into_next_nil (it : alloc.vec.into_iter.IntoIter T) (h : itList it = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i hd tl h'
    simp only [itList] at h
    simp [h] at h'

/-- A loop over a slice iterator is a left fold over the elements it has left. -/
theorem slice_loop
    (body : core.slice.iter.Iter T × σ → Result (ControlFlow (core.slice.iter.Iter T × σ) β))
    (s : Slice T) (abs : σ → A) (f : A → T → A) (fin : σ → β) (Inv : Nat → σ → Prop)
    (hstep : ∀ i st, (h : i < s.val.length) → Inv i st →
      ∃ st', body (⟨s, i⟩, st) = ok (cont (⟨s, i + 1⟩, st')) ∧ Inv (i + 1) st' ∧
        abs st' = f (abs st) s.val[i])
    (hdone : ∀ i st, s.val.length ≤ i → body (⟨s, i⟩, st) = ok (done (fin st)))
    (i : Nat) (st : σ) (hi : Inv i st) :
    ∃ st', loop body (⟨s, i⟩, st) = ok (fin st') ∧ abs st' = (s.val.drop i).foldl f (abs st) := by
  induction h : s.val.length - i generalizing i st with
  | zero =>
    have hle : s.val.length ≤ i := by omega
    refine ⟨st, ?_, by simp [List.drop_eq_nil_of_le hle]⟩
    rw [loop, hdone i st hle]
    simp
  | succ k ih =>
    have hlt : i < s.val.length := by omega
    obtain ⟨st', hb, hinv, habs⟩ := hstep i st hlt hi
    obtain ⟨st'', hl, ha⟩ := ih (i + 1) st' hinv (by omega)
    refine ⟨st'', ?_, ?_⟩
    · rw [loop, hb]
      simpa using hl
    · rw [ha, habs, List.drop_eq_getElem_cons hlt, List.foldl_cons]

/-- A loop over an owned iterator is a left fold over the elements it has left. -/
theorem vec_loop
    (body : alloc.vec.into_iter.IntoIter T × σ →
      Result (ControlFlow (alloc.vec.into_iter.IntoIter T × σ) β))
    (abs : σ → A) (f : A → T → A) (fin : σ → β) (Inv : List T → σ → Prop)
    (hstep : ∀ it x l st, itList it = x :: l → Inv (x :: l) st →
      ∃ it' st', body (it, st) = ok (cont (it', st')) ∧ itList it' = l ∧ Inv l st' ∧
        abs st' = f (abs st) x)
    (hdone : ∀ it st, itList it = [] → body (it, st) = ok (done (fin st)))
    (it : alloc.vec.into_iter.IntoIter T) (st : σ) (hi : Inv (itList it) st) :
    ∃ st', loop body (it, st) = ok (fin st') ∧ abs st' = (itList it).foldl f (abs st) := by
  induction h : itList it generalizing it st with
  | nil =>
    refine ⟨st, ?_, by simp⟩
    rw [loop, hdone it st h]
    simp
  | cons x l ih =>
    rw [h] at hi
    obtain ⟨it', st', hb, hl, hinv, habs⟩ := hstep it x l st h hi
    obtain ⟨st'', hr, ha⟩ := ih it' st' (by rw [hl]; exact hinv) hl
    refine ⟨st'', ?_, ?_⟩
    · rw [loop, hb]
      simpa using hr
    · rw [ha, habs]
      simp


/-! ## The abstraction to `LemmaCore` -/

/-- The boolean a model value is, if it is one. -/
def asBool : LemmaCore.Value S → Option Bool
  | .bool b => some b
  | _ => none

/-- What the combinators assume of the `Boolean` instance: it reads and makes the
booleans of the model. -/
structure LawfulBoolean (inst : analysis.Boolean V) (absVal : V → LemmaCore.Value S) : Prop where
  as_bool : ∀ v, inst.as_bool v = ok (asBool (absVal v))
  from_bool : ∀ b, ∃ v, inst.from_bool b = ok v ∧ absVal v = .bool b

/-- The missing keys of an outcome. -/
def outcomeKeys : LemmaCore.Outcome S → Nat
  | .val _ => 0
  | .veto r => r.keys.length

/-- The keys an analysis holds, missing keys of its veto included. A `Vec` holds at most
`Usize.max` elements, so the theorems bound the keys of their inputs. -/
def keyCount (a : LemmaCore.Analysis S) : Nat :=
  outcomeKeys a.outcome + a.opn.length + a.ask.length + a.dflt.length

section Abs
variable (absKey : K → LemmaCore.Key) (absVal : V → LemmaCore.Value S)

def absKeys (ks : alloc.vec.Vec K) : List LemmaCore.Key := ks.val.map absKey

def absReason : analysis.Reason K → LemmaCore.Reason
  | .Missing ks => .missing (absKeys absKey ks)
  | .Computation => .computation
  | .InvalidData k => .invalidData (absKey k)
  | .User m => .user m
  | .BadRequest k => .badRequest (absKey k)
  | .OutOfFuel => .outOfFuel
  | .Bug => .bug

def absOutcome : analysis.Outcome V K → LemmaCore.Outcome S
  | .Val v => .val (absVal v)
  | .Veto r => .veto (absReason absKey r)

def absA (a : analysis.Analysis V K) : LemmaCore.Analysis S where
  outcome := absOutcome absKey absVal a.outcome
  opn := absKeys absKey a.opn
  ask := absKeys absKey a.ask
  dflt := absKeys absKey a.dflt

/-- The keys of a list of analyses. -/
def total (l : List (analysis.Analysis V K)) : Nat :=
  (l.map fun a => keyCount (absA absKey absVal a)).sum

@[simp] theorem absKeys_length (ks : alloc.vec.Vec K) : (absKeys absKey ks).length = ks.val.length := by
  simp [absKeys]

@[simp] theorem absA_outcome (a : analysis.Analysis V K) :
    (absA absKey absVal a).outcome = absOutcome absKey absVal a.outcome := rfl
@[simp] theorem absA_opn (a : analysis.Analysis V K) :
    (absA absKey absVal a).opn = absKeys absKey a.opn := rfl
@[simp] theorem absA_ask (a : analysis.Analysis V K) :
    (absA absKey absVal a).ask = absKeys absKey a.ask := rfl
@[simp] theorem absA_dflt (a : analysis.Analysis V K) :
    (absA absKey absVal a).dflt = absKeys absKey a.dflt := rfl

theorem absA_with_dflt (a : analysis.Analysis V K) (ds : alloc.vec.Vec K) :
    absA absKey absVal { a with dflt := ds } = { absA absKey absVal a with dflt := absKeys absKey ds } := rfl

theorem opn_le (a : analysis.Analysis V K) : a.opn.val.length ≤ keyCount (absA absKey absVal a) := by
  simp [keyCount]; omega
theorem ask_le (a : analysis.Analysis V K) : a.ask.val.length ≤ keyCount (absA absKey absVal a) := by
  simp [keyCount]; omega
theorem dflt_le (a : analysis.Analysis V K) : a.dflt.val.length ≤ keyCount (absA absKey absVal a) := by
  simp [keyCount]

theorem total_cons (a : analysis.Analysis V K) (l : List (analysis.Analysis V K)) :
    total absKey absVal (a :: l) = keyCount (absA absKey absVal a) + total absKey absVal l := by
  simp [total]

theorem total_drop (s : List (analysis.Analysis V K)) (i : Nat) (h : i < s.length) :
    total absKey absVal (s.drop i) = keyCount (absA absKey absVal s[i]) + total absKey absVal (s.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h, total_cons]

/-! ### Outcomes -/

theorem is_val_eq (o : analysis.Outcome V K) :
    analysis.Outcome.is_val o = ok (absOutcome absKey absVal o).isVal := by
  cases o <;> rfl

theorem definitive_eq (o : analysis.Outcome V K) :
    analysis.Outcome.definitive o = ok (absOutcome absKey absVal o).definitive := by
  cases o with
  | Val v => rfl
  | Veto r =>
    cases r <;> simp [analysis.Outcome.definitive, analysis.Reason.is_missing, absOutcome,
      absReason, LemmaCore.Outcome.definitive, LemmaCore.Reason.isMissing]

theorem is_bool_eq {inst : analysis.Boolean V} (hb : LawfulBoolean inst absVal)
    (o : analysis.Outcome V K) (b : Bool) :
    analysis.Outcome.is_bool inst o b = ok ((absOutcome absKey absVal o).isBool b) := by
  cases o with
  | Val v =>
    simp only [analysis.Outcome.is_bool, hb.as_bool, absOutcome]
    cases h : absVal v with
    | bool x => cases x <;> cases b <;> simp [asBool, LemmaCore.Outcome.isBool]
    | _ => simp [asBool, LemmaCore.Outcome.isBool]
  | Veto r => rfl

theorem is_empty_eq (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty v = ok v.val.isEmpty := by
  cases h : v.val <;> simp [alloc.vec.Vec.is_empty, h]

theorem can_yield_eq (a : analysis.Analysis V K) :
    analysis.Analysis.can_yield a = ok (absA absKey absVal a).canYield := by
  simp only [analysis.Analysis.can_yield, is_val_eq absKey absVal, is_empty_eq,
    LemmaCore.Analysis.canYield, absA_outcome, absA_ask]
  cases (absOutcome absKey absVal a.outcome).isVal <;> simp [absKeys]

theorem settled_definitive_eq (a : analysis.Analysis V K) :
    analysis.Analysis.settled_definitive a = ok (absA absKey absVal a).settledDefinitive := by
  simp only [analysis.Analysis.settled_definitive, definitive_eq absKey absVal,
    is_empty_eq, LemmaCore.Analysis.settledDefinitive, absA_outcome, absA_opn]
  cases (absOutcome absKey absVal a.outcome).definitive <;> simp [absKeys]

theorem mk_eq (o : analysis.Outcome V K) (opn ask dflt : alloc.vec.Vec K) :
    ∃ r, analysis.mk o opn ask dflt = ok r ∧
      absA absKey absVal r = LemmaCore.mk (absOutcome absKey absVal o) (absKeys absKey opn)
        (absKeys absKey ask) (absKeys absKey dflt) := by
  cases o <;> simp [analysis.mk, analysis.Outcome.is_val, absA, LemmaCore.mk, absOutcome,
    LemmaCore.Outcome.isVal, absKeys]

theorem foldl_append (g : analysis.Analysis V K → List LemmaCore.Key) (init : List LemmaCore.Key)
    (l : List (analysis.Analysis V K)) :
    l.foldl (fun acc a => acc ++ g a) init = init ++ (l.map g).flatten := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp] theorem absKeys_isEmpty (v : alloc.vec.Vec K) : (absKeys absKey v).isEmpty = v.val.isEmpty := by
  cases h : v.val <;> simp [absKeys, h]

@[simp] theorem absKeys_eq_nil (v : alloc.vec.Vec K) : (absKeys absKey v = []) ↔ v.val = [] := by
  simp [absKeys]

/-- The step of a loop that appends a key list of the current analysis. -/
theorem append_step {inst : core.clone.Clone K} (hc : LawfulClone inst) (s : Slice (analysis.Analysis V K))
    (i : Nat) (hi : i < s.val.length) (out more : alloc.vec.Vec K)
    (hm : more.val.length ≤ keyCount (absA absKey absVal s.val[i]))
    (hinv : out.val.length + total absKey absVal (s.val.drop i) ≤ Usize.max) :
    ∃ r, analysis.append inst out (alloc.vec.Vec.deref more) = ok r ∧
      r.val.length + total absKey absVal (s.val.drop (i + 1)) ≤ Usize.max ∧
      absKeys absKey r = absKeys absKey out ++ absKeys absKey more := by
  rw [total_drop absKey absVal s.val i hi] at hinv
  obtain ⟨r, hr, hv⟩ := append_eq hc out more (by omega)
  refine ⟨r, hr, ?_, by simp [absKeys, hv]⟩
  rw [hv, List.length_append]
  omega

/-- The step of a loop that keeps its key list. -/
theorem keep_step (s : Slice (analysis.Analysis V K)) (i : Nat) (hi : i < s.val.length)
    (out : alloc.vec.Vec K) (hinv : out.val.length + total absKey absVal (s.val.drop i) ≤ Usize.max) :
    out.val.length + total absKey absVal (s.val.drop (i + 1)) ≤ Usize.max := by
  rw [total_drop absKey absVal s.val i hi] at hinv
  omega

/-! ### `allDflt` -/

theorem all_dflt_eq {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (s : Slice (analysis.Analysis V K)) (h : total absKey absVal s.val ≤ Usize.max) :
    ∃ r, analysis.all_dflt inst s = ok r ∧
      absKeys absKey r = LemmaCore.allDflt (s.val.map (absA absKey absVal)) := by
  unfold analysis.all_dflt analysis.all_dflt_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, ha⟩ := slice_loop (fun p => analysis.all_dflt_loop.body inst p.1 p.2) s
    (absKeys absKey) (fun acc a => acc ++ absKeys absKey a.dflt) id
    (fun i out => out.val.length + total absKey absVal (s.val.drop i) ≤ Usize.max)
    (by
      intro i out hi hinv
      obtain ⟨r, hr, hb, hv⟩ := append_step absKey absVal hc s i hi out s.val[i].dflt
        (dflt_le absKey absVal _) hinv
      exact ⟨r, by simp [analysis.all_dflt_loop.body, next_lt s i hi, hr], hb, hv⟩)
    (by
      intro i out hi
      simp [analysis.all_dflt_loop.body, next_ge s i hi])
    0 (alloc.vec.Vec.new K) (by simpa using h)
  refine ⟨st, hl, ?_⟩
  rw [ha, foldl_append]
  simp [LemmaCore.allDflt, absKeys, List.map_map, Function.comp_def]

/-! ### `strictAsk` -/

theorem foldl_or_append (g : analysis.Analysis V K → List LemmaCore.Key)
    (p : analysis.Analysis V K → Bool) (init : List LemmaCore.Key) (b : Bool)
    (l : List (analysis.Analysis V K)) :
    l.foldl (fun acc a => (acc.1 ++ g a, acc.2 || p a)) (init, b) =
      (init ++ (l.map g).flatten, b || l.any p) := by
  induction l generalizing init b with
  | nil => simp
  | cons a l ih => simp [ih, Bool.or_assoc]

theorem strict_ask_eq {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (s : Slice (analysis.Analysis V K)) (h : total absKey absVal s.val ≤ Usize.max) :
    ∃ r, analysis.strict_ask inst s = ok r ∧
      absKeys absKey r = LemmaCore.strictAsk (s.val.map (absA absKey absVal)) := by
  unfold analysis.strict_ask analysis.strict_ask_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, ha⟩ := slice_loop (fun p => analysis.strict_ask_loop.body inst p.1 p.2.1 p.2.2) s
    (fun st => (absKeys absKey st.1, st.2))
    (fun acc a => (acc.1 ++ (absA absKey absVal a).askOrOpen,
      acc.2 || (absA absKey absVal a).settledDefinitive)) id
    (fun i st => st.1.val.length + total absKey absVal (s.val.drop i) ≤ Usize.max)
    (by
      rintro i ⟨out, settled⟩ hi hinv
      cases hv : (absOutcome absKey absVal s.val[i].outcome).isVal
      · obtain ⟨r, hr, hb, he⟩ := append_step absKey absVal hc s i hi out s.val[i].ask
          (ask_le absKey absVal _) hinv
        refine ⟨(r, settled || (absA absKey absVal s.val[i]).settledDefinitive), ?_, hb, ?_⟩
        · cases hs : (absA absKey absVal s.val[i]).settledDefinitive <;>
            simp [analysis.strict_ask_loop.body, next_lt s i hi,
              settled_definitive_eq absKey absVal, is_val_eq absKey absVal, hv, hr, hs]
        · simp [he, LemmaCore.Analysis.askOrOpen, hv]
      · obtain ⟨r, hr, hb, he⟩ := append_step absKey absVal hc s i hi out s.val[i].opn
          (opn_le absKey absVal _) hinv
        refine ⟨(r, settled || (absA absKey absVal s.val[i]).settledDefinitive), ?_, hb, ?_⟩
        · cases hs : (absA absKey absVal s.val[i]).settledDefinitive <;>
            simp [analysis.strict_ask_loop.body, next_lt s i hi,
              settled_definitive_eq absKey absVal, is_val_eq absKey absVal, hv, hr, hs]
        · simp [he, LemmaCore.Analysis.askOrOpen, hv])
    (by
      rintro i ⟨out, settled⟩ hi
      simp [analysis.strict_ask_loop.body, next_ge s i hi])
    0 (alloc.vec.Vec.new K, false) (by simpa using h)
  obtain ⟨out, settled⟩ := st
  simp only [id] at hl
  simp only [hl, bind_ok]
  rw [foldl_or_append] at ha
  simp only [Prod.mk.injEq, List.drop_zero, Bool.false_or] at ha
  obtain ⟨h1, h2⟩ := ha
  simp only [LemmaCore.strictAsk, List.any_map, List.map_map, Function.comp_def, ← h2]
  cases settled
  · exact ⟨out, rfl, by rw [h1]; simp [absKeys]⟩
  · exact ⟨alloc.vec.Vec.new K, rfl, by simp [absKeys]⟩

end Abs

/-! ### `strictOpen` -/

/-- The step of `strict_open` on the model: the keys so far and how far the scan has come. -/
def openStep (acc : List LemmaCore.Key × analysis.OpenScan) (a : LemmaCore.Analysis S) :
    List LemmaCore.Key × analysis.OpenScan :=
  match acc.2 with
  | .Before =>
    if a.outcome.definitive then
      (if a.opn = [] then (acc.1, .Stopped) else (acc.1 ++ a.opn, .All))
    else (acc.1 ++ a.opn, .Before)
  | .All => (acc.1 ++ a.opn, .All)
  | .Stopped => (acc.1, .Stopped)

/-- The open keys from a point of the scan on. -/
def openFrom : analysis.OpenScan → List (LemmaCore.Analysis S) → List LemmaCore.Key
  | .Before, l => LemmaCore.strictOpen l
  | .All, l => LemmaCore.allOpn l
  | .Stopped, _ => []

theorem foldl_openStep (l : List (LemmaCore.Analysis S)) (acc : List LemmaCore.Key)
    (m : analysis.OpenScan) : (l.foldl openStep (acc, m)).1 = acc ++ openFrom m l := by
  induction l generalizing acc m with
  | nil => cases m <;> simp [openFrom, LemmaCore.strictOpen, LemmaCore.allOpn]
  | cons a l ih =>
    cases m with
    | Before =>
      simp only [List.foldl_cons, openStep, openFrom, LemmaCore.strictOpen]
      by_cases hd : a.outcome.definitive = true
      · by_cases ho : a.opn = []
        · simp [hd, ho, ih, openFrom]
        · simp [hd, ho, ih, openFrom]
      · simp [hd, ih, openFrom]
    | All => simp [openStep, ih, openFrom, LemmaCore.allOpn]
    | Stopped => simp [openStep, ih, openFrom]

section Abs
variable (absKey : K → LemmaCore.Key) (absVal : V → LemmaCore.Value S)

theorem strict_open_eq {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (s : Slice (analysis.Analysis V K)) (h : total absKey absVal s.val ≤ Usize.max) :
    ∃ r, analysis.strict_open inst s = ok r ∧
      absKeys absKey r = LemmaCore.strictOpen (s.val.map (absA absKey absVal)) := by
  unfold analysis.strict_open analysis.strict_open_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, ha⟩ := slice_loop (fun p => analysis.strict_open_loop.body inst p.1 p.2.1 p.2.2) s
    (fun st => (absKeys absKey st.1, st.2)) (fun acc a => openStep acc (absA absKey absVal a))
    (fun st => st.1)
    (fun i st => st.1.val.length + total absKey absVal (s.val.drop i) ≤ Usize.max)
    (by
      rintro i ⟨out, m⟩ hi hinv
      obtain ⟨r, hr, hb, he⟩ := append_step absKey absVal hc s i hi out s.val[i].opn
        (opn_le absKey absVal _) hinv
      have hk := keep_step absKey absVal s i hi out hinv
      cases m with
      | Before =>
        cases hd : (absOutcome absKey absVal s.val[i].outcome).definitive
        · exact ⟨(r, .Before), by
            simp [analysis.strict_open_loop.body, next_lt s i hi, definitive_eq absKey absVal, hd, hr],
            hb, by simp [openStep, hd, he]⟩
        · by_cases ho : s.val[i].opn.val = []
          · exact ⟨(out, .Stopped), by
              simp [analysis.strict_open_loop.body, next_lt s i hi, definitive_eq absKey absVal, hd,
                is_empty_eq, ho],
              hk, by simp [openStep, hd, ho]⟩
          · exact ⟨(r, .All), by
              simp [analysis.strict_open_loop.body, next_lt s i hi, definitive_eq absKey absVal, hd,
                is_empty_eq, ho, hr],
              hb, by simp [openStep, hd, ho, he]⟩
      | All =>
        exact ⟨(r, .All), by simp [analysis.strict_open_loop.body, next_lt s i hi, hr], hb,
          by simp [openStep, he]⟩
      | Stopped =>
        exact ⟨(out, .Stopped), by simp [analysis.strict_open_loop.body, next_lt s i hi], hk,
          by simp [openStep]⟩)
    (by
      rintro i ⟨out, m⟩ hi
      simp [analysis.strict_open_loop.body, next_ge s i hi])
    0 (alloc.vec.Vec.new K, .Before) (by simpa using h)
  refine ⟨st.1, hl, ?_⟩
  have := congrArg Prod.fst ha
  simp only at this
  rw [this, ← List.foldl_map, foldl_openStep]
  simp [openFrom, absKeys]

/-! ### Junction keys -/

theorem junction_keys_eq {binst : analysis.Boolean V} (hb : LawfulBoolean binst absVal)
    {inst : core.clone.Clone K} (hc : LawfulClone inst) (absorbing : Bool)
    (s : Slice (analysis.Analysis V K)) (h : total absKey absVal s.val ≤ Usize.max) :
    ∃ r, analysis.junction_keys binst inst absorbing s = ok r ∧
      absKeys absKey r =
        (if (s.val.map (absA absKey absVal)).any
            (fun a => a.opn.isEmpty && a.outcome.isBool absorbing) then []
          else LemmaCore.allOpn (s.val.map (absA absKey absVal))) := by
  unfold analysis.junction_keys analysis.junction_keys_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, ha⟩ := slice_loop
    (fun p => analysis.junction_keys_loop.body binst inst absorbing p.1 p.2.1 p.2.2) s
    (fun st => (absKeys absKey st.1, st.2))
    (fun acc a => (acc.1 ++ (absA absKey absVal a).opn,
      acc.2 || ((absA absKey absVal a).opn.isEmpty &&
        (absA absKey absVal a).outcome.isBool absorbing))) id
    (fun i st => st.1.val.length + total absKey absVal (s.val.drop i) ≤ Usize.max)
    (by
      rintro i ⟨out, settled⟩ hi hinv
      obtain ⟨r, hr, hbd, he⟩ := append_step absKey absVal hc s i hi out s.val[i].opn
        (opn_le absKey absVal _) hinv
      refine ⟨(r, settled || ((absA absKey absVal s.val[i]).opn.isEmpty &&
        (absA absKey absVal s.val[i]).outcome.isBool absorbing)), ?_, hbd, by simp [he]⟩
      by_cases ho : s.val[i].opn.val = []
      · cases hbo : (absOutcome absKey absVal s.val[i].outcome).isBool absorbing <;>
          simp [analysis.junction_keys_loop.body, next_lt s i hi, is_empty_eq, ho, hr,
            is_bool_eq absKey absVal hb, hbo]
      · simp [analysis.junction_keys_loop.body, next_lt s i hi, is_empty_eq, ho, hr])
    (by
      rintro i ⟨out, settled⟩ hi
      simp [analysis.junction_keys_loop.body, next_ge s i hi])
    0 (alloc.vec.Vec.new K, false) (by simpa using h)
  obtain ⟨out, settled⟩ := st
  simp only [id] at hl
  simp only [hl, bind_ok]
  rw [foldl_or_append] at ha
  simp only [Prod.mk.injEq, List.drop_zero, Bool.false_or] at ha
  obtain ⟨h1, h2⟩ := ha
  simp only [List.any_map, Function.comp_def, ← h2, LemmaCore.allOpn, List.map_map]
  cases settled
  · exact ⟨out, rfl, by rw [h1]; simp [absKeys]⟩
  · exact ⟨alloc.vec.Vec.new K, rfl, by simp [absKeys]⟩

end Abs

/-! ### `vetoOf` and `allVals` -/

/-- `join_veto` on the model: the veto of a strict combination so far, then one more reason. -/
def joinA : Option LemmaCore.Reason → LemmaCore.Reason → Option LemmaCore.Reason
  | none, r => some r
  | some (.missing ks), .missing ks' => some (.missing (ks ++ ks'))
  | some (.missing _), r => some r
  | some d, _ => some d

def joinOpt (v : Option LemmaCore.Reason) : Option LemmaCore.Reason → Option LemmaCore.Reason
  | none => v
  | some r => joinA v r

theorem joinOpt_none (w : Option LemmaCore.Reason) : joinOpt none w = w := by
  cases w <;> rfl

def optKeys : Option LemmaCore.Reason → Nat
  | none => 0
  | some r => r.keys.length

theorem optKeys_joinA (v : Option LemmaCore.Reason) (r : LemmaCore.Reason) :
    optKeys (joinA v r) ≤ optKeys v + r.keys.length := by
  rcases v with _ | ⟨_ | _ | _ | _ | _ | _ | _⟩ <;>
    cases r <;> simp [joinA, optKeys, LemmaCore.Reason.keys]

theorem joinOpt_vetoOf_veto (v : Option LemmaCore.Reason) (r : LemmaCore.Reason)
    (os : List (LemmaCore.Outcome S)) :
    joinOpt v (LemmaCore.vetoOf (.veto r :: os)) = joinOpt (joinA v r) (LemmaCore.vetoOf os) := by
  rcases hw : LemmaCore.vetoOf os with _ | r'
  · rcases v with _ | ⟨_ | _ | _ | _ | _ | _ | _⟩ <;> cases r <;>
      simp [LemmaCore.vetoOf, hw, joinOpt, joinA, LemmaCore.Reason.isMissing]
  · rcases v with _ | ⟨_ | _ | _ | _ | _ | _ | _⟩ <;> cases r <;> cases r' <;>
      simp [LemmaCore.vetoOf, hw, joinOpt, joinA, LemmaCore.Reason.isMissing,
        LemmaCore.Reason.keys]

/-- The step of `strict_outcomes` on the model. -/
def outStep (acc : Option LemmaCore.Reason × List (LemmaCore.Value S) × Bool)
    (o : LemmaCore.Outcome S) : Option LemmaCore.Reason × List (LemmaCore.Value S) × Bool :=
  match o with
  | .val v => (acc.1, if acc.2.2 then acc.2.1 ++ [v] else acc.2.1, acc.2.2)
  | .veto r => (joinA acc.1 r, acc.2.1, false)

theorem foldl_outStep_veto (os : List (LemmaCore.Outcome S)) (v : Option LemmaCore.Reason)
    (vs : List (LemmaCore.Value S)) (b : Bool) :
    (os.foldl outStep (v, vs, b)).1 = joinOpt v (LemmaCore.vetoOf os) := by
  induction os generalizing v vs b with
  | nil => simp [LemmaCore.vetoOf, joinOpt]
  | cons o os ih =>
    cases o with
    | val x => simp [outStep, ih, LemmaCore.vetoOf]
    | veto r => simp [outStep, ih, joinOpt_vetoOf_veto]

theorem foldl_outStep_vals (os : List (LemmaCore.Outcome S)) (v : Option LemmaCore.Reason)
    (vs : List (LemmaCore.Value S)) (b : Bool) :
    (if (os.foldl outStep (v, vs, b)).2.2 then some (os.foldl outStep (v, vs, b)).2.1 else none) =
      (if b then (LemmaCore.allVals os).map (vs ++ ·) else none) := by
  induction os generalizing v vs b with
  | nil => cases b <;> simp [LemmaCore.allVals]
  | cons o os ih =>
    cases o with
    | val x =>
      rw [List.foldl_cons, show outStep (v, vs, b) (.val x) =
        (v, if b then vs ++ [x] else vs, b) from rfl, ih]
      cases b <;> simp [LemmaCore.allVals, Option.map_map, Function.comp_def]
    | veto r =>
      rw [List.foldl_cons, show outStep (v, vs, b) (.veto r) = (joinA v r, vs, false) from rfl, ih]
      cases b <;> simp [LemmaCore.allVals]

theorem push_eq (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    ∃ r, alloc.vec.Vec.push v x = ok r ∧ r.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have : v.val.length + 1 ≤ Usize.max := h
  simp [this]

section Abs
variable (absKey : K → LemmaCore.Key) (absVal : V → LemmaCore.Value S)

theorem join_veto_eq {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (acc : Option (analysis.Reason K)) (r : analysis.Reason K)
    (h : optKeys (acc.map (absReason absKey)) + (absReason absKey r).keys.length ≤ Usize.max) :
    ∃ x, analysis.join_veto inst acc r = ok x ∧
      x.map (absReason absKey) = joinA (acc.map (absReason absKey)) (absReason absKey r) := by
  rcases acc with _ | ⟨ks | _ | _ | _ | _ | _ | _⟩
  · exact ⟨some r, rfl, rfl⟩
  · cases r with
    | Missing more =>
      obtain ⟨y, hy, hv⟩ := append_eq hc ks more (by
        simpa [optKeys, absReason, LemmaCore.Reason.keys] using h)
      refine ⟨some (.Missing y), by simp [analysis.join_veto, hy], ?_⟩
      simp [absReason, joinA, absKeys, hv]
    | _ => exact ⟨_, rfl, rfl⟩
  all_goals exact ⟨_, rfl, by cases r <;> rfl⟩

/-- The keys and outcomes of the rest of a strict combination fit their vectors. -/
def OutInv (l : List (analysis.Analysis V K))
    (st : Option (analysis.Reason K) × alloc.vec.Vec V × Bool) : Prop :=
  optKeys (st.1.map (absReason absKey)) +
      (l.map fun a => outcomeKeys (absOutcome absKey absVal a.outcome)).sum ≤ Usize.max ∧
    st.2.1.val.length + l.length ≤ Usize.max

theorem strict_outcomes_eq {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (xs : alloc.vec.Vec (analysis.Analysis V K)) (h : total absKey absVal xs.val ≤ Usize.max) :
    ∃ veto vals, analysis.strict_outcomes inst xs = ok (veto, vals) ∧
      veto.map (absReason absKey) =
        LemmaCore.vetoOf ((xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome) ∧
      vals.map (fun vs => vs.val.map absVal) =
        LemmaCore.allVals ((xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome) := by
  obtain ⟨st, hl, ha⟩ := vec_loop
    (fun p => analysis.strict_outcomes_loop.body inst p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun st => (st.1.map (absReason absKey), st.2.1.val.map absVal, st.2.2))
    (fun acc a => outStep acc (absOutcome absKey absVal a.outcome)) id
    (OutInv absKey absVal)
    (by
      rintro it x l ⟨veto, vals, all⟩ hit ⟨h1, h2⟩
      obtain ⟨it', hn, hl'⟩ := into_next_cons it x l hit
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h1 h2
      cases hx : x.outcome with
      | Val v =>
        have hz : outcomeKeys (absOutcome absKey absVal x.outcome) = 0 := by
          simp [hx, absOutcome, outcomeKeys]
        cases all
        · refine ⟨it', (veto, vals, false), ?_, hl', ⟨by simp only; omega, by simp; omega⟩, ?_⟩
          · simp [analysis.strict_outcomes_loop.body, hn, hx]
          · simp [outStep, absOutcome]
        · obtain ⟨vals', hp, hv⟩ := push_eq vals v (by omega)
          refine ⟨it', (veto, vals', true), ?_, hl', ⟨by simp only; omega, by simp [hv]; omega⟩, ?_⟩
          · simp [analysis.strict_outcomes_loop.body, hn, hx, hp]
          · simp [outStep, absOutcome, hv]
      | Veto r =>
        have hr : outcomeKeys (absOutcome absKey absVal x.outcome) = (absReason absKey r).keys.length := by
          simp [hx, absOutcome, outcomeKeys]
        obtain ⟨veto', hj, hv⟩ := join_veto_eq absKey hc veto r (by omega)
        refine ⟨it', (veto', vals, false), ?_, hl', ⟨?_, by simp; omega⟩, ?_⟩
        · simp [analysis.strict_outcomes_loop.body, hn, hx, hj]
        · have := optKeys_joinA (veto.map (absReason absKey)) (absReason absKey r)
          simp only
          rw [hv]
          omega
        · simp [outStep, absOutcome, hv])
    (by
      rintro it ⟨veto, vals, all⟩ hit
      simp [analysis.strict_outcomes_loop.body, into_next_nil it hit])
    xs (none, alloc.vec.Vec.new V, true)
    (by
      refine ⟨?_, by simp [itList]⟩
      have : ((itList xs).map fun a => outcomeKeys (absOutcome absKey absVal a.outcome)).sum ≤
          total absKey absVal xs.val := by
        simp only [itList, total]
        apply List.sum_le_sum
        intro a _
        simp [keyCount]
        omega
      simp [optKeys]
      omega)
  have hl' : analysis.strict_outcomes_loop inst xs none (alloc.vec.Vec.new V) true = ok st := hl
  have e : analysis.strict_outcomes inst xs =
      (do
        let (veto, vals, all) ← analysis.strict_outcomes_loop inst xs none (alloc.vec.Vec.new V) true
        if all then ok (veto, some vals) else ok (veto, none)) := by
    unfold analysis.strict_outcomes
    exact bind_ok _ _
  rw [e, hl', bind_ok]
  obtain ⟨veto, vals, all⟩ := st
  have hos : (itList xs).map (fun a => absOutcome absKey absVal a.outcome) =
      (xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome := by
    simp [itList, Function.comp_def]
  rw [← List.foldl_map, hos] at ha
  generalize (xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome = os at ha ⊢
  have hveto : veto.map (absReason absKey) = (os.foldl outStep (none, [], true)).1 := by
    simpa using congrArg Prod.fst ha
  have hall : all = (os.foldl outStep (none, [], true)).2.2 := by
    simpa using congrArg (·.2.2) ha
  have hvs : vals.val.map absVal = (os.foldl outStep (none, [], true)).2.1 := by
    simpa using congrArg (·.2.1) ha
  have key := foldl_outStep_vals os none [] true
  rw [← hall, ← hvs] at key
  rw [foldl_outStep_veto] at hveto
  refine ⟨veto, if all then some vals else none, by cases all <;> rfl, by rw [hveto, joinOpt_none], ?_⟩
  simp only [ite_true, List.nil_append, Option.map_id'] at key
  cases all
  · simp only [Bool.false_eq_true, ite_false] at key ⊢
    exact key
  · simp only [ite_true, Option.map_some] at key ⊢
    exact key

/-! ## Strict operators -/

theorem deref_val (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- `strict` returns the parts of `LemmaCore.strict`: the veto (`vetoOf`), the values
(`allVals`), the open keys (`strictOpen`), the asked keys (`strictAsk`) and the
defaulted keys (`allDflt`). -/
theorem strict_refines {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (xs : alloc.vec.Vec (analysis.Analysis V K)) (h : total absKey absVal xs.val ≤ Usize.max) :
    ∃ p, analysis.strict inst xs = ok p ∧
      p.veto.map (absReason absKey) =
        LemmaCore.vetoOf ((xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome) ∧
      p.vals.map (fun vs => vs.val.map absVal) =
        LemmaCore.allVals ((xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome) ∧
      absKeys absKey p.opn = LemmaCore.strictOpen (xs.val.map (absA absKey absVal)) ∧
      absKeys absKey p.ask = LemmaCore.strictAsk (xs.val.map (absA absKey absVal)) ∧
      absKeys absKey p.dflt = LemmaCore.allDflt (xs.val.map (absA absKey absVal)) := by
  have hs : total absKey absVal (alloc.vec.Vec.deref xs).val ≤ Usize.max := by
    rw [deref_val]; exact h
  obtain ⟨opn, ho, eo⟩ := strict_open_eq absKey absVal hc _ hs
  obtain ⟨ask, ha, ea⟩ := strict_ask_eq absKey absVal hc _ hs
  obtain ⟨dflt, hd, ed⟩ := all_dflt_eq absKey absVal hc _ hs
  obtain ⟨veto, vals, hv, ev, evs⟩ := strict_outcomes_eq absKey absVal hc xs h
  rw [deref_val] at eo ea ed
  exact ⟨⟨veto, vals, opn, ask, dflt⟩, by simp [analysis.strict, ho, ha, hd, hv], ev, evs, eo, ea, ed⟩

end Abs

/-- `LemmaCore.combine` from the parts `strict` returns: the veto if there is one, else
the operator applied to the values. -/
def combineParts (veto : Option LemmaCore.Reason) (vals : Option (List (LemmaCore.Value S)))
    (f : List (LemmaCore.Value S) → LemmaCore.Outcome S) : LemmaCore.Outcome S :=
  match veto with
  | some r => .veto r
  | none =>
    match vals with
    | some vs => f vs
    | none => .veto .bug

/-- `LemmaCore.strict` is `mk` of its parts, combined by `combineParts`. -/
theorem strict_eq_parts (l : List (LemmaCore.Analysis S))
    (f : List (LemmaCore.Value S) → LemmaCore.Outcome S) :
    LemmaCore.strict l f =
      LemmaCore.mk
        (combineParts (LemmaCore.vetoOf (l.map LemmaCore.Analysis.outcome))
          (LemmaCore.allVals (l.map LemmaCore.Analysis.outcome)) f)
        (LemmaCore.strictOpen l) (LemmaCore.strictAsk l) (LemmaCore.allDflt l) := rfl

section Abs
variable (absKey : K → LemmaCore.Key) (absVal : V → LemmaCore.Value S)

/-- A caller that applies `f` to the parts `strict` returns and finishes with `mk` gets
`LemmaCore.strict`. -/
theorem strict_apply {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (xs : alloc.vec.Vec (analysis.Analysis V K)) (h : total absKey absVal xs.val ≤ Usize.max)
    (f : List (LemmaCore.Value S) → LemmaCore.Outcome S) :
    ∃ p, analysis.strict inst xs = ok p ∧
      LemmaCore.strict (xs.val.map (absA absKey absVal)) f =
        LemmaCore.mk
          (combineParts (p.veto.map (absReason absKey)) (p.vals.map fun vs => vs.val.map absVal) f)
          (absKeys absKey p.opn) (absKeys absKey p.ask) (absKeys absKey p.dflt) := by
  obtain ⟨p, hp, ev, evs, eo, ea, ed⟩ := strict_refines absKey absVal hc xs h
  exact ⟨p, hp, by rw [strict_eq_parts, ev, evs, eo, ea, ed]⟩

/-! ## Dependent terms -/

/-- `rest` has the shape of `LemmaCore.restOf sel g`: computed by `g` from the selector's
value, or the selector's own veto. -/
def RestOf (g : LemmaCore.Value S → LemmaCore.Analysis S) (sel : analysis.Analysis V K) :
    analysis.Rest V K → Prop
  | .Computed r => ∃ v, sel.outcome = .Val v ∧ absA absKey absVal r = g (absVal v)
  | .SelectorVeto => (absOutcome absKey absVal sel.outcome).isVal = false

/-- The keys of the rest. -/
def restKeys : analysis.Rest V K → Nat
  | .Computed r => keyCount (absA absKey absVal r)
  | .SelectorVeto => 0

theorem dependent_refines {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (g : LemmaCore.Value S → LemmaCore.Analysis S) (sel : analysis.Analysis V K)
    (rest : analysis.Rest V K) (hshape : RestOf absKey absVal g sel rest)
    (h : 2 * keyCount (absA absKey absVal sel) + restKeys absKey absVal rest ≤ Usize.max) :
    ∃ r, analysis.dependent inst sel rest = ok r ∧
      absA absKey absVal r =
        LemmaCore.dependent (absA absKey absVal sel) (LemmaCore.restOf (absA absKey absVal sel) g) := by
  have hso := opn_le absKey absVal sel
  have hsd := dflt_le absKey absVal sel
  cases rest with
  | Computed r =>
    obtain ⟨v, hv, hg⟩ := hshape
    simp only [restKeys] at h
    have hro := opn_le absKey absVal r
    have hra := ask_le absKey absVal r
    have hrd := dflt_le absKey absVal r
    obtain ⟨o1, h1, e1⟩ := append_eq hc sel.opn r.opn (by omega)
    obtain ⟨a1, h2, e2⟩ := append_eq hc sel.opn r.ask (by omega)
    obtain ⟨d1, h3, e3⟩ := append_eq hc sel.dflt r.dflt (by omega)
    obtain ⟨m, hm, em⟩ := mk_eq absKey absVal r.outcome o1 a1 d1
    refine ⟨m, ?_, ?_⟩
    · simp [analysis.dependent, is_val_eq absKey absVal, hv, absOutcome, LemmaCore.Outcome.isVal,
        clone_vec_eq hc, h1, h2, h3, hm, massert]
    · have hr : LemmaCore.restOf (absA absKey absVal sel) g = absA absKey absVal r := by
        simp [LemmaCore.restOf, hv, absOutcome, hg]
      rw [em, hr]
      simp [LemmaCore.dependent, absKeys, e1, e2, e3, hv, absOutcome, LemmaCore.Outcome.isVal]
  | SelectorVeto =>
    simp only [RestOf] at hshape
    obtain ⟨o1, h1, e1⟩ := append_eq hc sel.opn sel.opn (by omega)
    obtain ⟨d1, h3, e3⟩ := append_eq hc sel.dflt sel.dflt (by omega)
    obtain ⟨m, hm, em⟩ := mk_eq absKey absVal sel.outcome o1 sel.ask d1
    refine ⟨m, ?_, ?_⟩
    · simp [analysis.dependent, is_val_eq absKey absVal, hshape, clone_vec_eq hc, h1, h3, hm, massert]
    · have hr : LemmaCore.restOf (absA absKey absVal sel) g = absA absKey absVal sel := by
        cases ho : sel.outcome with
        | Val v => simp [ho, absOutcome, LemmaCore.Outcome.isVal] at hshape
        | Veto r => simp [LemmaCore.restOf, ho, absOutcome]
      rw [em, hr]
      simp [LemmaCore.dependent, absKeys, e1, e3, hshape]

/-! ## The veto probe -/

theorem is_veto_a_refines {binst : analysis.Boolean V} (hb : LawfulBoolean binst absVal)
    (a : analysis.Analysis V K) :
    ∃ r, analysis.is_veto_a binst a = ok r ∧
      absA absKey absVal r = LemmaCore.isVetoA (absA absKey absVal a) := by
  obtain ⟨t, ht, et⟩ := hb.from_bool (!(absOutcome absKey absVal a.outcome).isVal)
  obtain ⟨m, hm, em⟩ := mk_eq absKey absVal (.Val t) a.opn (alloc.vec.Vec.new K) a.dflt
  refine ⟨m, ?_, ?_⟩
  · simp [analysis.is_veto_a, is_val_eq absKey absVal, ht, hm]
  · rw [em]
    simp [LemmaCore.isVetoA, absOutcome, et, absKeys]

end Abs

/-! ## `and` and `or` -/

/-- The step of `junction_outcome` on the model: whether an operand absorbed, and the
first operand that is not the identity. -/
def junStep (absorbing : Bool) (acc : Bool × Option (LemmaCore.Outcome S)) (o : LemmaCore.Outcome S) :
    Bool × Option (LemmaCore.Outcome S) :=
  if o.isBool absorbing then (true, acc.2)
  else if o.isBool (!absorbing) then acc
  else (acc.1, match acc.2 with
    | none => some o
    | some first => some first)

theorem junStep_absorb {absorbing : Bool} {o : LemmaCore.Outcome S} (acc : Bool × Option (LemmaCore.Outcome S))
    (h1 : o.isBool absorbing = true) : junStep absorbing acc o = (true, acc.2) := by
  simp [junStep, h1]

theorem junStep_identity {absorbing : Bool} {o : LemmaCore.Outcome S} (acc : Bool × Option (LemmaCore.Outcome S))
    (h1 : o.isBool absorbing = false) (h2 : o.isBool (!absorbing) = true) :
    junStep absorbing acc o = acc := by
  simp [junStep, h1, h2]

theorem junStep_other {absorbing : Bool} {o : LemmaCore.Outcome S} (acc : Bool × Option (LemmaCore.Outcome S))
    (h1 : o.isBool absorbing = false) (h2 : o.isBool (!absorbing) = false) :
    junStep absorbing acc o = (acc.1, acc.2.or (some o)) := by
  rcases acc with ⟨b, _ | first⟩ <;> simp [junStep, h1, h2]

theorem foldl_junStep_fst (absorbing : Bool) (os : List (LemmaCore.Outcome S)) (b : Bool)
    (found : Option (LemmaCore.Outcome S)) :
    (os.foldl (junStep absorbing) (b, found)).1 = (b || os.any (·.isBool absorbing)) := by
  induction os generalizing b found with
  | nil => simp
  | cons o os ih =>
    rw [List.foldl_cons, List.any_cons]
    cases h1 : o.isBool absorbing
    · cases h2 : o.isBool (!absorbing)
      · rw [junStep_other _ h1 h2, ih]
        simp
      · rw [junStep_identity _ h1 h2, ih]
        simp
    · rw [junStep_absorb _ h1, ih]
      simp

theorem foldl_junStep_snd (absorbing : Bool) (os : List (LemmaCore.Outcome S)) (b : Bool)
    (found : Option (LemmaCore.Outcome S)) (h : os.any (·.isBool absorbing) = false) :
    (os.foldl (junStep absorbing) (b, found)).2 =
      found.or (os.find? (fun o => !o.isBool (!absorbing))) := by
  induction os generalizing b found with
  | nil => cases found <;> simp
  | cons o os ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.foldl_cons, List.find?_cons]
    cases h2 : o.isBool (!absorbing)
    · rw [junStep_other _ h.1 h2, ih _ _ h.2]
      cases found <;> simp
    · rw [junStep_identity _ h.1 h2, ih _ _ h.2]
      simp

section Abs
variable (absKey : K → LemmaCore.Key) (absVal : V → LemmaCore.Value S)

theorem junction_outcome_eq {binst : analysis.Boolean V} (hb : LawfulBoolean binst absVal)
    (absorbing : Bool) (xs : alloc.vec.Vec (analysis.Analysis V K)) :
    ∃ o, analysis.junction_outcome binst absorbing xs = ok o ∧
      absOutcome absKey absVal o =
        LemmaCore.junctionOutcome absorbing ((xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome) := by
  obtain ⟨st, hl, ha⟩ := vec_loop
    (fun p => analysis.junction_outcome_loop.body binst absorbing p.1 p.2.1 p.2.2)
    (fun st => (st.1, st.2.map (absOutcome absKey absVal)))
    (fun acc a => junStep absorbing acc (absOutcome absKey absVal a.outcome)) id
    (fun _ _ => True)
    (by
      rintro it x l ⟨absorbed, found⟩ hit -
      obtain ⟨it', hn, hl'⟩ := into_next_cons it x l hit
      by_cases h1 : (absOutcome absKey absVal x.outcome).isBool absorbing = true
      · refine ⟨it', (true, found), ?_, hl', trivial, ?_⟩
        · simp [analysis.junction_outcome_loop.body, hn, is_bool_eq absKey absVal hb, h1]
        · simp [junStep, h1]
      · by_cases h2 : (absOutcome absKey absVal x.outcome).isBool (!absorbing) = true
        · refine ⟨it', (absorbed, found), ?_, hl', trivial, ?_⟩
          · simp [analysis.junction_outcome_loop.body, hn, is_bool_eq absKey absVal hb, h1, h2]
          · simp [junStep, h1, h2]
        · cases found with
          | none =>
            refine ⟨it', (absorbed, some x.outcome), ?_, hl', trivial, ?_⟩
            · simp [analysis.junction_outcome_loop.body, hn, is_bool_eq absKey absVal hb, h1, h2]
            · simp [junStep, h1, h2]
          | some first =>
            refine ⟨it', (absorbed, some first), ?_, hl', trivial, ?_⟩
            · simp [analysis.junction_outcome_loop.body, hn, is_bool_eq absKey absVal hb, h1]
            · simp [junStep, h1, h2])
    (by
      rintro it ⟨absorbed, found⟩ hit
      simp [analysis.junction_outcome_loop.body, into_next_nil it hit])
    xs (false, none) trivial
  have hl' : analysis.junction_outcome_loop binst xs absorbing false none = ok st := hl
  have e : analysis.junction_outcome binst absorbing xs =
      (do
        let (absorbed, found) ← analysis.junction_outcome_loop binst xs absorbing false none
        if absorbed then
          let t ← binst.from_bool absorbing
          ok (analysis.Outcome.Val t)
        else
          match found with
          | none =>
            let t ← binst.from_bool (¬ absorbing)
            ok (analysis.Outcome.Val t)
          | some outcome => ok outcome) := by
    unfold analysis.junction_outcome
    exact bind_ok _ _
  rw [e, hl', bind_ok]
  obtain ⟨absorbed, found⟩ := st
  have hos : (itList xs).map (fun a => absOutcome absKey absVal a.outcome) =
      (xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome := by
    simp [itList, Function.comp_def]
  rw [← List.foldl_map, hos] at ha
  generalize (xs.val.map (absA absKey absVal)).map LemmaCore.Analysis.outcome = os at ha ⊢
  have h1 : absorbed = (os.foldl (junStep absorbing) (false, none)).1 := by
    simpa using congrArg Prod.fst ha
  have h2 : found.map (absOutcome absKey absVal) = (os.foldl (junStep absorbing) (false, none)).2 := by
    simpa using congrArg Prod.snd ha
  rw [foldl_junStep_fst, Bool.false_or] at h1
  unfold LemmaCore.junctionOutcome
  cases absorbed
  · rw [foldl_junStep_snd _ _ _ _ h1.symm] at h2
    simp only [Option.none_or] at h2
    rw [← h1]
    cases found with
    | none =>
      obtain ⟨t, ht, et⟩ := hb.from_bool (!absorbing)
      refine ⟨.Val t, by simp [ht], ?_⟩
      simp only [Option.map_none] at h2
      simp [← h2, absOutcome, et]
    | some o =>
      refine ⟨o, by simp, ?_⟩
      simp only [Option.map_some] at h2
      simp [← h2]
  · obtain ⟨t, ht, et⟩ := hb.from_bool absorbing
    refine ⟨.Val t, by simp [ht], ?_⟩
    rw [← h1]
    simp [absOutcome, et]

theorem junction_refines {binst : analysis.Boolean V} (hb : LawfulBoolean binst absVal)
    {inst : core.clone.Clone K} (hc : LawfulClone inst) (absorbing : Bool)
    (xs : alloc.vec.Vec (analysis.Analysis V K)) (h : total absKey absVal xs.val ≤ Usize.max) :
    ∃ r, analysis.junction binst inst absorbing xs = ok r ∧
      absA absKey absVal r = LemmaCore.junction absorbing (xs.val.map (absA absKey absVal)) := by
  have hs : total absKey absVal (alloc.vec.Vec.deref xs).val ≤ Usize.max := by
    rw [deref_val]; exact h
  obtain ⟨keys, hk, ek⟩ := junction_keys_eq absKey absVal hb hc absorbing _ hs
  obtain ⟨dflt, hd, ed⟩ := all_dflt_eq absKey absVal hc _ hs
  obtain ⟨o, ho, eo⟩ := junction_outcome_eq absKey absVal hb absorbing xs
  obtain ⟨m, hm, em⟩ := mk_eq absKey absVal o keys keys dflt
  rw [deref_val] at ek ed
  refine ⟨m, by simp [analysis.junction, hk, hd, ho, clone_vec_eq hc, hm], ?_⟩
  rw [em, eo, ek, ed]
  rfl

/-! ## `choose` -/

theorem choose_outcome_eq {binst : analysis.Boolean V} (hb : LawfulBoolean binst absVal)
    (c b d : analysis.Outcome V K) :
    ∃ o, analysis.choose_outcome binst c b d = ok o ∧
      absOutcome absKey absVal o =
        LemmaCore.chooseOutcome (absOutcome absKey absVal c) (absOutcome absKey absVal b)
          (absOutcome absKey absVal d) := by
  cases c with
  | Val v =>
    cases hv : absVal v with
    | bool x =>
      cases x
      · exact ⟨d, by simp [analysis.choose_outcome, hb.as_bool, hv, asBool], by
          simp [absOutcome, hv, LemmaCore.chooseOutcome]⟩
      · exact ⟨b, by simp [analysis.choose_outcome, hb.as_bool, hv, asBool], by
          simp [absOutcome, hv, LemmaCore.chooseOutcome]⟩
    | _ =>
      exact ⟨.Veto .Bug, by simp [analysis.choose_outcome, hb.as_bool, hv, asBool], by
        simp [absOutcome, absReason, hv, LemmaCore.chooseOutcome]⟩
  | Veto r => exact ⟨.Veto r, rfl, rfl⟩

theorem choose_a_refines {binst : analysis.Boolean V} (hb : LawfulBoolean binst absVal)
    {inst : core.clone.Clone K} (hc : LawfulClone inst) (c b d : analysis.Analysis V K)
    (h : keyCount (absA absKey absVal c) + keyCount (absA absKey absVal b) +
      keyCount (absA absKey absVal d) ≤ Usize.max) :
    ∃ r, analysis.choose_a binst inst c b d = ok r ∧
      absA absKey absVal r =
        LemmaCore.chooseA (absA absKey absVal c) (absA absKey absVal b) (absA absKey absVal d) := by
  have := opn_le absKey absVal c
  have := ask_le absKey absVal c
  have := dflt_le absKey absVal c
  have := opn_le absKey absVal b
  have := ask_le absKey absVal b
  have := dflt_le absKey absVal b
  have := opn_le absKey absVal d
  have := ask_le absKey absVal d
  have := dflt_le absKey absVal d
  obtain ⟨v, hv, ev⟩ := append_eq hc c.dflt b.dflt (by omega)
  obtain ⟨ds, hds, eds⟩ := append_eq hc v d.dflt (by rw [ev, List.length_append]; omega)
  have hdsA : absKeys absKey ds =
      (absA absKey absVal c).dflt ++ (absA absKey absVal b).dflt ++ (absA absKey absVal d).dflt := by
    simp [absKeys, eds, ev]
  by_cases hco : c.opn.val = []
  · have hcoA : (absA absKey absVal c).opn = [] := by simp [hco]
    cases hcv : c.outcome with
    | Val x =>
      cases hx : absVal x with
      | bool y =>
        cases y
        · refine ⟨{ d with dflt := ds }, ?_, ?_⟩
          · simp [analysis.choose_a, hv, hds, is_empty_eq, hco, hcv, hb.as_bool, hx, asBool]
          · have hc' : (absA absKey absVal c).outcome = .val (.bool false) := by
              simp [hcv, absOutcome, hx]
            simp only [LemmaCore.chooseA, hcoA, ite_true, hc']
            rw [absA_with_dflt, hdsA]
        · refine ⟨{ b with dflt := ds }, ?_, ?_⟩
          · simp [analysis.choose_a, hv, hds, is_empty_eq, hco, hcv, hb.as_bool, hx, asBool]
          · have hc' : (absA absKey absVal c).outcome = .val (.bool true) := by
              simp [hcv, absOutcome, hx]
            simp only [LemmaCore.chooseA, hcoA, ite_true, hc']
            rw [absA_with_dflt, hdsA]
      | _ =>
        obtain ⟨m, hm, em⟩ := mk_eq absKey absVal (.Veto .Bug) (alloc.vec.Vec.new K)
          (alloc.vec.Vec.new K) ds
        refine ⟨m, ?_, ?_⟩
        · simp [analysis.choose_a, hv, hds, is_empty_eq, hco, hcv, hb.as_bool, hx, asBool, hm]
        · simp only [LemmaCore.chooseA, hcoA, ite_true, absA_outcome, hcv, absOutcome, hx, em, hdsA]
          simp [absReason, absKeys]
    | Veto r =>
      obtain ⟨m, hm, em⟩ := mk_eq absKey absVal (.Veto r) (alloc.vec.Vec.new K)
        (alloc.vec.Vec.new K) ds
      refine ⟨m, ?_, ?_⟩
      · simp [analysis.choose_a, hv, hds, is_empty_eq, hco, hcv, hm]
      · simp only [LemmaCore.chooseA, hcoA, ite_true, absA_outcome, hcv, absOutcome, em, hdsA]
        simp [absKeys]
  · have hcoA : (absA absKey absVal c).opn ≠ [] := by simp [hco]
    obtain ⟨v2, hv2, ev2⟩ := append_eq hc c.opn b.opn (by omega)
    obtain ⟨opn, hopn, eopn⟩ := append_eq hc v2 d.opn (by rw [ev2, List.length_append]; omega)
    obtain ⟨o, ho, eo⟩ := choose_outcome_eq absKey absVal hb c.outcome b.outcome d.outcome
    have hopnA : absKeys absKey opn =
        (absA absKey absVal c).opn ++ (absA absKey absVal b).opn ++ (absA absKey absVal d).opn := by
      simp [absKeys, eopn, ev2]
    have hfin : ∀ ask : alloc.vec.Vec K, ∀ m, analysis.mk o opn ask ds = ok m →
        absKeys absKey ask =
          (if (absA absKey absVal b).canYield || (absA absKey absVal d).canYield then
            (absA absKey absVal c).opn ++
              (if (absA absKey absVal b).canYield then (absA absKey absVal b).ask else []) ++
              (if (absA absKey absVal d).canYield then (absA absKey absVal d).ask else [])
          else []) →
        absA absKey absVal m =
          LemmaCore.chooseA (absA absKey absVal c) (absA absKey absVal b) (absA absKey absVal d) := by
      intro ask m hm eask
      obtain ⟨m', hm', em'⟩ := mk_eq absKey absVal o opn ask ds
      rw [hm] at hm'
      simp only [ok.injEq] at hm'
      subst hm'
      rw [em']
      simp only [LemmaCore.chooseA, hcoA, ite_false, absA_outcome, hdsA, hopnA, eask, eo]
    cases hby : (absA absKey absVal b).canYield <;> cases hdy : (absA absKey absVal d).canYield
    · obtain ⟨m, hm, -⟩ := mk_eq absKey absVal o opn (alloc.vec.Vec.new K) ds
      refine ⟨m, ?_, hfin _ m hm (by simp [hby, hdy, absKeys])⟩
      simp [analysis.choose_a, hv, hds, is_empty_eq, hco, can_yield_eq absKey absVal, hby, hdy,
        clone_vec_eq hc, hv2, hopn, ho, hm]
    · obtain ⟨a2, ha2, ea2⟩ := append_eq hc c.opn d.ask (by omega)
      obtain ⟨m, hm, -⟩ := mk_eq absKey absVal o opn a2 ds
      refine ⟨m, ?_, hfin _ m hm (by simp [hby, hdy, absKeys, ea2])⟩
      simp [analysis.choose_a, hv, hds, is_empty_eq, hco, can_yield_eq absKey absVal, hby, hdy,
        clone_vec_eq hc, hv2, hopn, ho, hm, ha2]
    · obtain ⟨a1, ha1, ea1⟩ := append_eq hc c.opn b.ask (by omega)
      obtain ⟨m, hm, -⟩ := mk_eq absKey absVal o opn a1 ds
      refine ⟨m, ?_, hfin _ m hm (by simp [hby, hdy, absKeys, ea1])⟩
      simp [analysis.choose_a, hv, hds, is_empty_eq, hco, can_yield_eq absKey absVal, hby, hdy,
        clone_vec_eq hc, hv2, hopn, ho, hm, ha1]
    · obtain ⟨a1, ha1, ea1⟩ := append_eq hc c.opn b.ask (by omega)
      obtain ⟨a2, ha2, ea2⟩ := append_eq hc a1 d.ask (by rw [ea1, List.length_append]; omega)
      obtain ⟨m, hm, -⟩ := mk_eq absKey absVal o opn a2 ds
      refine ⟨m, ?_, hfin _ m hm (by simp [hby, hdy, absKeys, ea2, ea1])⟩
      simp [analysis.choose_a, hv, hds, is_empty_eq, hco, can_yield_eq absKey absVal, hby, hdy,
        clone_vec_eq hc, hv2, hopn, ho, hm, ha1, ha2]

/-! ## `find` -/

theorem no_match_eq : ∃ r, analysis.no_match V K = ok r ∧
    absA absKey absVal r = (LemmaCore.noMatch : LemmaCore.Analysis S) := by
  obtain ⟨m, hm, em⟩ := mk_eq absKey absVal (.Veto .Computation : analysis.Outcome V K)
    (alloc.vec.Vec.new K) (alloc.vec.Vec.new K) (alloc.vec.Vec.new K)
  exact ⟨m, by simp [analysis.no_match, hm], by rw [em]; simp [LemmaCore.noMatch, absOutcome, absReason, absKeys]⟩

end Abs

theorem outcomeKeys_chooseOutcome (c b d : LemmaCore.Outcome S) :
    outcomeKeys (LemmaCore.chooseOutcome c b d) ≤ outcomeKeys c + outcomeKeys b + outcomeKeys d := by
  unfold LemmaCore.chooseOutcome
  split <;> simp [outcomeKeys, LemmaCore.Reason.keys]
  omega

theorem keyCount_mk (o : LemmaCore.Outcome S) (opn ask dflt : List LemmaCore.Key) :
    keyCount (LemmaCore.mk o opn ask dflt) ≤ outcomeKeys o + opn.length + ask.length + dflt.length := by
  unfold LemmaCore.mk keyCount
  split <;> simp

/-- `choose` holds at most the keys of its parts, the condition's open keys twice. -/
theorem keyCount_chooseA (c b d : LemmaCore.Analysis S) :
    keyCount (LemmaCore.chooseA c b d) ≤ 2 * keyCount c + keyCount b + keyCount d := by
  have hm := keyCount_mk (S := S)
  unfold LemmaCore.chooseA
  simp only [keyCount] at hm ⊢
  split
  · split
    · simp; omega
    · simp; omega
    · have := hm (.veto .bug) [] [] (c.dflt ++ b.dflt ++ d.dflt)
      simp [outcomeKeys, LemmaCore.Reason.keys] at this ⊢; omega
    · rename_i r hr
      have := hm (.veto r) [] [] (c.dflt ++ b.dflt ++ d.dflt)
      simp [outcomeKeys, hr] at this ⊢; omega
  · have h1 := hm (LemmaCore.chooseOutcome c.outcome b.outcome d.outcome) (c.opn ++ b.opn ++ d.opn)
      (if b.canYield || d.canYield then
        c.opn ++ (if b.canYield then b.ask else []) ++ (if d.canYield then d.ask else []) else [])
      (c.dflt ++ b.dflt ++ d.dflt)
    have h2 := outcomeKeys_chooseOutcome c.outcome b.outcome d.outcome
    have h3 : (if b.canYield || d.canYield then
        c.opn ++ (if b.canYield then b.ask else []) ++ (if d.canYield then d.ask else [])
        else []).length ≤ c.opn.length + b.ask.length + d.ask.length := by
      cases b.canYield <;> cases d.canYield <;> simp
      omega
    simp only [List.length_append] at h1 ⊢
    omega

/-- `findA` as the right fold it is. -/
theorem findA_foldr (l : List (LemmaCore.Analysis S × LemmaCore.Analysis S)) :
    LemmaCore.findA l = l.foldr (fun p acc => LemmaCore.chooseA p.1 p.2 acc) LemmaCore.noMatch := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [LemmaCore.findA, ih]; rfl

section Abs
variable (absKey : K → LemmaCore.Key) (absVal : V → LemmaCore.Value S)

/-- The keys of a pair of condition and element, the condition counted twice. -/
def pairKeys (p : analysis.Analysis V K × analysis.Analysis V K) : Nat :=
  2 * keyCount (absA absKey absVal p.1) + keyCount (absA absKey absVal p.2)

theorem find_a_refines {binst : analysis.Boolean V} (hb : LawfulBoolean binst absVal)
    {inst : core.clone.Clone K} (hc : LawfulClone inst)
    (pairs : alloc.vec.Vec (analysis.Analysis V K × analysis.Analysis V K))
    (h : (pairs.val.map (pairKeys absKey absVal)).sum ≤ Usize.max) :
    ∃ r, analysis.find_a binst inst pairs = ok r ∧
      absA absKey absVal r =
        LemmaCore.findA (pairs.val.map fun p => (absA absKey absVal p.1, absA absKey absVal p.2)) := by
  obtain ⟨acc0, h0, e0⟩ := no_match_eq absKey absVal (V := V) (K := K) (S := S)
  let rev : alloc.vec.into_iter.IntoIter (analysis.Analysis V K × analysis.Analysis V K) :=
    ({ slice := core.slice.Slice.reverse pairs.slice } : alloc.vec.Vec _)
  have hrev : itList rev = pairs.val.reverse := by
    simp [rev, itList, core.slice.Slice.reverse, alloc.vec.Vec.val]
  obtain ⟨st, hl, ha⟩ := vec_loop
    (fun p => analysis.find_a_loop.body binst inst p.1 p.2)
    (absA absKey absVal) (fun acc p => LemmaCore.chooseA (absA absKey absVal p.1) (absA absKey absVal p.2) acc) id
    (fun l acc => keyCount (absA absKey absVal acc) + (l.map (pairKeys absKey absVal)).sum ≤ Usize.max)
    (by
      rintro it ⟨c, e⟩ l acc hit hinv
      obtain ⟨it', hn, hl'⟩ := into_next_cons it (c, e) l hit
      simp only [List.map_cons, List.sum_cons, pairKeys] at hinv
      obtain ⟨r, hr, er⟩ := choose_a_refines absKey absVal hb hc c e acc (by omega)
      have hk := keyCount_chooseA (absA absKey absVal c) (absA absKey absVal e) (absA absKey absVal acc)
      rw [← er] at hk
      exact ⟨it', r, by simp [analysis.find_a_loop.body, hn, hr], hl', by omega, er⟩)
    (by
      rintro it acc hit
      simp [analysis.find_a_loop.body, into_next_nil it hit])
    rev acc0
    (by
      rw [hrev, e0, List.map_reverse, List.sum_reverse]
      simpa [keyCount, LemmaCore.noMatch, LemmaCore.mk, outcomeKeys, LemmaCore.Outcome.isVal,
        LemmaCore.Reason.keys] using h)
  have hl' : analysis.find_a_loop binst inst rev acc0 = ok st := hl
  have e : analysis.find_a binst inst pairs = analysis.find_a_loop binst inst rev acc0 := by
    unfold analysis.find_a
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, h0]
    exact bind_ok _ _
  refine ⟨st, by rw [e, hl'], ?_⟩
  rw [ha, hrev, e0, List.foldl_reverse, findA_foldr, List.foldr_map]

end Abs

end LemmaVerified
