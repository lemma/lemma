module
public import Proofs.Machine.BytesMeasure

/-! The two-cursor merge starts fresh on every factor. Cancellation can
leave its output unchanged. In either case all earlier outputs are prefixes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Ir
open Lemma.Proofs Lemma.eval.context

namespace Lemma.Machine.GlobalBytes

abbrev MergeCursor := Expanded × Usize × Usize

abbrev combineBody (a b : Expanded) (k : I64) (z : MergeCursor) :=
  dimension_plus_multiple_loop.body a.deref b.deref k z.1 z.2.1 z.2.2

def MergeWrite (v w : Expanded) :=
  w = v ∨ ∃ p, v.push p = ok w

theorem exponentWrite {v m a k b w} (call : push_exponent v m a k b = ok w) : MergeWrite v w := by
  unfold push_exponent at call
  obtain ⟨x,-,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · exact .inr ⟨_,call⟩
  exact .inl (Result.ok_injective call).symm

def CombineEdge (z : MergeCursor) (step : ControlFlow MergeCursor Expanded) : Prop :=
  match step with
  | .done v => v = z.1
  | .cont t => MergeWrite z.1 t.1

theorem combineEdge {a b k z step} (body : combineBody a b k z = ok step) :
    CombineEdge z step := by
  obtain ⟨u,i,j⟩ := z
  dsimp only [combineBody,dimension_plus_multiple_loop.body] at body
  obtain ⟨more,-,body⟩ := (bind_eq_ok ..).mp body
  split at body
  · split at body
    · obtain ⟨⟨m,y⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨next,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact exponentWrite add
    split at body
    · obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨next,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact Or.inr ⟨_,push⟩
    obtain ⟨⟨m,y⟩,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨n,x⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    split at body
    · obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨next,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact exponentWrite add
    split at body
    · obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨next,-,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact Or.inr ⟨_,push⟩
    obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨next,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨last,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact exponentWrite add
  cases Result.ok_injective body
  rfl

def CombinePaid (out : Expanded) (z : MergeCursor) (step : ControlFlow MergeCursor Expanded) :=
  CombineEdge z step ∧ z.1.val <+: out.val ∧ GraphRoom z.1.val.length 32

theorem combinePaid {a b k z out}
    (path : History (combineBody a b k) CombineEdge z out) (le : out.val.length ≤ nameLimit) :
    z.1.val <+: out.val ∧ History (combineBody a b k) (CombinePaid out) z out := by
  induction path with
  | stop call edge =>
    have eq := show _ = _ from edge
    subst_vars
    exact ⟨List.prefix_refl _,.stop call ⟨rfl,List.prefix_refl _,nameRoom le (by decide)⟩⟩
  | @more s u t call edge rest ih =>
    obtain ⟨pre,paid⟩ := ih le
    have one : s.1.val <+: u.1.val := by
      rcases (show MergeWrite s.1 u.1 from edge) with eq | ⟨p,push⟩
      · rw [eq]
      exact ⟨[p],(Replay.vec_push_ok_val push).symm⟩
    have full := one.trans pre
    exact ⟨full,.more call ⟨edge,full,nameRoom (full.length_le.trans le) (by decide)⟩ paid⟩

def CombinePath (a b : Expanded) (k : I64) (v : Expanded) :=
  dimension_plus_multiple a.deref b.deref k = ok v ∧
  GraphRoom a.val.length 32 ∧ GraphRoom b.val.length 32 ∧ GraphRoom v.val.length 32 ∧
  History (combineBody a b k) (CombinePaid v) (alloc.vec.Vec.new _,0#usize,0#usize) v

theorem combinePath {a b : Expanded} {k v}
    (la : a.val.length ≤ nameLimit) (lb : b.val.length ≤ nameLimit)
    (call : dimension_plus_multiple a.deref b.deref k = ok v) (lv : v.val.length ≤ nameLimit) :
    CombinePath a b k v := by
  have full := historyOfCall (body := combineBody a b k) (work := CombineEdge)
    (s := (alloc.vec.Vec.new _,0#usize,0#usize)) (t := v)
    (fun _ => True) (fun _ => True) call trivial (fun _ _ r eq =>
      ⟨combineEdge eq,by cases r <;> trivial⟩)
  exact ⟨call,nameRoom la (by decide),nameRoom lb (by decide),nameRoom lv (by decide),
    (combinePaid full.1 lv).2⟩

end Lemma.Machine.GlobalBytes
