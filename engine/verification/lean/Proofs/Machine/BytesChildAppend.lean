module
public import Proofs.Machine.BytesCanonCalls
public import Proofs.Machine.BytesChild

/-! The receiver of push_reached can already own children. Link each new
read set to the actual slice element copied while that receiver grows. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.Link.HeapSpec Lemma.eval.query.world Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

def AppendAction (src : Slice Reached) (z : Children × Usize)
    (r : ControlFlow (Children × Usize) Children) : Prop :=
  (r = .done z.1 ∧ ¬ z.2 < src.len) ∨ ∃ x s v j, src.val[z.2.val]? = some x ∧
    x.reads.copy = ok s ∧ z.1.push {x with reads := s} = ok v ∧ r = .cont (v,j)

theorem appendAction {src z r}
    (eq : push_reached_loop.body src (Prod.fst z) (Prod.snd z) = ok r) :
    AppendAction src z r := by
  obtain ⟨v,i⟩ := z
  simp only [push_reached_loop.body] at eq
  split at eq
  · rename_i lt
    have le : i.val < src.val.length := by simpa using lt
    obtain ⟨x,slot⟩ : ∃ x, src.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem le⟩
    rw [slice_index_ok slot,bind_ok] at eq
    obtain ⟨s,copy,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨u,push,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    exact .inr ⟨x,s,u,j,slot,copy,push,(Result.ok_injective eq).symm⟩
  · rename_i stop
    exact .inl ⟨(Result.ok_injective eq).symm,stop⟩

abbrev appendBody (src : Slice Reached) (z : Children × Usize) :=
  push_reached_loop.body src z.1 z.2

def AppendPath (v : Children) (src : Slice Reached) (out : Children) : Prop :=
  History (appendBody src) (fun z r =>
    z.1.val <+: out.val ∧ ChildrenSpace z.1 ∧ ChildCopies z.1 ∧ AppendAction src z r)
    (v,0#usize) out

theorem appendPath {v src out} (space : ChildrenSpace out) (copies : ChildCopies out)
    (call : push_reached v src = ok out) : AppendPath v src out := by
  have run : loop (appendBody src) (v,0#usize) = ok out := by
    unfold push_reached push_reached_loop at call
    exact call
  have trace := okHistory (work := AppendAction src) run (fun _ _ eq => appendAction eq)
  have pay {u : Children} (pre : u.val <+: out.val) : ChildrenSpace u ∧ ChildCopies u := by
    have le := pre.length_le
    exact ⟨⟨⟨VecFits.mono space.1.1 le le_rfl,fun a b ha hb => space.1.2 a b (by omega) (by omega)⟩,
      fun x hx => space.2 x (pre.mem hx)⟩,fun x hx => copies x (pre.mem hx)⟩
  suffices ∀ z, History (appendBody src) (AppendAction src) z out →
      z.1.val <+: out.val ∧ History (appendBody src) (fun y r =>
        y.1.val <+: out.val ∧ ChildrenSpace y.1 ∧ ChildCopies y.1 ∧ AppendAction src y r)
        z out from (this _ trace).2
  intro z path
  clear trace run call
  induction path with
  | @stop z t eq action =>
    have same : t = z.1 := by
      rcases action with ⟨h,-⟩ | ⟨x,s,u,j,-,-,-,h⟩ <;> cases h
      rfl
    have pre : z.1.val <+: t.val := same ▸ List.prefix_refl _
    exact ⟨pre,.stop eq ⟨pre,(pay pre).1,(pay pre).2,action⟩⟩
  | @more z u t eq action _ ih =>
    obtain ⟨suffixPath,rest⟩ := ih space copies pay
    have one : z.1.val <+: u.1.val := by
      rcases action with ⟨bad,-⟩ | ⟨x,s,v,j,-,-,push,e⟩
      · cases bad
      cases e
      exact ⟨_,(Replay.vec_push_ok_val push).symm⟩
    have pre := one.trans suffixPath
    exact ⟨pre,.more eq ⟨pre,(pay pre).1,(pay pre).2,action⟩ rest⟩

def PartialStorage (v : Children) : Prop :=
  ChildrenSpace v ∧ ChildCopies v ∧ ∀ prior src, push_reached prior src = ok v → AppendPath prior src v

theorem destination {v} (space : ChildrenSpace v) (copies : ChildCopies v) : PartialStorage v :=
  ⟨space,copies,fun _ _ call => appendPath space copies call⟩

end Lemma.Machine.GlobalBytes
