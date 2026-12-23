module
public import Proofs.Steps.KeyIssueHost

/-! The allocation host can change capacities and the representation of
the temporary set. The sequence of heap writes is fixed by the row data
and the order of the first occurrences. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Link.Lists Lemma.Ir

namespace Lemma.Proofs.IssueHost
open Lemma.eval

inductive Part (d : keyed.KeyIssues) : Nat → heap.ReqDraft → Prop where
  | empty {i} (h : i < d.empty.val.length) :
      Part d i (.KeyContainsValue d.empty.val[i])
  | duplicate {j key} (h : j < d.conflicting.val.length)
      (inside : d.conflicting.val[j].val < d.rows.val.length)
      (read : keyed.key_of d.values d.rows.val[d.conflicting.val[j].val] = ok key) :
      Part d (d.empty.val.length + j) (.KeysDistinct key)

theorem Part.unique {d i r q} (a : Part d i r) (b : Part d i q) : r = q := by
  cases a with
  | empty h =>
    cases b with
    | empty => rfl
    | duplicate => omega
  | @duplicate j key h inside read =>
    generalize hj : d.empty.val.length + j = k at b
    cases b with
    | empty => omega
    | @duplicate n val other okRow call =>
      have := Nat.add_left_cancel hj
      subst n
      rw [read,ok.injEq] at call
      rw [call]

inductive Writes (ctx : context.Ctx) (base : heap.Heap) (frame : Usize)
    (d : keyed.KeyIssues) : Nat → Usize → heap.Heap → List Usize → Prop where
  | start {owner h} (create : outcomes.subject ctx base frame = ok (owner,h)) :
      Writes ctx base frame d 0 owner h []
  | next {i owner h ids r x out} (prev : Writes ctx base frame d i owner h ids)
      (arg : Part d i r) (write : h.intern (.Source owner r) = ok (x,out)) :
      Writes ctx base frame d (i+1) owner out (S1Keep ids x)

variable {ctx : context.Ctx} {base : heap.Heap} {frame : Usize} {d : keyed.KeyIssues}

theorem Writes.unique {n a h ids b k ys}
    (left : Writes ctx base frame d n a h ids) (right : Writes ctx base frame d n b k ys) :
    a = b ∧ h = k ∧ ids = ys := by
  induction left generalizing b k ys with
  | start create =>
    cases right with
    | start other =>
      rw [create,ok.injEq,Prod.mk.injEq] at other
      exact ⟨other.1,other.2,rfl⟩
  | next prev arg write ih =>
    cases right with
    | next before req put =>
      obtain ⟨rfl,rfl,rfl⟩ := ih before
      rw [← arg.unique req,write,ok.injEq,Prod.mk.injEq] at put
      obtain ⟨rfl,rfl⟩ := put
      exact ⟨rfl,rfl,rfl⟩

def Finished (ctx : context.Ctx) (base : heap.Heap) (frame : Usize) (d : keyed.KeyIssues)
    (n : Nat) (o : outcome.Outcome) (out : heap.Heap) : Prop :=
  ∃ owner h, ∃ (ids : Slice Usize) (x : Usize), Writes ctx base frame d n owner h ids.val ∧
    h.intern (.Violation ids) = ok (x,out) ∧ o = .Violation x

theorem Finished.unique {n o out q dst}
    (a : Finished ctx base frame d n o out) (b : Finished ctx base frame d n q dst) :
    o = q ∧ out = dst := by
  obtain ⟨_,_,ids,_,left,put,rfl⟩ := a
  obtain ⟨_,_,ys,_,right,write,rfl⟩ := b
  obtain ⟨_,rfl,eq⟩ := left.unique right
  rw [← Slice.ext ids ys eq,put,ok.injEq,Prod.mk.injEq] at write
  exact ⟨congrArg _ write.1,write.2⟩

end Lemma.Proofs.IssueHost
