module
public import Specification.Ir.QuerySplit
public import Proofs.FiniteAnswers
public import Proofs.QueryRankWorldAnswer
public import Proofs.TypeSound.Main4
public import Proofs.StabilityTotal

@[expose] public section

namespace Lemma.Ir

open QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {g : Place} {es ts : List Entry}
  {o u : Outcome} {Φ Ψ : Frame} {l : Nat}

/-- A successful completion belongs to one result of each partition,
independent of the order of its total answer. -/
theorem GuardResult.unique {a b : GuardResult}
    (left : GuardResult.atRequest g c a) (right : GuardResult.atRequest g c b) : a = b := by
  obtain ⟨xs,first,rfl⟩ := left
  obtain ⟨ys,second,rfl⟩ := right
  have move : ∀ {xs ys}, TotalLaw c xs → TotalLaw c ys → ∀ {v},
      Memo.ofEntries xs g = some v → Memo.ofEntries ys g = some v := by
    intro xs ys one two v read
    obtain ⟨i,e,hi,place,result⟩ := RKA.entry_of_memo read
    rw [← place,← result]
    exact Memo.ofEntries_of_mem two.1.1 ((one.unique two e).mp (List.mem_of_getElem? hi))
  cases h : Memo.ofEntries xs g with
  | none =>
    cases h' : Memo.ofEntries ys g with
    | none => rfl
    | some v => cases h.symm.trans (move second first h')
  | some v => rw [move first second h]

/-- At every repeated read of a settled condition the whole outcome
persists. No such restriction is justified for a pending violation. -/
theorem settled_guard (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts) (ext : Extends c t)
    (before : Memo.ofEntries es g = some o) (after : Memo.ofEntries ts g = some u)
    (settled : o.AllFinal) : u = o := by
  obtain ⟨i,e,hi,loc,result⟩ := RKA.entry_of_memo before
  obtain ⟨j,f,hj,pos,other⟩ := RKA.entry_of_memo after
  rw [← result] at settled
  rw [← result,← other]
  exact stabilityTotalExact c t A es ts setup valid law total ext
    e (List.mem_of_getElem? hi) f (List.mem_of_getElem? hj) (loc.trans pos.symm) settled

/-- Identical bindings transport the complete outcome to the shared
place, including pending and all-final violations. -/
theorem ConditionAt.read {p : Place} (same : ConditionAt c.prog g p)
    (answer : IsAnswer c es) (found : Memo.ofEntries es p = some o) :
    Memo.ofEntries es g = some o := by
  induction same with
  | here => exact found
  | «name» definition member _ ih =>
    obtain ⟨i,e,hi,loc,result⟩ := RKA.entry_of_memo found
    have step := step_full answer hi
    rw [loc,result] at step
    generalize e.reads = rs at step
    cases step with
    | «name» hd hm read =>
      rw [definition] at hd
      cases hd
      rw [member] at hm
      cases hm
      exact ih read
  | argument binding _ ih =>
    obtain ⟨i,e,hi,loc,result⟩ := RKA.entry_of_memo found
    have step := step_full answer hi
    rw [loc,result] at step
    generalize e.reads = rs at step
    cases step with
    | givenBound supplied force =>
      rw [binding] at supplied
      cases supplied
      cases force with
      | pending h => exact ih h
    | givenSupplied h | givenFallback h | givenPresent h => rw [binding] at h; cases h
  | binder binding _ ih =>
    obtain ⟨i,e,hi,loc,result⟩ := RKA.entry_of_memo found
    have step := step_full answer hi
    rw [loc,result] at step
    generalize e.reads = rs at step
    cases step with
    | binder supplied force =>
      rw [binding] at supplied
      cases supplied
      cases force with
      | pending h => exact ih h

/-- Two uses of a name in different subexpressions or members share
the member's result when they refer to the same concrete instance.
This tests the full instance, including argument thunks and row path. -/
theorem shared_name (left : IsAnswer c es) (right : IsAnswer c ts)
    (same : Φ.instance = Ψ.instance)
    (first : Memo.ofEntries es ⟨Φ,.name l⟩ = some o)
    (second : Memo.ofEntries ts ⟨Ψ,.name l⟩ = some u) : o = u := by
  obtain ⟨i,e,hi,loc,result⟩ := RKA.entry_of_memo first
  obtain ⟨j,f,hj,pos,other⟩ := RKA.entry_of_memo second
  have a := step_full left hi
  have b := step_full right hj
  rw [loc,result] at a
  rw [pos,other] at b
  generalize e.reads = rs at a
  generalize f.reads = ss at b
  cases a with
  | «name» hd hm read =>
    cases b with
    | «name» hd' hm' read' =>
      rw [same,hd'] at hd
      cases hd
      rw [hm'] at hm
      cases hm
      rw [same] at read
      exact agree_answers left right _ _ _ read read'

/-- Different bindings may still identify the same argument. The
forced expression and its complete evaluation frame must coincide. -/
theorem shared_argument {a : Expr} {arg : Frame} {i j : Nat} {x y : Option Expr}
    (left : IsAnswer c es) (right : IsAnswer c ts)
    (bound : Φ.instance.argument i = some (.pending a arg))
    (bound' : Ψ.instance.argument j = some (.pending a arg))
    (first : Memo.ofEntries es ⟨Φ,.given i x⟩ = some o)
    (second : Memo.ofEntries ts ⟨Ψ,.given j y⟩ = some u) : o = u := by
  have firstArg : ConditionAt c.prog ⟨arg,a⟩ ⟨Φ,.given i x⟩ := .argument bound .here
  have secondArg : ConditionAt c.prog ⟨arg,a⟩ ⟨Ψ,.given j y⟩ := .argument bound' .here
  exact agree_answers left right _ _ _ (firstArg.read left first) (secondArg.read right second)

end Lemma.Ir
