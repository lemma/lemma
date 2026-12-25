module
public import Proofs.Query.RequiredProject
public import Proofs.Query.InspectionMarks
public import Proofs.Query.InspectionScan
public import Proofs.Steps.ListsSrcFun
public import Proofs.Machine.Reps

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.InspectionMarks

open eval.query.inspection

variable {memo : eval.outcome.Memo} {marks : Slice Bool} {nodes : List ir.program.Node}
    {heap : eval.heap.Heap} {c : Ctx} {es : List Entry} {n : Nat} {e : Entry}
    {frame : Usize} {Φ : Frame} {xs : List Expr} {parts : Slice Usize}

theorem concrete (wf : WfHeap nodes heap) (exprs : WfExprs nodes)
    (rep : MemoRep c nodes heap memo es) {i : Nat} {a : Entry} (get : es[i]? = some a)
    {q : eval.outcome.Place} (place : PlaceRep nodes heap q a.place) :
    ∃ r, memo.entries.val[i]? = some r ∧ r.place = q := by
  obtain ⟨r,hr,related⟩ := (Lemma.Machine.memoRep_get rep).2 i a get
  exact ⟨r,hr,(Lists.placeRep_eq_iff wf exprs related.1 place).mpr rfl⟩

theorem operands_read (wf : WfHeap nodes heap) (exprs : WfExprs nodes)
    (rep : MemoRep c nodes heap memo es) (answer : IsAnswer c es) (get : es[n]? = some e)
    (space : n ≤ marks.val.length) (scope : FrameRep nodes heap frame.val Φ)
    (args : List.Forall₂ (fun (id : Usize) x => ExprRep nodes id.val x) parts.val xs)
    (read : ∀ x ∈ xs, InspectionScan.Edge c.prog e.place ⟨Φ,x⟩) :
    operands memo marks frame parts ⦃ next => next.val.length = marks.val.length ∧
      ∀ (j : Nat) (a : Entry), es[j]? = some a →
        (next.val[j]? = some true ↔ marks.val[j]? = some true ∨ ∃ x ∈ xs, a.place = ⟨Φ,x⟩) ⦄ := by
  refine spec_mono (operands_spec rep.2.2 (Lists.entries_nodup wf exprs rep.1 answer.1)
    frame parts (marks := marks) ?_) ?_
  · intro id mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨x,hx,rx⟩ := Lemma.Ir.forall₂_getElem? args hi
    have edge := read x (List.mem_of_getElem? hx)
    obtain ⟨j,a,lt,ha,eq⟩ := read_earlier answer get (edge.read (answer.2 n _ get))
    exact ⟨j,lt_of_lt_of_le lt space,concrete wf exprs rep ha (by rw [eq]; exact ⟨scope,rx⟩)⟩
  · rintro next ⟨len,marksAt⟩
    refine ⟨len,fun j a ha => ?_⟩
    rw [marksAt]
    apply or_congr_right
    constructor
    · rintro ⟨id,mem,r,hr,eq⟩
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨x,hx,rx⟩ := Lemma.Ir.forall₂_getElem? args hi
      obtain ⟨q,hq,relation⟩ := (Lemma.Machine.memoRep_get rep).2 j a ha
      rw [hr] at hq
      cases hq
      exact ⟨x,List.mem_of_getElem? hx,
        (Lists.placeRep_eq_iff wf exprs relation.1 (show PlaceRep nodes heap ⟨frame,id⟩ ⟨Φ,x⟩ from
          ⟨scope,rx⟩)).mp eq⟩
    · rintro ⟨x,hx,eq⟩
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨id,hid,rx⟩ := forall₂_getElem?' args hi
      exact ⟨id,List.mem_of_getElem? hid,concrete wf exprs rep ha (by rw [eq]; exact ⟨scope,rx⟩)⟩

theorem mark_read (wf : WfHeap nodes heap) (exprs : WfExprs nodes)
    (rep : MemoRep c nodes heap memo es) (answer : IsAnswer c es) (get : es[n]? = some e)
    (space : n ≤ marks.val.length) {p : eval.outcome.Place} {π : Place}
    (operand : PlaceRep nodes heap p π) (edge : InspectionScan.Edge c.prog e.place π) :
    mark memo marks p ⦃ next => next.val.length = marks.val.length ∧
      ∀ (j : Nat) (a : Entry), es[j]? = some a →
        (next.val[j]? = some true ↔ marks.val[j]? = some true ∨ a.place = π) ⦄ := by
  obtain ⟨i,b,lt,hb,rfl⟩ := read_earlier answer get (edge.read (answer.2 n _ get))
  obtain ⟨r,hr,eq⟩ := concrete wf exprs rep hb operand
  have within := lt_of_lt_of_le lt space
  refine spec_mono (mark_spec rep.2.2 (Lists.entries_nodup wf exprs rep.1 answer.1)
    hr eq within) ?_
  intro next updated
  refine ⟨by simp [updated],fun j a ha => ?_⟩
  rw [updated,List.getElem?_set]
  by_cases same : j = i
  · subst j
    rw [hb] at ha
    cases ha
    simp [within]
  · simp [Ne.symm same,places_ne answer.1 ha hb same]

theorem binding_read (wf : WfHeap nodes heap) (exprs : WfExprs nodes)
    (rep : MemoRep c nodes heap memo es) (answer : IsAnswer c es) (get : es[n]? = some e)
    (space : n ≤ marks.val.length) {t : Usize} {τ : Thunk}
    (thunk : ThunkRep nodes heap t.val τ)
    (edge : ∀ x Ψ, τ = .pending x Ψ → InspectionScan.Edge c.prog e.place ⟨Ψ,x⟩) :
    binding heap memo marks t ⦃ next => next.val.length = marks.val.length ∧
      ∀ (j : Nat) (a : Entry), es[j]? = some a →
        (next.val[j]? = some true ↔ marks.val[j]? = some true ∨
          ∃ x Ψ, τ = .pending x Ψ ∧ a.place = ⟨Ψ,x⟩) ⦄ := by
  unfold binding
  refine spec_bind (RequiredLoop.pending_place_spec thunk) ?_
  intro o h
  cases τ with
  | ready v =>
    change o = none at h
    simp [h]
  | pending x Ψ =>
    obtain ⟨p,rfl,hp⟩ := h
    simpa using mark_read wf exprs rep answer get space hp (edge x Ψ rfl)

end Lemma.Link.InspectionMarks
