module
public import Proofs.Steps.ListsHeapFun

/-! Package S3: an id stands for one subject, source, outcome and place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem forall₂_fun {α β : Type} {R : α → β → Prop} (hf : ∀ a x y, R a x → R a y → x = y)
    {l : List α} {a b : List β} (h : List.Forall₂ R l a) (h' : List.Forall₂ R l b) : a = b := by
  induction h generalizing b with
  | nil => cases h'; rfl
  | cons hx _ ih =>
    cases h' with
    | cons hx' hr' => rw [hf _ _ _ hx hx', ih hr']

theorem valuesFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {l : List Nat}
    {a b : List Value} (h : List.Forall₂ (ValueRep nodes cs) l a)
    (h' : List.Forall₂ (ValueRep nodes cs) l b) : a = b :=
  forall₂_fun (R := ValueRep nodes cs) (fun _ _ _ hx hy => valueFun hx _ hy) h h'

theorem thunksFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {l : List Nat}
    {a b : List Ir.Thunk} (h : List.Forall₂ (ThunkRep nodes cs) l a)
    (h' : List.Forall₂ (ThunkRep nodes cs) l b) : a = b :=
  forall₂_fun (R := ThunkRep nodes cs) (fun _ _ _ hx hy => thunkFun hx _ hy) h h'

theorem subjectFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat}
    {s s' : Subject} (h : SubjectRep nodes cs i s) (h' : SubjectRep nodes cs i s') : s = s' := by
  cases h with
  | mk h hp hm hb =>
    cases h' with
    | mk h' hp' hm' hb' =>
      cases cell_eq h h'
      rw [pathFun hp _ hp', optNatRep_fun hm hm']
      have hb2 := forall₂_fun (R := fun (e : eval.heap.Enclosing) (p : Expr × Nat) =>
          ExprRep nodes e.operator.val p.1 ∧ NatRep e.position p.2) (fun e x y hx hy =>
          Prod.ext (exprFun hx.1 _ hy.1) (natRep_fun hx.2 hy.2)) hb hb'
      rw [hb2]

theorem reqFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {r : eval.heap.Req}
    {q q' : Requirement} (h : ReqRep nodes cs r q) (h' : ReqRep nodes cs r q') : q = q' := by
  cases r <;> cases q <;> cases q' <;> simp only [ReqRep] at h h' <;> try rfl
  · rw [tyRep_fun h h']
  · rw [valueFun h _ h']
  · rw [← h.1, ← h'.1, valuesFun h.2 h'.2]
  · rw [← h, ← h']
  · rw [← h.1, ← h'.1, valuesFun h.2 h'.2]
  · rw [natRep_fun h.1 h'.1, natRep_fun h.2.1 h'.2.1, ← h.2.2.2, ← h'.2.2.2]
  · rw [valueFun h _ h']
  · rw [valuesFun h h']
  · rw [valueFun h _ h']
  · rw [valuesFun h.1 h'.1, valuesFun h.2 h'.2]
  · rw [natRep_fun h.1 h'.1, valuesFun h.2 h'.2]

theorem sourceFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat}
    {s s' : Source} (h : SourceRep nodes cs i s) (h' : SourceRep nodes cs i s') : s = s' := by
  cases h with
  | mk h hs hr =>
    cases h' with
    | mk h' hs' hr' =>
      cases cell_eq h h'
      rw [subjectFun hs hs', reqFun hr hr']

theorem sourcesFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {l : List Nat}
    {a b : List Source} (h : List.Forall₂ (SourceRep nodes cs) l a)
    (h' : List.Forall₂ (SourceRep nodes cs) l b) : a = b :=
  forall₂_fun (R := SourceRep nodes cs) (fun _ _ _ hx hy => sourceFun hx hy) h h'

theorem outcomeFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {o : eval.outcome.Outcome} {x y : Outcome} (h : OutcomeRep nodes cs o x)
    (h' : OutcomeRep nodes cs o y) : x = y := by
  cases h with
  | val hv =>
    cases h' with
    | val hv' => rw [valueFun hv _ hv']
  | violation hne h =>
    cases h' with
    | violation hne' h' => simp [sourcesFun h h']

theorem placeFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {p : eval.outcome.Place} {x y : Place} (h : PlaceRep nodes cs p x) (h' : PlaceRep nodes cs p y) :
    x = y := by
  obtain ⟨hf, he⟩ := h
  obtain ⟨hf', he'⟩ := h'
  cases x; cases y
  simp only [Place.mk.injEq]
  exact ⟨frameFun hf _ hf', exprFun he _ he'⟩

theorem placesFun {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {l : List eval.outcome.Place} {a b : List Place} (h : List.Forall₂ (PlaceRep nodes cs) l a)
    (h' : List.Forall₂ (PlaceRep nodes cs) l b) : a = b :=
  forall₂_fun (R := PlaceRep nodes cs) (fun _ _ _ hx hy => placeFun hx hy) h h'

end Lemma.Link.Lists
