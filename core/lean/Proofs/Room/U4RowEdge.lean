module
public import Proofs.Room.U3SiteEdge
public import Proofs.Room.SpanLoop
public import Proofs.Encode.IntakeCtx
public import Proofs.Table.Access

/-! `graph::row_edge`: the site edge that the member at an index of a definition makes, when it is
the first member of its label and a `given` list of rows (the second kind of `Hnf.SiteEdge`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.HeapSpec

theorem findIdx?_forall₂ {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.findIdx? p = l₂.findIdx? q
  | _, _, .nil => rfl
  | _, _, .cons hab h => by
    rw [List.findIdx?_cons, List.findIdx?_cons, hpq _ _ hab, findIdx?_forall₂ hpq h]

/-- The member at the index `i` of `D` is the first with its label, a `given`, and a list of the
instances of `f` or of its rows. -/
def RowEdgeAt (D : Definition) (i f : Nat) : Prop :=
  ∃ m, D.members[i]? = some m ∧ D.members.findIdx? (fun y => decide (y.label = m.label)) = some i ∧
    m.expr.IsGiven ∧ (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f))

/-- `row_edge` gives the edge of the member at the index `i`, with its label, if it makes one. -/
theorem row_edge_spec {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d i : Usize)
    {rd : ir.program.Definition} {D : Definition} {rm : ir.program.Member}
    (hrd : ctx.program.definitions.val[d.val]? = some rd)
    (hdr : DefRep ctx.program.exprs.nodes.val rd D) (hrm : rd.members.val[i.val]? = some rm) :
    eval.query.graph.row_edge ctx d i ⦃ r =>
      (r = none → ∀ f, ¬ RowEdgeAt D i.val f) ∧
      ∀ s fu, r = some (s, fu) → s = eval.heap.Seg.Label rm.label ∧ RowEdgeAt D i.val fu.val ⦄ := by
  obtain ⟨m, hm, hmrep⟩ : ∃ m, D.members[i.val]? = some m ∧
      MemberRep ctx.program.exprs.nodes.val rm m := by
    have := Lemma.Link.Encode.forall₂_getElem?' hdr.1 i.val
    rw [hrm] at this
    cases hm : D.members[i.val]? with
    | none => rw [hm] at this; exact this.elim
    | some m => rw [hm] at this; exact ⟨m, rfl, this⟩
  have hlab : rm.label.val = m.label := hmrep.1.1
  unfold eval.query.graph.row_edge
  rw [vec_index_ok hrd, bind_ok, vec_index_ok hrm, bind_ok]
  unfold eval.context.Ctx.is_first_member
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (member_index_find hT d rm.label)
  rw [hrd] at hov
  dsimp only at hov
  have hidx : rd.members.val.findIdx? (fun y => decide (y.label = rm.label)) =
      D.members.findIdx? (fun y => decide (y.label = m.label)) := by
    refine findIdx?_forall₂ (R := MemberRep ctx.program.exprs.nodes.val) ?_ hdr.1
    intro a b hab
    have : a.label.val = b.label := hab.1.1
    rw [decide_eq_decide]
    constructor
    · intro h; rw [← this, h, hlab]
    · intro h; exact usize_ext (by rw [this, h, hlab])
  rw [hidx] at hov
  have hnot : ∀ f, RowEdgeAt D i.val f → o.map (·.val) = some i.val := by
    rintro f ⟨m', hm', hfirst, -⟩
    rw [hm] at hm'
    obtain rfl := Option.some.inj hm'
    rw [hov, hfirst]
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨fun _ f hf => by simpa using hnot f hf, fun s fu h => by simp at h⟩
  | some k =>
    simp only [bind_ok]
    by_cases hk : k = i
    · subst hk
      simp only [decide_true, ↓reduceIte]
      step with is_given_agree ctx rm m hmrep as ⟨b1, hb1⟩
      by_cases hg : b1 = true
      · simp only [hg, ↓reduceIte]
        step with row_definition_agree rm.ty m.ty hmrep.2.1 as ⟨o2, ho2n, ho2s⟩
        cases o2 with
        | none =>
          simp only [spec_ok]
          refine ⟨fun _ f hf => ?_, fun s fu h => by simp at h⟩
          obtain ⟨m', hm', -, -, ht⟩ := hf
          rw [hm] at hm'
          obtain rfl := Option.some.inj hm'
          exact ho2n rfl f ht
        | some f =>
          simp only [spec_ok]
          refine ⟨fun h => by simp at h, fun s fu h => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, m, hm, by simpa using hov.symm, hb1.mp hg, ho2s f rfl⟩
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨fun _ f hf => ?_, fun s fu h => by simp at h⟩
        obtain ⟨m', hm', -, hgv, -⟩ := hf
        rw [hm] at hm'
        obtain rfl := Option.some.inj hm'
        exact hg (hb1.mpr hgv)
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨fun _ f hf => ?_, fun s fu h => by simp at h⟩
      have := hnot f hf
      simp only [Option.map_some, Option.some.injEq] at this
      exact hk (usize_ext this)

end Lemma.Link.RoomUnit
