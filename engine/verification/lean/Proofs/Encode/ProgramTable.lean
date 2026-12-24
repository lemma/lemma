module
public import Proofs.Encode.ExprTable
public import Proofs.Encode.Exprs

/-! The Rust program that stands for a representable program: its table of expressions, its
definitions, its measures and its root. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem vecOf_forall₂ {α β : Type} {R : α → β → Prop} {g : β → α} {l : List β}
    (hl : l.length ≤ Usize.max) (h : ∀ x ∈ l, R (g x) x) :
    List.Forall₂ R (vecOf (l.map g)).val l := by
  rw [vecOf_val_le (by simpa using hl)]
  exact forall₂_enc h

noncomputable def encMember (f : Expr → Usize) (m : MemberDecl) : ir.program.Member :=
  ⟨vecOf (m.rowArguments.map fun a => (uz a.1, uz a.2)),
    uz m.label, encTy m.ty, uz m.about, f m.expr⟩

noncomputable def encRow (f : Expr → Usize) (r : UnitRow) : ir.program.UnitRow :=
  ⟨uz r.name, f r.size⟩

noncomputable def encTable (f : Expr → Usize) (t : Table) : ir.program.Table :=
  ⟨uz t.measure, vecOf (t.rows.map (encRow f))⟩

noncomputable def encDef (f : Expr → Usize) (D : Definition) : ir.program.Definition :=
  ⟨vecOf (D.members.map (encMember f)), vecOf (D.key.map uz),
    vecOf (D.tables.map (encTable f))⟩

noncomputable def encMeasureDecl : MeasureDecl → ir.program.MeasureDecl
  | .own => .Own
  | .derived fs => .Derived (vecOf (fs.map fun p => (uz p.1, iz p.2)))

/-- The nodes of a table that each stand for an expression of the program, no two for one, are no more
than the expressions of the program. -/
theorem nodes_le_expressions {P : Program} (hC : P.Counted) {nodes : List ir.program.Node}
    (hinj : ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j)
    (hall : ∀ i < nodes.length, ∃ e, ExprRep nodes i e ∧ P.HasExpr e) :
    nodes.length ≤ P.expressions := by
  classical
  obtain ⟨es, hes, hlen⟩ := Program.expressions_spec hC
  have : Nonempty Expr := ⟨.boolean false⟩
  choose! f hf using hall
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range nodes.length) (t := es.toFinset) f
    (fun i hi => by
      have := hf i (Finset.mem_range.mp hi)
      exact List.mem_toFinset.mpr (hes _ this.2))
    (fun i hi j hj heq => by
      have h1 := (hf i (Finset.mem_range.mp hi)).1
      have h2 := (hf j (Finset.mem_range.mp hj)).1
      exact hinj i j (f i) h1 (heq ▸ h2))
  rw [Finset.card_range] at hcard
  exact (hcard.trans (List.toFinset_card_le es)).trans hlen

theorem exists_program (P : Program) (hN : P.Named) (hC : P.Counted)
    (hw : LabelRoom P.largest) (nodesRoom : 64 * P.expressions ≤ Usize.max) :
    ∃ rp : ir.program.Program, ProgramRep rp P ∧ SizeNodesRust rp P ∧ WfProgram rp ∧
      rp.exprs.nodes.val.length < nameLimit ∧
      rp.exprs.slots.val.length ≤ max 16 (4 * rp.exprs.nodes.val.length) ∧
      ∀ i < rp.exprs.nodes.val.length, ∃ e, ExprRep rp.exprs.nodes.val i e ∧ P.HasExpr e := by
  obtain ⟨nodes, f, hlen, hwf, hrep, hall⟩ := exists_exprTable P hN hC hw
  obtain ⟨hroot, hmeas, hdefs, -⟩ := hN
  have hbelow := (Program.largest_spec hC).2.1
  have hcount := nodes_le_expressions hC hwf.2.1 hall
  obtain ⟨cdefs, cmeas, cmeasC, cdefsC, -, -, -, -⟩ := hC
  have hle : ∀ {α : Type} (l : List α), l.length < nameLimit → l.length ≤ Usize.max :=
    fun l h => length_le_max h
  have hrep' : ∀ e, P.HasExpr e → ExprRep (mkVec nodes (length_le_max hlen)).val (f e).val e := by
    intro e he
    rw [mkVec_val]
    exact hrep e he
  have hsz : nodes.length + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have least : 4294967295 ≤ Usize.max := by scalar_tac
    have word : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    omega
  obtain ⟨s, hsl, hsf⟩ := exists_exprSlots (mkVec nodes (length_le_max hlen))
    (UScalar.ofNatCore (nodes.length + 1) hsz) (by simp)
  refine ⟨⟨⟨mkVec nodes (length_le_max hlen), s⟩, vecOf (P.definitions.map (encDef f)),
    vecOf (P.measures.map encMeasureDecl), uz P.root⟩, ⟨?_, ?_, uz_natRep hroot⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show List.Forall₂ _ (vecOf (P.definitions.map (encDef f))).val _
    refine vecOf_forall₂ (hle _ cdefs) fun D hD => ?_
    obtain ⟨hmem, hkey, htab⟩ := hdefs D hD
    obtain ⟨cm, ck, ct, cty, crow⟩ := cdefsC D hD
    refine ⟨?_, ?_, ?_⟩
    · refine vecOf_forall₂ (hle _ cm) fun m hm => ?_
      obtain ⟨h1, h2, h3, named⟩ := hmem m hm
      obtain ⟨ty, count⟩ := cty m hm
      refine ⟨uz_natRep h1, tyRep_enc h3 ty (hbelow D hD m hm) hw, uz_natRep h2,
        hrep' m.expr ⟨D, hD, Or.inl ⟨m, hm, Relation.ReflTransGen.refl⟩⟩, ?_⟩
      refine vecOf_forall₂ (g := fun a => (uz a.1, uz a.2)) (hle _ count) fun a ha => ?_
      exact ⟨uz_natRep (named a ha).1, uz_natRep (named a ha).2⟩
    · refine vecOf_forall₂ (R := NatRep) (hle _ ck) fun l hl => ?_
      exact uz_natRep (hkey l hl)
    · refine vecOf_forall₂ (hle _ ct) fun t ht => ?_
      obtain ⟨h1, h2⟩ := htab t ht
      refine ⟨uz_natRep h1, ?_⟩
      refine vecOf_forall₂ (hle _ (crow t ht)) fun r hr => ?_
      exact ⟨uz_natRep (h2 r hr),
        hrep' r.size ⟨D, hD, Or.inr ⟨t, ht, r, hr, Or.inl Relation.ReflTransGen.refl⟩⟩⟩
  · show List.Forall₂ _ (vecOf (P.measures.map encMeasureDecl)).val _
    refine vecOf_forall₂ (hle _ cmeas) fun m hm => ?_
    cases m with
    | own => exact trivial
    | derived fs =>
      show List.Forall₂ _ (vecOf _).val _
      refine vecOf_forall₂ (hle _ (cmeasC _ hm)) fun p hp => ?_
      exact ⟨uz_natRep ((hmeas _ hm) p hp).1, iz_intRep ((hmeas _ hm) p hp).2⟩
  · intro D hD t ht r hr
    exact ⟨_, hrep' _ ⟨D, hD, Or.inr ⟨t, ht, r, hr, Or.inr rfl⟩⟩⟩
  · refine ⟨?_, exprsIndexAgrees_of_slotsFor (by rw [hsl]; simp) hsf⟩
    show WfExprs (mkVec nodes _).val
    rw [mkVec_val]
    exact hwf
  · show (mkVec nodes _).val.length < nameLimit
    rw [mkVec_val]
    exact hlen
  · show s.val.length ≤ max 16 (4 * (mkVec nodes _).val.length)
    rw [hsl, mkVec_val]
    simp only [UScalar.ofNatCore_val_eq]
    omega
  · intro i hi
    rw [mkVec_val] at hi ⊢
    exact hall i hi

end Lemma.Link.Encode
