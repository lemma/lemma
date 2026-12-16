module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q13Kids

/-! `plan::room` (`query_room`), `kids_of`: the children of an occurrence (`Expr.children`, with the
frames of a body in a region `F * (len al + 1)`) are `kidOccs`; and what each child of `kidOccs`
holds: its expression and evidence are the parts, its environments, frames and abstract frames are
those of the occurrence except for the body of a pushed operand. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat) (reg : Bool)

/-! ## `pushes` -/

theorem pushes_spec {ra : ir.annotations.Annotations} {nodes : List ir.program.Node} {id : Nat}
    {e : Expr} (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n)
    (a : plan.AnnRef) (x : Ann) (ha : AnnRefRep ra a x) :
    plan.room.pushes ra n a ⦃ r => r = pushesL e x ⦄ := by
  unfold plan.room.pushes
  obtain ⟨bo, hbo, hbm⟩ := ExprRep.body_op_rep he hn
  rw [hbo]
  simp only [bind_ok]
  cases bo with
  | none =>
    cases hb : e.bodyOp? with
    | some _ => rw [hb] at hbm; exact absurd hbm (by simp)
    | none =>
      simp [core.option.Option.is_some, pushesL, hb]
  | some p =>
    cases hb : e.bodyOp? with
    | none => rw [hb] at hbm; obtain ⟨_, _⟩ := p; exact absurd hbm (by simp)
    | some q =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      obtain ⟨u, hu, huv⟩ := AnnRefRep.parts_len ha
      rw [hu]
      simp only [bind_ok, spec_ok, pushesL, hb, Option.isSome_some, Bool.true_and]
      by_cases h2 : x.parts.length = 2
      · have : u = 2#usize := UScalar.eq_of_val_eq (by rw [huv, h2]; rfl)
        simp [this, h2]
      · have : u ≠ 2#usize := by
          intro h; apply h2; rw [← huv, h]; rfl
        simp [this, h2]

/-! ## The children of `kidOccs` -/

theorem pushesL_body {e : Expr} {a : Ann} (h : pushesL e a = true) :
    ∃ l b al ab, e.bodyOp? = some (l, b) ∧ e.parts = [l, b] ∧ a.parts = [al, ab] := by
  unfold pushesL at h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at h
  obtain ⟨⟨⟨l, b⟩, hb⟩, h2⟩ := h
  obtain ⟨al, ab, hab⟩ := List.length_eq_two.mp h2
  exact ⟨l, b, al, ab, hb, Expr.parts_of_bodyOp hb, hab⟩

theorem pushesL_plain {e : Expr} {a : Ann} (h : pushesL e a = false) :
    ∀ val l body al ab, e.bodyOp? = some val → e.parts = [l, body] → a.parts = [al, ab] → False := by
  intro val l body al ab h1 _ h3
  unfold pushesL at h
  rw [h1, h3] at h
  simp at h

/-- The children of an occurrence where the operand of the body is not pushed: its parts with
their evidence, the rest of the occurrence. -/
theorem kidOccs_plain' (o : Occ) (h : pushesL o.e o.a = false) :
    kidOccs P A N reg o = (o.e.parts.zip o.a.parts).map fun p =>
      ⟨o.d, o.W, o.C, p.1, p.2, o.F, o.abs, isListE o.e⟩ := by
  rw [kidOccs_plain P A N reg o (pushesL_plain h)]
  apply List.map_congr_left
  intro p _
  cases o.e <;> rfl

theorem kidOccs_length (o : Occ) :
    (kidOccs P A N reg o).length =
      if pushesL o.e o.a then 2 else min o.e.parts.length o.a.parts.length := by
  cases hp : pushesL o.e o.a
  · rw [kidOccs_plain' P A N reg o hp]
    simp
  · obtain ⟨l, b, al, ab, h1, h2, h3⟩ := pushesL_body hp
    rw [kidOccs_body P A N reg o h1 h2 h3]
    simp

/-- A child of `kidOccs`: the part and its evidence, the definition, whether it is a producer of
elements, and its environments, frames and abstract frames. -/
structure KidFacts (o c : Occ) (j : Nat) : Prop where
  e : o.e.parts[j]? = some c.e
  a : o.a.parts[j]? = some c.a
  d : c.d = o.d
  prod : c.prod = if pushesL o.e o.a then (isMapE o.e && j == 1) else isListE o.e
  same : ¬ (pushesL o.e o.a = true ∧ j = 1) →
    c.W = o.W ∧ c.C = o.C ∧ c.F = o.F ∧ c.abs = o.abs
  body : pushesL o.e o.a = true → j = 1 →
    c.W = o.W.push (kidCnt P A N false o.W o.e o.a 0) ∧
    c.C = o.C.push (kidCnt P A N true o.C o.e o.a 0) ∧
    c.F = (if reg then o.F * (len (o.a.parts.getD 0 default) + 1)
      else (o.a.parts.getD 0 default).total + o.F) ∧
    c.abs = (⟨o.F, o.F * (kidCnt P A N false o.W o.e o.a 0).el⟩ : Abs) ::
      o.abs.map fun x => (⟨x.a * (len (o.a.parts.getD 0 default) + 1),
        x.t * (len (o.a.parts.getD 0 default) + 1)⟩ : Abs)

theorem kidOccs_facts (o : Occ) (j : Nat) (hj : j < (kidOccs P A N reg o).length) :
    KidFacts P A N reg o (kidOccs P A N reg o)[j] j := by
  cases hp : pushesL o.e o.a
  · have hk := kidOccs_plain' P A N reg o hp
    have hj' : j < (o.e.parts.zip o.a.parts).length := by
      have := hj; rw [hk] at this; simpa using this
    have hz : (kidOccs P A N reg o)[j] = ⟨o.d, o.W, o.C, (o.e.parts.zip o.a.parts)[j].1,
        (o.e.parts.zip o.a.parts)[j].2, o.F, o.abs, isListE o.e⟩ := by
      simp only [hk, List.getElem_map]
    rw [hz]
    have hl : j < o.e.parts.length ∧ j < o.a.parts.length := by
      simp only [List.length_zip] at hj'; omega
    refine ⟨?_, ?_, rfl, by simp [hp], fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (by simp [hp])⟩
    · simp [List.getElem_zip, List.getElem?_eq_getElem hl.1]
    · simp [List.getElem_zip, List.getElem?_eq_getElem hl.2]
  · obtain ⟨l, b, al, ab, h1, h2, h3⟩ := pushesL_body hp
    have hk := kidOccs_body P A N reg o h1 h2 h3
    have hj2 : j < 2 := by have := hj; rw [hk] at this; simpa using this
    have hk0 : kidCnt P A N false o.W o.e o.a 0 = cnt P A N o.W l al := by
      rw [kidCnt_part P A N false o.W o.e o.a (p := l) (by rw [h2]; rfl), h3]; rfl
    have hc0 : kidCnt P A N true o.C o.e o.a 0 = cntB P A N true o.C l al := by
      rw [kidCnt_part P A N true o.C o.e o.a (p := l) (by rw [h2]; rfl), h3]; rfl
    have hal : o.a.parts.getD 0 default = al := by rw [h3]; rfl
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp only [hk, List.getElem_cons_zero]
      refine ⟨by rw [h2]; rfl, by rw [h3]; rfl, rfl, by simp [hp], fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun _ h => absurd h (by simp)⟩
    · simp only [hk, List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨by rw [h2]; rfl, by rw [h3]; rfl, rfl, ?_, fun h => absurd ⟨hp, rfl⟩ h,
        fun _ _ => ?_⟩
      · simp only [hp, ↓reduceIte]
        cases o.e <;> rfl
      · rw [hk0, hc0, hal]
        exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## `kids_of` -/

/-- An occurrence of the Rust stands for an occurrence of `Room.occWF`: its expression, evidence
and frames. -/
def KRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (k : plan.occurrences.Occurrence) (c : Occ) : Prop :=
  ExprRep rp.exprs.nodes.val k.expr.val c.e ∧ AnnRefRep ra k.ann c.a ∧ k.frames.val = cl c.F

theorem kids_of_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hin : BudgetInputs rp ra P A) (k : plan.occurrences.Occurrence) (o : Occ) (hk : KRep rp ra k o)
    (hpl : o.e.parts.length ≤ Usize.max) :
    plan.room.kids_of rp ra k reg ⦃ v => List.Forall₂ (KRep rp ra) v.val (kidOccs P A N reg o) ⦄ := by
  obtain ⟨hE, hX, hF⟩ := hk
  have hwa : WfAnnotations ra := hin.2.2.2.1
  obtain ⟨v0, hv0, hrel⟩ := children_of_annotations (rp := rp) hin.2.2.2.1 k o.e o.a hE hX hpl o.F hF
  obtain ⟨n, hn⟩ := occ_exprrep_node hE
  unfold plan.room.kids_of
  rw [hv0]
  simp only [bind_ok]
  cases hp : pushesL o.e o.a
  · -- the plain children
    have hrel' : List.Forall₂ (KRep rp ra) v0.val (kidOccs P A N reg o) := by
      rw [kidOccs_plain' P A N reg o hp]
      have hpl' : o.e.bodyOp? = none ∨ o.a.parts.length ≠ 2 := by
        unfold pushesL at hp
        cases hb : o.e.bodyOp? with
        | none => exact Or.inl rfl
        | some _ => rw [hb] at hp; right; simpa using hp
      rw [kidsOf_plain hpl'] at hrel
      rw [List.forall₂_map_right_iff] at hrel ⊢
      exact hrel.imp fun x y h => ⟨h.1, h.2.2.2, h.2.1⟩
    cases reg
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hrel'
    · simp only [↓reduceIte]
      rw [vec_index_at rp.exprs.nodes k.expr hn]
      simp only [bind_ok]
      apply spec_bind (pushes_spec hE hn k.ann o.a hX)
      intro b hb
      subst hb
      simp only [hp, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hrel'
  · obtain ⟨l, b, al, ab, h1, h2, h3⟩ := pushesL_body hp
    rw [kidsOf_body h1 h3] at hrel
    obtain ⟨k0, k1, hv⟩ : ∃ k0 k1, v0.val = [k0, k1] := by
      have := hrel.length_eq
      simp only [List.length_cons, List.length_nil] at this
      obtain ⟨k0, k1, h⟩ := List.length_eq_two.mp this
      exact ⟨k0, k1, h⟩
    rw [hv] at hrel
    obtain ⟨r0, r1⟩ : OccurrenceRep rp ra k0 (l, o.F, k.in_body, al) ∧
        OccurrenceRep rp ra k1 (b, al.total + o.F, true, ab) := by
      cases hrel with
      | cons h0 ht => cases ht with
        | cons h1' _ => exact ⟨h0, h1'⟩
    rw [kidOccs_body P A N reg o h1 h2 h3]
    cases reg
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [hv]
      exact .cons ⟨r0.1, r0.2.2.2, r0.2.1⟩ (.cons ⟨r1.1, r1.2.2.2, r1.2.1⟩ .nil)
    · simp only [↓reduceIte]
      rw [vec_index_at rp.exprs.nodes k.expr hn]
      simp only [bind_ok]
      apply spec_bind (pushes_spec hE hn k.ann o.a hX)
      intro bb hbb
      subst hbb
      simp only [hp, ↓reduceIte]
      obtain ⟨al', hal', hrepal⟩ := AnnRefRep.part hwa hX 0#usize (by rw [h3]; simp)
      rw [hal']
      simp only [bind_ok]
      simp only [h3] at hrepal
      have e0 : (0#usize).val = 0 := rfl
      simp only [e0, List.getElem_cons_zero] at hrepal
      step with len_spec ra al' al hrepal (ann_len_lt hrepal) as ⟨i, hi⟩
      step with sat_add_cl i 1#u128 _ 1 hi cl_one' as ⟨i1, hi1⟩
      step with sat_mul_cl k.frames i1 _ _ hF hi1 as ⟨i2, hi2⟩
      have hget : v0.val[(1#usize).val]? = some k1 := by rw [hv]; rfl
      simp only [vec_idx_mut 1#usize hget, bind_ok]
      refine (spec_ok (v0.set 1#usize { k1 with frames := i2 })).mpr ?_
      rw [alloc.vec.Vec.set_val_eq, hv]
      show List.Forall₂ (KRep rp ra) ([k0, k1].set 1 { k1 with frames := i2 }) _
      simp only [List.set_cons_succ, List.set_cons_zero]
      exact .cons ⟨r0.1, r0.2.2.2, r0.2.1⟩ (.cons ⟨r1.1, r1.2.2.2, hi2⟩ .nil)

end Lemma.Link.RoomQ
