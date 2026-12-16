module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q3Fix
public import Proofs.Plan.OccAnn
public import Proofs.Plan.LengthsBase
public import Proofs.Plan.PremisesBasic
public import Proofs.Reasons.ScopeRows

/-! `plan::room` (`query_room`), what the count of one node reads: `op_at` (an operand of an
enclosing list operator, the innermost first), `len` (`Room.len`), `part_or_default`
(`a.parts.getD i default`), `supplied` (`Room.supplied`), and `project_count` (`Room.projCnt`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

/-- The operands of the Rust (the innermost last) stand for those of the Lean (the innermost
first). -/
def OpsRep (ops : List plan.room.Cnt) (E : List Room.Cnt) : Prop :=
  List.Forall₂ CntRep ops E.reverse

theorem op_at_spec (ops : Slice plan.room.Cnt) (E : List Room.Cnt) (h : OpsRep ops.val E)
    (j : Usize) : plan.room.op_at ops j ⦃ r => CntRep r (E.getD j.val Room.Cnt.zero) ⦄ := by
  unfold plan.room.op_at
  have hlen : ops.val.length = E.length := by simpa using h.length_eq
  by_cases hj : j < Slice.len ops
  · have hj' : j.val < ops.val.length := (slice_len_lt ops j).mp hj
    simp only [hj, ↓reduceIte]
    have hl : (Slice.len ops).val = ops.val.length := rfl
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi3' : i3.val < ops.val.length := by omega
    rw [slice_at i3 (List.getElem?_eq_getElem hi3')]
    simp only [spec_ok]
    have hr := forall₂_getElem h hi3' (by simp; omega)
    have hjE : j.val < E.length := by omega
    have : E.reverse[i3.val]'(by simp; omega) = E[j.val] := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [this] at hr
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjE] using hr
  · have hj' : ¬ j.val < ops.val.length := fun h => hj ((slice_len_lt ops j).mpr h)
    simp only [hj, ↓reduceIte]
    rw [cnt_zero_eq]
    simp only [spec_ok]
    have : E.getD j.val Room.Cnt.zero = Room.Cnt.zero := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : E.length ≤ j.val)]
    rw [this]
    exact zeroC_rep

theorem len_spec (ra : ir.annotations.Annotations) (a : plan.AnnRef) (x : Ann)
    (ha : AnnRefRep ra a x) (hx : x.length < 2 ^ 64) :
    plan.room.len ra a ⦃ r => r.val = cl (Room.len x) ⦄ := by
  unfold plan.room.len
  obtain ⟨u, hu, huv⟩ := AnnRefRep.length ha
  rw [hu]
  simp only [bind_ok]
  have hc : (UScalar.cast .U128 u).val = cl x.length := by
    rw [UScalar.cast_val_eq, cl_of_le (by unfold planCap; omega), huv]
    apply Nat.mod_eq_of_lt
    have : (2 : Nat) ^ UScalarTy.U128.numBits = 2 ^ 128 := by simp [UScalarTy.numBits]
    rw [this]; omega
  have h1 : (1#u128 : U128).val = cl 1 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
  simp only [lift, bind_ok]
  exact sat_add_cl _ 1#u128 x.length 1 hc h1

theorem part_or_default_spec (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (a : plan.AnnRef) (x : Ann) (ha : AnnRefRep ra a x) (i : Usize) :
    plan.room.part_or_default ra a i ⦃ r => AnnRefRep ra r (x.parts.getD i.val default) ⦄ := by
  unfold plan.room.part_or_default
  obtain ⟨u, hu, huv⟩ := AnnRefRep.parts_len ha
  rw [hu]
  simp only [bind_ok]
  by_cases hi : i < u
  · have hi' : i.val < x.parts.length := by scalar_tac
    simp only [hi, ↓reduceIte]
    obtain ⟨p, hp, hpr⟩ := AnnRefRep.part hw ha i hi'
    rw [hp]
    simp only [spec_ok]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using hpr
  · have hi' : ¬ i.val < x.parts.length := by scalar_tac
    simp only [hi, ↓reduceIte, spec_ok]
    have : x.parts.getD i.val default = default := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.parts.length ≤ i.val)]
    rw [this]
    rfl


theorem many_rep (i : U128) (N : Nat) (hi : i.val = cl (N + 1)) :
    CntRep { v := 1#u128, ei := i, el := i, fa := 1#u128, ee := 1#u128, fe := 0#u128 }
      ⟨1, N + 1, N + 1, 1, 1, 0⟩ :=
  ⟨by simp [cl_one], hi, hi, by simp [cl_one], by simp [cl_one], by simp [cl_zero]⟩

theorem setRep_card (v : alloc.vec.Vec Usize) (s : Finset Nat) (h : SetRep v s) :
    s.card = v.val.length := by
  rw [h.2.2, List.toFinset_card_of_nodup (h.1.imp fun hab => Nat.ne_of_lt hab)]
  simp [ids]

/-- `supplied`: `Room.supplied`. -/
theorem supplied_spec (rp : ir.program.Program) (P : Program) (hP : ProgramRep rp P) (rows : U128)
    (N : Nat) (hN : rows.val = cl N) (d l : Usize) (dl ll : Nat) (hd : NatRep d dl)
    (hl : NatRep l ll) :
    plan.room.supplied rp rows d l ⦃ r => CntRep r (Room.supplied P N dl ll) ⦄ := by
  unfold plan.room.supplied
  have h1 : (1#u128 : U128).val = cl 1 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
  step with sat_add_cl rows 1#u128 N 1 hN h1 as ⟨i, hi⟩
  step with lm_member_ty rp P hP d l dl ll hd hl as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Room.supplied, ho]
    exact cnt_one_spec
  | some t =>
    obtain ⟨T, hT, hmt⟩ := ho
    simp only [Room.supplied, hmt]
    cases t with
    | Elem e =>
      cases T <;> simp only [TyRep] at hT
      exact cnt_one_spec
    | Keyed v ps =>
      cases T <;> simp only [TyRep] at hT
      exact cnt_one_spec
    | List e =>
      cases T with
      | list f =>
        simp only [TyRep] at hT
        cases e <;> cases f <;> simp only [ElemRep] at hT <;> try exact cnt_one_spec
        · -- a list of instances
          rename_i v s
          simp only []
          rw [setRep_card v s hT]
          by_cases hv : v.val.length = 1
          · have : alloc.vec.Vec.len v = 1#usize := by
              apply UScalar.eq_of_val_eq; simp [hv]
            simp only [this, ↓reduceIte, hv, spec_ok]
            exact many_rep i N hi
          · have : ¬ alloc.vec.Vec.len v = 1#usize := by
              intro h; apply hv; have := congrArg UScalar.val h; simpa using this
            simp only [this, ↓reduceIte, hv]
            exact cnt_one_spec
        · simp only [spec_ok]
          exact many_rep i N hi
      | _ => simp only [TyRep] at hT

theorem row_zero_rep :
    CntRep { v := 0#u128, ei := 1#u128, el := 1#u128, fa := 0#u128, ee := 1#u128, fe := 0#u128 }
      ⟨0, 1, 1, 0, 1, 0⟩ :=
  ⟨by simp [cl_zero], by simp [cl_one], by simp [cl_one], by simp [cl_zero], by simp [cl_one],
    by simp [cl_zero]⟩

/-- `row_zero`: `Room.rowZero`. -/
theorem row_zero_spec (rp : ir.program.Program) (P : Program) (hP : ProgramRep rp P) (d l : Usize)
    (dl ll : Nat) (hd : NatRep d dl) (hl : NatRep l ll) :
    plan.room.row_zero rp d l ⦃ r => CntRep r (Room.rowZero P dl ll) ⦄ := by
  unfold plan.room.row_zero
  step with lm_member_ty rp P hP d l dl ll hd hl as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Room.rowZero, ho]
    exact cnt_zero_spec
  | some t =>
    obtain ⟨T, hT, hmt⟩ := ho
    simp only [Room.rowZero, hmt]
    cases t with
    | Elem e =>
      cases T <;> simp only [TyRep] at hT
      exact cnt_zero_spec
    | Keyed v ps =>
      cases T <;> simp only [TyRep] at hT
      exact cnt_zero_spec
    | List e =>
      cases T with
      | list f =>
        simp only [TyRep] at hT
        cases e <;> cases f <;> simp only [ElemRep] at hT <;> try exact cnt_zero_spec
        · -- a list of instances
          rename_i v s
          simp only []
          rw [setRep_card v s hT]
          by_cases hv : v.val.length = 1
          · have : alloc.vec.Vec.len v = 1#usize := by
              apply UScalar.eq_of_val_eq; simp [hv]
            simp only [this, ↓reduceIte, hv, spec_ok]
            exact row_zero_rep
          · have : ¬ alloc.vec.Vec.len v = 1#usize := by
              intro h; apply hv; have := congrArg UScalar.val h; simpa using this
            simp only [this, ↓reduceIte, hv]
            exact cnt_zero_spec
        · simp only [spec_ok]
          exact row_zero_rep
      | _ => simp only [TyRep] at hT


/-! ## `project_count` -/

theorem def_member_mem {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The greatest of the counts `f` of a list, part by part. -/
def supF (L : List Nat) (f : Nat → Room.Cnt) : Room.Cnt :=
  ⟨(L.map fun x => (f x).v).foldr max 0, (L.map fun x => (f x).ei).foldr max 0,
    (L.map fun x => (f x).el).foldr max 0, (L.map fun x => (f x).fa).foldr max 0,
    (L.map fun x => (f x).ee).foldr max 0, (L.map fun x => (f x).fe).foldr max 0⟩

theorem foldr_max_toFinset (L : List Nat) (g : Nat → Nat) :
    (L.map g).foldr max 0 = L.toFinset.sup g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih]

theorem supF_toFinset (L : List Nat) (f : Nat → Room.Cnt) :
    supF L f = Room.Cnt.supOver L.toFinset f := by
  simp only [supF, Room.Cnt.supOver, foldr_max_toFinset]

theorem supF_concat (L : List Nat) (x : Nat) (f : Nat → Room.Cnt) :
    supF (L ++ [x]) f = (supF L f).sup (f x) := by
  simp only [supF, List.map_append, List.map_cons, List.map_nil, foldr_max_concat, Room.Cnt.sup]

/-- What a projection reads of the member `l` of `dd`: a member of the program, or one whose counts
are zero in both tables. -/
def ProjOk (P : Program) (E : Room.Env) (dd l : Nat) : Prop :=
  ((P.definitions[dd]?).bind (·.member l)).isSome ∨
    (E.low dd l = Room.Cnt.zero ∧ E.row dd l = Room.Cnt.zero)

/-- `project_count`: `Room.projCnt`, for the definitions of a `Vec`. -/
theorem project_count_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin : BudgetInputs rp ra P A) (env : plan.room.Env) (hra : env.annotations = ra)
    (E : Room.Env) (hlow : TabRep env.low.val E.low) (hrow : TabRep env.row.val E.row)
    (ds : Slice Usize) (l : Usize) (hok : ∀ dd ∈ ds.val, ProjOk P E dd.val l.val)
    (a : plan.AnnRef) (x : Ann) (ha : AnnRefRep ra a x) :
    plan.room.project_count env ds l a ⦃ r =>
      CntRep r (Room.projCnt A E l.val (ds.val.map (·.val)).toFinset x) ⦄ := by
  unfold plan.room.project_count plan.room.project_count_loop plan.room.project_count_loop.body
  rw [cnt_zero_eq, hra]
  simp only [bind_ok]
  obtain ⟨ra0, hra0, hrav⟩ := AnnRefRep.rank ha
  let f : Nat → Room.Cnt := fun dd => if (A.member dd l.val).rank < x.rank then E.low dd l.val
    else E.row dd l.val
  apply loop.spec_decr_nat
    (measure := fun (q : plan.room.Cnt × Usize) => ds.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ds.val.length ∧
      CntRep q.1 (supF ((ds.val.take q.2.val).map (·.val)) f))
  · rintro ⟨acc, i⟩ ⟨hi, hacc⟩
    dsimp only at hi hacc ⊢
    by_cases hil : i < Slice.len ds
    · have hil' : i.val < ds.val.length := (slice_len_lt ds i).mp hil
      simp only [hil, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hil')]
      simp only [bind_ok]
      have hmem : ds.val[i.val] ∈ ds.val := List.getElem_mem hil'
      have hc : ∀ c : plan.room.Cnt,
          (c = tget env.low.val (ds.val[i.val]).val l.val ∨
            c = tget env.row.val (ds.val[i.val]).val l.val) →
          (∀ r1 : Usize, ((A.member (ds.val[i.val]).val l.val).rank = r1.val) →
            (r1 < ra0 → c = tget env.low.val (ds.val[i.val]).val l.val) →
            (¬ r1 < ra0 → c = tget env.row.val (ds.val[i.val]).val l.val) →
            CntRep c (f (ds.val[i.val]).val)) ∧
          ((E.low (ds.val[i.val]).val l.val = Room.Cnt.zero ∧
            E.row (ds.val[i.val]).val l.val = Room.Cnt.zero) → CntRep c (f (ds.val[i.val]).val)) := by
        intro c hcc
        refine ⟨fun r1 hr1 hlo hro => ?_, fun hz => ?_⟩
        · by_cases hlt : r1 < ra0
          · have : (A.member (ds.val[i.val]).val l.val).rank < x.rank := by
              rw [hr1, ← hrav]; scalar_tac
            simp only [f, this, ↓reduceIte]
            rw [hlo hlt]; exact hlow _ _
          · have : ¬ (A.member (ds.val[i.val]).val l.val).rank < x.rank := by
              rw [hr1, ← hrav]; scalar_tac
            simp only [f, this, ↓reduceIte]
            rw [hro hlt]; exact hrow _ _
        · have hf : f (ds.val[i.val]).val = Room.Cnt.zero := by
            simp only [f]; split <;> simp [hz.1, hz.2]
          rw [hf]
          rcases hcc with h | h
          · rw [h, ← hz.1]; exact hlow _ _
          · rw [h, ← hz.2]; exact hrow _ _
      rcases hok _ hmem with hm | hz
      · -- a member of the program
        obtain ⟨D, hD, m, hDm⟩ : ∃ D, P.definitions[(ds.val[i.val]).val]? = some D ∧
            ∃ m, D.member l.val = some m := by
          cases hD : P.definitions[(ds.val[i.val]).val]? with
          | none => simp [hD] at hm
          | some D =>
            cases hDm : D.member l.val with
            | none => simp [hD, hDm] at hm
            | some m => exact ⟨D, rfl, m, hDm⟩
        obtain ⟨hmD, hml⟩ := def_member_mem hDm
        have hdlt := lt_trans (List.getElem?_eq_some_iff.mp hD).1 hin.2.2.2.2.1.2.2.1.1
        have hllt := (hin.2.2.2.2.1.2.1.2.2.1 D (List.mem_of_getElem? hD)).1 m hmD
        have hma := PremMemberAnn_rep hin.2.2.1 ds.val[i.val] l _ D m ⟨rfl, hdlt⟩ hD hmD
          ⟨hml.symm, hllt.1⟩
        step with hma as ⟨ar, har⟩
        rw [hml] at har
        obtain ⟨r1, hr1, hr1v⟩ := AnnRefRep.rank har
        rw [hr1, hra0]
        simp only [bind_ok]
        by_cases hlt : r1 < ra0
        · simp only [hlt, ↓reduceIte]
          step with lookup_spec env.low (ds.val[i.val]) l as ⟨c, hcv⟩
          have hcr := (hc c (Or.inl hcv)).1 r1 hr1v.symm (fun _ => hcv) (fun h => absurd hlt h)
          step with cnt_sup_spec acc c _ _ hacc hcr as ⟨acc1, hacc1⟩
          step as ⟨i4, hi4⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi4, List.take_add_one, List.getElem?_eq_getElem hil']
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
          rw [supF_concat]
          exact hacc1
        · simp only [hlt, ↓reduceIte]
          step with lookup_spec env.row (ds.val[i.val]) l as ⟨c, hcv⟩
          have hcr := (hc c (Or.inr hcv)).1 r1 hr1v.symm (fun h => absurd h hlt) (fun _ => hcv)
          step with cnt_sup_spec acc c _ _ hacc hcr as ⟨acc1, hacc1⟩
          step as ⟨i4, hi4⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi4, List.take_add_one, List.getElem?_eq_getElem hil']
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
          rw [supF_concat]
          exact hacc1
      · -- zero in both tables
        step with PremMemberAnn_spec ra (ds.val[i.val]) l as ⟨ar, har⟩
        have hrk : ∃ r1, plan.ann_rank ra ar = ok r1 := by
          rcases hroot : memberRoot ra (ds.val[i.val]).val l.val with _ | u
          · rw [hroot] at har; subst har; exact ⟨0#usize, rfl⟩
          · rw [hroot] at har; subst har
            obtain ⟨mm, hmm, hmr⟩ : ∃ mm ∈ ra.members.val, mm.root = u := by
              unfold memberRoot at hroot
              cases hf : ra.members.val.find? (fun m => m.definition.val == (ds.val[i.val]).val &&
                  m.label.val == l.val) with
              | none => rw [hf] at hroot; simp at hroot
              | some mm =>
                rw [hf] at hroot
                exact ⟨mm, List.mem_of_find?_eq_some hf, by simpa using hroot⟩
            have hu : u.val < ra.nodes.val.length := hmr ▸ hin.2.2.2.1.2.1 mm hmm
            obtain ⟨nd, hnd⟩ : ∃ nd, ra.nodes.val[u.val]? = some nd :=
              ⟨_, List.getElem?_eq_getElem hu⟩
            exact ⟨nd.rank, by simp [plan.ann_rank, alloc.vec.Vec.index_slice_index, vec_idx u hnd]⟩
        obtain ⟨r1, hr1⟩ := hrk
        rw [hr1, hra0]
        simp only [bind_ok]
        by_cases hlt : r1 < ra0
        · simp only [hlt, ↓reduceIte]
          step with lookup_spec env.low (ds.val[i.val]) l as ⟨c, hcv⟩
          have hcr := (hc c (Or.inl hcv)).2 hz
          step with cnt_sup_spec acc c _ _ hacc hcr as ⟨acc1, hacc1⟩
          step as ⟨i4, hi4⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi4, List.take_add_one, List.getElem?_eq_getElem hil']
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
          rw [supF_concat]
          exact hacc1
        · simp only [hlt, ↓reduceIte]
          step with lookup_spec env.row (ds.val[i.val]) l as ⟨c, hcv⟩
          have hcr := (hc c (Or.inr hcv)).2 hz
          step with cnt_sup_spec acc c _ _ hacc hcr as ⟨acc1, hacc1⟩
          step as ⟨i4, hi4⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi4, List.take_add_one, List.getElem?_eq_getElem hil']
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
          rw [supF_concat]
          exact hacc1
    · have hil' : ¬ i.val < ds.val.length := fun h => hil ((slice_len_lt ds i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = ds.val.length := by omega
      rw [hie, List.take_length, supF_toFinset] at hacc
      exact hacc
  · refine ⟨by simp, ?_⟩
    exact zeroC_rep

end Lemma.Link.RoomQ
