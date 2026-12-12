module
public import Proofs.Room.Q22All

/-! `plan::room` (`query_room`), `walk_all`: the loop over the roots of a definition, with the row
of the first member of each label (`RowOK`, `RowIn`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)

/-- The two loops over the roots are the same loop. -/
theorem walk_roots_loops_eq (program : ir.program.Program) (a : ir.annotations.Annotations)
    (i : U128) (s s1 s2 : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (b : Bool) (i1 i2 : U128)
    (s3 : Slice (alloc.vec.Vec (Usize × U128))) (i3 : U128) (s4 : Slice (alloc.vec.Vec (Usize × U128)))
    (frames : Slice U128)
    (out : plan.room.Folds) (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (i4 p : Usize)
    (row : alloc.vec.Vec (Usize × U128)) (roots : alloc.vec.Vec plan.occurrences.Root) (r : Usize) :
    plan.room.walk_all_loop0_loop1 program a i s s1 s2 b i1 i2 s3 i3 s4 frames out e v v1 i4 p row
      roots r =
    plan.room.walk_all_loop0_loop0 program a i s s1 s2 b i1 i2 s3 i3 s4 frames out e v v1 i4 p row
      roots r := by
  unfold plan.room.walk_all_loop0_loop1 plan.room.walk_all_loop0_loop0
  rfl

/-- The entries of a row: each the first with its label, each the label of a member of `D`. -/
def RowIn (D : Definition) (row : List (Usize × U128)) : Prop :=
  ∀ x ∈ row, rfind row x.1.val = some x.2 ∧ ∃ m ∈ D.members, m.label = x.1.val

theorem rowIn_nil (D : Definition) : RowIn D [] := by
  intro x hx; simp at hx

theorem rowIn_push (D : Definition) (row : List (Usize × U128)) (h : RowIn D row) (lu : Usize)
    (v : U128) (hn : rfind row lu.val = none) (hm : ∃ m ∈ D.members, m.label = lu.val) :
    RowIn D (row ++ [(lu, v)]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨h1, h2⟩ := h x hx
    refine ⟨?_, h2⟩
    rw [rfind_append_one, h1]
  · simp only [List.mem_singleton] at hx
    subst hx
    refine ⟨?_, hm⟩
    rw [rfind_append_one, hn]
    simp

/-- The first member with its label has no earlier one in the row. -/
theorem rfind_none_of_first (E : Nat → Env) (d F : Nat) (D : Definition)
    (row : List (Usize × U128)) (r : Nat) (h : RowOK P A N E d F D row r) (hr : r < D.members.length)
    (hf : D.members.findIdx? (fun y => decide (y.label = D.members[r].label)) = some r) :
    rfind row D.members[r].label = none := by
  have hl := h D.members[r].label
  have hnone : (D.members.take r).find? (fun m => decide (m.label = D.members[r].label)) = none := by
    rw [List.find?_eq_none]
    intro y hy hpy
    obtain ⟨hil, -, hlt⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj' : j < r := by simp at hj; omega
    have := hlt j hj'
    rw [List.getElem_take] at hpy
    exact this hpy
  rw [hnone] at hl
  cases hr' : rfind row D.members[r].label with
  | none => rfl
  | some y => rw [hr'] at hl; simp at hl

/-- The loop over the roots of the definition `p`: their occurrences folded, and the row of `p`. -/
theorem walk_roots_spec {ra : ir.annotations.Annotations} {reg : Bool} (w : plan.room.Walk)
    (hin : PlanInputs w.program ra P A) (hw : WalkRep ra P A N reg M e1 mm w)
    (L R G : Nat → Nat → Cnt) (hlow : TabRep w.low.val L) (hrow : TabRep w.row.val R)
    (harg : ∀ d < P.definitions.length, ∀ l, CntRep (tget w.arg.val d l) (G d l))
    (hrows : w.rows.val = cl N)
    (hproj : ∀ d dd l, ProjOk P (envG L R G d) dd l)
    (frames : Slice U128) (p : Usize) (D : Definition) (hD : P.definitions[p.val]? = some D)
    (f : U128) (hf : frames.val[p.val]? = some f) (F : Nat) (hF : f.val = cl F)
    (roots : alloc.vec.Vec plan.occurrences.Root)
    (hroots : List.Forall₂ (RootLRep w.program ra) roots.val (D.rootsOf A p.val))
    (out : plan.room.Folds) (X : FoldsN) (hX : FoldsRep out n X) :
    plan.room.walk_all_loop0_loop0 w.program w.annotations w.rows w.low w.row w.arg w.reg w.keys
      w.e1 w.mem w.mem_max w.sup frames out w.program.exprs w.program.definitions w.program.measures
      w.program.root p (alloc.vec.Vec.new (Usize × U128)) roots 0#usize ⦃ r =>
      FoldsRep r.1 n (stepL P A N reg n M e1 mm X
        ((D.roots A p.val).flatMap fun x => occO P A N reg (rootO (envG L R G p.val) p.val F x))) ∧
      RowOK P A N (envG L R G) p.val F D r.2.val (D.rootsOf A p.val).length ∧ RowIn D r.2.val ⦄ := by
  have hrep : P.Representable := hin.2.2.2.2.1
  have hpd : p.val < P.definitions.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hD; cases hD
  have hplt : p.val < nameLimit := by
    have := hrep.2.2.1.1; omega
  have hDm : D ∈ P.definitions := List.mem_of_getElem? hD
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hin.1 ⟨rfl, hplt⟩ hD
  have hann := hw.ann
  subst hann
  have hrl := hroots.length_eq
  have hg := get_of_forall₂ hroots
  have henv : EnvRep w.program w.annotations P N
      ⟨w.program, w.annotations, w.rows, p, w.low, w.row, w.arg⟩ (envG L R G p.val) :=
    ⟨rfl, rfl, hrows, rfl, hplt, hlow, hrow, harg p.val hpd, hproj p.val⟩
  let E := envG L R G
  unfold plan.room.walk_all_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : plan.room.Folds × alloc.vec.Vec (Usize × U128) × Usize) =>
      roots.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ roots.val.length ∧
      FoldsRep q.1 n (stepL P A N reg n M e1 mm X
        (((D.rootsOf A p.val).take q.2.2.val).flatMap fun x => occO P A N reg (rootO (E p.val) p.val F x.2))) ∧
      q.2.1.val.length ≤ q.2.2.val ∧ RowOK P A N E p.val F D q.2.1.val q.2.2.val ∧
      RowIn D q.2.1.val)
  · rintro ⟨o1, row, r⟩ ⟨hr, hXo, hrowl, hrowok, hrowin⟩
    dsimp only at hr hXo hrowl hrowok hrowin ⊢
    unfold plan.room.walk_all_loop0_loop0.body
    by_cases hlt : r < alloc.vec.Vec.len roots
    · have hlt' : r.val < roots.val.length := (vec_len_lt roots r).mp hlt
      simp only [hlt, ↓reduceIte]
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx r (List.getElem?_eq_getElem hlt')]
      simp only [bind_ok]
      rw [slice_at p hf]
      simp only [bind_ok]
      have hrlt : r.val < (D.rootsOf A p.val).length := by omega
      have hx := hg r.val hlt' hrlt
      have hxm : (D.rootsOf A p.val)[r.val] ∈ D.rootsOf A p.val := List.getElem_mem hrlt
      apply spec_bind (walk_root_spec P A N n M e1 mm hin w hw rfl p (E p.val) henv rfl
        ⟨roots.val[r.val].expr, f, false, roots.val[r.val].ann⟩
        (rootO (E p.val) p.val F (D.rootsOf A p.val)[r.val].2) ⟨hx.1.1, hx.1.2, hF⟩
        (rootsOf_has P A p.val D hDm _ hxm) rfl rfl rfl rfl o1 _ hXo)
      rintro o2 ⟨hX2, hroot⟩
      have hfold : FoldsRep o2 n (stepL P A N reg n M e1 mm X
          (((D.rootsOf A p.val).take (r.val + 1)).flatMap
            fun x => occO P A N reg (rootO (E p.val) p.val F x.2))) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hrlt]
        simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rw [stepL_append]
        exact hX2
      have hr1 : r.val + 1 ≤ Usize.max := by have := roots.property; scalar_tac
      by_cases hmem : r.val < D.members.length
      · have hx1 := rootsOf_member A p.val D r.val hmem
        rw [List.getElem?_eq_getElem hrlt] at hx1
        have hxe := Option.some.inj hx1
        have hlab := hx.2
        rw [hxe] at hlab
        obtain ⟨lu, hlu, hluv⟩ := Option.map_eq_some_iff.mp hlab
        rw [hlu]
        simp only
        obtain ⟨rm, hrm, hmrep⟩ := PremMember_of_rep hdr (List.getElem?_eq_getElem hmem)
        step with is_first_member_spec w.program p r rd D D.members[r.val] rm hrd hdr hrm hmrep
          as ⟨b1, hb1⟩
        have hval : o2.root.val = cl (memV P A N E p.val F D.members[r.val]) := by
          rw [hroot]
          simp only [memV, rootO, hxe]
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          step as ⟨r2, hr2⟩
          refine ⟨by omega, by rw [hr2]; exact hfold, by omega, ?_, hrowin, by omega⟩
          rw [hr2]
          exact rowOK_skip P A N E p.val F D row.val r.val hrowok hmem
            (fun h => by have := hb1.mpr h; cases this)
        · rw [vec_idx p hrd]
          simp only [bind_ok]
          rw [vec_idx r hrm]
          simp only [bind_ok]
          have heq : rm.label = lu := UScalar.eq_of_val_eq (by rw [hmrep.1.1, hluv])
          simp only [heq, ↓reduceIte]
          have hpush : row.val.length < Usize.max := by have := roots.property; scalar_tac
          step with alloc.vec.Vec.push_spec row (lu, o2.root) hpush as ⟨row2, hrow2⟩
          step as ⟨r2, hr2⟩
          have hfirst := hb1.mp rfl
          refine ⟨by omega, by rw [hr2]; exact hfold, by rw [hrow2, hr2]; simp; omega, ?_, ?_,
            by omega⟩
          · rw [hrow2, hr2]
            exact rowOK_push P A N E p.val F D row.val r.val hrowok hmem lu hluv o2.root hval
          · rw [hrow2]
            apply rowIn_push D row.val hrowin lu o2.root
            · rw [hluv]
              exact rfind_none_of_first P A N E p.val F D row.val r.val hrowok hmem hfirst
            · exact ⟨D.members[r.val], List.getElem_mem hmem, hluv.symm⟩
      · have hnone := rootsOf_table A p.val D r.val (by omega) _
          (List.getElem?_eq_getElem hrlt)
        have hlab := hx.2
        rw [hnone, Option.map_eq_none_iff] at hlab
        rw [hlab]
        simp only [bind_ok]
        step as ⟨r2, hr2⟩
        refine ⟨by omega, by rw [hr2]; exact hfold, by omega, ?_, hrowin, by omega⟩
        rw [hr2]
        exact rowOK_same P A N E p.val F D row.val r.val hrowok (by omega)
    · have hge : r.val = roots.val.length := by
        have : ¬ r.val < roots.val.length := fun h => hlt ((vec_len_lt roots r).mpr h)
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hge, hrl, List.take_length] at hXo
      rw [hge, hrl] at hrowok
      refine ⟨?_, hrowok, hrowin⟩
      unfold Definition.roots
      rw [List.flatMap_map]
      exact hXo
  · refine ⟨by simp, ?_, by simp, ?_, rowIn_nil D⟩
    · simpa [stepL] using hX
    · exact rowOK_zero P A N E p.val F D

end Lemma.Link.RoomQ
