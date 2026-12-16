module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q23Roots

/-! `plan::room` (`query_room`), `walk_all`: the loop over the definitions. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)

/-! ## The rows of the definitions -/

theorem mgetU_init (t : List (alloc.vec.Vec (Usize × U128))) (v : alloc.vec.Vec (Usize × U128))
    (d l : Nat) (h : d < t.length) : mgetU (t ++ [v]) d l = mgetU t d l := by
  unfold mgetU trow
  rw [List.getElem?_append_left h]

theorem mgetU_last (t : List (alloc.vec.Vec (Usize × U128))) (v : alloc.vec.Vec (Usize × U128))
    (l : Nat) : mgetU (t ++ [v]) t.length l = (rfind v.val l).getD 0#u128 := by
  unfold mgetU trow
  rw [List.getElem?_append_right (le_refl _)]
  simp

theorem mgetU_out (t : List (alloc.vec.Vec (Usize × U128))) (d l : Nat) (h : t.length ≤ d) :
    mgetU t d l = 0#u128 := by
  unfold mgetU trow
  rw [List.getElem?_eq_none h]
  simp [rfind]

theorem memG_out (E : Nat → Env) (Fr : Nat → Nat) (d l : Nat) (h : P.definitions.length ≤ d) :
    memG P A N E Fr d l = 0 := by
  unfold memG
  rw [List.getElem?_eq_none h]
  rfl

theorem row_memG (E : Nat → Env) (Fr : Nat → Nat) (d : Nat) (D : Definition)
    (hD : P.definitions[d]? = some D) (row : List (Usize × U128)) (k : Nat)
    (hk : D.members.length ≤ k) (h : RowOK P A N E d (Fr d) D row k) (l : Nat) :
    ((rfind row l).getD 0#u128).val = cl (memG P A N E Fr d l) := by
  have hl := h l
  rw [List.take_of_length_le hk] at hl
  unfold memG
  rw [hD]
  simp only [Option.bind_some, Definition.member]
  cases hf : D.members.find? (·.label = l) with
  | none =>
    rw [hf] at hl
    cases hr : rfind row l with
    | none => simp [cl_zero]
    | some y => rw [hr] at hl; simp at hl
  | some m =>
    rw [hf] at hl
    cases hr : rfind row l with
    | none => rw [hr] at hl; simp at hl
    | some y => rw [hr] at hl; simpa using hl

theorem trow_init (t : List (alloc.vec.Vec (Usize × U128))) (v : alloc.vec.Vec (Usize × U128))
    (d : Nat) (h : d < t.length) : trow (t ++ [v]) d = trow t d := by
  unfold trow
  rw [List.getElem?_append_left h]

theorem trow_last (t : List (alloc.vec.Vec (Usize × U128))) (v : alloc.vec.Vec (Usize × U128)) :
    trow (t ++ [v]) t.length = v.val := by
  unfold trow
  rw [List.getElem?_append_right (le_refl _)]
  simp

/-- `walk_all`: the occurrences of every root of every definition `p` with `Fr p` frames (without
the definitions with no frames when `skip`) folded, and the row of each definition walked: the
`rrOne` and the families of the first member of each label (`memG`, `Room.memRF` for
`Room.rootEnv` and `Program.framesOf`). -/
theorem walk_all_spec {ra : ir.annotations.Annotations} {reg : Bool} (w : plan.room.Walk)
    (hin : BudgetInputs w.program ra P A) (hw : WalkRep ra P A N reg M e1 mm w)
    (L R G : Nat → Nat → Cnt) (hlow : TabRep w.low.val L) (hrow : TabRep w.row.val R)
    (harg : ∀ d < P.definitions.length, ∀ l, CntRep (tget w.arg.val d l) (G d l))
    (hrows : w.rows.val = cl N)
    (hproj : ∀ d dd l, ProjOk P (envG L R G d) dd l)
    (frames : Slice U128) (Fr : Nat → Nat)
    (hfr : ∀ p < P.definitions.length, ∃ f, frames.val[p]? = some f ∧ f.val = cl (Fr p))
    (skip : Bool) (out : plan.room.Folds) (X : FoldsN) (hX : FoldsRep P out n X) :
    plan.room.walk_all w frames skip (alloc.vec.Vec.new _) out ⦃ r =>
      FoldsRep P r.2 n (stepL P A N reg n M e1 mm X (occWG P A N reg (envG L R G) skip Fr)) ∧
      r.1.val.length = P.definitions.length ∧
      (∀ dd l, (skip = false ∨ 0 < Fr dd) →
        (mgetU r.1.val dd l).val = cl (memG P A N (envG L R G) Fr dd l)) ∧
      ∀ dd D, P.definitions[dd]? = some D → RowIn D (trow r.1.val dd) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hnd : P.definitions.length < nameLimit := hrep.2.2.1.1
  have hdl : w.program.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  let E := envG L R G
  let g : Nat → List Occ := fun d => if skip && Fr d == 0 then [] else occDG P A N reg E d (Fr d)
  unfold plan.room.walk_all
  step with TableSpec.member_table_spec w.program hin.2.2.2.2.2.2.members as ⟨members, ht⟩
  unfold plan.room.walk_all_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × U128)) × plan.room.Folds × Usize) =>
      P.definitions.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ P.definitions.length ∧ q.1.val.length = q.2.2.val ∧
      FoldsRep P q.2.1 n (stepL P A N reg n M e1 mm X ((List.range q.2.2.val).flatMap g)) ∧
      (∀ dd < q.2.2.val, ∀ l, (skip = false ∨ 0 < Fr dd) →
        (mgetU q.1.val dd l).val = cl (memG P A N E Fr dd l)) ∧
      ∀ dd < q.2.2.val, ∀ D, P.definitions[dd]? = some D → RowIn D (trow q.1.val dd))
  · rintro ⟨mem, o1, p⟩ ⟨hp, hml, hXo, hmem, hrin⟩
    dsimp only at hp hml hXo hmem hrin ⊢
    unfold plan.room.walk_all_loop0.body
    by_cases hlt : p < alloc.vec.Vec.len w.program.definitions
    · have hlt' : p.val < P.definitions.length := by
        have := (vec_len_lt _ p).mp hlt; omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨f, hf, hfv⟩ := hfr p.val hlt'
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[p.val]? = some D :=
        ⟨P.definitions[p.val], List.getElem?_eq_getElem hlt'⟩
      have hp1 : p.val + 1 ≤ Usize.max := by have := w.program.definitions.property; scalar_tac
      have hpush : mem.val.length < Usize.max := by have := w.program.definitions.property; scalar_tac
      have hrange : (List.range (p.val + 1)).flatMap g = (List.range p.val).flatMap g ++ g p.val := by
        rw [List.range_succ, List.flatMap_append]; simp
      -- the step of a definition that is walked
      have hwalk : (skip = false ∨ 0 < Fr p.val) →
          (do
            let roots ← plan.occurrences.roots_of w.program w.annotations p
            let (out1, row) ← plan.room.walk_all_loop0_loop0 w.program w.annotations w.rows w.low
              w.row w.arg w.reg w.keys w.e1 w.mem w.mem_max w.sup frames o1 members p
              (alloc.vec.Vec.new (Usize × U128)) roots 0#usize
            let mem1 ← alloc.vec.Vec.push mem row
            let p1 ← p + 1#usize
            ok (cont (mem1, out1, p1) : ControlFlow
              (alloc.vec.Vec (alloc.vec.Vec (Usize × U128)) × plan.room.Folds × Usize)
              (alloc.vec.Vec (alloc.vec.Vec (Usize × U128)) × plan.room.Folds))) ⦃ r => match r with
              | ControlFlow.cont q => (q.2.2.val ≤ P.definitions.length ∧ q.1.val.length = q.2.2.val ∧
                  FoldsRep P q.2.1 n (stepL P A N reg n M e1 mm X ((List.range q.2.2.val).flatMap g)) ∧
                  (∀ dd < q.2.2.val, ∀ l, (skip = false ∨ 0 < Fr dd) →
                    (mgetU q.1.val dd l).val = cl (memG P A N E Fr dd l)) ∧
                  ∀ dd < q.2.2.val, ∀ D, P.definitions[dd]? = some D → RowIn D (trow q.1.val dd)) ∧
                  P.definitions.length - q.2.2.val < P.definitions.length - p.val
              | ControlFlow.done _ => False ⦄ := by
        intro hc
        have hgp : g p.val = occDG P A N reg E p.val (Fr p.val) := by
          simp only [g]
          rcases hc with h | h
          · simp [h]
          · simp [Nat.pos_iff_ne_zero.mp h]
        have hin' : BudgetInputs w.program w.annotations P A := by rw [hw.ann]; exact hin
        step with lroots_of_spec w.program w.annotations P A hin' p p.val D ⟨rfl, by omega⟩ hD
          as ⟨roots, hroots⟩
        apply spec_bind (walk_roots_spec P A N n M e1 mm w hin hw L R G hlow hrow harg hrows hproj
          members ht frames p D hD f hf (Fr p.val) hfv roots (by rw [← hw.ann]; exact hroots) o1 _ hXo)
        rintro ⟨out1, row⟩ ⟨hX1, hrow1⟩
        step with alloc.vec.Vec.push_spec mem row hpush as ⟨mem1, hmem1⟩
        step as ⟨p1, hp1'⟩
        refine ⟨by omega, by rw [hmem1]; simp [hml, hp1'], ?_, ?_, ?_, by omega⟩
        · rw [hp1', hrange, stepL_append, hgp]
          unfold occDG
          rw [hD]
          exact hX1
        · intro dd hdd l hc'
          rw [hmem1]
          by_cases hdp : dd < p.val
          · rw [mgetU_init _ _ _ _ (by omega)]
            exact hmem dd hdp l hc'
          · have : dd = p.val := by omega
            subst this
            rw [← hml, mgetU_last, hml]
            exact row_memG P A N E Fr p.val D hD row.val _ (rootsOf_length A p.val D) hrow1.1 l
        · intro dd hdd D' hD'
          rw [hmem1]
          by_cases hdp : dd < p.val
          · rw [trow_init _ _ _ (by omega)]
            exact hrin dd hdp D' hD'
          · have : dd = p.val := by omega
            subst this
            rw [hD] at hD'
            cases hD'
            rw [← hml, trow_last]
            exact hrow1.2
      cases skip
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [walk_roots_loops_eq]
        refine spec_mono (hwalk (Or.inl rfl)) fun r hr => ?_
        cases r with
        | cont q => simpa using hr
        | done y => exact hr.elim
      · simp only [↓reduceIte]
        rw [slice_at p hf]
        simp only [bind_ok]
        by_cases hpos : f > 0#u128
        · simp only [hpos, ↓reduceIte]
          have : 0 < Fr p.val := by
            have : 0 < f.val := by scalar_tac
            exact cl_pos.mp (by omega)
          refine spec_mono (hwalk (Or.inr this)) fun r hr => ?_
          cases r with
          | cont q => simpa using hr
          | done y => exact hr.elim
        · simp only [hpos, ↓reduceIte]
          have hz : Fr p.val = 0 := by
            have : f.val = 0 := by scalar_tac
            have := (cl_pos (a := Fr p.val)).not.mp (by omega)
            omega
          step with alloc.vec.Vec.push_spec mem (alloc.vec.Vec.new (Usize × U128)) hpush
            as ⟨mem1, hmem1⟩
          step as ⟨p1, hp1'⟩
          refine ⟨by omega, by rw [hmem1]; simp [hml, hp1'], ?_, ?_, ?_, by omega⟩
          · rw [hp1', hrange]
            have : g p.val = [] := by simp [g, hz]
            rw [this, List.append_nil]
            exact hXo
          · intro dd hdd l hc'
            rw [hmem1]
            by_cases hdp : dd < p.val
            · rw [mgetU_init _ _ _ _ (by omega)]
              exact hmem dd hdp l hc'
            · have : dd = p.val := by omega
              subst this
              simp [hz] at hc'
          · intro dd hdd D' hD'
            rw [hmem1]
            by_cases hdp : dd < p.val
            · rw [trow_init _ _ _ (by omega)]
              exact hrin dd hdp D' hD'
            · have : dd = p.val := by omega
              subst this
              rw [← hml, trow_last]
              exact rowIn_nil D'
    · have hge : p.val = P.definitions.length := by
        have : ¬ p.val < w.program.definitions.val.length := fun h => hlt ((vec_len_lt _ p).mpr h)
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨?_, by omega, fun dd l hc => ?_, fun dd D' hD' => ?_⟩
      · rw [hge] at hXo
        exact hXo
      · by_cases hdd : dd < p.val
        · exact hmem dd hdd l hc
        · rw [mgetU_out _ _ _ (by omega), memG_out P A N E Fr dd l (by omega), cl_zero]
          rfl
      · have hdd : dd < p.val := by
          have := (List.getElem?_eq_some_iff.mp hD').1; omega
        exact hrin dd hdd D' hD'
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], by simpa [stepL] using hX, fun dd h => by simp at h,
      fun dd h => by simp at h⟩

end Lemma.Link.RoomQ
