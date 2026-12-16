module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q7Count

/-! `plan::room` (`query_room`), the quantities of one occurrence from the counts of its parts:
`leaves` is `Room.Λ`, `reads` is `Room.rd`, `reads_per_element` is `Room.rd1`, `reads_fixed` is
`Room.rd0`, `call_reads` is `Room.rc`, `shape` is `Room.shape` and `abs_t` is `Occ.absT`, each
saturated at `planCap`. The counts of the parts stand at their positions where
`quantities_need_part` says so (`QKids`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The counts of the parts that the quantities of an occurrence read stand at their positions. -/
def QKids (kids : List plan.room.Cnt) (e : Expr) (K : Nat → Cnt) : Prop :=
  ∀ i < e.parts.length, qneedsL e i = true → ∃ h : i < kids.length, CntRep kids[i] (K i)

theorem cl_two : cl 2 = 2 := cl_of_le (by unfold planCap; omega)
theorem cl_two' : (2#u128 : U128).val = cl 2 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
theorem cl_three' : (3#u128 : U128).val = cl 3 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
theorem cl_four' : (4#u128 : U128).val = cl 4 := by rw [cl_of_le (by unfold planCap; omega)]; rfl

theorem two_mul_len {β : Type} (l : List (β × β)) :
    (l.flatMap fun b => [b.1, b.2]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem two_mul_len' {β : Type} (l : List β) (f g : β → Nat) :
    (l.flatMap fun b => [f b, g b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring

/-- The loop of a unit in `leaves`: the product of one more than the values of the factors. -/
theorem leaves_loop0_spec (fs : alloc.vec.Vec ir.program.Factor) (kids : Slice plan.room.Cnt)
    (K : Nat → Cnt)
    (hK : ∀ j < fs.val.length, ∃ h : j < kids.val.length, CntRep kids.val[j] (K j)) :
    plan.room.leaves_loop0 fs kids 1#u128 0#usize ⦃ r =>
      r.val = cl ((List.range fs.val.length).map fun j => 1 + (K j).v).prod ⦄ := by
  unfold plan.room.leaves_loop0 plan.room.leaves_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      q.1.val = cl ((List.range q.2.val).map fun j => 1 + (K j).v).prod)
  · rintro ⟨p, j⟩ ⟨hj, hp⟩
    dsimp only at hj hp ⊢
    by_cases hjl : j < alloc.vec.Vec.len fs
    · have hjl' : j.val < fs.val.length := (vec_len_lt fs j).mp hjl
      simp only [hjl, ↓reduceIte]
      obtain ⟨hk, hkr⟩ := hK j.val hjl'
      step with kid_at kids j (K j.val) hk hkr as ⟨c, hc⟩
      step with sat_add_cl 1#u128 c.v 1 _ cl_one' hc.v as ⟨i1, hi1⟩
      step with sat_mul_cl p i1 _ _ hp hi1 as ⟨p1, hp1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hp1, hj1, List.range_succ, List.map_append, List.prod_append]
      simp
    · have hjl' : ¬ j.val < fs.val.length := fun h => hjl ((vec_len_lt fs j).mpr h)
      simp only [hjl, ↓reduceIte, spec_ok]
      have : j.val = fs.val.length := by omega
      rw [this] at hp
      exact hp
  · exact ⟨by simp, by simp [cl_one]⟩

/-- The loop of a `choose` in `leaves`: four and the value of each branch. -/
theorem leaves_loop1_spec (bs : alloc.vec.Vec ir.program.Branch) (kids : Slice plan.room.Cnt)
    (K : Nat → Cnt)
    (hK : ∀ i < bs.val.length, ∃ h : 2 * i + 2 < kids.val.length,
      CntRep kids.val[2 * i + 2] (K (2 * i + 2))) :
    plan.room.leaves_loop1 bs kids 0#u128 0#usize ⦃ r =>
      r.val = cl ((List.range bs.val.length).map fun i => 4 + (K (2 * i + 2)).v).sum ⦄ := by
  unfold plan.room.leaves_loop1 plan.room.leaves_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => bs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ bs.val.length ∧
      q.1.val = cl ((List.range q.2.val).map fun i => 4 + (K (2 * i + 2)).v).sum)
  · rintro ⟨s, i⟩ ⟨hi, hs⟩
    dsimp only at hi hs ⊢
    by_cases hil : i < alloc.vec.Vec.len bs
    · have hil' : i.val < bs.val.length := (vec_len_lt bs i).mp hil
      simp only [hil, ↓reduceIte]
      obtain ⟨hk, hkr⟩ := hK i.val hil'
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hk3 : i3.val < kids.val.length := by omega
      have hkr3 : CntRep kids.val[i3.val] (K (2 * i.val + 2)) := by
        have : i3.val = 2 * i.val + 2 := by omega
        simp only [this]; exact hkr
      step with kid_at kids i3 _ hk3 hkr3 as ⟨c, hc⟩
      step with sat_add_cl 4#u128 c.v 4 _ cl_four' hc.v as ⟨i4, hi4⟩
      step with sat_add_cl s i4 _ _ hs hi4 as ⟨s1, hs1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hi5, List.range_succ, List.map_append, List.sum_append]
      simp
    · have hil' : ¬ i.val < bs.val.length := fun h => hil ((vec_len_lt bs i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have : i.val = bs.val.length := by omega
      rw [this] at hs
      exact hs
  · exact ⟨by simp, by simp [cl_zero]⟩

/-- `leaves`: `Room.Λ`. -/
theorem leaves_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A) (env : plan.room.Env) (E : Env)
    (henv : EnvRep rp ra P N env E) {id : Nat} {node : ir.program.Node}
    (hn : rp.exprs.nodes.val[id]? = some node) {e : Expr} (he : ExprRep rp.exprs.nodes.val id e)
    (a : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra a x) (conc : Bool) (kids : Slice plan.room.Cnt)
    (hK : QKids kids.val e (kidCnt P A N conc E e x)) (value : plan.room.Cnt)
    (hv : CntRep value (cntB P A N conc E e x)) :
    plan.room.leaves env node a kids value ⦃ r => r.val = cl (Λ P A N conc E e x) ⦄ := by
  have hPR := ExprRep.parts_rep he hn
  have hplen := hPR.length_eq
  have hz : ∀ (i : Nat) (j : Usize), j.val = i → i < e.parts.length → qneedsL e i = true →
      Slice.index_usize kids j ⦃ r => CntRep r (kidCnt P A N conc E e x i) ⦄ := by
    intro i j hj hi hnd
    obtain ⟨h, hr⟩ := hK i hi hnd
    exact kid_at kids j _ (by omega) (by simp only [hj]; exact hr)
  cases he <;> (simp only [hn, Option.some.injEq] at *) <;> subst node <;>
    simp only [plan.room.leaves, Λ]
  case boolean | number | text | self | apply | prim | range | lower | upper | member | violate
    | list | append | map | filter | sort | find | any | all | sum | product | top | unique | index
    | lookup | sizeOf => simp [cl_one]
  case and | or => simp [cl_zero]
  case givenNone | givenSome | «name» | binder =>
    exact sat_add_cl 1#u128 value.v 1 _ cl_one' hv.v
  case first | last =>
    exact sat_add_cl 2#u128 value.v 2 _ cl_two' hv.v
  case unit =>
    rename_i fs fl hf
    have hl : fs.val.length = fl.length := by
      simpa [nodeParts, Expr.parts] using hplen
    have := leaves_loop0_spec fs kids (kidCnt P A N conc E (.unit fl) x) (fun j hj =>
      hK j (by simp [Expr.parts]; omega) (by simp [qneedsL]))
    rw [hl] at this
    exact this
  case choose =>
    rename_i d bs t x0 bl ty hd hb ht
    have hbl : bs.val.length = bl.length := by
      have := hplen
      simp only [nodeParts, Expr.parts, List.length_cons] at this
      rw [two_mul_len' bs.val (fun b => b.condition.val) (fun b => b.value.val), two_mul_len bl]
        at this
      omega
    have hpl : (x0.choose bl ty).parts.length = 1 + 2 * bl.length := by
      simp only [Expr.parts, List.length_cons, two_mul_len bl]; omega
    have hl1 := leaves_loop1_spec bs kids (kidCnt P A N conc E (.choose x0 bl ty) x) (fun i hi =>
      hK (2 * i + 2) (by rw [hpl]; omega) (by simp [qneedsL]))
    rw [hbl] at hl1
    step with hl1 as ⟨s, hs⟩
    step with sat_add_cl s 3#u128 _ 3 hs cl_three' as ⟨i1, hi1⟩
    step with hz 0 0#usize (by simp) (by rw [hpl]; omega) (by simp [qneedsL]) as ⟨c, hc⟩
    exact sat_add_cl i1 c.v _ _ hi1 hc.v
  case project =>
    rename_i j u ds t e0 l s0 ty he0 hl hs ht
    step with hz 0 0#usize (by simp) (by simp [Expr.parts]) (by simp [qneedsL]) as ⟨c, hc⟩
    have hpc := project_count_spec rp ra P A hin env henv.ann E henv.low henv.row
      (alloc.vec.Vec.deref ds) u (fun dd _ => henv.proj _ _) a x hx
    have hset : ((alloc.vec.Vec.deref ds).val.map (·.val)).toFinset = s0 := by
      rw [setRep_finset hs]; simp [alloc.vec.Vec.deref]
    rw [hset, hl.1] at hpc
    step with hpc as ⟨c1, hc1⟩
    step with sat_add_cl 1#u128 c1.v 1 _ cl_one' hc1.v as ⟨i1, hi1⟩
    step with sat_mul_cl c.v i1 _ _ hc.v hi1 as ⟨i2, hi2⟩
    exact sat_add_cl 1#u128 i2 1 _ cl_one' hi2

/-- The loop of a unit in `reads`: the values of the factors added. -/
theorem reads_loop_spec (fs : alloc.vec.Vec ir.program.Factor) (kids : Slice plan.room.Cnt)
    (K : Nat → Cnt)
    (hK : ∀ j < fs.val.length, ∃ h : j < kids.val.length, CntRep kids.val[j] (K j))
    (s0 : U128) (S : Nat) (hs0 : s0.val = cl S) :
    plan.room.reads_loop fs kids s0 0#usize ⦃ r =>
      r.val = cl (S + ((List.range fs.val.length).map fun j => (K j).v).sum) ⦄ := by
  unfold plan.room.reads_loop plan.room.reads_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      q.1.val = cl (S + ((List.range q.2.val).map fun j => (K j).v).sum))
  · rintro ⟨s, j⟩ ⟨hj, hs⟩
    dsimp only at hj hs ⊢
    by_cases hjl : j < alloc.vec.Vec.len fs
    · have hjl' : j.val < fs.val.length := (vec_len_lt fs j).mp hjl
      simp only [hjl, ↓reduceIte]
      obtain ⟨hk, hkr⟩ := hK j.val hjl'
      step with kid_at kids j (K j.val) hk hkr as ⟨c, hc⟩
      step with sat_add_cl s c.v _ _ hs hc.v as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hj1, List.range_succ, List.map_append, List.sum_append]
      simp [Nat.add_assoc]
    · have hjl' : ¬ j.val < fs.val.length := fun h => hjl ((vec_len_lt fs j).mpr h)
      simp only [hjl, ↓reduceIte, spec_ok]
      have : j.val = fs.val.length := by omega
      rw [this] at hs
      exact hs
  · exact ⟨by simp, by simpa using hs0⟩

theorem cast_len_cl {T : Type} (v : alloc.vec.Vec T) (n : Nat) (h : v.val.length = n) :
    (UScalar.cast .U128 (alloc.vec.Vec.len v)).val = cl n := by
  have := castU128_cl (alloc.vec.Vec.len v)
  simp only [lift, spec_ok] at this
  rw [this, alloc.vec.Vec.len_val]
  simp only [alloc.vec.Vec.length]
  rw [h]

/-- `reads`: `Room.rd`. -/
theorem reads_spec (ra : ir.annotations.Annotations) (hwa : WfAnnotations ra) (P : Program) [policy : ReadPolicy P]
    (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (keys : U128) (hk : keys.val = cl (κ P))
    {nodes : List ir.program.Node} {id : Nat} {node : ir.program.Node} (hn : nodes[id]? = some node)
    {e : Expr} (he : ExprRep nodes id e) (hpm : e.parts.length ≤ Usize.max)
    (a : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra a x) (kids : Slice plan.room.Cnt)
    (hK : QKids kids.val e (kidCnt P A N conc E e x)) (sup : U128)
    (hs : ∀ l fb, e = .given l fb → sup.val = cl (readSupply P A N E.d l)) :
    plan.room.reads ra keys node a kids sup ⦃ r => r.val = cl (rd P A N conc E e x) ⦄ := by
  have hPR := ExprRep.parts_rep he hn
  have hplen := hPR.length_eq
  have hz : ∀ (i : Nat) (j : Usize), j.val = i → i < e.parts.length → qneedsL e i = true →
      Slice.index_usize kids j ⦃ r => CntRep r (kidCnt P A N conc E e x i) ⦄ := by
    intro i j hj hi hnd
    obtain ⟨h, hr⟩ := hK i hi hnd
    exact kid_at kids j _ (by omega) (by simp only [hj]; exact hr)
  have hparts : ∀ (n : ir.program.Node), (nodeParts n).length = e.parts.length →
      (do
        let v ← plan.occurrences.node_parts n
        let i := alloc.vec.Vec.len v
        ok (UScalar.cast .U128 i) : Result U128) ⦃ r => r.val = cl e.parts.length ⦄ := by
    intro n hl
    obtain ⟨v, hv, hvv⟩ := node_parts_ids n (by omega)
    rw [hv]
    simp only [bind_ok, spec_ok]
    refine cast_len_cl v _ ?_
    rw [← hl, ← hvv]
    simp [Lemma.Link.ids]
  unfold plan.room.reads
  step with part_or_default_spec ra hwa a x hx 0#usize as ⟨ar, har⟩
  step with len_spec ra ar _ har (ann_len_lt har) as ⟨al, hal⟩
  cases he <;> (simp only [hn, Option.some.injEq] at *) <;> subst node <;> simp only [rd]
  case boolean | number | text | self | apply | list => simp [cl_zero]
  case givenNone | givenSome => exact max_cl 1#u128 sup 1 _ cl_one' (hs _ _ rfl)
  case «name» | binder | sizeOf | map => simp [cl_one]
  case append | top | first | last => simp [cl_two]
  case prim | range | lower | upper | member | and | or | choose | violate =>
    exact hparts _ hplen
  case filter | sort | sum | product | any | all => exact sat_add_cl 1#u128 al 1 _ cl_one' hal
  case find =>
    step with sat_mul_cl 2#u128 al 2 _ cl_two' hal as ⟨i1, hi1⟩
    exact sat_add_cl 1#u128 i1 1 _ cl_one' hi1
  case unique | index =>
    step with sat_add_cl 1#u128 keys 1 _ cl_one' hk as ⟨i1, hi1⟩
    step with sat_mul_cl al i1 _ _ hal hi1 as ⟨i2, hi2⟩
    exact sat_add_cl 1#u128 i2 1 _ cl_one' hi2
  case lookup =>
    rename_i t v x0 es ht hes
    have hl : v.val.length = es.length := by simpa [Lemma.Link.ids] using hes.length_eq
    step with castU128_cl (alloc.vec.Vec.len v) as ⟨i1, hi1⟩
    rw [alloc.vec.Vec.len_val] at hi1
    simp only [alloc.vec.Vec.length] at hi1
    rw [hl] at hi1
    exact sat_add_cl 1#u128 i1 1 _ cl_one' hi1
  case project =>
    step with hz 0 0#usize (by simp) (by simp [Expr.parts]) (by simp [qneedsL]) as ⟨c, hc⟩
    exact sat_add_cl 1#u128 c.v 1 _ cl_one' hc.v
  case unit =>
    rename_i fs fl hf
    have hl : fs.val.length = fl.length := by
      simpa [nodeParts, Expr.parts] using hplen
    step with castU128_cl (alloc.vec.Vec.len fs) as ⟨s, hs⟩
    rw [alloc.vec.Vec.len_val] at hs
    simp only [alloc.vec.Vec.length] at hs
    have := reads_loop_spec fs kids (kidCnt P A N conc E (.unit fl) x) (fun j hj =>
      hK j (by simp [Expr.parts]; omega) (by simp [qneedsL])) s _ hs
    rw [hl] at this
    exact this

/-- `reads_per_element`: `Room.rd1`. -/
theorem reads_per_element_spec (P : Program) (keys : U128) (hk : keys.val = cl (κ P))
    {nodes : List ir.program.Node} {id : Nat} {node : ir.program.Node} (hn : nodes[id]? = some node)
    {e : Expr} (he : ExprRep nodes id e) :
    plan.room.reads_per_element keys node ⦃ r => r.val = cl (rd1 P e) ⦄ := by
  cases he <;> (simp only [hn, Option.some.injEq] at *) <;> subst node <;>
    simp only [plan.room.reads_per_element, rd1]
  case filter | sort | sum | product | any | all => simp [cl_one]
  case find => simp [cl_two]
  case unique | index => exact sat_add_cl 1#u128 keys 1 _ cl_one' hk
  all_goals simp [cl_zero]

/-- `reads_fixed`: `Room.rd0`. -/
theorem reads_fixed_spec (ra : ir.annotations.Annotations) (hwa : WfAnnotations ra) (P : Program) [policy : ReadPolicy P]
    (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (keys : U128) (hk : keys.val = cl (κ P))
    {nodes : List ir.program.Node} {id : Nat} {node : ir.program.Node} (hn : nodes[id]? = some node)
    {e : Expr} (he : ExprRep nodes id e) (hpm : e.parts.length ≤ Usize.max)
    (a : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra a x) (kids : Slice plan.room.Cnt)
    (hK : QKids kids.val e (kidCnt P A N conc E e x)) (sup : U128)
    (hs : ∀ l fb, e = .given l fb → sup.val = cl (readSupply P A N E.d l)) :
    plan.room.reads_fixed ra keys node a kids sup ⦃ r => r.val = cl (rd0 P A N conc E e x) ⦄ := by
  have hr := reads_spec ra hwa P A N conc E keys hk hn he hpm a x hx kids hK sup hs
  cases he <;> (simp only [hn, Option.some.injEq] at *) <;> subst node <;>
    simp only [plan.room.reads_fixed, rd0]
  case filter | sort | sum | product | any | all | find | unique | index => simp [cl_one]
  all_goals exact hr

/-- `call_reads`: `Room.rc`, from `rd0`. -/
theorem call_reads_spec (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (conc : Bool) (E : Env)
    {nodes : List ir.program.Node} {id : Nat} {node : ir.program.Node} (hn : nodes[id]? = some node)
    {e : Expr} (he : ExprRep nodes id e) (x : Ann) (fixed : U128)
    (hf : fixed.val = cl (rd0 P A N conc E e x)) :
    plan.room.call_reads node fixed ⦃ r => r.val = cl (rc P A N conc E e x) ⦄ := by
  have hPR := ExprRep.parts_rep he hn
  have hplen := hPR.length_eq
  cases he <;> (simp only [hn, Option.some.injEq] at *) <;> subst node <;>
    simp only [plan.room.call_reads, rc]
  case project => simp [cl_two]
  case unit =>
    rename_i fs fl hf'
    have hl : fs.val.length = fl.length := by
      simpa [nodeParts, Expr.parts] using hplen
    step with castU128_cl (alloc.vec.Vec.len fs) as ⟨i1, hi1⟩
    rw [alloc.vec.Vec.len_val] at hi1
    simp only [alloc.vec.Vec.length] at hi1
    rw [hl] at hi1
    exact sat_mul_cl 2#u128 i1 2 _ cl_two' hi1
  all_goals exact (spec_ok _).mpr hf

/-- `shape`: `Room.shape`, with `ops` the operands in scope. -/
theorem shape_spec {nodes : List ir.program.Node} {id : Nat} {node : ir.program.Node}
    (hn : nodes[id]? = some node) {e : Expr} (he : ExprRep nodes id e) (E : Env) (ops : U128)
    (ho : ops.val = cl E.ops.length) :
    plan.room.shape node ops ⦃ r => r.val = cl (shape E e) ⦄ := by
  have hPR := ExprRep.parts_rep he hn
  have hplen := hPR.length_eq
  cases he <;> (simp only [hn, Option.some.injEq] at *) <;> subst node <;>
    simp only [plan.room.shape, shape]
  case apply =>
    rename_i d n args dl nl ars hd hn' ha
    have hl : args.val.length = ars.length := by
      simpa [nodeParts, Expr.parts] using hplen
    step with castU128_cl (alloc.vec.Vec.len args) as ⟨i1, hi1⟩
    rw [alloc.vec.Vec.len_val] at hi1
    simp only [alloc.vec.Vec.length] at hi1
    rw [hl] at hi1
    exact sat_add_cl i1 ops _ _ hi1 ho
  case unit =>
    rename_i fs fl hf
    have hl : fs.val.length = fl.length := by
      simpa [nodeParts, Expr.parts] using hplen
    simp only [spec_ok]
    exact cast_len_cl fs _ hl
  all_goals simp [cl_zero]

/-- The abstract frames of the Rust (the innermost last) stand for those of the Lean (the
innermost first). -/
def AbsRep (abs : List plan.room.Abs) (xs : List Abs) : Prop :=
  List.Forall₂ (fun r x => r.a.val = cl x.a ∧ r.t.val = cl x.t) abs xs.reverse

/-- `abs_t`: `Occ.absT`. -/
theorem abs_t_spec (abs : Slice plan.room.Abs) (xs : List Abs) (h : AbsRep abs.val xs) (j : Usize) :
    plan.room.abs_t abs j ⦃ r => r.val = cl (((xs[j.val]?).map (·.t)).getD 0) ⦄ := by
  unfold plan.room.abs_t
  have hlen : abs.val.length = xs.length := by simpa using h.length_eq
  by_cases hj : j < Slice.len abs
  · have hj' : j.val < abs.val.length := (slice_len_lt abs j).mp hj
    simp only [hj, ↓reduceIte]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hi3' : i3.val < abs.val.length := by
      have : (Slice.len abs).val = abs.val.length := rfl
      omega
    rw [slice_at i3 (List.getElem?_eq_getElem hi3')]
    simp only [bind_ok, spec_ok]
    have hr := List.forall₂_iff_get.mp h
    have hx : xs.reverse[i3.val]'(by simp; omega) = xs[j.val]'(by omega) := by
      rw [List.getElem_reverse]
      congr 1
      have : (Slice.len abs).val = abs.val.length := rfl
      omega
    have := (hr.2 i3.val hi3' (by simp; omega)).2
    simp only [List.get_eq_getElem] at this
    rw [this, hx, List.getElem?_eq_getElem (by omega)]
    rfl
  · have hj' : ¬ j.val < abs.val.length := fun h' => hj ((slice_len_lt abs j).mpr h')
    simp only [hj, ↓reduceIte, spec_ok]
    rw [List.getElem?_eq_none (by omega)]
    simp [cl_zero]

end Lemma.Link.RoomQ
