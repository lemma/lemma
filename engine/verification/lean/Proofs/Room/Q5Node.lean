module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q4Node
public import Proofs.Plan.OccRep

/-! `plan::room` (`query_room`), the count of one node: `Room.cntF` at one node is `cntNode` of the
counts of its parts (the body of a `map` with its operand pushed), and the fuel `sizeOf e + 1` of
`Room.cntB` is enough: more gives the same count. `needs_part` and `quantities_need_part` are
`needsL` and `qneedsL`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The count of an expression from the counts `K i` of its parts, where `K 1` of a `map` or a
`product` is the count of its body with the operand pushed, and `K 2` of a concrete one the
abstract count of its body with the operand pushed (`Room.cntF` at one node). -/
noncomputable def cntNode (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env)
    (e : Expr) (a : Ann) (K : Nat → Cnt) : Cnt :=
  match e with
  | .list es _ =>
    ⟨1, ((List.range es.length).map fun i => (K i).v).sum, es.length, 1,
      ((List.range es.length).map fun i => (K i).v).foldr max 0,
      ((List.range es.length).map fun i => (K i).fa).foldr max 0⟩
  | .append _ _ =>
    ⟨1, (K 0).ei + (K 1).ei, (K 0).el + (K 1).el, (K 0).fa + (K 1).fa + 1, max (K 0).ee (K 1).ee,
      max (K 0).fe (K 1).fe⟩
  | .map _ _ =>
    let al := a.parts.getD 0 default
    let bA := if conc then K 2 else K 1
    ⟨1, max (len al * (K 1).v) bA.v, len al, 1, max (K 1).v bA.v, max (K 1).fa bA.fa⟩
  | .product _ _ =>
    let al := a.parts.getD 0 default
    let bA := if conc then K 2 else K 1
    ⟨1, 0, 0, 1 + max ((K 0).v * len al * (K 1).fa) bA.fa, 0, 0⟩
  | .filter _ _ | .sort _ _ _ | .top _ _ | .index _ =>
    ⟨1, (K 0).ei, (K 0).el, (K 0).fa + 1, (K 0).ee, (K 0).fe⟩
  | .first _ | .last _ | .find _ _ | .lookup _ _ =>
    ⟨1 + (K 0).ei, 0, 0, 1 + (K 0).el * (K 0).fe, 0, 0⟩
  | .choose _ bs _ =>
    (((List.range bs.length).map fun i => K (2 * i + 2)).foldl Cnt.add (K 0)).own
  | .name l => (E.low E.d l).own
  | .binder j =>
    ⟨1 + (if conc then (E.ops.getD j Cnt.zero).ee else (E.ops.getD j Cnt.zero).ei), 0, 0,
      1 + (if conc then (E.ops.getD j Cnt.zero).fe
        else (E.ops.getD j Cnt.zero).el * (E.ops.getD j Cnt.zero).fe), 0, 0⟩
  | .given l fb =>
    let c := Cnt.sup (Cnt.sup (match fb with
      | some _ => Cnt.add (K 0) (rowZero P E.d l)
      | none => Cnt.zero) (E.arg E.d l)) (supplied P N E.d l)
    ⟨max c.v 1, c.ei, c.el, c.fa + 1, c.ee, c.fe⟩
  | .project _ l s _ => (Cnt.sup (Cnt.scale (K 0).v (projCnt A E l s a)) Cnt.one).own
  | .range _ _ => ⟨1, 0, 0, (K 0).fa + (K 1).fa + 1, 0, 0⟩
  | .lower _ | .upper _ => ⟨1, 0, 0, (K 0).fa + 1, 0, 0⟩
  | _ => ⟨1, 0, 0, 1, 0, 0⟩

/-- The count of the part `i` with fuel `k`, zero when there is none. -/
noncomputable def partF (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (k : Nat) (E : Env)
    (e : Expr) (a : Ann) (i : Nat) : Cnt :=
  match e.parts[i]? with
  | some p => cntF P A N conc k E p (a.parts.getD i default)
  | none => Cnt.zero

/-- What `Room.cntF` reads of the part `i` with fuel `k`: the body of a `map` or a `product` with
the operand pushed (`1`), and abstractly (`2`). -/
noncomputable def kidF (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (k : Nat) (E : Env)
    (e : Expr) (a : Ann) (i : Nat) : Cnt :=
  match e with
  | .map _ b | .product _ b =>
    if i = 1 then cntF P A N conc k (E.push (partF P A N conc k E e a 0)) b (a.parts.getD 1 default)
    else if i = 2 then
      cntF P A N false k (E.push (partF P A N conc k E e a 0)) b (a.parts.getD 1 default)
    else partF P A N conc k E e a i
  | _ => partF P A N conc k E e a i

theorem cntF_succ (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (k : Nat) (E : Env)
    (e : Expr) (a : Ann) :
    cntF P A N conc (k + 1) E e a = cntNode P A N conc E e a (kidF P A N conc k E e a) := by
  cases e <;> simp only [cntF, cntNode, kidF, partF, Expr.parts] <;> cases conc <;> rfl

theorem sizeOf_part {e p : Expr} {i : Nat} (h : e.parts[i]? = some p) :
    SizeOf.sizeOf p < SizeOf.sizeOf e :=
  Expr.sizeOf_lt_of_mem_parts (List.mem_of_getElem? h)

/-- One more fuel than the size gives the same count, abstract or concrete. -/
theorem cntF_fuel_succ_all (P : Program) (A : Annotations) (N : Nat) :
    ∀ k (conc : Bool) (E : Env) (e : Expr) (a : Ann), SizeOf.sizeOf e < k →
      cntF P A N conc (k + 1) E e a = cntF P A N conc k E e a := by
  intro k
  induction k with
  | zero => intro conc E e a h; omega
  | succ k ih =>
    intro conc E e a he
    rw [cntF_succ, cntF_succ]
    have hp : ∀ E' i, partF P A N conc (k + 1) E' e a i = partF P A N conc k E' e a i := by
      intro E' i
      unfold partF
      cases hpi : e.parts[i]? with
      | none => rfl
      | some p =>
        have := sizeOf_part hpi
        exact ih conc E' p _ (by omega)
    have hk : kidF P A N conc (k + 1) E e a = kidF P A N conc k E e a := by
      funext i
      cases e with
      | map l b =>
        have : SizeOf.sizeOf b < SizeOf.sizeOf (Expr.map l b) :=
          sizeOf_part (i := 1) (by simp [Expr.parts])
        simp only [kidF]
        split
        · rw [hp E 0]
          exact ih conc _ b _ (by omega)
        · split
          · rw [hp E 0]
            exact ih false _ b _ (by omega)
          · exact hp E i
      | product l b =>
        have : SizeOf.sizeOf b < SizeOf.sizeOf (Expr.product l b) :=
          sizeOf_part (i := 1) (by simp [Expr.parts])
        simp only [kidF]
        split
        · rw [hp E 0]
          exact ih conc _ b _ (by omega)
        · split
          · rw [hp E 0]
            exact ih false _ b _ (by omega)
          · exact hp E i
      | _ => simp only [kidF]; exact hp E i
    rw [hk]

/-- One more fuel than the size gives the same count. -/
theorem cntF_fuel_succ (P : Program) (A : Annotations) (N : Nat) (conc : Bool) :
    ∀ k (E : Env) (e : Expr) (a : Ann), SizeOf.sizeOf e < k →
      cntF P A N conc (k + 1) E e a = cntF P A N conc k E e a :=
  fun k => cntF_fuel_succ_all P A N k conc

theorem cntF_fuel (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) : ∀ j, cntF P A N conc (SizeOf.sizeOf e + 1 + j) E e a = cntB P A N conc E e a := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, cntF_fuel_succ P A N conc _ E e a (by omega), ih]

theorem cntF_eq_cntB (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) (k : Nat) (hk : SizeOf.sizeOf e < k) : cntF P A N conc k E e a = cntB P A N conc E e a := by
  have := cntF_fuel P A N conc E e a (k - (SizeOf.sizeOf e + 1))
  rwa [show SizeOf.sizeOf e + 1 + (k - (SizeOf.sizeOf e + 1)) = k by omega] at this

/-- The count of the part `i` (`Room.kidCnt`). -/
noncomputable def partB (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) (i : Nat) : Cnt :=
  match e.parts[i]? with
  | some p => cntB P A N conc E p (a.parts.getD i default)
  | none => Cnt.zero

theorem partB_eq_kidCnt (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env)
    (e : Expr) (a : Ann) : partB P A N conc E e a = kidCnt P A N conc E e a := rfl

/-- What the count of an expression reads of its part `i`: the body of a `map` or a `product` with
the operand pushed (`1`), and abstractly (`2`). -/
noncomputable def kidB (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) (i : Nat) : Cnt :=
  match e with
  | .map _ b | .product _ b =>
    if i = 1 then cntB P A N conc (E.push (partB P A N conc E e a 0)) b (a.parts.getD 1 default)
    else if i = 2 then
      cntB P A N false (E.push (partB P A N conc E e a 0)) b (a.parts.getD 1 default)
    else partB P A N conc E e a i
  | _ => partB P A N conc E e a i

theorem cntB_unfold (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) : cntB P A N conc E e a = cntNode P A N conc E e a (kidB P A N conc E e a) := by
  unfold cntB
  rw [cntF_succ]
  have hp : ∀ E' i, partF P A N conc (SizeOf.sizeOf e) E' e a i = partB P A N conc E' e a i := by
    intro E' i
    unfold partF partB
    cases hpi : e.parts[i]? with
    | none => rfl
    | some p => exact cntF_eq_cntB P A N conc E' p _ _ (sizeOf_part hpi)
  have hk : kidF P A N conc (SizeOf.sizeOf e) E e a = kidB P A N conc E e a := by
    funext i
    cases e with
    | map l b =>
      simp only [kidF, kidB]
      split
      · rw [hp E 0]
        exact cntF_eq_cntB P A N conc _ b _ _ (sizeOf_part (i := 1) (by simp [Expr.parts]))
      · split
        · rw [hp E 0]
          exact cntF_eq_cntB P A N false _ b _ _ (sizeOf_part (i := 1) (by simp [Expr.parts]))
        · exact hp E i
    | product l b =>
      simp only [kidF, kidB]
      split
      · rw [hp E 0]
        exact cntF_eq_cntB P A N conc _ b _ _ (sizeOf_part (i := 1) (by simp [Expr.parts]))
      · split
        · rw [hp E 0]
          exact cntF_eq_cntB P A N false _ b _ _ (sizeOf_part (i := 1) (by simp [Expr.parts]))
        · exact hp E i
    | _ => simp only [kidF, kidB]; exact hp E i
  rw [hk]

/-! ## Which parts are read -/

/-- `counts_body`: the count of the expression reads its body with the operand pushed, and in a
concrete count also abstractly: a `map` or a `product`. -/
def bodyE : Expr → Bool
  | .map _ _ | .product _ _ => true
  | _ => false


/-- `needs_part`: the parts that the count of the expression reads. -/
def needsL : Expr → Nat → Bool
  | .list _ _, _ | .append _ _, _ | .map _ _, _ | .product _ _, _ | .range _ _, _ => true
  | .filter _ _, i | .sort _ _ _, i | .top _ _, i | .index _, i | .first _, i | .last _, i
  | .find _ _, i | .lookup _ _, i | .project _ _ _ _, i | .lower _, i | .upper _, i
  | .given _ _, i => i == 0
  | .choose _ _ _, i => i == 0 || (2 ≤ i && i % 2 == 0)
  | _, _ => false

/-- `quantities_need_part`: the parts that the quantities of an occurrence read. -/
def qneedsL : Expr → Nat → Bool
  | .unit _, _ => true
  | .choose _ _ _, i => i == 0 || (2 ≤ i && i % 2 == 0)
  | .project _ _ _ _, i | .first _, i | .last _, i | .find _ _, i | .lookup _ _, i | .unique _, i
  | .index _, i => i == 0
  | _, _ => false

theorem choose_need_spec (i : Usize) :
    (if i = 0#usize then ok true
      else if i >= 2#usize then (do let i1 ← i / 2#usize; let i2 ← i1 * 2#usize; ok (i2 = i))
      else ok false : Result Bool) ⦃ r => r = (i.val == 0 || (2 ≤ i.val && i.val % 2 == 0)) ⦄ := by
  by_cases h0 : i = 0#usize
  · subst h0; simp
  · have h0' : i.val ≠ 0 := by intro h; apply h0; scalar_tac
    simp only [h0, ↓reduceIte]
    by_cases h2 : i >= 2#usize
    · have h2' : 2 ≤ i.val := by scalar_tac
      simp only [h2, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have : (i2 = i) ↔ i.val % 2 = 0 := by
        constructor
        · intro h; rw [← h, hi2, hi1]; simp
        · intro h; apply UScalar.eq_of_val_eq; rw [hi2, hi1]; omega
      by_cases hm : i.val % 2 = 0 <;> simp [hm, h0', h2', this]
    · have h2' : ¬ 2 ≤ i.val := by scalar_tac
      simp [h2, h0', h2']

theorem dec0 (i : Usize) : decide (i = 0#usize) = (i.val == 0) := by
  by_cases h : i = 0#usize
  · subst h; simp
  · have : i.val ≠ 0 := by intro h'; apply h; scalar_tac
    simp [h, this]

/-- The node of an expression of the table. -/
theorem exprRep_node {nodes : List ir.program.Node} {i : Nat} {e : Expr} (h : ExprRep nodes i e) :
    ∃ n, nodes[i]? = some n := occ_exprrep_node h

theorem needs_part_spec {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) (i : Usize) :
    plan.room.needs_part n i ⦃ r => r = needsL e i.val ⦄ := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;>
    simp only [plan.room.needs_part, needsL, spec_ok] <;>
    first
    | exact choose_need_spec i
    | exact dec0 i

theorem quantities_need_part_spec {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) (i : Usize) :
    plan.room.quantities_need_part n i ⦃ r => r = qneedsL e i.val ⦄ := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;>
    simp only [plan.room.quantities_need_part, qneedsL, spec_ok] <;>
    first
    | exact choose_need_spec i
    | exact dec0 i

/-! ## `node_count` -/

/-- The Rust `Env` stands for the Lean `Room.Env`, its operands aside (the Rust has them apart). The
counts read from `arg` are those of the definition of the environment only (`cntF` reads
`E.arg E.d`). -/
structure EnvRep (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (N : Nat) (env : plan.room.Env) (E : Env) : Prop where
  prog : env.program = rp
  ann : env.annotations = ra
  rows : env.rows.val = cl N
  d : env.d.val = E.d
  dlt : E.d < nameLimit
  low : TabRep env.low.val E.low
  row : TabRep env.row.val E.row
  arg : ∀ l, CntRep (tget env.arg.val E.d l) (E.arg E.d l)
  proj : ∀ dd l, ProjOk P E dd l

/-- A part that the count reads stands at `at0 + i` of the counts. -/
def KidsRep (kids : List plan.room.Cnt) (at0 : Nat) (e : Expr) (K : Nat → Cnt) : Prop :=
  ∀ i < e.parts.length, needsL e i = true → ∃ h : at0 + i < kids.length, CntRep kids[at0 + i] (K i)

theorem kid_at (kids : Slice plan.room.Cnt) (j : Usize) (X : Cnt) (h : j.val < kids.val.length)
    (hr : CntRep kids.val[j.val] X) : Slice.index_usize kids j ⦃ r => CntRep r X ⦄ := by
  rw [slice_at j (List.getElem?_eq_getElem h)]
  simpa using hr

theorem ann_len_lt {ra : ir.annotations.Annotations} {a : plan.AnnRef} {x : Ann}
    (h : AnnRefRep ra a x) : x.length < 2 ^ 64 := by
  obtain ⟨r, -, hr⟩ := AnnRefRep.length h
  have h1 := r.hBounds
  have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    apply Nat.pow_le_pow_right (by omega)
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  omega

theorem cl_one' : (1#u128 : U128).val = cl 1 := by rw [cl_one]; rfl
theorem cl_zero' : (0#u128 : U128).val = cl 0 := by rw [cl_zero]; rfl

/-- The loop of a list expression: the sum and the greatest of the values of the elements, and
the greatest of their families. -/
theorem list_loop_spec (es : alloc.vec.Vec Usize) (kids : Slice plan.room.Cnt) (at0 : Usize)
    (K : Nat → Cnt)
    (hK : ∀ i < es.val.length, ∃ h : at0.val + i < kids.val.length, CntRep kids.val[at0.val + i] (K i)) :
    plan.room.node_count_loop1 es kids at0 0#u128 0#u128 0#u128 0#usize ⦃ r =>
      r.1.val = cl ((List.range es.val.length).map fun i => (K i).v).sum ∧
      r.2.1.val = cl (((List.range es.val.length).map fun i => (K i).v).foldr max 0) ∧
      r.2.2.val = cl (((List.range es.val.length).map fun i => (K i).fa).foldr max 0) ⦄ := by
  unfold plan.room.node_count_loop1 plan.room.node_count_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × U128 × U128 × Usize) => es.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ es.val.length ∧
      q.1.val = cl ((List.range q.2.2.2.val).map fun i => (K i).v).sum ∧
      q.2.1.val = cl (((List.range q.2.2.2.val).map fun i => (K i).v).foldr max 0) ∧
      q.2.2.1.val = cl (((List.range q.2.2.2.val).map fun i => (K i).fa).foldr max 0))
  · rintro ⟨s, m, f, i⟩ ⟨hi, hs, hm, hf⟩
    dsimp only at hi hs hm hf ⊢
    by_cases hil : i < alloc.vec.Vec.len es
    · have hil' : i.val < es.val.length := (vec_len_lt es i).mp hil
      simp only [hil, ↓reduceIte]
      obtain ⟨hk, hkr⟩ := hK i.val hil'
      step as ⟨i2, hi2⟩
      have hk2 : i2.val < kids.val.length := by omega
      have hkr2 : CntRep kids.val[i2.val] (K i.val) := by simp only [hi2]; exact hkr
      step with kid_at kids i2 (K i.val) hk2 hkr2 as ⟨c, hc⟩
      step with sat_add_cl s c.v _ _ hs hc.v as ⟨s1, hs1⟩
      step with kid_at kids i2 (K i.val) hk2 hkr2 as ⟨c1, hc1⟩
      step with max_cl m c1.v _ _ hm hc1.v as ⟨m1, hm1⟩
      step with kid_at kids i2 (K i.val) hk2 hkr2 as ⟨c2, hc2⟩
      step with max_cl f c2.fa _ _ hf hc2.fa as ⟨f1, hf1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · rw [hs1, hi3, List.range_succ, List.map_append, List.sum_append]; simp
      · rw [hm1, hi3, List.range_succ, List.map_append, List.map_singleton, foldr_max_concat]
      · rw [hf1, hi3, List.range_succ, List.map_append, List.map_singleton, foldr_max_concat]
    · have hil' : ¬ i.val < es.val.length := fun h => hil ((vec_len_lt es i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have : i.val = es.val.length := by omega
      rw [this] at hs hm hf
      exact ⟨hs, hm, hf⟩
  · refine ⟨by simp, ?_, ?_, ?_⟩ <;> simp [cl_zero]

/-- The loop of a `choose`: the counts of the default and the values added. -/
theorem choose_loop_spec (bs : alloc.vec.Vec ir.program.Branch) (kids : Slice plan.room.Cnt)
    (at0 : Usize) (K : Nat → Cnt) (c : plan.room.Cnt) (hc : CntRep c (K 0))
    (hK : ∀ i < bs.val.length, ∃ h : at0.val + (2 * i + 2) < kids.val.length,
      CntRep kids.val[at0.val + (2 * i + 2)] (K (2 * i + 2))) :
    plan.room.node_count_loop0 bs kids at0 c 0#usize ⦃ r =>
      CntRep r (((List.range bs.val.length).map fun i => K (2 * i + 2)).foldl Cnt.add (K 0)) ⦄ := by
  unfold plan.room.node_count_loop0 plan.room.node_count_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : plan.room.Cnt × Usize) => bs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ bs.val.length ∧
      CntRep q.1 (((List.range q.2.val).map fun i => K (2 * i + 2)).foldl Cnt.add (K 0)))
  · rintro ⟨c0, i⟩ ⟨hi, hc0⟩
    dsimp only at hi hc0 ⊢
    by_cases hil : i < alloc.vec.Vec.len bs
    · have hil' : i.val < bs.val.length := (vec_len_lt bs i).mp hil
      simp only [hil, ↓reduceIte]
      obtain ⟨hk, hkr⟩ := hK i.val hil'
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hk4 : i4.val < kids.val.length := by omega
      have hkr4 : CntRep kids.val[i4.val] (K (2 * i.val + 2)) := by
        have : i4.val = at0.val + (2 * i.val + 2) := by omega
        simp only [this]; exact hkr
      step with kid_at kids i4 _ hk4 hkr4 as ⟨c1, hc1⟩
      step with cnt_add_spec c0 c1 _ _ hc0 hc1 as ⟨c2, hc2⟩
      step as ⟨i5, hi5⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi5, List.range_succ, List.map_append, List.foldl_append]
      simpa using hc2
    · have hil' : ¬ i.val < bs.val.length := fun h => hil ((vec_len_lt bs i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have : i.val = bs.val.length := by omega
      rw [this] at hc0
      exact hc0
  · exact ⟨by simp, by simpa using hc⟩

theorem castU128_cl (u : Usize) :
    lift (UScalar.cast .U128 u) ⦃ r => r.val = cl u.val ⦄ := by
  simp only [lift, spec_ok]
  have h1 := u.hBounds
  have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    apply Nat.pow_le_pow_right (by omega)
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [UScalar.cast_val_eq, cl_of_le (by unfold planCap; omega)]
  apply Nat.mod_eq_of_lt
  have : (2 : Nat) ^ UScalarTy.U128.numBits = 2 ^ 128 := by simp [UScalarTy.numBits]
  rw [this]; omega

theorem setRep_finset {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s) :
    s = (v.val.map (·.val)).toFinset := h.2.2

/-- `node_count`: `cntNode` of the counts of the parts that it reads. -/
theorem node_count_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A) (env : plan.room.Env) (E : Env)
    (henv : EnvRep rp ra P N env E) (ops : Slice plan.room.Cnt) (hops : OpsRep ops.val E.ops)
    {id : Nat} {node : ir.program.Node} (hn : rp.exprs.nodes.val[id]? = some node) {e : Expr}
    (he : ExprRep rp.exprs.nodes.val id e)
    (a : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra a x)
    (kids : Slice plan.room.Cnt) (at0 : Usize) (K : Nat → Cnt) (hK : KidsRep kids.val at0.val e K)
    (conc : Bool)
    (hK2 : conc = true → bodyE e = true →
      ∃ h : at0.val + 2 < kids.val.length, CntRep kids.val[at0.val + 2] (K 2)) :
    plan.room.node_count env ops node a kids at0 conc ⦃ r => CntRep r (cntNode P A N conc E e x K) ⦄ := by
  have hPR := ExprRep.parts_rep he hn
  have hwa : WfAnnotations ra := hin.2.2.2.1
  have hz : ∀ (i : Nat) (j : Usize), j.val = at0.val + i → i < e.parts.length → needsL e i = true →
      Slice.index_usize kids j ⦃ r => CntRep r (K i) ⦄ := by
    intro i j hj hi hnd
    obtain ⟨h, hr⟩ := hK i hi hnd
    exact kid_at kids j (K i) (by omega) (by simp only [hj]; exact hr)
  have hplen := hPR.length_eq
  cases he <;> (simp only [hn, Option.some.injEq] at *) <;> subst node <;>
    simp only [plan.room.node_count, cntNode]
  case boolean | number | text | self | apply | unit | prim | member | and | or | violate | any
    | all | sum | unique | sizeOf =>
    exact (spec_ok _).mpr ⟨cl_one', cl_zero', cl_zero', cl_one', cl_zero', cl_zero'⟩
  case list =>
    rename_i v t es ty hes ht
    have hl : v.val.length = es.length := by simpa [ids] using hes.length_eq
    step with list_loop_spec v kids at0 K (fun i hi => hK i (by simp [Expr.parts]; omega)
      (by simp [needsL])) as ⟨s1, m1, f1, hs1, hm1, hf1⟩
    step with castU128_cl (alloc.vec.Vec.len v) as ⟨i1, hi1⟩
    refine ⟨cl_one', ?_, ?_, cl_one', ?_, ?_⟩ <;> dsimp only
    · rw [hs1, hl]
    · rw [hi1, alloc.vec.Vec.len_val]; exact congrArg cl hl
    · rw [hm1, hl]
    · rw [hf1, hl]
  case choose =>
    rename_i d bs t x0 bl ty hd hb ht
    have h2 : ∀ {β : Type} (l : List β) (f g : β → Nat),
        (l.flatMap fun b => [f b, g b]).length = 2 * l.length := by
      intro β l f g
      induction l with
      | nil => rfl
      | cons b l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring
    have h2' : ∀ (l : List (Expr × Expr)), (l.flatMap fun b => [b.1, b.2]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring
    have hbl : bs.val.length = bl.length := by
      have := hplen
      simp only [nodeParts, Expr.parts, List.length_cons] at this
      rw [h2 bs.val (fun b => b.condition.val) (fun b => b.value.val), h2' bl] at this
      omega
    have hpl : (x0.choose bl ty).parts.length = 1 + 2 * bl.length := by
      simp only [Expr.parts, List.length_cons, h2' bl]; omega
    step with hz 0 at0 (by simp) (by rw [hpl]; omega) (by simp [needsL]) as ⟨c, hc⟩
    have := choose_loop_spec bs kids at0 K c hc (fun i hi => hK (2 * i + 2) (by rw [hpl]; omega)
      (by simp [needsL]))
    rw [hbl] at this
    step with this as ⟨c1, hc1⟩
    exact own_spec c1 _ hc1
  case givenNone =>
    rename_i u l hl
    simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte]
    step with cnt_zero_spec as ⟨f0, hf0⟩
    step with spec_mono (P₁ := fun r => CntRep r (E.arg env.d.val u.val)) (lookup_spec env.arg env.d u)
      (fun r hr => by rw [hr, henv.d]; exact henv.arg u.val) as ⟨c, hc⟩
    rw [henv.d, hl.1] at hc
    step with cnt_sup_spec f0 c _ _ hf0 hc as ⟨c1, hc1⟩
    rw [henv.prog]
    step with supplied_spec rp P hin.1 env.rows N henv.rows env.d u E.d l ⟨henv.d, henv.dlt⟩ hl as
      ⟨c2, hc2⟩
    step with cnt_sup_spec c1 c2 _ _ hc1 hc2 as ⟨c3, hc3⟩
    step with max_cl c3.v 1#u128 _ 1 hc3.v cl_one' as ⟨i1, hi1⟩
    step with sat_add_cl c3.fa 1#u128 _ 1 hc3.fa cl_one' as ⟨i2, hi2⟩
    exact ⟨hi1, hc3.ei, hc3.el, hi2, hc3.ee, hc3.fe⟩
  case givenSome =>
    rename_i u j l e0 hl he0
    simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte]
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨f0, hf0⟩
    rw [henv.prog]
    step with row_zero_spec rp P hin.1 env.d u E.d l ⟨henv.d, henv.dlt⟩ hl as ⟨r0, hr0⟩
    step with cnt_add_spec f0 r0 _ _ hf0 hr0 as ⟨f1, hf1⟩
    step with spec_mono (P₁ := fun r => CntRep r (E.arg env.d.val u.val)) (lookup_spec env.arg env.d u)
      (fun r hr => by rw [hr, henv.d]; exact henv.arg u.val) as ⟨c, hc⟩
    rw [henv.d, hl.1] at hc
    step with cnt_sup_spec f1 c _ _ hf1 hc as ⟨c1, hc1⟩
    step with supplied_spec rp P hin.1 env.rows N henv.rows env.d u E.d l ⟨henv.d, henv.dlt⟩ hl as
      ⟨c2, hc2⟩
    step with cnt_sup_spec c1 c2 _ _ hc1 hc2 as ⟨c3, hc3⟩
    step with max_cl c3.v 1#u128 _ 1 hc3.v cl_one' as ⟨i1, hi1⟩
    step with sat_add_cl c3.fa 1#u128 _ 1 hc3.fa cl_one' as ⟨i2, hi2⟩
    exact ⟨hi1, hc3.ei, hc3.el, hi2, hc3.ee, hc3.fe⟩
  case «name» =>
    rename_i u l hl
    have := lookup_rep env.low E.low henv.low env.d u
    rw [henv.d, hl.1] at this
    step with this as ⟨c, hc⟩
    exact own_spec c _ hc
  case binder =>
    rename_i u k hk
    step with op_at_spec ops E.ops hops u as ⟨op, hop⟩
    rw [hk.1] at hop
    cases conc
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      step with sat_mul_cl op.el op.fe _ _ hop.el hop.fe as ⟨f, hf⟩
      step with sat_add_cl 1#u128 op.ei 1 _ cl_one' hop.ei as ⟨i1, hi1⟩
      step with sat_add_cl 1#u128 f 1 _ cl_one' hf as ⟨i2, hi2⟩
      exact ⟨hi1, cl_zero', cl_zero', hi2, cl_zero', cl_zero'⟩
    · simp only [↓reduceIte, bind_ok]
      step with sat_add_cl 1#u128 op.ee 1 _ cl_one' hop.ee as ⟨i1, hi1⟩
      step with sat_add_cl 1#u128 op.fe 1 _ cl_one' hop.fe as ⟨i2, hi2⟩
      exact ⟨hi1, cl_zero', cl_zero', hi2, cl_zero', cl_zero'⟩
  case project =>
    rename_i j u ds t e0 l s0 ty he0 hl hs ht
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    have hpc := project_count_spec rp ra P A hin env henv.ann E henv.low henv.row
      (alloc.vec.Vec.deref ds) u (fun dd _ => henv.proj _ _) a x hx
    have hset : ((alloc.vec.Vec.deref ds).val.map (·.val)).toFinset = s0 := by
      rw [setRep_finset hs]; simp [alloc.vec.Vec.deref]
    rw [hset, hl.1] at hpc
    step with hpc as ⟨c1, hc1⟩
    step with cnt_scale_spec c.v (K 0).v hc.v c1 _ hc1 as ⟨c2, hc2⟩
    step with cnt_one_spec as ⟨c3, hc3⟩
    step with cnt_sup_spec c2 c3 _ _ hc2 hc3 as ⟨c4, hc4⟩
    exact own_spec c4 _ hc4
  case append =>
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    have hb1 : at0.val + 1 ≤ Usize.max := by
      obtain ⟨h, -⟩ := hK 1 (by simp [Expr.parts]) (by simp [needsL])
      have := kids.property; omega
    step as ⟨i0, hi0⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c1, hc1⟩
    step with sat_add_cl c.ei c1.ei _ _ hc.ei hc1.ei as ⟨i1, hi1⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c2, hc2⟩
    step with sat_add_cl c.el c2.el _ _ hc.el hc2.el as ⟨i2, hi2⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c3, hc3⟩
    step with sat_add_cl c.fa c3.fa _ _ hc.fa hc3.fa as ⟨i3, hi3⟩
    step with sat_add_cl i3 1#u128 _ 1 hi3 cl_one' as ⟨i4, hi4⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c4, hc4⟩
    step with max_cl c.ee c4.ee _ _ hc.ee hc4.ee as ⟨i5, hi5⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c5, hc5⟩
    step with max_cl c.fe c5.fe _ _ hc.fe hc5.fe as ⟨i6, hi6⟩
    exact ⟨cl_one', hi1, hi2, hi4, hi5, hi6⟩
  case map =>
    rw [henv.ann]
    step with part_or_default_spec ra hwa a x hx 0#usize as ⟨ar, har⟩
    step with len_spec ra ar _ har (ann_len_lt har) as ⟨al, hal⟩
    have hb1 : at0.val + 1 ≤ Usize.max := by
      obtain ⟨h, -⟩ := hK 1 (by simp [Expr.parts]) (by simp [needsL])
      have := kids.property; omega
    rename_i l b
    apply spec_bind (Pₘ := fun r => CntRep r (if conc then K 2 else K 1))
    · cases conc
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨j0, hj0⟩
        exact hz 1 j0 (by omega) (by simp [Expr.parts]) (by simp [needsL])
      · simp only [↓reduceIte]
        obtain ⟨h2, hr2⟩ := hK2 rfl rfl
        have hb2 : at0.val + 2 ≤ Usize.max := by have := kids.property; omega
        step as ⟨j0, hj0⟩
        exact kid_at kids j0 (K 2) (by omega) (by simp only [hj0]; exact hr2)
    intro bA hbA
    step as ⟨i0, hi0⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    step with sat_mul_cl al c.v _ _ hal hc.v as ⟨i1, hi1⟩
    step with max_cl i1 bA.v _ _ hi1 hbA.v as ⟨i2, hi2⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c1, hc1⟩
    step with max_cl c1.v bA.v _ _ hc1.v hbA.v as ⟨i3, hi3⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c2, hc2⟩
    step with max_cl c2.fa bA.fa _ _ hc2.fa hbA.fa as ⟨i4, hi4⟩
    exact ⟨cl_one', hi2, hal, cl_one', hi3, hi4⟩
  case product =>
    rw [henv.ann]
    step with part_or_default_spec ra hwa a x hx 0#usize as ⟨ar, har⟩
    step with len_spec ra ar _ har (ann_len_lt har) as ⟨al, hal⟩
    have hb1 : at0.val + 1 ≤ Usize.max := by
      obtain ⟨h, -⟩ := hK 1 (by simp [Expr.parts]) (by simp [needsL])
      have := kids.property; omega
    rename_i l b
    apply spec_bind (Pₘ := fun r => CntRep r (if conc then K 2 else K 1))
    · cases conc
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨j0, hj0⟩
        exact hz 1 j0 (by omega) (by simp [Expr.parts]) (by simp [needsL])
      · simp only [↓reduceIte]
        obtain ⟨h2, hr2⟩ := hK2 rfl rfl
        have hb2 : at0.val + 2 ≤ Usize.max := by have := kids.property; omega
        step as ⟨j0, hj0⟩
        exact kid_at kids j0 (K 2) (by omega) (by simp only [hj0]; exact hr2)
    intro bA hbA
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    step with sat_mul_cl c.v al _ _ hc.v hal as ⟨i1, hi1⟩
    step as ⟨i0, hi0⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c1, hc1⟩
    step with sat_mul_cl i1 c1.fa _ _ hi1 hc1.fa as ⟨i2, hi2⟩
    step with max_cl i2 bA.fa _ _ hi2 hbA.fa as ⟨i3, hi3⟩
    step with sat_add_cl 1#u128 i3 1 _ cl_one' hi3 as ⟨i4, hi4⟩
    exact ⟨cl_one', cl_zero', cl_zero', hi4, cl_zero', cl_zero'⟩
  case range =>
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    have hb1 : at0.val + 1 ≤ Usize.max := by
      obtain ⟨h, -⟩ := hK 1 (by simp [Expr.parts]) (by simp [needsL])
      have := kids.property; omega
    step as ⟨i0, hi0⟩
    step with hz 1 i0 (by omega) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c1, hc1⟩
    step with sat_add_cl c.fa c1.fa _ _ hc.fa hc1.fa as ⟨i1, hi1⟩
    step with sat_add_cl i1 1#u128 _ 1 hi1 cl_one' as ⟨i2, hi2⟩
    exact ⟨cl_one', cl_zero', cl_zero', hi2, cl_zero', cl_zero'⟩
  case lower | upper =>
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    step with sat_add_cl c.fa 1#u128 _ 1 hc.fa cl_one' as ⟨i1, hi1⟩
    exact ⟨cl_one', cl_zero', cl_zero', hi1, cl_zero', cl_zero'⟩
  case filter | sort | top | index =>
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    step with sat_add_cl c.fa 1#u128 _ 1 hc.fa cl_one' as ⟨i1, hi1⟩
    exact ⟨cl_one', hc.ei, hc.el, hi1, hc.ee, hc.fe⟩
  case first | last | find | lookup =>
    step with hz 0 at0 (by simp) (by simp [Expr.parts]) (by simp [needsL]) as ⟨c, hc⟩
    step with sat_add_cl 1#u128 c.ei 1 _ cl_one' hc.ei as ⟨i1, hi1⟩
    step with sat_mul_cl c.el c.fe _ _ hc.el hc.fe as ⟨i2, hi2⟩
    step with sat_add_cl 1#u128 i2 1 _ cl_one' hi2 as ⟨i3, hi3⟩
    exact ⟨hi1, cl_zero', cl_zero', hi3, cl_zero', cl_zero'⟩

end Lemma.Link.RoomQ
