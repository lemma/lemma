module
public import Proofs.Bounds.GuardUnconditionalEvidence
public import Proofs.Query.ConditionPass

/-! Bound each reverse row separately. Decisions with few operands charge
the active table. A wide primitive can only reference a child in the same
frame, so its repeated operands charge that frame's evidence. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Aeneas.Std Lemma.Link Lemma.eval PatternWitness PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {d : Region c} {base same : Place → Bool} {b : Bool}

private theorem link_length (xs : List Place) (rows : Rows) (q y : Place) :
    (xs.foldl (link y) rows q).length = (rows q).length + xs.count q := by
  induction xs generalizing rows with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.count_cons]
    by_cases h : a = q
    · subst a
      simp [link]
      omega
    · simp [link,h,Ne.symm h]

private theorem count_gate (y q : Place) (on : base y = false → d.active y) :
    (edges (gate c.prog base same b y).inputs).count q ≤
      (if d.active y then 4 else 0) +
      (if inFrame q.frame y then y.expr.strictParts.length else 0) := by
  cases off : base y with
  | true => simp [gate,off,edges]
  | false =>
    rw [ite_eq_left (on off)]
    have width := (List.count_le_length (a := q)).trans
      (gate_edges (P := c.prog) (base := base) (same := same) (b := b) y)
    unfold allowance at width
    by_cases few : y.expr.strictParts.length ≤ 4
    · omega
    split
    · omega
    next outside =>
      obtain ⟨Φ,x⟩ := y
      change ¬ x.strictParts.length ≤ 4 at few
      have other : Other x := by
        unfold Other
        split <;> first | trivial | simp [Expr.strictParts,Expr.bodyOp?] at few
      rw [ordinary_rule other off]
      have any : ∀ xs : List Place, edges (Gate.any xs).inputs = xs := by
        intro xs
        cases xs <;> rfl
      rw [any,List.count_eq_zero_of_not_mem]
      · exact Nat.zero_le _
      · intro mem
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
        exact outside (decide_eq_true ⟨rfl,by dsimp; omega⟩)

private theorem registered_cap (ps : List Place) (rows : Rows) (q : Place)
    (on : ∀ y ∈ ps, base y = false → d.active y) :
    (ps.foldl (register (inputs (gate c.prog base same b))) rows q).length ≤
      (rows q).length + 4 * (ps.filter fun y => decide (d.active y)).length +
      ((ps.filter (inFrame q.frame)).map fun y => y.expr.strictParts.length).sum := by
  induction ps generalizing rows with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply le_trans (ih _ (fun x hx => on x (List.mem_cons_of_mem _ hx)))
    rw [register,link_length]
    have count := count_gate (same := same) (b := b) y q (on y (by simp))
    unfold inputs
    by_cases active : d.active y <;> by_cases localRow : inFrame q.frame y = true <;>
      simp [active,localRow] at count ⊢ <;> omega

theorem index_bound_active {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {es : List Entry} {root : outcome.Place} {π : Place}
    (input : QueryInputs ctx h c memo es root π)
    (unseeded : ∀ q, HasEntry es q → base q = false → d.active q)
    (small : ActiveRows d es) (i : Usize) (y : Place)
    (key : (es.map Entry.place)[i.val]? = some y) (q : Place) :
    (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length +
      allowance y ≤ Usize.max := by
  let ps := (es.map Entry.place).take i.val
  have sub : ps.Sublist (es.map Entry.place) := List.take_sublist _ _
  have on : ∀ z ∈ ps, base z = false → d.active z := by
    intro z mem clear
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (sub.subset mem)
    exact unseeded _ ⟨a,ma,rfl⟩ clear
  have active := (sub.filter (fun z => decide (d.active z))).length_le
  rw [List.filter_map,List.length_map] at active
  have count := active.trans small
  have frame := frame_cost input.setup input.total q.frame ps sub
  have parent : y.expr.strictParts.length ≤ Annotations.spotNodes c.prog c.ann := by
    by_cases zero : y.expr.strictParts.length = 0
    · simp [zero]
    simpa [inFrame,zero] using frame_cost input.setup input.total y.frame [y]
      (List.singleton_sublist.mpr (List.mem_of_getElem? key))
  have spots := input.representable.2.1.2.1
  unfold nodeLimit at spots
  have word := Encode.usize_max_word
  have big : 16 ≤ Usize.max := by scalar_tac
  apply le_trans (Nat.add_le_add_right
    (registered_cap (same := same) (b := b) ps (fun _ => []) q on) _)
  rw [List.length_nil,allowance]
  omega

theorem index_bound {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {es : List Entry} {root : outcome.Place} {π : Place} {k : Key}
    (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ d.seed q k))
    (small : ActiveRows d es) (i : Usize) (y : Place)
    (key : (es.map Entry.place)[i.val]? = some y) (q : Place) :
    (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length +
      allowance y ≤ Usize.max := by
  refine index_bound_active input ?_ small i y key q
  intro z mem clear
  by_contra absent
  have yes := (required z mem).mpr (fun present => absurd present absent)
  simp [clear] at yes

end Lemma.Ir.Execution.Conditions
