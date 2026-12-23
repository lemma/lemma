module
public import Proofs.Query.RustRecord
public import Proofs.Steps.Veto
import all Aeneas.Data.List.List
public import Proofs.Query.RustSearchChoices

/-! The closed set of one outcome in `engine/src/core/eval/query/table.rs`: `is_rigid`
decides `Value.Rigid` of the value of a cell (`is_rigid_spec`), `veto_status` classifies violations,
`Rep::of_outcome` is `ARep.ofOutcome`
(`rep_of_outcome_spec`) and `Rep::add` the join with it (`rep_add_spec`). All return `ok` on a
heap that is well formed (`WfHeap`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Ir

open Classical in
/-- The closed set of one outcome: a rigid value is `single`; a list or a table, an instance value
and any other value are themselves; a violation with a `present` source is `top`, any other
violation `plain true`. `Rep::of_outcome`. -/
noncomputable def ARep.ofOutcome : Outcome → ARep
  | .violation ss hne =>
    if (Outcome.violation ss hne).HasPresent then .top AParts.empty else .plain true AParts.empty
  | .val v =>
    if v.Rigid then .single v else
      match v with
      | .list _ => .plain false ⟨[v], [], []⟩
      | .keyed _ => .plain false ⟨[v], [], []⟩
      | .inst j => .plain false ⟨[], [j], []⟩
      | _ => .plain false ⟨[], [], [v]⟩

theorem rigid_range {a b : Value} : (Value.range a b).Rigid ↔ a.Rigid ∧ b.Rigid := by
  constructor
  · intro h
    cases h with
    | scalar h => simp [view] at h
    | range ha hb => exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact .range ha hb

theorem not_rigid {v : Value} (hv : view v = none) (hr : ∀ a b, v ≠ .range a b) : ¬ v.Rigid := by
  intro h
  cases h with
  | scalar h => exact h hv
  | range => exact hr _ _ rfl

end Lemma.Ir

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Ir

/-! ## `is_rigid` -/

/-- The state of the loop of `is_rigid` for the value `x` of the cell `root`: the ids of the stack
are values, and the id at a position is at most `root` less the position (so the stack has at most
`root + 1` ids); while `rigid`, `x` is rigid exactly when the values of the stack are, and once not
`rigid`, `x` is not. -/
def RigidInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (root : Nat) (x : Value)
    (st : List Usize) (rigid : Bool) : Prop :=
  (∀ (k : Nat) (j : Usize), st[k]? = some j → j.val + k ≤ root ∧
    ∃ y, ValueRep nodes heap j.val y) ∧
  (rigid = true → (x.Rigid ↔ ∀ j ∈ st, ∀ y, ValueRep nodes heap j.val y → y.Rigid)) ∧
  (rigid = false → ¬ x.Rigid)

/-- The measure of the loop: while `rigid`, one more than the sum of `3 ^ id` over the stack. -/
def rigidMeasure (q : alloc.vec.Vec Usize × Bool) : Nat :=
  if q.2 then (q.1.val.map fun j => 3 ^ j.val).sum + 1 else 0

theorem sum_pow_append {l : List Usize} {a b : Usize} :
    ((l ++ [a, b]).map fun j => 3 ^ j.val).sum =
      (l.map fun j => 3 ^ j.val).sum + 3 ^ a.val + 3 ^ b.val := by
  simp [List.sum_append]; omega

theorem sum_pow_one {l : List Usize} {a : Usize} :
    ((l ++ [a]).map fun j => 3 ^ j.val).sum = (l.map fun j => 3 ^ j.val).sum + 3 ^ a.val := by
  simp [List.sum_append]

theorem pow3_two {a b j : Nat} (ha : a < j) (hb : b < j) : 3 ^ a + 3 ^ b < 3 ^ j := by
  have h1 : 3 ^ a ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 ^ b ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ^ j = 3 * 3 ^ (j - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h4 : 0 < 3 ^ (j - 1) := Nat.pow_pos (by omega)
  omega

/-- The range traversal only writes ids at a depth below the heap length.
A refusal ends the traversal at that write. -/
theorem rigid_traversal {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {v : Usize} {x : Value} (hx : ValueRep nodes heap v.val x)
    {M : Type} (ix : eval.table.IndexBuffer M)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (write : ∀ (s : M) (stack : alloc.vec.Vec Usize) (id : Usize),
      active s → stack.val.length < heap.cells.val.length →
      ∃ next, (∃ dst, ix.plantypingSlotSelfUsizeInst.store s stack id = ok (.Ok (),next,dst) ∧
        dst.val = stack.val ++ [id] ∧ active next) ∨
      ∃ reason dst, ix.plantypingSlotSelfUsizeInst.store s stack id = ok (.Err reason,next,dst) ∧
        denied next reason)
    (state : M) (start : active state) :
    eval.query.table.try_is_rigid ix heap v state ⦃ r => match r.1 with
      | .Ok b => active r.2 ∧ (b = true ↔ x.Rigid)
      | .Err reason => denied r.2 reason ⦄ := by
  have hcl : heap.cells.val.length ≤ Usize.max := heap.cells.property
  have hvl := Lemma.Link.ValueRep.lt hx
  unfold eval.query.table.try_is_rigid
  obtain ⟨mid,⟨s0,hs0,hs0v,live⟩ | ⟨reason,dst,hs0,stop⟩⟩ :=
    write state (alloc.vec.Vec.new Usize) v start (by simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) hvl)
  case inr =>
    simp [hs0,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok,stop]
  simp only [hs0,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have hs0' : s0.val = [v] := by rw [hs0v]; rfl
  unfold eval.query.table.try_is_rigid_loop
  apply loop.spec_decr_nat (measure := fun q => rigidMeasure q.2)
    (inv := fun q => active q.1 ∧ RigidInv nodes heap v.val x q.2.1.val q.2.2)
  · rintro ⟨s, st, rg⟩ ⟨ready,hpos, htrue, hfalse⟩
    dsimp only at ready hpos htrue hfalse ⊢
    unfold eval.query.table.try_is_rigid_loop.body
    cases rg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨ready,?_⟩
      simp only [false_iff]
      exact hfalse rfl
    | true =>
      have hiff := htrue rfl
      simp only [↓reduceIte]
      unfold alloc.vec.Vec.is_empty
      rw [bind_ok]
      by_cases hemp : st.length = 0
      · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
        refine ⟨ready,?_⟩
        simp only [true_iff]
        have : st.val = [] := List.eq_nil_of_length_eq_zero hemp
        rw [hiff, this]
        simp
      · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hn : 0 < st.val.length := by
          have : st.length = st.val.length := rfl
          omega
        obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
          (by simp; omega)
        rw [hi, bind_ok]
        have hiv' : i.val = st.val.length - 1 := by simpa using hiv
        have hil : i.val < st.val.length := by omega
        obtain ⟨j, hj⟩ : ∃ j, st.val[i.val]? = some j := ⟨_, List.getElem?_eq_getElem hil⟩
        rw [vec_index_ok hj, bind_ok]
        obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
          (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i j (by rfl))
        rw [hst1, bind_ok]
        rw [Lemma.Link.QuerySearch.resize_eq_take _ _ _ (by omega)] at hst1v
        have hsplit : st.val = st.val.take i.val ++ [j] := by
          have := List.take_append_drop i.val st.val
          rw [List.drop_eq_getElem_cons hil, List.drop_eq_nil_of_le (by omega)] at this
          have hjj : st.val[i.val] = j := by
            rw [List.getElem?_eq_getElem hil] at hj; exact Option.some.inj hj
          rw [hjj] at this
          exact this.symm
        obtain ⟨hjpos, y, hy⟩ := hpos i.val j hj
        have hpos1 : ∀ (k : Nat) (u : Usize), st1.val[k]? = some u → u.val + k ≤ v.val ∧
            ∃ y, ValueRep nodes heap u.val y := by
          intro k u hu
          rw [hst1v] at hu
          rw [List.getElem?_take] at hu
          split at hu
          · exact hpos k u hu
          · exact absurd hu (by simp)
        have hiff1 : x.Rigid ↔ (∀ u ∈ st1.val, ∀ z, ValueRep nodes heap u.val z → z.Rigid) ∧
            y.Rigid := by
          rw [hiff, hsplit, hst1v]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · intro h
            exact ⟨fun u hu z hz => h u (Or.inl hu) z hz, h j (Or.inr rfl) y hy⟩
          · rintro ⟨h1, h2⟩ u (hu | rfl) z hz
            · exact h1 u hu z hz
            · exact Lists.valueFun hy z hz ▸ h2
        have hsum : (st.val.map fun j => 3 ^ j.val).sum =
            (st1.val.map fun j => 3 ^ j.val).sum + 3 ^ j.val := by
          rw [hst1v, ← sum_pow_one, ← hsplit]
        generalize hjn : j.val = jn at hy
        cases hy with
        | bool hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨ready,hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar (by simp [view])⟩⟩,
            by simp⟩, ?_⟩
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | num hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨ready,hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar (by simp [view])⟩⟩,
            by simp⟩, ?_⟩
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | @amt _ _ _ _ _ n hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨ready,hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar ?_⟩⟩,
            by simp⟩, ?_⟩
          · cases n <;> simp [view]
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | text hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨ready,hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar (by simp [view])⟩⟩,
            by simp⟩, ?_⟩
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | @range _ a b xa xb hc ha hb =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok]
          simp only
          have hparts := hw.2.1 j.val _ hc
          have hab : a.val < j.val ∧ b.val < j.val :=
            ⟨hparts a.val (by simp [cellParts]), hparts b.val (by simp [cellParts])⟩
          have hst1l : st1.val.length = i.val := by rw [hst1v]; simp; omega
          obtain ⟨t,⟨st2,hst2,hst2v,ready2⟩ | ⟨reason,dst,hst2,stop⟩⟩ :=
            write s st1 a ready (by omega)
          case inr =>
            simp [hst2,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,spec_ok,stop]
          obtain ⟨u,⟨st3,hst3,hst3v,ready3⟩ | ⟨reason,dst,hst3,stop⟩⟩ :=
            write t st2 b ready2 (by rw [hst2v]; simp; omega)
          case inr =>
            simp [hst2,hst3,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,spec_ok,stop]
          simp only [hst2,hst3,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
          have hst3' : st3.val = st1.val ++ [a, b] := by rw [hst3v, hst2v]; simp
          refine ⟨⟨ready3,?_, ?_, by simp⟩, ?_⟩
          · intro k u hu
            rw [hst3'] at hu
            by_cases hk : k < i.val
            · rw [List.getElem?_append_left (by omega)] at hu
              exact hpos1 k u hu
            · rw [List.getElem?_append_right (by omega), hst1l] at hu
              have : k - i.val = 0 ∨ k - i.val = 1 := by
                rcases Nat.lt_or_ge (k - i.val) 2 with h | h
                · omega
                · rw [List.getElem?_eq_none (by simp; omega)] at hu
                  exact absurd hu (by simp)
              rcases this with h0 | h1
              · rw [h0] at hu; simp at hu; subst hu
                exact ⟨by omega, xa, ha⟩
              · rw [h1] at hu; simp at hu; subst hu
                exact ⟨by omega, xb, hb⟩
          · intro _
            rw [hiff1, rigid_range, hst3']
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨h1, h2a, h2b⟩ u (hu | rfl | rfl) z hz
              · exact h1 u hu z hz
              · exact Lists.valueFun ha z hz ▸ h2a
              · exact Lists.valueFun hb z hz ▸ h2b
            · intro h
              exact ⟨fun u hu z hz => h u (Or.inl hu) z hz, h a (Or.inr (Or.inl rfl)) xa ha,
                h b (Or.inr (Or.inr rfl)) xb hb⟩
          · simp only [rigidMeasure, ↓reduceIte, hsum, hst3', sum_pow_append]
            have := pow3_two hab.1 hab.2
            omega
        | list hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨ready,hpos1, by simp, fun _ h => ?_⟩, by simp [rigidMeasure]⟩
          exact not_rigid (by simp [view]) (by simp) (hiff1.mp h).2
        | inst hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨ready,hpos1, by simp, fun _ h => ?_⟩, by simp [rigidMeasure]⟩
          exact not_rigid (by simp [view]) (by simp) (hiff1.mp h).2
        | keyed hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨ready,hpos1, by simp, fun _ h => ?_⟩, by simp [rigidMeasure]⟩
          exact not_rigid (by simp [view]) (by simp) (hiff1.mp h).2
  · refine ⟨live,?_, fun _ => ?_, by simp⟩
    · intro k u hu
      rw [hs0'] at hu
      cases k with
      | zero => simp at hu; subst hu; exact ⟨by simp, x, hx⟩
      | succ k => simp at hu
    · rw [hs0']
      simp only [List.mem_singleton]
      constructor
      · rintro h u rfl z hz
        exact Lists.valueFun hx z hz ▸ h
      · intro h
        exact h v rfl x hx

theorem is_rigid_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {v : Usize} {x : Value} (hx : ValueRep nodes heap v.val x) :
    eval.query.table.try_is_rigid directIds heap v () ⦃ r =>
      ∃ b, r = (.Ok b,()) ∧ (b = true ↔ x.Rigid) ⦄ := by
  refine spec_mono (rigid_traversal hw hx directIds (fun _ => True) (fun _ _ => False)
    ?_ () trivial) ?_
  · intro s stack id _ small
    obtain ⟨v,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec stack id
      (lt_of_lt_of_le small heap.cells.property))
    refine ⟨s,.inl ⟨v,?_,eq,trivial⟩⟩
    simp only [

      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push,bind_ok]
  · rintro ⟨b,⟨⟩⟩ h
    cases b with
    | Ok value => exact ⟨value,rfl,h.2⟩
    | Err reason => exact False.elim h

/-! ## `Rep::of_outcome` and `Rep::add` -/

theorem ofOutcome_size (O : Outcome) : (ARep.ofOutcome O).size ≤ 1 := by
  cases O with
  | violation ss hne =>
    simp only [ARep.ofOutcome]
    split <;> simp [ARep.size, ARep.parts, AParts.size, AParts.empty]
  | val v =>
    simp only [ARep.ofOutcome]
    split
    · simp [ARep.size, ARep.parts, AParts.size, AParts.empty]
    · cases v <;> simp [ARep.size, ARep.parts, AParts.size]

/-- The parts with one value in the set `p.other`, `p.lists` or `p.insts` of empty parts. -/
theorem idSet_insert_one {s : eval.query.table.IdSet} (h : IdSetRep s []) (v : Usize) :
    eval.query.table.IdSet.insert s v ⦃ r => IdSetRep r.2 [v.val] ⦄ := by
  refine spec_mono (idSet_insert_spec h v (by simp; scalar_tac)) ?_
  rintro r ⟨-, hr⟩
  simpa using hr

/-- `Rep::of_outcome` on a well formed heap: `ARep.ofOutcome`. -/
theorem rep_of_outcome_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {o : eval.outcome.Outcome} {O : Outcome}
    (h : OutcomeRep nodes heap o O) :
    eval.query.table.Rep.of_outcome heap o ⦃ r => RepRep nodes heap r (ARep.ofOutcome O) ⦄ := by
  unfold eval.query.table.Rep.of_outcome eval.query.table.Rep.try_of_outcome
  cases h with
  | @violation v ss hne hs =>
    have decision := veto_status_spec (OutcomeRep.violation hne hs)
    simp only
    rw [decision, bind_ok]
    obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
    by_cases pending : (Outcome.violation ss hne).HasPresent
    · rw [Outcome.vetoStatus_none.mpr pending]
      simp only [direct_empty_parts,hp,bind_ok,uncurry,plan.types.copied,
        core.result.Result.Insts.CoreOpsTry.branch,spec_ok,ARep.ofOutcome, pending, ↓reduceIte]
      exact hpr
    · have final := Outcome.allFinal_of_not_hasPresent pending
      rw [Outcome.vetoStatus_true.mpr ⟨(by intro v e; cases e), final⟩]
      simp only [direct_empty_parts,hp,bind_ok,uncurry,plan.types.copied,
        core.result.Result.Insts.CoreOpsTry.branch,spec_ok,ARep.ofOutcome, pending, ↓reduceIte]
      exact ⟨rfl, hpr⟩
  | @val v x hx =>
    obtain ⟨_, hb, b, rfl, hbv⟩ := spec_imp_exists (is_rigid_spec hw hx)
    simp only
    simp only [hb,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases b with
    | true =>
      simp only [↓reduceIte,bind_ok,uncurry,plan.types.copied,spec_ok]
      have : x.Rigid := hbv.mp rfl
      simp only [ARep.ofOutcome, this, ↓reduceIte]
      exact hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnr : ¬ x.Rigid := fun h => by simpa using hbv.mpr h
      obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
      simp only [direct_empty_parts,hp,bind_ok,uncurry]
      obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := hpr
      cases hlf; cases hif; cases hof
      have hx' := hx
      generalize hvn : v.val = vn at hx'
      cases hx' with
      | bool hc => exact absurd (.scalar (by simp [view])) hnr
      | num hc => exact absurd (.scalar (by simp [view])) hnr
      | @amt _ _ _ _ _ n hc => exact absurd (.scalar (by cases n <;> simp [view])) hnr
      | text hc => exact absurd (.scalar (by simp [view])) hnr
      | range hc ha hb =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one ho v)
        simp only [direct_insert_id,hs1,bind_ok,uncurry,
          plan.types.copied,spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[], hl, .nil⟩, ⟨[], hi, .nil⟩, ⟨[v.val], hs1r, .cons hx .nil⟩⟩
      | list hc =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one hl v)
        simp only [direct_insert_id,hs1,bind_ok,uncurry,
          plan.types.copied,spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[v.val], hs1r, .cons hx .nil⟩, ⟨[], hi, .nil⟩, ⟨[], ho, .nil⟩⟩
      | inst hc =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one hi v)
        simp only [direct_insert_id,hs1,bind_ok,uncurry,
          plan.types.copied,spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[], hl, .nil⟩, ⟨[v.val], hs1r, .cons hx .nil⟩, ⟨[], ho, .nil⟩⟩
      | keyed hc =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one hl v)
        simp only [direct_insert_id,hs1,bind_ok,uncurry,
          plan.types.copied,spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[v.val], hs1r, .cons hx .nil⟩, ⟨[], hi, .nil⟩, ⟨[], ho, .nil⟩⟩

/-- `Rep::add`: the join with the closed set of one more outcome. -/
theorem rep_add_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (eqv : Value → Value → Bool)
    (heqv : ∀ (i j : Usize) (x y : Value), ValueRep nodes heap i.val x → ValueRep nodes heap j.val y →
      (eqv x y = true ↔ i = j))
    {rep : eval.query.table.Rep} {A : ARep} (ha : RepRep nodes heap rep A)
    {o : eval.outcome.Outcome} {O : Outcome} (ho : OutcomeRep nodes heap o O)
    (hroom : A.size + 3 ≤ Usize.max) :
    eval.query.table.Rep.add heap rep o ⦃ r => ∃ C, RepRep nodes heap r C ∧
      ARep.Same C (ARep.join eqv A (ARep.ofOutcome O)) ⦄ := by
  unfold eval.query.table.Rep.add eval.query.table.Rep.try_add
  obtain ⟨one, h1, h1r⟩ := spec_imp_exists (rep_of_outcome_spec hw ho)
  have c := direct_copy_result (call := eval.query.table.Rep.try_of_outcome directIds heap o ()) h1
  simp only [c,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  have := ofOutcome_size O
  exact rep_join_spec eqv heqv ha h1r (by omega)

end Lemma.Link.QueryTable
