module
public import Proofs.Encode.IntakeStack
public import Proofs.Machine.PlaceRoom
public import Proofs.Machine.IdStacks
public import Proofs.CommonRust

/-! `Request::tree_room`: one step can read a value that the request supplies and the values inside
it (`ReqStepRoom`), or the walk stops, and then the value costs more than a 64th of the indices
(`ReqVal.cost`, a part of the work of a call). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- What `ReqStepRoom` says of one value: its rows, its units, or its items and the units that they
name. -/
def OwnRoom (y : ReqVal) : Prop :=
  match y with
  | .rows n => n ≤ stepRoom
  | .amount _ fs => fs.length ≤ stepRoom
  | .list items => items.length ≤ stepRoom ∧ (items.map itemUnits).sum ≤ stepRoom
  | _ => True

theorem reqStepRoom_iff (rv : ReqVal) : ReqStepRoom rv ↔ ∀ y, ReqVal.Sub y rv → OwnRoom y :=
  Iff.rfl

theorem units_le_cost {n : ℚ} (fs : List (Key × Nat × Nat × Int)) :
    fs.length ≤ (ReqVal.amount n fs).cost := by
  have key : fs.length ≤ (fs.map fun f => 8 * (f.1.length + 3)).sum := by
    induction fs with
    | nil => simp
    | cons f fs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  simp only [ReqVal.cost]
  omega

theorem amountUnits_le_cost (y : ReqVal) : amountUnits y ≤ y.cost := by
  cases y <;> simp only [amountUnits, Nat.zero_le]
  exact units_le_cost _

theorem itemUnits_le_cost (y : ReqVal) : itemUnits y ≤ y.cost := by
  cases y with
  | range a b =>
    have := amountUnits_le_cost a
    have := amountUnits_le_cost b
    simp only [itemUnits, ReqVal.cost]
    omega
  | amount n fs => exact units_le_cost _
  | _ => simp [itemUnits, amountUnits]

theorem itemUnits_sum_le_costs (ys : List ReqVal) :
    (ys.map itemUnits).sum ≤ ReqVal.costs ys := by
  induction ys with
  | nil => simp [ReqVal.costs]
  | cons y ys ih =>
    have := itemUnits_le_cost y
    simp only [List.map_cons, List.sum_cons, ReqVal.costs]
    omega

theorem sum_take_succ {α : Type} (f : α → Nat) (l : List α) (i : Nat) (hi : i < l.length) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append]
  simp

theorem sum_take_le {α : Type} (f : α → Nat) (l : List α) (i : Nat) :
    ((l.take i).map f).sum ≤ (l.map f).sum :=
  ((List.take_sublist i l).map f).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem amount_units_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {y : ReqVal} (hrep : ReqValRep rq.values.val heap v.val y) :
    eval.request.Request.amount_units rq v ⦃ r => match r with
      | .Ok n => n.val = amountUnits y ∧ n.val ≤ stepRoom
      | .Err s => s = .Index ∧ stepRoom < amountUnits y ⦄ := by
  unfold eval.request.Request.amount_units
  cases hrep with
  | amount h hv hq hf =>
    rename_i r fv n fs
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok]
    have hlen : (alloc.vec.Vec.len fv).val = fs.length := by
      rw [alloc.vec.Vec.len_val]; exact List.Forall₂.length_eq hf
    refine spec_bind (step_room_spec _) ?_
    intro r1 hr1
    cases r1 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hr1.1, by simp only [amountUnits]; have := hr1.2; omega⟩
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨by simp only [amountUnits]; exact hlen, by have : _ ≤ _ := hr1; omega⟩
  | bool h => rw [scan_vec_index_ok _ _ _ h]; simp [amountUnits]
  | num h hv hq => rw [scan_vec_index_ok _ _ _ h]; simp [amountUnits]
  | text h hp => rw [scan_vec_index_ok _ _ _ h]; simp [amountUnits]
  | ratio h hv hq => rw [scan_vec_index_ok _ _ _ h]; simp [amountUnits]
  | range h hx hy => rw [scan_vec_index_ok _ _ _ h]; simp [amountUnits]
  | list h hi => rw [scan_vec_index_ok _ _ _ h]; simp [amountUnits]
  | rows h hn => rw [scan_vec_index_ok _ _ _ h]; simp [amountUnits]

theorem item_units_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {y : ReqVal} (hrep : ReqValRep rq.values.val heap v.val y) :
    eval.request.Request.item_units rq v ⦃ r => match r with
      | .Ok n => n.val = itemUnits y ∧ n.val ≤ 2 * stepRoom
      | .Err s => s = .Index ∧ stepRoom < itemUnits y ⦄ := by
  have plain : itemUnits y = amountUnits y →
      eval.request.Request.amount_units rq v ⦃ r => match r with
        | .Ok n => n.val = itemUnits y ∧ n.val ≤ 2 * stepRoom
        | .Err s => s = .Index ∧ stepRoom < itemUnits y ⦄ := by
    intro he
    refine spec_mono (amount_units_spec hrep) ?_
    intro r hr
    cases r with
    | Ok n => exact ⟨by rw [he]; exact hr.1, by have := hr.2; omega⟩
    | Err s => exact ⟨hr.1, by rw [he]; exact hr.2⟩
  unfold eval.request.Request.item_units
  cases hrep with
  | range h hx hy =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok]
    refine spec_bind (amount_units_spec hx) ?_
    intro r1 hr1
    cases r1 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hr1.1, by simp only [itemUnits]; have := hr1.2; omega⟩
    | Ok n1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine spec_bind (amount_units_spec hy) ?_
      intro r2 hr2
      cases r2 with
      | Err s =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hr2.1, by simp only [itemUnits]; have := hr2.2; omega⟩
      | Ok n2 =>
        have h1 := hr1.2
        have h2 := hr2.2
        have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
        simp only [bind_ok]
        step as ⟨i, hi⟩
        exact ⟨by simp only [itemUnits]; have := hr1.1; have := hr2.1; omega, by omega⟩
  | amount h hv hq hf => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact plain rfl
  | bool h => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact plain rfl
  | num h hv hq => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact plain rfl
  | text h hp => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact plain rfl
  | ratio h hv hq => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact plain rfl
  | list h hi => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact plain rfl
  | rows h hn => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact plain rfl

theorem items_room_spec {rq : eval.request.Request} {heap : eval.heap.Heap}
    {items : Slice Usize} {ys : List ReqVal}
    (hrep : List.Forall₂ (ReqValRep rq.values.val heap) (items.val.map (·.val)) ys) :
    eval.request.Request.items_room rq items ⦃ r => match r with
      | .Ok _ => ys.length ≤ stepRoom ∧ (ys.map itemUnits).sum ≤ stepRoom
      | .Err s => s = .Index ∧
        (stepRoom < ys.length ∨ stepRoom < (ys.map itemUnits).sum) ⦄ := by
  have hlen : items.val.length = ys.length := by
    have := List.Forall₂.length_eq hrep
    simpa using this
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hsl : (Slice.len items).val = ys.length := by rw [← hlen]; simp
  unfold eval.request.Request.items_room
  refine spec_bind (step_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    refine ⟨hr0.1, Or.inl ?_⟩
    have := hr0.2
    omega
  | Ok u =>
  have hl64 : ys.length ≤ stepRoom := by
    have : (Slice.len items).val ≤ _ := hr0
    omega
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  unfold eval.request.Request.items_room_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ items.val.length ∧
      q.1.val = ((ys.take q.2.val).map itemUnits).sum ∧ q.1.val ≤ stepRoom)
  · rintro ⟨units, i⟩ ⟨hi, hu, hu64⟩
    simp only at hi hu hu64 ⊢
    unfold eval.request.Request.items_room_loop.body
    by_cases hlt : i < Slice.len items
    · have hi' : i.val < items.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      step as ⟨it, hit⟩
      have hyi : i.val < ys.length := by omega
      have hrepi : ReqValRep rq.values.val heap it.val ys[i.val] := by
        have h1 := (List.forall₂_iff_get.mp hrep).2 i.val (by simpa using hi') hyi
        simp only [List.get_eq_getElem, List.getElem_map] at h1
        have h2 : it = items.val[i.val] := hit
        rw [h2]
        exact h1
      have hsucc := sum_take_succ itemUnits ys i.val hyi
      have hfull := sum_take_le itemUnits ys (i.val + 1)
      refine spec_bind (item_units_spec hrepi) ?_
      intro r1 hr1
      cases r1 with
      | Err s =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        refine ⟨hr1.1, Or.inr ?_⟩
        have := hr1.2
        omega
      | Ok n =>
        have hn1 := hr1.1
        have hn2 := hr1.2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨units1, hunits1⟩
        refine spec_bind (step_room_spec _) ?_
        intro r2 hr2
        cases r2 with
        | Err s =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          refine ⟨hr2.1, Or.inr ?_⟩
          have := hr2.2
          omega
        | Ok u2 =>
          have h64 : units1.val ≤ stepRoom := hr2
          simp only [bind_ok]
          step as ⟨i3, hi3⟩
          refine ⟨by omega, ?_, h64, by omega⟩
          rw [hi3, hsucc]
          omega
    · have hi' : items.val.length ≤ i.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      rw [List.take_of_length_le (by omega)] at hu
      exact ⟨hl64, by omega⟩
  · exact ⟨by simp, by simp, by simp⟩

/-! ## The cost of the values on the stack -/

theorem costs_append (a b : List ReqVal) :
    ReqVal.costs (a ++ b) = ReqVal.costs a + ReqVal.costs b := by
  simp [Lemma.Link.QueryWorld.costs_eq]

theorem costs_reverse (a : List ReqVal) : ReqVal.costs a.reverse = ReqVal.costs a := by
  simp [Lemma.Link.QueryWorld.costs_eq, List.sum_reverse]

theorem length_le_costs (ys : List ReqVal) : 4 * ys.length ≤ ReqVal.costs ys := by
  induction ys with
  | nil => simp [ReqVal.costs]
  | cons y ys ih =>
    have := Lemma.Link.QueryWorld.cost_pos y
    simp only [List.length_cons, ReqVal.costs]
    omega

/-- The values inside a value cost less than it. -/
theorem costs_parts (z : ReqVal) : ReqVal.costs z.parts + 4 ≤ z.cost := by
  cases z <;> simp only [ReqVal.parts, ReqVal.costs, ReqVal.cost] <;> omega

/-- The values that the ids of a stack stand for, the top first. -/
def StackVals (vals : List eval.request.ReqVal) (heap : eval.heap.Heap)
    (w : eval.stacks.IdStack) (ys : List ReqVal) : Prop :=
  List.Forall₂ (fun (i : Usize) y => ReqValRep vals heap i.val y) (idsOf w).reverse ys

theorem repsFun {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {is : List Usize}
    {a b : List ReqVal}
    (h : List.Forall₂ (fun (i : Usize) y => ReqValRep vals heap i.val y) is a)
    (h' : List.Forall₂ (fun (i : Usize) y => ReqValRep vals heap i.val y) is b) : a = b := by
  induction h generalizing b with
  | nil => cases h'; rfl
  | cons hx _ ih =>
    cases h' with
    | cons hy ht => rw [Lemma.Link.gv_reqValRep_fun hx _ hy, ih ht]

/-- The cost of the values on a stack: the measure of the walk. -/
noncomputable def stackCost (vals : List eval.request.ReqVal) (heap : eval.heap.Heap)
    (w : eval.stacks.IdStack) : Nat :=
  sInf {n | ∃ ys, StackVals vals heap w ys ∧ ReqVal.costs ys = n}

theorem stackCost_eq {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    {w : eval.stacks.IdStack} {ys : List ReqVal} (h : StackVals vals heap w ys) :
    stackCost vals heap w = ReqVal.costs ys := by
  have hset : {n | ∃ ys, StackVals vals heap w ys ∧ ReqVal.costs ys = n} = {ReqVal.costs ys} := by
    ext n
    constructor
    · rintro ⟨ys', h', rfl⟩
      rw [repsFun h' h]
      rfl
    · intro hn
      exact ⟨ys, h, hn.symm⟩
  unfold stackCost
  rw [hset]
  exact csInf_singleton _

/-- A value that is checked leaves the values inside it to check. -/
theorem cover_step {rv z : ReqVal} {ys' new : List ReqVal}
    (hcov : ∀ y, ReqVal.Sub y rv → OwnRoom y ∨ ∃ z' ∈ z :: ys', ReqVal.Sub y z')
    (hown : OwnRoom z) (hp : ∀ p ∈ z.parts, p ∈ new) (hr : ∀ q ∈ ys', q ∈ new) :
    ∀ y, ReqVal.Sub y rv → OwnRoom y ∨ ∃ z' ∈ new, ReqVal.Sub y z' := by
  intro y hy
  rcases hcov y hy with h | ⟨z', hz', hsub⟩
  · exact Or.inl h
  · rcases List.mem_cons.mp hz' with rfl | hz'
    · rcases Relation.ReflTransGen.cases_tail hsub with heq | ⟨w, hw, hwz⟩
      · subst heq; exact Or.inl hown
      · exact Or.inr ⟨w, hp w hwz, hw⟩
    · exact Or.inr ⟨z', hr z' hz', hsub⟩

/-! ## The checks -/

theorem value_room_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {i : Nat}
    {y : ReqVal} {val : eval.request.ReqVal} (hrep : ReqValRep rq.values.val heap i y)
    (hval : rq.values.val[i]? = some val) :
    eval.request.Request.value_room rq val ⦃ r => match r with
      | .Ok _ => OwnRoom y
      | .Err s => s = .Index ∧ stepRoom < y.cost ⦄ := by
  unfold eval.request.Request.value_room
  cases hrep with
  | amount h hv hq hf =>
    rename_i r fv n fs
    rw [h] at hval; cases hval
    have hlen : (alloc.vec.Vec.len fv).val = fs.length := by
      rw [alloc.vec.Vec.len_val]; exact List.Forall₂.length_eq hf
    refine spec_mono (step_room_spec _) ?_
    intro r1 hr1
    cases r1 with
    | Ok u => have : _ ≤ _ := hr1; simp only [OwnRoom]; omega
    | Err s => exact ⟨hr1.1, by have := hr1.2; have := units_le_cost (n := n) fs; omega⟩
  | rows h hn =>
    rename_i nu nl
    rw [h] at hval; cases hval
    have hnl : nu.val = nl := hn.1
    refine spec_mono (step_room_spec _) ?_
    intro r1 hr1
    cases r1 with
    | Ok u => have : _ ≤ _ := hr1; simp only [OwnRoom]; omega
    | Err s => exact ⟨hr1.1, by have := hr1.2; simp only [ReqVal.cost]; omega⟩
  | list h hi =>
    rename_i v items
    rw [h] at hval; cases hval
    have hi' : List.Forall₂ (ReqValRep rq.values.val heap)
        ((alloc.vec.Vec.deref v).val.map (·.val)) items := by
      simpa [ids, alloc.vec.Vec.deref] using hi
    refine spec_mono (items_room_spec hi') ?_
    intro r1 hr1
    cases r1 with
    | Ok u => exact hr1
    | Err s =>
      refine ⟨hr1.1, ?_⟩
      have := itemUnits_sum_le_costs items
      simp only [ReqVal.cost]
      rcases hr1.2 with h1 | h1 <;> omega
  | bool h => rw [h] at hval; cases hval; simp [OwnRoom]
  | num h hv hq => rw [h] at hval; cases hval; simp [OwnRoom]
  | text h hp => rw [h] at hval; cases hval; simp [OwnRoom]
  | ratio h hv hq => rw [h] at hval; cases hval; simp [OwnRoom]
  | range h hx hy => rw [h] at hval; cases hval; simp [OwnRoom]

theorem idsOf_length {w : eval.stacks.IdStack} {B : Nat} (h : IdStackOk w B) :
    (idsOf w).length = w.top.val := by
  have := h.1
  simp only [idsOf, List.length_take]
  omega

open Lemma.Link.Encode (directSearch)

theorem push_items_spec (w : eval.stacks.IdStack) (items : Slice Usize)
    (hok : IdStackOk w (heapRoom + 2)) :
    eval.request.push_items directSearch w items () ⦃ r => match r.1 with
      | .Ok _ => IdStackOk r.2.1 (heapRoom + 2) ∧ idsOf r.2.1 = idsOf w ++ items.val
      | .Err s => s = .Index ∧ heapRoom < w.top.val + items.val.length ⦄ := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold eval.request.push_items eval.request.push_items_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.stacks.IdStack × Unit × Usize) => items.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ items.val.length ∧ IdStackOk q.1 (heapRoom + 2) ∧
      idsOf q.1 = idsOf w ++ items.val.take q.2.2.val ∧ q.1.top.val = w.top.val + q.2.2.val)
  · rintro ⟨w1, u, i⟩ ⟨hi, hok1, hids, htop⟩
    simp only at hi hok1 hids htop ⊢
    unfold eval.request.push_items_loop.body
    by_cases hlt : i < Slice.len items
    · have hi' : i.val < items.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      simp only [eval.stacks.IdStack.len, bind_ok]
      refine spec_bind (room_spec _) ?_
      intro r1 hr1
      cases r1 with
      | Err s =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hr1.1, by have := hr1.2; omega⟩
      | Ok u =>
        have h8 : w1.top.val ≤ heapRoom := hr1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step as ⟨x, hx⟩
        obtain ⟨w2,push,hok2, htop2, hids2⟩ := spec_imp_exists
          (idstack_push_fits w1 (heapRoom + 2) x hok1 (by omega) (by omega))
        simp only [Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push,
          push,uncurry,bind_ok]
        step as ⟨i2, hi2⟩
        refine ⟨by omega, hok2, ?_, by omega, by omega⟩
        rw [hids2, hids, hi2, List.take_add_one, List.getElem?_eq_getElem hi', hx]
        simp
    · have hi' : items.val.length ≤ i.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      rw [List.take_of_length_le hi'] at hids
      exact ⟨hok1, hids⟩
  · exact ⟨by simp, hok, by simp, by simp⟩

/-- `Request::nested_room`: the walk over a value and the values inside it. One step can read the
value, or the value costs more than a 64th of the indices. -/
theorem nested_room_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) :
    eval.request.Request.nested_room directSearch rq v () ⦃ r => match r.1 with
      | .Ok _ => ReqStepRoom rv
      | .Err s => s = .Index ∧ stepRoom < rv.cost ⦄ := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold eval.request.Request.nested_room
  step with idstack_new as ⟨w0, h01, h02, h03⟩
  have hok0 : IdStackOk w0 (heapRoom + 2) := ⟨by rw [h02, h03]; simp, by rw [h03]; simp⟩
  simp only [Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push, Std.bind_assoc]
  step with idstack_push_fits w0 (heapRoom + 2) v hok0 (by omega) (by omega)
    as ⟨w1, hok1, htop1, hids1⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  unfold eval.request.Request.walk_values eval.request.Request.walk_values_loop
  apply loop.spec_decr_nat
    (measure := fun w => stackCost rq.values.val heap w.1)
    (inv := fun w => ∃ ys, StackVals rq.values.val heap w.1 ys ∧
      IdStackOk w.1 (heapRoom + 2) ∧ ReqVal.costs ys ≤ rv.cost ∧
      ∀ y, ReqVal.Sub y rv → OwnRoom y ∨ ∃ z ∈ ys, ReqVal.Sub y z)
  · rintro ⟨w,u⟩ ⟨ys, hys, hok, hcost, hcov⟩
    simp only at hys hok hcost hcov
    unfold eval.request.Request.walk_values_loop.body
    step with idstack_is_empty w as ⟨b, hb⟩
    have hlenw := idsOf_length hok
    have hlys : ys.length = w.top.val := by
      have := List.Forall₂.length_eq hys
      simp only [List.length_reverse] at this
      omega
    by_cases hbt : b = true
    · subst hbt
      have htop : w.top.val = 0 := by simpa using hb.symm
      have hnil : ys = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      simp only [ite_true, spec_ok]
      refine (reqStepRoom_iff rv).mpr fun y hy => ?_
      rcases hcov y hy with h | ⟨z, hz, -⟩
      · exact h
      · simp at hz
    · have hbf : b = false := by simpa using hbt
      subst hbf
      simp only [Bool.false_eq_true, ite_false]
      have hne : w.top.val ≠ 0 := by
        intro h0
        have : (false = decide (w.top.val = 0)) := hb
        simp [h0] at this
      step with idstack_pop w _ hok hne as ⟨x, w1', hok1', hitems, htop', hids'⟩
      have hys2 := hys
      unfold StackVals at hys2
      rw [hids', List.reverse_append, List.reverse_singleton, List.singleton_append] at hys2
      cases hys2 with
      | cons hz hys' =>
      rename_i z ys'
      have hys'' : StackVals rq.values.val heap w1' ys' := hys'
      have hlys' : ys'.length = w1'.top.val := by
        simp only [List.length_cons] at hlys
        omega
      obtain ⟨val, hval⟩ := reqValRep_node hz
      rw [vec_index_usize_ok _ _ _ hval]
      simp only [bind_ok]
      have hmeas0 : stackCost rq.values.val heap w = z.cost + ReqVal.costs ys' := by
        rw [stackCost_eq hys]; rfl
      have hcz : z.cost + ReqVal.costs ys' ≤ rv.cost := hcost
      have h4 := length_le_costs ys'
      have hparts := costs_parts z
      refine spec_bind (value_room_spec hz hval) ?_
      intro r1 hr1
      cases r1 with
      | Err s =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨hr1.1, by have := hr1.2; omega⟩
      | Ok u =>
      have hown : OwnRoom z := hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have leaf : z.parts = [] → (∃ ys, StackVals rq.values.val heap w1' ys ∧
          IdStackOk w1' (heapRoom + 2) ∧ ReqVal.costs ys ≤ rv.cost ∧
          ∀ y, ReqVal.Sub y rv → OwnRoom y ∨ ∃ z ∈ ys, ReqVal.Sub y z) ∧
          stackCost rq.values.val heap w1' < stackCost rq.values.val heap w := by
        intro hp
        refine ⟨⟨ys', hys'', hok1', by omega,
          cover_step hcov hown (by rw [hp]; simp) (fun q hq => hq)⟩, ?_⟩
        rw [hmeas0, stackCost_eq hys'']
        have := Lemma.Link.QueryWorld.cost_pos z
        omega
      cases hz with
      | range h hx hy =>
        rename_i a b ya yb
        rw [h] at hval; cases hval
        simp only [eval.stacks.IdStack.len, bind_ok]
        refine spec_bind (room_spec _) ?_
        intro r2 hr2
        cases r2 with
        | Err s =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hr2.1, by have := hr2.2; omega⟩
        | Ok u2 =>
          have h8 : w1'.top.val ≤ heapRoom := hr2
          simp only [bind_ok]
          obtain ⟨w2,push,hok2, htop2, hids2⟩ := spec_imp_exists
            (idstack_push_fits w1' (heapRoom + 2) a hok1' (by omega) (by omega))
          obtain ⟨w3,push',hok3,htop3,hids3⟩ := spec_imp_exists
            (idstack_push_fits w2 (heapRoom + 2) b hok2 (by omega) (by omega))
          simp only [Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push,
            push,push',uncurry,bind_ok,spec_ok]
          have hnew : StackVals rq.values.val heap w3 (yb :: ya :: ys') := by
            unfold StackVals
            rw [hids3, hids2, List.reverse_append, List.reverse_append]
            exact List.Forall₂.cons hy (List.Forall₂.cons hx hys')
          have hc : ReqVal.costs (yb :: ya :: ys') + 16 = (ReqVal.range ya yb).cost +
              ReqVal.costs ys' := by
            simp only [ReqVal.costs, ReqVal.cost]; omega
          refine ⟨⟨yb :: ya :: ys', hnew, hok3, by omega,
            cover_step hcov hown (by simp [ReqVal.parts]) (fun q hq => by simp [hq])⟩, ?_⟩
          rw [hmeas0, stackCost_eq hnew]
          omega
      | list h hi =>
        rename_i vi items
        rw [h] at hval; cases hval
        simp only []
        have hder : (alloc.vec.Vec.deref vi).val = vi.val := by simp [alloc.vec.Vec.deref]
        refine spec_bind (push_items_spec w1' (alloc.vec.Vec.deref vi) hok1') ?_
        rintro ⟨r2, w2, u⟩ hr2
        cases r2 with
        | Err s =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          have hl : vi.val.length = items.length := by
            have := List.Forall₂.length_eq hi
            simpa [ids] using this
          have h2 : heapRoom < w1'.top.val + vi.val.length := by
            rw [← hder]; exact hr2.2
          refine ⟨hr2.1, ?_⟩
          simp only [ReqVal.cost] at hcz
          omega
        | Ok u2 =>
          obtain ⟨hok2, hids2⟩ : IdStackOk w2 (heapRoom + 2) ∧
            idsOf w2 = idsOf w1' ++ vi.val := by
            rw [← hder]; exact hr2
          simp
          have hi' : List.Forall₂ (fun (i : Usize) y => ReqValRep rq.values.val heap i.val y)
              vi.val items := List.forall₂_map_left_iff.mp hi
          have hnew : StackVals rq.values.val heap w2 (items.reverse ++ ys') := by
            unfold StackVals
            rw [hids2, List.reverse_append]
            exact List.rel_append (List.rel_reverse hi') hys'
          have hc : ReqVal.costs (items.reverse ++ ys') + 16 ≤ (ReqVal.list items).cost +
              ReqVal.costs ys' := by
            rw [costs_append, costs_reverse]
            simp only [ReqVal.cost]; omega
          refine ⟨⟨items.reverse ++ ys', hnew, hok2, by omega,
            cover_step hcov hown (fun p hp => List.mem_append_left _ (List.mem_reverse.mpr hp))
              (fun q hq => List.mem_append_right _ hq)⟩, ?_⟩
          rw [hmeas0, stackCost_eq hnew]
          omega
      | bool h => rw [h] at hval; cases hval; simp only [spec_ok]; exact leaf rfl
      | num h hv hq => rw [h] at hval; cases hval; simp only [spec_ok]; exact leaf rfl
      | text h hp => rw [h] at hval; cases hval; simp only [spec_ok]; exact leaf rfl
      | amount h hv hq hf => rw [h] at hval; cases hval; simp only [spec_ok]; exact leaf rfl
      | ratio h hv hq => rw [h] at hval; cases hval; simp only [spec_ok]; exact leaf rfl
      | rows h hn => rw [h] at hval; cases hval; simp only [spec_ok]; exact leaf rfl
  · have hv1 : StackVals rq.values.val heap w1 [rv] := by
      unfold StackVals
      rw [hids1, h01]
      exact List.Forall₂.cons hrep List.Forall₂.nil
    exact ⟨[rv], hv1, hok1, by simp [ReqVal.costs], fun y hy => Or.inr ⟨rv, by simp, hy⟩⟩

/-- A value with no value inside it is all its subvalues. -/
theorem sub_leaf {y rv : ReqVal} (hp : rv.parts = []) (h : ReqVal.Sub y rv) : y = rv := by
  rcases Relation.ReflTransGen.cases_tail h with heq | ⟨w, -, hw⟩
  · exact heq.symm
  · rw [hp] at hw; cases hw

theorem tree_walk_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) :
    eval.request.Request.try_tree_room directSearch rq v () ⦃ r => match r.1 with
      | .Ok _ => ReqStepRoom rv
      | .Err s => s = .Index ∧ stepRoom < rv.cost ⦄ := by
  obtain ⟨val, hval⟩ := reqValRep_node hrep
  unfold eval.request.Request.try_tree_room
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.request.ReqVal)
      rq.values v = ok val by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hval]]
  simp only [bind_ok]
  have leaf : rv.parts = [] →
      eval.request.Request.value_room rq val ⦃ r => match r with
        | .Ok _ => ReqStepRoom rv
        | .Err s => s = .Index ∧ stepRoom < rv.cost ⦄ := by
    intro hp
    refine spec_mono (value_room_spec hrep hval) ?_
    intro r hr
    cases r with
    | Ok u => exact (reqStepRoom_iff rv).mpr fun y hy => (sub_leaf hp hy) ▸ hr
    | Err s => exact hr
  cases hrep with
  | range h hx hy => rw [h] at hval; cases hval; exact nested_room_spec (.range h hx hy)
  | list h hi => rw [h] at hval; cases hval; exact nested_room_spec (.list h hi)
  | bool h => rw [h] at hval; cases hval; refine spec_bind (leaf rfl) ?_; intro r hr; simpa
  | num h hv hq => rw [h] at hval; cases hval; refine spec_bind (leaf rfl) ?_; intro r hr; simpa
  | text h hp => rw [h] at hval; cases hval; refine spec_bind (leaf rfl) ?_; intro r hr; simpa
  | amount h hv hq hf => rw [h] at hval; cases hval; refine spec_bind (leaf rfl) ?_; intro r hr; simpa
  | ratio h hv hq => rw [h] at hval; cases hval; refine spec_bind (leaf rfl) ?_; intro r hr; simpa
  | rows h hn => rw [h] at hval; cases hval; refine spec_bind (leaf rfl) ?_; intro r hr; simpa

/-- `Request::tree_room`: one step can read the value, or the value costs more than a 64th of the
indices. A value with no value inside it is checked by itself (`value_room`), a range or a list by
the walk (`nested_room`). -/
theorem tree_room_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) :
    eval.request.Request.tree_room rq v ⦃ r => match r with
      | .Ok _ => ReqStepRoom rv
      | .Err s => s = .Index ∧ stepRoom < rv.cost ⦄ := by
  unfold eval.request.Request.tree_room
  refine spec_bind (tree_walk_spec hrep) ?_
  rintro ⟨r,u⟩ hr
  simpa

end Lemma.Machine
