module
public import Proofs.Table.AppsOrder

/-! A step of a walk of the search for the applications (`ApplicationSearch::walk`), on a node that
is not marked yet: after it is marked, its name is inserted when it is an application, and its
parts are pushed (`tail_spec`), the walk keeps `WInv` and its measure decreases. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Encode

/-- The sum of the numbers of the parts outside bodies of the nodes. -/
def partsTotal (nodes : List ir.program.Node) : Nat := (nodes.map fun n => (partsOutside n).length).sum

open Classical in
/-- The number of the nodes that the roots `R` reach. -/
noncomputable def reachedCount (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) :
    Nat :=
  ((List.range nodes.length).map fun e => if Reached nodes R e then 1 else 0).sum

/-- The marked nodes, when the roots `R` reach them, are no more than the nodes those roots
reach. -/
theorem stampW_le_count {nodes : List ir.program.Node} {R : List (Option Usize × Usize)}
    {seen : List Usize} {st : Nat} (hl : seen.length = nodes.length)
    (h : ∀ e, Stamped seen st e → Reached nodes R e) :
    stampW seen st (fun _ => 1) ≤ reachedCount nodes R := by
  unfold stampW reachedCount
  rw [hl]
  apply List.sum_le_sum
  intro e _
  by_cases hs : Stamped seen st e
  · simp [hs, h e hs]
  · simp [hs]

/-- The weights of the marked nodes, each at most `B`, sum to at most `B` times their number. -/
theorem stampW_le_mul {seen : List Usize} {st : Nat} {w : Nat → Nat} {B : Nat}
    (h : ∀ e, Stamped seen st e → w e ≤ B) :
    stampW seen st w ≤ stampW seen st (fun _ => 1) * B := by
  unfold stampW
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro e _
  by_cases hs : Stamped seen st e
  · simp [hs, h e hs]
  · simp [hs]

/-- The marks of a walk from the root `k` of `R` are nodes that `R` reaches. -/
theorem reached_of_wseen {nodes : List ir.program.Node} {d k ρ : Nat}
    {R : List (Option Usize × Usize)} {owner : Option Usize} {ρu : Usize} (hρ : ρu.val = ρ)
    (hR : R[k]? = some (owner, ρu)) {seen : List Usize} {S : List Nat}
    (h : WSeen nodes d R k ρ seen S) (e : Nat) (he : Stamped seen (d + 1) e) : Reached nodes R e := by
  rcases h.2.2.2.1 e he with ⟨r, hr, hre⟩ | hre
  · exact ⟨r, List.mem_of_mem_take hr, hre⟩
  · exact ⟨(owner, ρu), List.mem_of_getElem? hR, by rw [hρ]; exact hre⟩

/-- The order of a walk from the root `ρ` of the definition `d` with the stack `S` (its top last):
the marked nodes are `V`, which holds the marks `V0` from before the walk, and the walk ends with the
nodes that `ρ` reaches and `V0` does not hold added in the order of `outsideOrder` (`Run`). -/
def WOrd (nodes : List ir.program.Node) (d ρ : Nat) (seen : List Usize) (S : List Nat) : Prop :=
  ∃ V0 V : List Nat, (∀ e, Stamped seen (d + 1) e ↔ e ∈ V) ∧ V0 <+: V ∧
    Run nodes V S.reverse (V0 ++ dedupEx V0 (outsideOrder nodes ρ))

/-- The high water of the stack of the search: every top a walk reaches is at most one root and the
parts of the nodes it marked, fewer than `2 ^ 32` nodes of fewer than `2 ^ 32` parts each (`SearchOk`),
and the buffer of the stack never shrinks. -/
def stackCap : Nat := 1 + (2 ^ 32 - 1) * (2 ^ 32 - 1)

/-- A push keeps the buffer of the stack within the larger of its length and the new top. -/
theorem stack_push_items (s : eval.stacks.IdStack) (x : Usize) (hs : StackOk s)
    (hb : s.top.val < Usize.max) :
    eval.stacks.IdStack.push s x ⦃ r => StackOk r ∧ stackItems r = stackItems s ++ [x] ∧
      r.top.val = s.top.val + 1 ∧ r.items.val.length ≤ max s.items.val.length (s.top.val + 1) ⦄ := by
  have hs' : s.top.val ≤ s.items.val.length := hs
  unfold eval.stacks.IdStack.push
  by_cases hc : s.top < alloc.vec.Vec.len s.items
  · have hc' : s.top.val < s.items.val.length := by simpa [alloc.vec.Vec.len] using hc
    simp only [hc, ↓reduceIte]
    rw [idx_mut_eq _ _ hc']
    step as ⟨t, ht⟩
    simp only [StackOk, stackItems, ht, alloc.vec.Vec.set, alloc.vec.Vec.from_val]
    refine ⟨by simp; omega, ?_, trivial, by simp⟩
    rw [List.take_add_one, List.getElem?_set_self (by omega)]
    simp [List.take_set_of_le (le_refl _)]
  · have hc' : s.top.val = s.items.val.length := by
      simp [alloc.vec.Vec.len] at hc; omega
    simp only [hc, ↓reduceIte]
    step as ⟨v, hv⟩
    step as ⟨t, ht⟩
    simp only [StackOk, stackItems, hv, ht]
    refine ⟨?_, ?_, trivial, ?_⟩
    · simp; omega
    · rw [hc']; simp
    · simp; omega

/-- The loop that pushes the parts of a node keeps the buffer of the stack within the larger of its
length and the top after the pushes. -/
theorem push_parts_items (stack : eval.stacks.IdStack) (parts : alloc.vec.Vec Usize) (i : Usize)
    (hs : StackOk stack) (hi : i.val ≤ parts.val.length)
    (hb : stack.top.val + i.val ≤ Usize.max) :
    eval.context.ApplicationSearch.walk_loop0_loop0 stack parts i ⦃ r =>
      r.items.val.length ≤ max stack.items.val.length (stack.top.val + i.val) ⦄ := by
  unfold eval.context.ApplicationSearch.walk_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.stacks.IdStack × Usize) => q.2.val)
    (inv := fun q => StackOk q.1 ∧ q.2.val ≤ parts.val.length ∧
      q.1.top.val + q.2.val = stack.top.val + i.val ∧
      q.1.items.val.length ≤ max stack.items.val.length q.1.top.val)
  · rintro ⟨st, j⟩ ⟨hst, hj, ht, hit⟩
    simp only at hst hj ht hit ⊢
    unfold eval.context.ApplicationSearch.walk_loop0_loop0.body
    by_cases hc : j > 0#usize
    · have hj0 : 0 < j.val := by simpa using hc
      simp only [hc, ↓reduceIte]
      step as ⟨j1, hj1⟩
      step as ⟨x, hx⟩
      refine spec_bind (stack_push_items st x hst (by omega)) ?_
      intro st' hpp
      obtain ⟨hst', -, htop, hit'⟩ := hpp
      simp only [spec_ok]
      refine ⟨hst', by omega, by omega, by omega, by omega⟩
    · simp only [hc, ↓reduceIte, spec_ok]
      have : j.val = 0 := by scalar_tac
      omega
  · dsimp only
    exact ⟨hs, hi, rfl, by omega⟩

/-- What a walk from the root `ρ`, the root `k` of `R`, of the definition `d` keeps, with at most
`base` entries of the earlier definitions; the buffer of its stack is within `stackCap`. -/
def WInv (rp : ir.program.Program) (d : Nat) (R : List (Option Usize × Usize)) (k ρ base : Nat)
    (kt : eval.table.KeyTable) (apps : List eval.context.Application) (seen : List Usize)
    (st : eval.stacks.IdStack) : Prop :=
  TabInv rp d R (k + 1) kt apps seen ∧
  kt.entries.val.length ≤ base + stampW seen (d + 1) (fun _ => 1) ∧
  WSeen rp.exprs.nodes.val d R k ρ seen ((stackItems st).map (·.val)) ∧
  StackOk st ∧ st.top.val ≤ 1 + stampW seen (d + 1) (partsW rp.exprs.nodes.val) ∧
  st.items.val.length ≤ stackCap ∧
  WOrd rp.exprs.nodes.val d ρ seen ((stackItems st).map (·.val))

/-- The measure of a walk: the nodes it has not marked, then the stack. -/
def wMeasure (rp : ir.program.Program) (d : Nat) (seen : List Usize) (top : Nat) : Nat :=
  (rp.exprs.nodes.val.length - stampW seen (d + 1) (fun _ => 1)) *
    (partsTotal rp.exprs.nodes.val + 2) + top

theorem partsW_le_total (nodes : List ir.program.Node) (seen : List Usize)
    (hl : seen.length = nodes.length) (st : Nat) :
    stampW seen st (partsW nodes) ≤ partsTotal nodes := by
  have := stampW_le seen st (partsW nodes)
  rw [hl, sum_partsW] at this
  exact this

theorem count_le (seen : List Usize) (st : Nat) :
    stampW seen st (fun _ => 1) ≤ seen.length := by
  have := stampW_le seen st (fun _ => 1)
  rwa [sum_one] at this

/-- The step of a walk on the node `id`, popped from the stack and not marked. -/
theorem tail_spec (rp : ir.program.Program) {d k : Nat} {R : List (Option Usize × Usize)}
    {owner : Option Usize} {ρ : Usize} (du stamp : Usize) (hdu : du.val = d)
    (hst : stamp.val = d + 1) (hR : R[k]? = some (owner, ρ)) (base : Nat)
    (stackRoom : stackCap ≤ Usize.max ∨ 1 + partsTotal rp.exprs.nodes.val ≤ Usize.max)
    (tableRoom : base + reachedCount rp.exprs.nodes.val R + 2 ≤ Usize.max)
    (hcap : reachedCount rp.exprs.nodes.val R ≤ 2 ^ 32 - 1)
    (hnodes : ∀ (e : Nat) (n : ir.program.Node), Reached rp.exprs.nodes.val R e →
      rp.exprs.nodes.val[e]? = some n →
      (partsOutside n).length ≤ 2 ^ 32 - 1 ∧ ∀ j ∈ partsOutside n, j < rp.exprs.nodes.val.length)
    (kt : eval.table.KeyTable) (v : alloc.vec.Vec eval.context.Application)
    (seen : alloc.vec.Vec Usize) (st st1 : eval.stacks.IdStack) (id : Usize)
    (node : ir.program.Node)
    (hI : WInv rp d R k ρ.val base kt v.val seen.val st)
    (hok1 : StackOk st1) (hitems : st1.items = st.items)
    (hit : stackItems st = stackItems st1 ++ [id])
    (htop : st1.top.val + 1 = st.top.val)
    (hnode : rp.exprs.nodes.val[id.val]? = some node)
    (hun : ¬ Stamped seen.val (d + 1) id.val) :
    (do
      let (v2, named) ←
        (ok (alloc.vec.Vec.set seen id stamp, appName node) :
          Result (alloc.vec.Vec Usize × Option Usize))
      let parts ← eval.context.parts_outside_bodies node
      let (kt1, v3) ←
        match named with
        | none => ok (kt, v)
        | some «name» =>
          do
          let i1 := alloc.vec.Vec.len v
          let (b1, kt2) ← eval.table.KeyTable.insert kt (du, «name», 0#usize) i1
          let v4 ←
            if b1
            then alloc.vec.Vec.push v ({ owner, expr := id } : eval.context.Application)
            else ok v
          ok (kt2, v4)
      let i1 := alloc.vec.Vec.len parts
      let is2 ← eval.context.ApplicationSearch.walk_loop0_loop0 st1 parts i1
      ok (cont (kt1, v3, v2, is2)) :
      Result (ControlFlow (eval.table.KeyTable × alloc.vec.Vec eval.context.Application ×
        alloc.vec.Vec Usize × eval.stacks.IdStack) (eval.table.KeyTable ×
        alloc.vec.Vec eval.context.Application × alloc.vec.Vec Usize × eval.stacks.IdStack)))
      ⦃ r => match r with
        | done _ => False
        | cont q => WInv rp d R k ρ.val base q.1 q.2.1.val q.2.2.1.val q.2.2.2 ∧
            wMeasure rp d q.2.2.1.val q.2.2.2.top.val < wMeasure rp d seen.val st.top.val ⦄ := by
  dsimp only
  obtain ⟨hT, hcnt, hW, hok, htopW, hits, V0, V, hVs, hV0, hrun⟩ := hI
  rw [hit, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append] at hrun
  have hidV : id.val ∉ V := fun h => hun ((hVs id.val).mpr h)
  have hrun1 := run_visit_inv hrun hidV
  have hpat : partsAt rp.exprs.nodes.val id.val = partsOutside node := by simp [partsAt, hnode]
  have hN := hW.1
  have hidN : id.val < rp.exprs.nodes.val.length := by
    have := (List.getElem?_eq_some_iff.mp hnode).1; omega
  have hidl : id.val < seen.val.length := by omega
  -- the counts after the mark
  have hset : (alloc.vec.Vec.set seen id stamp).val = seen.val.set id.val stamp := by simp
  have hc1 : stampW (seen.val.set id.val stamp) (d + 1) (fun _ => 1) =
      stampW seen.val (d + 1) (fun _ => 1) + 1 := stampW_set _ _ _ hidl hun stamp hst
  have hw1 : stampW (seen.val.set id.val stamp) (d + 1) (partsW rp.exprs.nodes.val) =
      stampW seen.val (d + 1) (partsW rp.exprs.nodes.val) + partsW rp.exprs.nodes.val id.val :=
    stampW_set _ _ _ hidl hun stamp hst
  have hcN := count_le (seen.val.set id.val stamp) (d + 1)
  simp only [List.length_set] at hcN
  have hWP := partsW_le_total rp.exprs.nodes.val (seen.val.set id.val stamp) (by simp [hN]) (d + 1)
  have hpw : partsW rp.exprs.nodes.val id.val = (partsOutside node).length := by
    simp [partsW, hnode]
  have hreach : ReachesOutside rp.exprs.nodes.val ρ.val id.val := (hW.2.2.2.2.2.2 id.val
    (by rw [hit]; simp)).2
  have hpn := hnodes id.val node ⟨(owner, ρ), List.mem_of_getElem? hR, hreach⟩ hnode
  -- the stack after the parts
  have hS : WSeen rp.exprs.nodes.val d R k ρ.val (seen.val.set id.val stamp)
      ((stackItems st1).map (·.val) ++ (partsOutside node).reverse) := by
    rw [hit, List.map_append] at hW
    exact wseen_mark hW hnode hst hpn.2
  -- the marks after the mark
  have hrS := reached_of_wseen rfl hR hS
  have hC := stampW_le_count (by simp [hN]) hrS
  have hPW : stampW (seen.val.set id.val stamp) (d + 1) (partsW rp.exprs.nodes.val) ≤
      stampW (seen.val.set id.val stamp) (d + 1) (fun _ => 1) * (2 ^ 32 - 1) := by
    refine stampW_le_mul fun e he => ?_
    unfold partsW
    cases hn : rp.exprs.nodes.val[e]? with
    | none => simp
    | some n => simpa using (hnodes e n (hrS e he) hn).1
  have hPW' : stampW (seen.val.set id.val stamp) (d + 1) (fun _ => 1) * (2 ^ 32 - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have word : 2 ^ 32 - 1 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
  unfold stackCap at stackRoom
  -- the parts
  obtain ⟨parts, hp, hpv⟩ := spec_imp_exists (parts_outside_bodies_spec node (by omega))
  rw [hp, bind_ok]
  have hpl : parts.val.length = (partsOutside node).length := by
    have := congrArg List.length hpv; simpa [ids] using this
  have htop1 : st1.top.val + parts.val.length ≤ Usize.max := by omega
  have hpush := spec_and
    (push_parts_spec st1 parts (alloc.vec.Vec.len parts) hok1 (by simp) (by simpa using htop1))
    (push_parts_items st1 parts (alloc.vec.Vec.len parts) hok1 (by simp) (by simpa using htop1))
  -- the table
  have hmatch : (match appName node with
        | none => ok (kt, v)
        | some «name» =>
          do
          let i1 := alloc.vec.Vec.len v
          let (b1, kt2) ← eval.table.KeyTable.insert kt (du, «name», 0#usize) i1
          let v4 ←
            if b1
            then alloc.vec.Vec.push v ({ owner, expr := id } : eval.context.Application)
            else ok v
          ok (kt2, v4) : Result (eval.table.KeyTable × alloc.vec.Vec eval.context.Application))
      ⦃ q => TabInv rp d R (k + 1) q.1 q.2.val (seen.val.set id.val stamp) ∧
        q.1.entries.val.length ≤ kt.entries.val.length + 1 ⦄ := by
    cases happ : appName node with
    | none =>
      show (ok (kt, v)) ⦃ _ ⦄
      rw [spec_ok]
      exact ⟨tab_mark hT hnode happ stamp, by dsimp only; omega⟩
    | some nm =>
      dsimp only
      have hlv : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val _
      have hroomI : kt.entries.val.length + 2 ≤ Usize.max := by omega
      have hvl : v.val.length < Usize.max := by rw [hT.2.1]; omega
      step with Lemma.Bytes.insert_slots_spec kt (du, nm, 0#usize) (alloc.vec.Vec.len v) hT.1
        (fun _ => by have := hroomI; omega) as ⟨b1, kt2, hinsP, hw2, hsa⟩
      have hfirst : keyGet kt d nm.val 0 = none →
          (outsideOrder rp.exprs.nodes.val ρ.val).find?
            (isApplicationNamed rp.exprs.nodes.val nm.val) = some id.val := by
        intro hk
        have hp := hT.2.2.2.2.2.2 nm.val
        unfold KeyPartial at hp
        rw [hk] at hp
        refine find_of_run _ hV0 (run_prefix hrun1) (fun z hz => ?_) ?_
        · have := hp z ((hVs z).mpr hz)
          rw [isAppNamed_iff_bool] at this
          simpa using this
        · rw [← isAppNamed_iff_bool, isAppNamed_iff hnode, happ]; rfl
      obtain ⟨hTi, hli⟩ := tab_insert hT hnode happ hR hreach hW.2.2.1 hfirst hdu hlv hinsP hw2 hsa stamp
      cases b1 with
      | true =>
        obtain ⟨v4, hv4, hv4v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
          ({ owner, expr := id } : eval.context.Application) hvl)
        simp only [ite_true, hv4, bind_ok, spec_ok]
        refine ⟨by rw [hv4v]; simpa using hTi, hli⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, spec_ok]
        exact ⟨by simpa using hTi, hli⟩
  step with hmatch as ⟨kt1, v3, hT1, hl1⟩
  step with hpush as ⟨st2, hok2, hit2, htop2, hits2⟩
  have hlenP : (alloc.vec.Vec.len parts).val = parts.val.length := alloc.vec.Vec.len_val _
  rw [hlenP, List.take_length] at hit2
  rw [hlenP] at htop2 hits2
  have hS2 : (stackItems st2).map (·.val) =
      (stackItems st1).map (·.val) ++ (partsOutside node).reverse := by
    rw [hit2, List.map_append, List.map_reverse]
    congr 2
  refine ⟨⟨by rw [hset]; exact hT1, ?_, by rw [hset, hS2]; exact hS, hok2, ?_, ?_,
    V0, V ++ [id.val], fun e => ?_, hV0.trans (List.prefix_append _ _), ?_⟩, ?_⟩
  · rw [hset, hc1]; omega
  · rw [hset, hw1, htop2, hpl, hpw]; omega
  · have hcap' : st1.top.val + parts.val.length ≤ stackCap := by
      unfold stackCap; rw [hpl, ← hpw]; omega
    rw [hitems] at hits2
    unfold stackCap at hits hcap' ⊢
    omega
  · rw [hset]
    constructor
    · intro he
      rcases stamped_set he with rfl | he
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ ((hVs e).mp he)
    · intro he
      rcases List.mem_append.mp he with he | he
      · have hne : id.val ≠ e := fun h => hidV (h ▸ he)
        exact stamped_set_of hne ((hVs e).mpr he)
      · simp only [List.mem_singleton] at he
        subst he
        exact stamped_set_self hidl hst
  · rw [hS2, List.reverse_append, List.reverse_reverse, ← hpat]
    exact hrun1
  · unfold wMeasure
    rw [hset, hc1, htop2, hpl]
    have hcl : stampW seen.val (d + 1) (fun _ => 1) + 1 ≤ rp.exprs.nodes.val.length := by omega
    obtain ⟨A, hA⟩ : ∃ A, rp.exprs.nodes.val.length - stampW seen.val (d + 1) (fun _ => 1) = A + 1 :=
      ⟨rp.exprs.nodes.val.length - stampW seen.val (d + 1) (fun _ => 1) - 1, by omega⟩
    have hA' : rp.exprs.nodes.val.length - (stampW seen.val (d + 1) (fun _ => 1) + 1) = A := by
      omega
    rw [hA, hA', Nat.succ_mul]
    omega

end Lemma.Link.TableSpec
