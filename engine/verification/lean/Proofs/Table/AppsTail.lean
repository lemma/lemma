module
public import Proofs.Table.AppsNames
public import Proofs.Plan.SearchReplay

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

open Classical in
/-- The parts of the nodes that the roots `R` reach, together. -/
noncomputable def reachedParts (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) :
    Nat :=
  ((List.range nodes.length).map fun e => if Reached nodes R e then partsW nodes e else 0).sum

/-- The weights of the marked nodes, when the roots `R` reach them, are no more than those of the nodes
those roots reach. -/
theorem stampW_le_parts {nodes : List ir.program.Node} {R : List (Option Usize × Usize)}
    {seen : List Usize} {st : Nat} (hl : seen.length = nodes.length)
    (h : ∀ e, Stamped seen st e → Reached nodes R e) :
    stampW seen st (partsW nodes) ≤ reachedParts nodes R := by
  unfold stampW reachedParts
  rw [hl]
  apply List.sum_le_sum
  intro e _
  by_cases hs : Stamped seen st e
  · simp [hs, h e hs]
  · simp [hs]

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

/-- The marks of a walk from the root `k` of `R` are nodes that `R` reaches. -/
theorem reached_of_wseen {nodes : List ir.program.Node} {d k ρ : Nat}
    {R : List (Option Usize × Usize)} {owner : Option Usize} {ρu : Usize} (hρ : ρu.val = ρ)
    (hR : R[k]? = some (owner, ρu)) {seen : List Usize} {S : List Nat}
    (h : WSeen nodes d R k ρ seen S) (e : Nat) (he : Stamped seen (d + 1) e) : Reached nodes R e := by
  rcases h.2.2.2.1 e he with ⟨r, hr, hre⟩ | hre
  · exact ⟨r, List.mem_of_mem_take hr, hre⟩
  · exact ⟨(owner, ρu), List.mem_of_getElem? hR, by rw [hρ]; exact hre⟩

/-- The order of a walk from the root `ρ` of the definition `d` with the stack `S` (its top last):
the marked nodes are `V`, which holds the marks `V0` of the walks before it, the walk ends with the
nodes that `ρ` reaches and `V0` does not hold added in the order of `outsideOrder` (`Run`), and the
entries of the table name the applications in the order of the marks (`Named`). -/
def WOrd (rp : ir.program.Program) (d ρ : Nat) (V0 : List Nat) (kt : eval.table.KeyTable)
    (seen : List Usize) (S : List Nat) : Prop :=
  ∃ V : List Nat, (∀ e, Stamped seen (d + 1) e ↔ e ∈ V) ∧ V0 <+: V ∧
    Run rp.exprs.nodes.val V S.reverse
      (V0 ++ dedupEx V0 (outsideOrder rp.exprs.nodes.val ρ)) ∧ Named rp d kt V

/-- What a walk from the root `ρ`, the root `k` of `R`, of the definition `d` keeps, with at most
`base` entries of the earlier definitions. -/
def WInv (rp : ir.program.Program) (d : Nat) (R : List (Option Usize × Usize)) (k ρ base : Nat)
    (kt : eval.table.KeyTable) (apps : List eval.context.Application) (seen : List Usize)
    (st : eval.stacks.IdStack) : Prop :=
  TabInv rp d R (k + 1) kt apps seen ∧
  kt.entries.val.length ≤ base + stampW seen (d + 1) (fun _ => 1) ∧
  WSeen rp.exprs.nodes.val d R k ρ seen ((stackItems st).map (·.val)) ∧
  StackOk st ∧ st.top.val ≤ 1 + stampW seen (d + 1) (partsW rp.exprs.nodes.val) ∧
  WOrd rp d ρ (visited rp.exprs.nodes.val (R.take k)) kt seen ((stackItems st).map (·.val))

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

/-- The stack and both application vectors fit within the annotation count. -/
def WalkFits (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) (base : Nat) : Prop :=
  reachedParts nodes R < Lemma.Ir.nodeLimit ∧ base + reachedCount nodes R < Lemma.Ir.nodeLimit

/-- The step of a walk on the node `id`, popped from the stack and not marked. -/
theorem tail_spec (rp : ir.program.Program) {d k : Nat} {R : List (Option Usize × Usize)}
    {owner : Option Usize} {ρ : Usize} (du stamp : Usize) (hdu : du.val = d)
    (hst : stamp.val = d + 1) (hR : R[k]? = some (owner, ρ)) (base : Nat)
    (stackRoom : 1 + reachedParts rp.exprs.nodes.val R ≤ Usize.max)
    (tableRoom : base + reachedCount rp.exprs.nodes.val R + 2 ≤ Usize.max)
    (hnodes : ∀ (e : Nat) (n : ir.program.Node), Reached rp.exprs.nodes.val R e →
      rp.exprs.nodes.val[e]? = some n → ∀ j ∈ partsOutside n, j < rp.exprs.nodes.val.length)
    (kt : eval.table.KeyTable) (v : alloc.vec.Vec eval.context.Application)
    (seen : alloc.vec.Vec Usize) (st st1 : eval.stacks.IdStack) (id : Usize)
    (node : ir.program.Node)
    (hI : WInv rp d R k ρ.val base kt v.val seen.val st)
    (hok1 : StackOk st1)
    (hit : stackItems st = stackItems st1 ++ [id])
    (htop : st1.top.val + 1 = st.top.val)
    (hnode : rp.exprs.nodes.val[id.val]? = some node)
    (hun : ¬ Stamped seen.val (d + 1) id.val)
    (s : Slice ir.program.Node) (hs : s.val = rp.exprs.nodes.val) :
    eval.context.ApplicationSearch.visit directSearch
      ⟨kt,v,alloc.vec.Vec.set seen id stamp,st1⟩ s du owner id () ⦃ r =>
        r.1 = .Ok () ∧
        PlanRoom.SearchReplay (WalkFits rp.exprs.nodes.val R base) r.2.1
          (fun host state => eval.context.ApplicationSearch.visit
            (eval.context.SearchBuffer.Blanket host)
            ⟨kt,v,alloc.vec.Vec.set seen id stamp,st1⟩ s du owner id state) ∧ WInv rp d R k ρ.val base r.2.1.table r.2.1.applications.val
          r.2.1.seen.val r.2.1.stack ∧
        wMeasure rp d r.2.1.seen.val r.2.1.stack.top.val < wMeasure rp d seen.val st.top.val ⦄ := by
  obtain ⟨hT, hcnt, hW, hok, htopW, V, hVs, hV0, hrun, hnames⟩ := hI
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
    exact wseen_mark hW hnode hst hpn
  -- the marks after the mark
  have hrS := reached_of_wseen rfl hR hS
  have hC := stampW_le_count (by simp [hN]) hrS
  have hPW := stampW_le_parts (by simp [hN]) hrS
  -- the parts
  obtain ⟨parts, hp, hpv⟩ := outside_view node (by omega)
  have hpl : parts.val.length = (partsOutside node).length := by
    have := congrArg List.length hpv; simpa [ids] using this
  have htop1 : st1.top.val + parts.val.length ≤ Usize.max := by omega
  have hpush := push_parts_spec node st1 parts (alloc.vec.Vec.len parts) hpv hok1 (by simp) (by simpa using htop1)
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
        q.1.entries.val.length ≤ kt.entries.val.length + 1 ∧ Named rp d q.1 (V ++ [id.val]) ⦄ := by
    cases happ : appName node with
    | none =>
      show (ok (kt, v)) ⦃ _ ⦄
      rw [spec_ok]
      exact ⟨tab_mark hT hnode happ stamp, by dsimp only; omega, named_mark hnames hnode happ⟩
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
      have hNi := named_insert hnames hnode happ hdu hT.2.2.2.2.2.1 hinsP
      cases b1 with
      | true =>
        obtain ⟨v4, hv4, hv4v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
          ({ owner, expr := id } : eval.context.Application) hvl)
        simp only [ite_true, hv4, bind_ok, spec_ok]
        refine ⟨by rw [hv4v]; simpa using hTi, hli, hNi⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, spec_ok]
        exact ⟨by simpa using hTi, hli, hNi⟩
  obtain ⟨⟨kt1,v3⟩,record,hT1,hl1,hN1⟩ := spec_imp_exists hmatch
  obtain ⟨⟨_,st2,⟨⟩⟩,push,rfl,hok2,hit2,htop2⟩ := spec_imp_exists hpush
  have visit : eval.context.ApplicationSearch.visit directSearch
      ⟨kt,v,alloc.vec.Vec.set seen id stamp,st1⟩ s du owner id () =
        ok (.Ok (),⟨kt1,v3,alloc.vec.Vec.set seen id stamp,st2⟩,()) := by
    unfold eval.context.ApplicationSearch.visit
    rw [slice_index_ok (v := s) (by rw [hs]; exact hnode),bind_ok]
    have recordOk : ∀ label, appName node = some label →
        Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.record () kt v (du,label,0#usize) ⟨owner,id⟩ = ok (.Ok (),(),kt1,v3) := by
      intro label named
      rw [named] at record
      obtain ⟨⟨added,t⟩,insert,rest⟩ := (bind_eq_ok ..).mp record
      cases added <;> simp only [uncurry,Bool.false_eq_true,ite_false,ite_true,bind_ok] at rest
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective rest)
        simp [
          Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.record,insert]
      · obtain ⟨apps,write,endEq⟩ := (bind_eq_ok ..).mp rest
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective endEq)
        simp [
          Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.record,insert,write]
    have noName : appName node = none → kt = kt1 ∧ v = v3 := by
      intro absent
      rw [absent] at record
      exact Prod.mk.inj (ok_injective record)
    cases node
    case Apply d label args =>
      simp only [bind_ok,hp,recordOk label rfl,uncurry,core.result.Result.Insts.CoreOpsTry.branch,push]
    all_goals
      obtain ⟨rfl,rfl⟩ := noName rfl
      simp only [bind_ok,hp,push,uncurry]
  rw [visit,spec_ok]
  refine ⟨rfl,?_,?_⟩
  · intro g word entry app
    let current : eval.context.ApplicationSearch := ⟨kt,v,alloc.vec.Vec.set seen id stamp,st1⟩
    refine ⟨.visit current du node,?_,?_⟩
    · rintro ⟨partsFit,countFit⟩ width index application
      apply PlanRoom.visit_layout g width index application _ _
      · change st1.top.val + (partsOutside node).length ≤ _
        omega
      · change kt.entries.val.length + 1 < _
        omega
    · intro M host m live state prior physical obs here passed
      exact PlanRoom.search_visit physical here passed (g := g) obs (by rw [hs]; exact hnode)
        hT.2.1.symm hok1 (by omega) (by change st1.top.val + _ ≤ _; omega) visit
  dsimp only at hT1 hl1 hN1 hok2 hit2 htop2 ⊢
  have hlenP : (alloc.vec.Vec.len parts).val = parts.val.length := alloc.vec.Vec.len_val _
  rw [hlenP, List.take_length] at hit2
  rw [hlenP] at htop2
  have hS2 : (stackItems st2).map (·.val) =
      (stackItems st1).map (·.val) ++ (partsOutside node).reverse := by
    rw [hit2, List.map_append, List.map_reverse]
    congr 2
  refine ⟨⟨by rw [hset]; exact hT1, ?_, by rw [hset, hS2]; exact hS, hok2, ?_,
    V ++ [id.val], fun e => ?_, hV0.trans (List.prefix_append _ _), ?_, hN1⟩, ?_⟩
  · rw [hset, hc1]; omega
  · rw [hset, hw1, htop2, hpl, hpw]; omega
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
