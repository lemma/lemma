module
public import Proofs.Admission.EndsWalk
public import Proofs.Admission.EndsDeclarations

/-! The checks of the evidence return for every program and every evidence. The answer is a defect
that the artifact has, or the clauses of `Artifact.Valid` about the evidence and the numbers. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec PlanRoom ControlFlow plan.admission.evidence
open plan.admission (Invalid)

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

/-! ### The registration of the entries -/

theorem register_members_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (u : Uses) (a : ir.annotations.Annotations)
    (start : Marks u.members [] []) :
    u.register_members host state a ⦃ r =>
      EndsAt m live prior r.1 r.2.2 (fun b => if b then (memberKeys a).Nodup ∧
        ∃ t, r.2.1 = { u with members := t } ∧ Marks t (memberKeys a) []
        else ¬ (memberKeys a).Nodup) ⦄ := by
  unfold Uses.register_members Uses.register_members_loop
  refine register_loop_ends physical a.members (fun e => (e.definition,e.label,0#usize))
    Uses.members (fun u t => { u with members := t }) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) _ ?_ ?_ ?_ ?_ u here paid start
  · intro u h i
    simp [Uses.register_members_loop.body]
  · intro u h i le
    have stop : ¬ i < a.members.len := by scalar_tac
    simp [Uses.register_members_loop.body,stop]
  · intro u h i lt reason t h' run
    have more : i < a.members.len := by scalar_tac
    simp only [Uses.register_members_loop.body,ite_true,more,
      vec_index_ok (List.getElem?_eq_getElem lt),run,bind_ok,uncurry,branch_err,residual_err]
  · intro u h i lt b t h' j run inc
    have more : i < a.members.len := by scalar_tac
    simp only [Uses.register_members_loop.body,ite_true,more,
      vec_index_ok (List.getElem?_eq_getElem lt),run,bind_ok,uncurry,branch_ok,inc]

theorem register_units_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (u : Uses) (a : ir.annotations.Annotations)
    (start : Marks u.units [] []) :
    u.register_units host state a ⦃ r =>
      EndsAt m live prior r.1 r.2.2 (fun b => if b then (sizeKeys a).Nodup ∧
        ∃ t, r.2.1 = { u with units := t } ∧ Marks t (sizeKeys a) []
        else ¬ (sizeKeys a).Nodup) ⦄ := by
  unfold Uses.register_units Uses.register_units_loop
  refine register_loop_ends physical a.sizes (fun e => (e.definition,e.measure,e.unit))
    Uses.units (fun u t => { u with units := t }) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) _ ?_ ?_ ?_ ?_ u here paid start
  · intro u h i
    simp [Uses.register_units_loop.body]
  · intro u h i le
    have stop : ¬ i < a.sizes.len := by scalar_tac
    simp [Uses.register_units_loop.body,stop]
  · intro u h i lt reason t h' run
    have more : i < a.sizes.len := by scalar_tac
    simp only [Uses.register_units_loop.body,ite_true,more,
      vec_index_ok (List.getElem?_eq_getElem lt),run,bind_ok,uncurry,branch_err,residual_err]
  · intro u h i lt b t h' j run inc
    have more : i < a.sizes.len := by scalar_tac
    simp only [Uses.register_units_loop.body,ite_true,more,
      vec_index_ok (List.getElem?_eq_getElem lt),run,bind_ok,uncurry,branch_ok,inc]

theorem register_ranks_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (u : Uses) (a : ir.annotations.Annotations)
    (start : Marks u.ranks [] []) :
    u.register_ranks host state a ⦃ r =>
      EndsAt m live prior r.1 r.2.2 (fun b => if b then (rankKeys a).Nodup ∧
        ∃ t, r.2.1 = { u with ranks := t } ∧ Marks t (rankKeys a) []
        else ¬ (rankKeys a).Nodup) ⦄ := by
  unfold Uses.register_ranks Uses.register_ranks_loop
  refine register_loop_ends physical a.unit_ranks (fun e => (e.definition,e.measure,e.unit))
    Uses.ranks (fun u t => { u with ranks := t }) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) _ ?_ ?_ ?_ ?_ u here paid start
  · intro u h i
    simp [Uses.register_ranks_loop.body]
  · intro u h i le
    have stop : ¬ i < a.unit_ranks.len := by scalar_tac
    simp [Uses.register_ranks_loop.body,stop]
  · intro u h i lt reason t h' run
    have more : i < a.unit_ranks.len := by scalar_tac
    simp only [Uses.register_ranks_loop.body,ite_true,more,
      vec_index_ok (List.getElem?_eq_getElem lt),run,bind_ok,uncurry,branch_err,residual_err]
  · intro u h i lt b t h' j run inc
    have more : i < a.unit_ranks.len := by scalar_tac
    simp only [Uses.register_ranks_loop.body,ite_true,more,
      vec_index_ok (List.getElem?_eq_getElem lt),run,bind_ok,uncurry,branch_ok,inc]

/-! ### Keys and entries -/

private theorem nodup_same {α β γ : Type} {f : α → β} {h : α → γ} (xs : List α)
    (same : ∀ x y, f x = f y ↔ h x = h y) : (xs.map f).Nodup ↔ (xs.map h).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map,List.pairwise_map]
  simp only [ne_eq,same]

theorem distinct_iff (p : ir.program.Program) (a : ir.annotations.Annotations) :
    (artifactOf p a).TargetsDistinct ↔
      (memberKeys a).Nodup ∧ (sizeKeys a).Nodup ∧ (rankKeys a).Nodup := by
  unfold Artifact.TargetsDistinct memberKeys sizeKeys rankKeys
  simp only [artifactOf,List.map_map]
  refine and_congr (nodup_same _ ?_) (and_congr (nodup_same _ ?_) (nodup_same _ ?_))
  · intro x y
    simp only [Function.comp_apply,Prod.mk.injEq,and_true]
    exact ⟨fun eq => ⟨UScalar.eq_of_val_eq eq.1,UScalar.eq_of_val_eq eq.2⟩,
      fun eq => ⟨congrArg _ eq.1,congrArg _ eq.2⟩⟩
  all_goals
    intro x y
    simp only [Function.comp_apply,Prod.mk.injEq]
    exact ⟨fun eq => ⟨UScalar.eq_of_val_eq eq.1,UScalar.eq_of_val_eq eq.2.1,
      UScalar.eq_of_val_eq eq.2.2⟩,fun eq => ⟨congrArg _ eq.1,congrArg _ eq.2.1,congrArg _ eq.2.2⟩⟩

variable {p : ir.program.Program} {a : ir.annotations.Annotations} {sizes exprs : Slice U64}

/-- An artifact whose entries are at spots has every key at a spot. -/
theorem visited_of_atSpots (ok : (artifactOf p a).AtSpots) :
    (∀ k ∈ memberKeys a, keyNat k ∈ (spots (artifactOf p a)).filterMap Spot.memberKey) ∧
    (∀ k ∈ sizeKeys a, keyNat k ∈ (spots (artifactOf p a)).filterMap Spot.sizeKey) ∧
    ∀ k ∈ rankKeys a, keyNat k ∈ (spots (artifactOf p a)).filterMap Spot.sizeKey := by
  refine ⟨fun k mem => ?_,fun k mem => ?_,fun k mem => ?_⟩
  all_goals obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  · exact memberKey_spots.mpr (ok.1 _ (List.mem_map_of_mem he)).2
  · exact sizeKey_spots.mpr (ok.2.1 _ (List.mem_map_of_mem he)).2
  · exact sizeKey_spots.mpr (ok.2.2 _ (List.mem_map_of_mem he))

/-- Every number that a word holds is the value of a word. -/
theorem word_of {n : Nat} (small : n ≤ Usize.max) : ∃ w : Usize, w.val = n :=
  ⟨UScalar.ofNatCore (ty := .Usize) n (by
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      have := Nat.two_pow_pos UScalarTy.Usize.numBits
      simp only [Usize.max,Usize.numBits]
      omega
    omega),UScalar.ofNatCore_val_eq _⟩

/-- Every key at a spot and every root of a spot a node: the entries are at spots. -/
theorem atSpots_of_visited (tab : Tables (artifactOf p a) a sizes.val exprs.val)
    (inside : ∀ s ∈ spots (artifactOf p a), ∀ i, s.root (artifactOf p a) = some i →
      i < (artifactOf p a).annNodes.length)
    (members : ∀ k ∈ memberKeys a, keyNat k ∈ (spots (artifactOf p a)).filterMap Spot.memberKey)
    (units : ∀ k ∈ sizeKeys a, keyNat k ∈ (spots (artifactOf p a)).filterMap Spot.sizeKey)
    (ranks : ∀ k ∈ rankKeys a, keyNat k ∈ (spots (artifactOf p a)).filterMap Spot.sizeKey) :
    (artifactOf p a).AtSpots := by
  refine ⟨fun e mem => ?_,fun e mem => ?_,fun e mem => ?_⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have at_ := members _ (List.mem_map_of_mem hx)
    refine ⟨?_,memberKey_spots.mp at_⟩
    obtain ⟨sp,hsp,key⟩ := List.mem_filterMap.mp at_
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp hx
    have small : j < a.members.val.length := (List.getElem?_eq_some_iff.mp get).choose
    have cap : a.members.val.length ≤ Usize.max := by scalar_tac
    obtain ⟨w,word⟩ : ∃ w : Usize, w.val = j := word_of (Nat.le_trans (Nat.le_of_lt small) cap)
    obtain ⟨y,atY,root⟩ := tab.member_found (d := x.definition) (l := x.label) (j := w) (by
      rw [word,memberKeys,List.getElem?_map,get]; rfl)
    rw [word,get] at atY
    cases atY
    cases sp with
    | size => simp [Spot.memberKey] at key
    | member d l e =>
      simp only [Spot.memberKey,Option.some.injEq,keyNat,Prod.mk.injEq] at key
      obtain ⟨rfl,rfl,_⟩ := key
      exact inside _ hsp _ root
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have at_ := units _ (List.mem_map_of_mem hx)
    refine ⟨?_,sizeKey_spots.mp at_⟩
    obtain ⟨sp,hsp,key⟩ := List.mem_filterMap.mp at_
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp hx
    have small : j < a.sizes.val.length := (List.getElem?_eq_some_iff.mp get).choose
    have cap : a.sizes.val.length ≤ Usize.max := by scalar_tac
    obtain ⟨w,word⟩ : ∃ w : Usize, w.val = j := word_of (Nat.le_trans (Nat.le_of_lt small) cap)
    obtain ⟨y,atY,root⟩ := tab.size_found (d := x.definition) (m := x.measure) (u := x.unit)
      (j := w) (by rw [word,sizeKeys,List.getElem?_map,get]; rfl)
    rw [word,get] at atY
    cases atY
    cases sp with
    | member => simp [Spot.sizeKey] at key
    | size d m u e =>
      simp only [Spot.sizeKey,Option.some.injEq,keyNat,Prod.mk.injEq] at key
      obtain ⟨rfl,rfl,rfl⟩ := key
      exact inside _ hsp _ root
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact sizeKey_spots.mp (ranks _ (List.mem_map_of_mem hx))

/-! ### The whole check -/

/-- The clauses of `Artifact.Valid` that the evidence and the numbers have. -/
structure EvidenceValid (t : Artifact) : Prop where
  roots : ∀ r ∈ t.roots, r < t.nodes.length
  annNodes : ∀ i n, t.annNodes[i]? = some n → Artifact.AnnNodeOk i n
  distinct : t.TargetsDistinct
  targets : t.AtSpots
  occurrences : t.occurrences < nameLimit
  trees : t.trees < nameLimit

/-- The verdict after the walk. -/
theorem walk_verdict (tab : Tables (artifactOf p a) a sizes.val exprs.val)
    (nodes : ∀ i n, (artifactOf p a).annNodes[i]? = some n → Artifact.AnnNodeOk i n)
    {u : Uses} {M : Type} (here : M) (h : Walk (artifactOf p a) a u (spots (artifactOf p a))) :
    (do
      let b ← Targets.complete u.members
      if b then do
        let b1 ← Targets.complete u.units
        if b1 then do
          let b2 ← Targets.complete u.ranks
          if b2 then
            match u.invalid with
            | none => do
              let i4 ← lift (UScalar.cast .U64 core.num.U32.MAX)
              if u.occurrences > i4 then ok (.Ok (some Invalid.Unnumbered),here) else do
                let i5 ← lift (UScalar.cast .U64 core.num.U32.MAX)
                if u.trees > i5 then ok (.Ok (some Invalid.Unnumbered),here)
                else ok (.Ok none,here)
            | some expr => ok (.Ok (some (Invalid.Expression expr)),here)
          else ok (.Ok (some Invalid.Target),here)
        else ok (.Ok (some Invalid.Target),here)
      else ok (.Ok (some Invalid.Target),here) :
        Result (core.result.Result (Option Invalid) StopReason × M)) ⦃ r =>
      ∃ o, r = (.Ok o,here) ∧
        Said (artifactOf p a) (EvidenceValid (artifactOf p a)) o ⦄ := by
  obtain ⟨b,run,is⟩ := spec_imp_exists (targets_complete_ends h.members)
  obtain ⟨b1,run1,is1⟩ := spec_imp_exists (targets_complete_ends h.units)
  obtain ⟨b2,run2,is2⟩ := spec_imp_exists (targets_complete_ends h.ranks)
  simp only [run,bind_ok]
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    exact ⟨_,rfl,fun ok => by simpa using is.mpr (visited_of_atSpots ok).1⟩
  | true =>
    simp only [ite_true,run1,bind_ok]
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true,ite_false,spec_ok]
      exact ⟨_,rfl,fun ok => by simpa using is1.mpr (visited_of_atSpots ok).2.1⟩
    | true =>
      simp only [ite_true,run2,bind_ok]
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true,ite_false,spec_ok]
        exact ⟨_,rfl,fun ok => by simpa using is2.mpr (visited_of_atSpots ok).2.2⟩
      | true =>
        have numbers := h.numbers
        have roots := numbers.roots
        have occ := numbers.occurrences
        have trees := numbers.trees
        have sumOcc : ((spots (artifactOf p a)).map fun s =>
            (artifactOf p a).exprSizes.getD s.expr 0).sum = (artifactOf p a).occurrences := by
          rw [Artifact.occurrences,roots_spots,List.map_map]; rfl
        rw [sumOcc] at occ
        rw [← trees_spots] at trees
        simp only [ite_true]
        cases bad : u.invalid with
        | some e =>
          rw [bad] at roots
          obtain ⟨⟨x,mem,eq⟩,big⟩ := roots
          simp only [spec_ok]
          refine ⟨_,rfl,.inr ⟨?_,big⟩⟩
          rw [roots_spots]
          exact List.mem_map.mpr ⟨x,mem,eq⟩
        | none =>
          rw [bad] at roots
          have limit : (UScalar.cast .U64 core.num.U32.MAX).val = nameLimit - 1 := by decide
          have small : nameLimit - 1 < 2 ^ 64 - 1 := by decide
          have positive : 0 < nameLimit := by decide
          simp only [lift,bind_ok]
          split
          · rename_i many
            have many : nameLimit - 1 < u.occurrences.val := limit ▸ many
            rw [spec_ok]
            exact ⟨_,rfl,.inl (by omega)⟩
          · rename_i few
            have few : ¬ nameLimit - 1 < u.occurrences.val := fun h => few (by
              show (UScalar.cast .U64 core.num.U32.MAX).val < _
              rw [limit]; exact h)
            split
            · rename_i many
              have many : nameLimit - 1 < u.trees.val := limit ▸ many
              rw [spec_ok]
              exact ⟨_,rfl,.inr (by omega)⟩
            · rename_i less
              have less : ¬ nameLimit - 1 < u.trees.val := fun h => less (by
                show (UScalar.cast .U64 core.num.U32.MAX).val < _
                rw [limit]; exact h)
              rw [spec_ok]
              refine ⟨_,rfl,?_,nodes,(distinct_iff p a).mpr ⟨tab.memberOnce,tab.sizeOnce,tab.rankOnce⟩,
                atSpots_of_visited tab numbers.inside (is.mp rfl) (is1.mp rfl) (is2.mp rfl),
                by omega,by omega⟩
              intro r mem
              rw [roots_spots] at mem
              obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
              exact roots x hx

theorem evidence_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (p q : ir.program.Program)
    (a : ir.annotations.Annotations) (same : q.definitions = p.definitions) (exprs : Slice U64)
    (capped : Capped exprs.val (artifactOf p a).exprSizes) :
    evidence host state q a exprs ⦃ r =>
      EndsAt m live prior r.1 r.2
        (Said (artifactOf p a) (EvidenceValid (artifactOf p a))) ⦄ := by
  obtain ⟨⟨r0,s0,v0⟩,first,same0,ended0⟩ := spec_imp_exists
    (reserve_sizes physical here paid a.nodes.len)
  dsimp only at same0
  subst same0
  unfold evidence
  simp only [first,bind_ok,uncurry]
  cases r0 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended0
  | Ok =>
  obtain ⟨ev0,alive0,passed0,_⟩ := EndsAt.opened ended0
  obtain ⟨⟨sizes,valid⟩,scan,scanned⟩ := spec_imp_exists
    (annotations_scan a.nodes (artifactOf p a) rfl)
  simp only [branch_ok,scan,bind_ok,uncurry]
  cases valid with
  | false =>
    obtain ⟨n,get,bad⟩ := scanned
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    exact EndsAt.extend (EndsAt.here alive0 passed0 ⟨n,by simpa using get,by simpa using bad⟩)
  | true =>
  obtain ⟨trees,nodes⟩ := scanned
  dsimp only at alive0 trees
  refine spec_mono (?_ : _ ⦃ r => EndsAt m live (prior ++ ev0) r.1 r.2 _ ⦄)
    fun _ ended => EndsAt.extend ended
  obtain ⟨⟨r1,s1⟩,new1,ended1⟩ := spec_imp_exists
    (targets_new_ends physical alive0 passed0 a.members.len)
  simp only [ite_true,new1,bind_ok,uncurry]
  cases r1 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended1
  | Ok mt =>
  obtain ⟨ev1,alive1,passed1,marks1⟩ := EndsAt.opened ended1
  dsimp only at alive1
  refine spec_mono (?_ : _ ⦃ r => EndsAt m live (prior ++ ev0 ++ ev1) r.1 r.2 _ ⦄)
    fun _ ended => EndsAt.extend ended
  obtain ⟨⟨r2,s2⟩,new2,ended2⟩ := spec_imp_exists
    (targets_new_ends physical alive1 passed1 a.sizes.len)
  simp only [branch_ok,new2,bind_ok,uncurry]
  cases r2 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended2
  | Ok ut =>
  obtain ⟨ev2,alive2,passed2,marks2⟩ := EndsAt.opened ended2
  dsimp only at alive2
  refine spec_mono (?_ : _ ⦃ r => EndsAt m live (prior ++ ev0 ++ ev1 ++ ev2) r.1 r.2 _ ⦄)
    fun _ ended => EndsAt.extend ended
  obtain ⟨⟨r3,s3⟩,new3,ended3⟩ := spec_imp_exists
    (targets_new_ends physical alive2 passed2 a.unit_ranks.len)
  simp only [branch_ok,new3,bind_ok,uncurry]
  cases r3 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended3
  | Ok rt =>
  obtain ⟨ev3,alive3,passed3,marks3⟩ := EndsAt.opened ended3
  dsimp only at alive3
  refine spec_mono (?_ : _ ⦃ r => EndsAt m live (prior ++ ev0 ++ ev1 ++ ev2 ++ ev3) r.1 r.2 _ ⦄)
    fun _ ended => EndsAt.extend ended
  let u0 : Uses := ⟨mt,ut,rt,0#u64,0#u64,none⟩
  obtain ⟨⟨r4,u4,s4⟩,reg4,ended4⟩ := spec_imp_exists
    (register_members_ends physical alive3 passed3 u0 a marks1)
  have reg4 : Uses.register_members host ⟨mt,ut,rt,0#u64,0#u64,none⟩ s3 a = ok (r4,u4,s4) := reg4
  simp only [branch_ok,reg4,bind_ok,uncurry]
  cases r4 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended4
  | Ok b4 =>
  simp only [branch_ok,bind_ok]
  cases b4 with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    exact EndsAt.kept ended4 fun twin distinct => twin ((distinct_iff p a).mp distinct).1
  | true =>
  obtain ⟨ev4,alive4,passed4,once4,t4,eq4,marks4⟩ := EndsAt.opened ended4
  dsimp only at alive4 eq4
  subst eq4
  refine spec_mono
    (?_ : _ ⦃ r => EndsAt m live (prior ++ ev0 ++ ev1 ++ ev2 ++ ev3 ++ ev4) r.1 r.2 _ ⦄)
    fun _ ended => EndsAt.extend ended
  obtain ⟨⟨r5,u5,s5⟩,reg5,ended5⟩ := spec_imp_exists
    (register_units_ends physical alive4 passed4 { u0 with members := t4 } a marks2)
  simp only [ite_true,reg5,bind_ok,uncurry]
  cases r5 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended5
  | Ok b5 =>
  simp only [branch_ok,bind_ok]
  cases b5 with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    exact EndsAt.kept ended5 fun twin distinct => twin ((distinct_iff p a).mp distinct).2.1
  | true =>
  obtain ⟨ev5,alive5,passed5,once5,t5,eq5,marks5⟩ := EndsAt.opened ended5
  dsimp only at alive5 eq5
  subst eq5
  refine spec_mono
    (?_ : _ ⦃ r => EndsAt m live (prior ++ ev0 ++ ev1 ++ ev2 ++ ev3 ++ ev4 ++ ev5) r.1 r.2 _ ⦄)
    fun _ ended => EndsAt.extend ended
  obtain ⟨⟨r6,u6,s6⟩,reg6,ended6⟩ := spec_imp_exists
    (register_ranks_ends physical alive5 passed5 { u0 with members := t4, units := t5 } a marks3)
  simp only [ite_true,reg6,bind_ok,uncurry]
  cases r6 with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended6
  | Ok b6 =>
  simp only [branch_ok,bind_ok]
  cases b6 with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    exact EndsAt.kept ended6 fun twin distinct => twin ((distinct_iff p a).mp distinct).2.2
  | true =>
  obtain ⟨ev6,alive6,passed6,once6,t6,eq6,marks6⟩ := EndsAt.opened ended6
  dsimp only at alive6 eq6
  subst eq6
  have tab : Tables (artifactOf p a) a (alloc.vec.Vec.deref sizes).val exprs.val :=
    ⟨rfl,rfl,by rw [deref_val]; exact trees,capped,once4,once5,once6⟩
  have start : Walk (artifactOf p a) a { u0 with members := t4, units := t5, ranks := t6 } [] := by
    refine ⟨marks4,marks5,marks6,?_,?_,?_,?_⟩
    · simp [u0]
    · simp [u0]
    · simp [u0]
    · simp
  obtain ⟨v,w,walk,walked⟩ := definitions_walk tab q (by rw [same]; rfl) sizes rfl start
  simp only [ite_true,walk,bind_ok,uncurry]
  cases v with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok]
    exact EndsAt.kept ended6 fun _ => walked
  | true =>
  simp only [ite_true]
  refine spec_mono (walk_verdict tab nodes s6 walked) fun r done => ?_
  obtain ⟨o,rfl,said⟩ := done
  exact EndsAt.kept ended6 fun _ => said

end Lemma.Link.Admission
