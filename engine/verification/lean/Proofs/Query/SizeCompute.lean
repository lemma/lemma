module

public import Proofs.Query.SizeGivenAt
public import Proofs.Query.SizeElements
public import Proofs.Query.WorldCompute

/-! The size of what `World::compute` adds at a made place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record
open Lemma.Ir.RecordJoin

variable {C : Caps} {ctx : eval.context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
  {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {wd : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-- What the rules that read other records add to the places read. -/
def ruleLen (C : Caps) : Nat := 7 * C.elems + keyRules C + 10

/-- What `World::compute` adds at a place: programs of at most `e` parts in an expression, `q` paths of
the request, and values of it of at most `t` parts. To this come `metLen` for each place met that the world did
not meet before, and `runLen` for each place more that the rule asks for (`Spends`). -/
def computeLen (C : Caps) (e q t P N W K : Nat) : Nat :=
  namedLen C q t P W K + stepOfLen C e P N + (P + C.insts + 1) + givenRules C + ruleLen C +
    elementRules C (P + C.insts + 1 + ruleLen C) + 1

theorem elementRules_mono {m n : Nat} (h : m ≤ n) : elementRules C m ≤ elementRules C n := by
  unfold elementRules; omega

/-- A call for the place of `id` adds at most `k`, `M` for each place met that the world did not meet before,
of at most `P`, and `J` for each place more that the rule asks for, of at most `q`. -/
def Spends (C : Caps) (ctx : eval.context.Ctx) (P q M J id : Nat) (wd : eval.query.world.World)
    (heap : eval.heap.Heap) (k : Nat) {T : Type} (r : core.result.Result T eval.query.table.Halt)
    (wd' : eval.query.world.World) (heap' : eval.heap.Heap) : Prop :=
  ∃ g d, g ≤ P - wd.met.entries.val.length ∧ askedAt wd id + d ≤ q ∧
    Adds C ctx wd heap (k + g * M + d * J) r wd' heap' ∧
    wd.met.entries.val.length + g ≤ wd'.met.entries.val.length ∧
    ((∀ s, r ≠ .Err (.Stop s)) → askedAt wd id + d ≤ askedAt wd' id)

/-- What holds when a call does not stop, for the error that it passes on. -/
theorem passes {T T' : Type} {h : eval.query.table.Halt} {X : Prop}
    (a : (∀ s, (.Err h : core.result.Result T _) ≠ .Err (.Stop s)) → X)
    (hr : ∀ s, (.Err h : core.result.Result T' _) ≠ .Err (.Stop s)) : X :=
  a fun s e => hr s (by cases e; rfl)

/-- An error of a step of `compute`, with the places met and the places asked for. -/
macro "compute_err" g:term:max hg:term:max d:term:max hd:term:max z:term:max y:term:max m:term:max a:term:max :
    tactic => `(tactic|
  exact post_residual (post_ok.mpr ⟨$g, $d, $hg, $hd, ⟨StopOf.mono $z fun h => h.mono (by omega),
    Fit.mono $y (by omega)⟩, $m, $a⟩))

open plan.occurrences.Direct.Insts in
theorem family_growth (w : eval.query.world.World) (h : eval.heap.Heap)
    (i : Usize) (p : eval.outcome.Place) (r : eval.query.table.Rep) (el : eval.query.world.Elems) :
    Post (eval.query.world.World.add_family Lemma_irEvalStepsApplicationBuffer directIds
      w h i p r el ()) fun x => x.1 = .Ok () ∧ Grew h 1 x.2.1 := by
  unfold eval.query.world.World.add_family
  refine post_bind (post_true _) fun top _ => ?_
  split
  · refine post_bind (eval_query_world_World_rows_given w h p) ?_
    rintro ⟨res,t,⟨⟩⟩ ⟨g,b,eq⟩
    change res = _ at eq
    subst res
    simp only [uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    split
    · exact post_ok.mpr ⟨rfl,g⟩
    rw [direct_insert_id,Std.bind_assoc]
    refine post_bind (post_true _) ?_
    rintro ⟨_,_⟩ _
    simp only [uncurry,bind_ok]
    exact post_ok.mpr ⟨rfl,g⟩
  · exact post_ok.mpr ⟨rfl,(Grew.refl h).mono (by decide)⟩

set_option maxHeartbeats 8000000 in
/-- **`World::compute`** at a made place whose finished places are made. -/
theorem compute_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (K0 : Known nodes c w R E id.val wd heap ps) (hπ : ps[id.val]? = some π)
    (hm : Late.MadeP w c.ann S π) (hM : MadeAll w c.ann S wd ps) (hw : Held C ctx wd heap)
    (price : { n : Nat // runLen { C with insts := askedInstances w₀ c.ann S π } e P N ≤ n }) :
    Post (WorldStorage.directCompute wd heap id) fun r =>
      Spends C ctx P (w₀.asked c.ann S π).ncard (metLen W K) price.val id.val wd heap
        (computeLen C e c.requestPaths t P N W K) r.1 r.2.1 r.2.2 := by
  have hg := hm.1
  have hW := K0.core
  generalize hlen : computeLen C e c.requestPaths t P N W K = len
  unfold computeLen at hlen
  have hrule : ruleLen C = 7 * C.elems + keyRules C + 10 := rfl
  have hq := asked_le hs B hW K0.wf hπ hm fun v hv => (K0.asked v hv).1
  unfold WorldStorage.directCompute
  refine post_bind (P := fun r =>
    Spends C ctx P (w₀.asked c.ann S π).ncard (metLen W K) price.val id.val wd heap
      len r.1 r.2.1 r.2.2.1) ?_ ?_
  swap
  · rintro ⟨r,t,g,⟨⟩⟩ h
    exact post_ok.mpr h
  unfold eval.query.world.World.try_compute
  refine post_bind (post_and (post_spec (world_room_spec hW))
    (eval_query_world_World_room wd heap)) fun r0 hr0 => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err 0 (Nat.zero_le _) 0 hq hr0.2 (Fit.refl hw 0) (Nat.le_refl _) (fun _ => Nat.le_refl _)
  replace hr0 := hr0.1
  refine post_bind (post_spec (placeTable_place_spec hW.table hπ)) ?_
  rintro pi ⟨hpi, -⟩
  have A : At nodes c w R E id.val π pi wd heap ps := ⟨K0, hπ, hg, hpi⟩
  -- `named_by`
  rw [try_named_eq,Std.bind_assoc]
  refine post_bind (post_and (post_spec (named_by_spec hS hrep hδ A hr0.1))
    (named_by_size hS hrep hδ hs B ht A hr0.1 hw)) ?_
  rintro ⟨r1, W1, heap1⟩ ⟨hr1, g, hg0, ⟨e1, z1⟩, m1⟩
  dsimp only [uncurry] at hr1 e1 z1 m1 ⊢
  simp only [bind_ok,uncurry]
  have a1 := post_askedAt hr1
  refine post_branch (fun t1 hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 0 hq e1 z1 m1 (passes a1)
  clear e1
  replace a1 := a1 fun s h => by cases h
  obtain ⟨known, ways⟩ := t1
  obtain ⟨ps1, n1, M1, K1, hknown, -⟩ := hr1
  dsimp only at M1 K1 hknown
  have A1 := A.next M1 K1
  refine post_bind (post_and (post_spec (world_room_spec K1.core))
    (eval_query_world_World_room W1 heap1)) fun r2 hr2 => ?_
  have y1 := z1.size
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 0 hq hr2.2 z1 m1 (fun _ => a1)
  replace hr2 := hr2.1
  -- `step_of`
  rw [WorldStorage.try_step_eq,Std.bind_assoc]
  refine post_bind (post_and (post_spec (step_of_spec hS hrep hδ A1 hr2.1 hknown))
    (step_of_size_priced hS hrep hδ hs B hC he A1 hm (hM.move hW M1) hr2.1 hknown
      (known_met hS hs B hg hknown) z1.caps price)) ?_
  rintro ⟨r3, W2, heap2⟩ ⟨hr3, ⟨d, d1, ⟨e2, z2⟩, d2⟩, l2⟩
  dsimp only [uncurry] at hr3 e2 z2 l2 d2 ⊢
  simp only [bind_ok,uncurry]
  have m2 := m1.trans z2.met
  have hd : askedAt wd id.val + d ≤ (w₀.asked c.ann S π).ncard := by omega
  have a2 := fun h => (Nat.add_le_add_right a1 d).trans (d2 h)
  have z2 := z1.trans z2
  refine post_branch (fun a hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd e2 z2 m2 (passes a2)
  clear e2
  replace a2 := a2 fun s h => by cases h
  have l2 : a.reads.val.length ≤ P + C.insts + 1 := l2
  obtain ⟨ps2, n2, M2', K2, D, sr, hD, hsr, hst⟩ := hr3
  have A2 := A1.next M2' K2
  have y2 := z2.size
  refine post_bind (post_and (post_spec (world_room_spec K2.core))
    (eval_query_world_World_room W2 heap2)) fun r4 hr4 => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd hr4.2 z2 m2 (fun _ => a2)
  replace hr4 := hr4.1
  have hCsize : D.size + 2 ≤ Usize.max := by
    have h1 := repRep_size hD
    have h2 := hr4.1
    have h3 := usize_big
    unfold WorldEnsure.Fit at h2
    omega
  obtain ⟨rep,cp,hrep0⟩ := spec_imp_exists (rep_copy_spec hD hCsize)
  obtain ⟨reads,ns,hreads0⟩ := spec_imp_exists idSet_new_spec
  rw [Lemma.Link.WorldStorage.inputs_eq _ _ cp ns, Std.bind_assoc]
  have l0 := eval_query_table_IdSet_new
  rw [ns, post_ok] at l0
  refine post_bind (post_and (post_spec (insert_ids_spec A2 (qs := alloc.vec.Vec.deref a.reads)
    (by simpa [alloc.vec.Vec.deref] using hsr) (PlacesOf.empty hreads0)))
    (eval_query_world_World_insert_ids z2.caps (alloc.vec.Vec.deref a.reads) reads)) ?_
  rintro ⟨r5, W3, reads1, ⟨⟩⟩ ⟨hr5, ⟨e3, z3⟩, l3⟩
  dsimp only [uncurry] at hr5 e3 z3 l3 ⊢
  rw [Lemma.Proofs.deref_val] at e3 z3 l3
  rw [l0, List.length_nil] at l3
  have m3 := m2.trans z3.met
  have a3 := fun h => a2.trans (post_askedAt hr5 h)
  have z3 := z2.trans z3
  cases r5 <;> simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  swap
  · compute_err g hg0 d hd e3 z3 m3 (passes a3)
  clear e3
  replace a3 := a3 fun s h => by cases h
  obtain ⟨ps3, n3, M3', K3, hreads1⟩ := hr5
  have A3 := A2.next M3' K3
  have y3 := z3.size
  -- `given_rules`
  refine post_bind (post_and (post_spec (given_rules_spec hS hrep hδ A3 hr4.1 hD hst
    ⟨D, hrep0, ARep.Same.refl _⟩
    (el := { elems := reads, families := reads }) (T0 := fun _ => False) (F := fun _ => False)
    ⟨ThunksOf.empty hreads0, PlacesOf.empty hreads0⟩))
    (given_rules_size hS hrep hδ hs B hC A3 hm hr4.1 hD hst ⟨D, hrep0, ARep.Same.refl _⟩
    (el := { elems := reads, families := reads }) (T0 := fun _ => False) (F := fun _ => False)
    ⟨ThunksOf.empty hreads0, PlacesOf.empty hreads0⟩ z3.caps)) ?_
  rintro ⟨r6, W4, heap3, rep1, el, ⟨⟩⟩ ⟨hr6, e4, z4⟩
  dsimp only [uncurry] at hr6 e4 z4 ⊢
  have m4 := m3.trans z4.met
  have a4 := fun h => a3.trans (post_askedAt hr6 h)
  have z4 := z3.trans z4
  refine post_branch (fun global hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd e4 z4 m4 (passes a4)
  clear e4
  replace a4 := a4 fun s h => by cases h
  obtain ⟨ps4, n4, M4', K4, -, hrep1, hel, -⟩ := hr6
  have A4 := A3.next M4' K4
  have hreads4 := hreads1.mono M4'.step.places
  have y4 := z4.size
  refine post_bind (post_and (post_spec (world_room_spec K4.core))
    (eval_query_world_World_room _ _)) fun r7 hr7 => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd hr7.2 z4 m4 (fun _ => a4)
  replace hr7 := hr7.1
  -- `element_rules`
  refine post_bind (post_and (post_spec (element_rules_spec hS A4 hr7.1 hrep1 hreads4))
    (eval_query_world_World_element_rules z4.caps pi rep1 reads1)) ?_
  rintro ⟨r8, W5, heap4, rep2, reads2, ⟨⟩⟩ ⟨⟨hh4, hr8⟩, ⟨e5, z5⟩, l5⟩
  dsimp only [uncurry] at hh4 hr8 e5 z5 l5 ⊢
  subst hh4
  have m5 := m4.trans z5.met
  have a5 := fun h => a4.trans (post_askedAt hr8 h)
  have z5 := z4.trans z5
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd e5 z5 m5 (passes a5)
  clear e5
  replace a5 := a5 fun s h => by cases h
  obtain ⟨ps5, n5, M5', K5, hrep2, hreads2, hu1, hu2⟩ := hr8
  have A5 := A4.next M5' K5
  have y5 := z5.size
  -- `pick_rules`
  refine post_bind (post_and (post_spec (pick_rules_spec hS A5 hr7.1 hrep2 hreads2))
    (eval_query_world_World_pick_rules z5.caps pi rep2 reads2)) ?_
  rintro ⟨r9, W6, heap5, rep3, reads3, ⟨⟩⟩ ⟨⟨hh5, hr9⟩, ⟨e6, z6⟩, l6⟩
  dsimp only [uncurry] at hh5 hr9 e6 z6 l6 ⊢
  subst hh5
  have m6 := m5.trans z6.met
  have a6 := fun h => a5.trans (post_askedAt hr9 h)
  have z6 := z5.trans z6
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd e6 z6 m6 (passes a6)
  clear e6
  replace a6 := a6 fun s h => by cases h
  obtain ⟨ps6, n6, M6', K6, hrep3, hreads3, hu3, hu4⟩ := hr9
  have A6 := A5.next M6' K6
  have y6 := z6.size
  -- `body_rules`
  refine post_bind (post_and (post_spec (body_rules_spec hS A6 hr7.1 hrep3 hreads3
    (hel.mono (heapExtends_refl _) (M5'.step.places.trans M6'.step.places))))
    (eval_query_world_World_body_rules z6.caps pi rep3 reads3 el)) ?_
  rintro ⟨r10, W7, heap6, rep4, reads4, el1, ⟨⟩⟩ ⟨hr10, ⟨e7, z7⟩, l7⟩
  dsimp only [uncurry] at hr10 e7 z7 l7 ⊢
  have m7 := m6.trans z7.met
  have a7 := fun h => a6.trans (post_askedAt hr10 h)
  have z7 := z6.trans z7
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd e7 z7 m7 (passes a7)
  clear e7
  replace a7 := a7 fun s h => by cases h
  obtain ⟨ps7, n7, M7', K7, hfit7, hrep4, hreads5, hel1, hu5, hu6⟩ := hr10
  have A7 := A6.next M7' K7
  have y7 := z7.size
  -- `key_rules`
  refine post_bind (post_and (post_spec (key_rules_spec hS A7 hfit7 hreads5))
    (eval_query_world_World_key_rules z7.caps pi reads4)) ?_
  rintro ⟨r11, W8, heap7, reads6, ⟨⟩⟩ ⟨hr11, ⟨e8, z8⟩, l8⟩
  dsimp only [uncurry] at hr11 e8 z8 l8 ⊢
  have m8 := m7.trans z8.met
  have a8 := fun h => a7.trans (post_askedAt hr11 h)
  have z8 := z7.trans z8
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd e8 z8 m8 (passes a8)
  clear e8
  replace a8 := a8 fun s h => by cases h
  obtain ⟨ps8, n8, M8', K8, hreads7, hu7, hu8⟩ := hr11
  have A8 := A7.next M8' K8
  have y8 := z8.size
  refine post_bind (post_and (post_spec (world_room_spec K8.core))
    (eval_query_world_World_room _ _)) fun r12 hr12 => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd hr12.2 z8 m8 (fun _ => a8)
  replace hr12 := hr12.1
  have hU : UsesL w R π := ⟨hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩
  have hex := compute_rep_exact hS hg hst hU K8.table
  have hcap : RepCap C heap7.cells.val rep4 := by
    unfold RepCap
    rw [hC.lists, ← hC.len, ← hC.insts]
    exact exact_caps hS.fam hs B K8.wf hm hex (hrep4.mono M8'.step.heap)
  -- `elements`
  have l8 : reads6.items.val.length ≤ P + C.insts + 1 + ruleLen C := by
    omega
  have l9 := elementRules_mono (C := C) l8
  have hrdR : PlacesOf ps8 reads6 (· ∈ sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++
      Record.keyReads w R π) :=
    hreads7.congr fun σ => by
      first
      | (simp only [List.mem_append, or_assoc]; done)
      | (simp only [List.mem_append]; tauto)
  obtain ⟨shared,call,share⟩ := spec_imp_exists (share_spec A8 rep4 hrdR)
  rw [call,bind_ok]
  cases shared
  case true =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,plain,_⟩ := share rfl
    have nt : rep4.is_top = ok false := by rw [plain]; rfl
    simp only [↓reduceIte,eval.query.world.World.add_family,nt,bind_ok,uncurry,
      Bool.false_eq_true]
    refine post_bind (eval_query_world_World_room W8 heap7) fun result cap => ?_
    refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
    · exact post_ok.mpr ⟨g,d,hg0,hd,⟨trivial,z8.mono (by omega)⟩,m8,fun _ => a8⟩
    · compute_err g hg0 d hd cap z8 m8 (fun _ => a8)
  simp only [Bool.false_eq_true,↓reduceIte]
  refine post_bind (post_and (post_spec (elements_spec hS A8 hr12.1 (hrep4.mono M8'.step.heap) hex hrdR
      (fun ρ hρ => stepReads_may hS hg hst hU hρ) hu4 (hel1.mono M8'.step.heap M8'.step.places)))
    (eval_query_world_World_elements z8.caps pi rep4 hcap reads6 el1)) ?_
  rintro ⟨r13, W9, heap8, el2, ⟨⟩⟩ ⟨hr13, e9, z9⟩
  dsimp only [uncurry] at hr13 e9 z9 ⊢
  have m9 := m8.trans z9.met
  have a9 := fun h => a8.trans (post_askedAt hr13 h)
  have z9 := z8.trans (z9.mono l9)
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · compute_err g hg0 d hd e9 z9 m9 (passes a9)
  clear e9 l9 l8 l7 l6 l5 l3 K8 K7 K6 K5 K4 K3 K2 K1 M1 M2' M3' M4' M5' M6' M7' M8' A A1 A2 A3 A4 A5 A6 A7 A8
  have y9 := z9.size
  have z10 := z9.caps
  replace a9 := a9 fun s h => by cases h
  refine post_mono (P := fun r => Adds C ctx wd heap (len + g * metLen W K + d * price.val) r.1 r.2.1 r.2.2.1 ∧
    r.2.1 = W9) ?_ fun r h => ⟨g, d, hg0, hd, h.1, h.2 ▸ m9, fun _ => h.2 ▸ a9⟩
  generalize g * metLen W K = G at *
  generalize d * price.val = D at *
  refine post_bind (family_growth W9 heap8 id pi rep4 el2) ?_
  rintro ⟨res,h,el,⟨⟩⟩ ⟨eq,growth⟩
  change res = _ at eq
  subst res
  change Grew heap8 1 h at growth
  have final : Fit C ctx wd heap (len + G + D) W9 h :=
    ⟨Held.mono growth.cells z10, z9.cells.trans growth.cells, by
      have hh := growth.size
      unfold held at y9 ⊢
      omega, z9.met, z9.globals⟩
  simp only [uncurry,bind_ok]
  refine post_bind (eval_query_world_World_room W9 h) fun result cap => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  · exact post_ok.mpr ⟨⟨trivial,final⟩,rfl⟩
  · exact post_residual (post_ok.mpr ⟨⟨StopOf.mono cap fun h => h.mono final.size,final⟩,rfl⟩)

/-! Uniform specializations preserve the existing bounds and callers. -/

theorem compute_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (K0 : Known nodes c w R E id.val wd heap ps) (hπ : ps[id.val]? = some π)
    (hm : Late.MadeP w c.ann S π) (hM : MadeAll w c.ann S wd ps) (hw : Held C ctx wd heap) :
    Post (WorldStorage.directCompute wd heap id) fun r =>
      Spends C ctx P (w₀.asked c.ann S π).ncard (metLen W K) (runLen C e P N) id.val wd heap
        (computeLen C e c.requestPaths t P N W K) r.1 r.2.1 r.2.2 :=
  compute_size_priced hS hrep hδ hs B hC he ht K0 hπ hm hM hw
    ⟨runLen C e P N, asked_runLen hC B e π⟩

end Lemma.Size
