module
public import Proofs.Query.RoomLedgerBody

/-! The room of `compute`, route B, layer 4 (rd-run-10): **`force_rep`, `by_elements`,
`element_rules` and `pick_rules` in the ledger** (`force_rep_L`, `by_elements_L`,
`element_rules_L`, `pick_rules_L`). These functions intern no cell of their own: `force_rep` reads
a ready thunk (`Rep::of_outcome` takes the heap by reference) or the rep of a pending one
(`World::rep`, whose cells are the renamer's, counted by its memo), `by_elements` joins reps
(`Rep::join` takes no heap) and gives ids (`World::id`, places of the universe), `element_rules`
reads the binder (`is_element`, `frame_binder`, `pending_place` take the heap by reference) and
recalls the list place, `pick_rules` recalls the list place. So the objects of the runs at the place
are untouched (no `wl_run`), and the ledger holds after them by `rep_L`, `recall_L` and `id_L`
alone, for the places they read in the universe of the places (`U.places`). The room is
`8 * S + 2 ≤ Usize.max` (two sets of outcomes joined, `repSize_le`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## `force_rep` -/

/-- **`World::force_rep` in the ledger** (`force_rep_R` with `rep_L`): what forcing the thunk may
give and the place it read, or the place of a pending thunk that is not finished; the place of a
pending thunk is a place of the universe. -/
theorem force_rep_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hU : ∀ x Ψ, τ = .pending x Ψ → (⟨Ψ, x⟩ : Place) ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.force_rep W heap t ⦃ q =>
      (P.queryRoom A N ≤ roomCap → ∀ C, BufferFunding C → ForceWork C W heap t q) ∧
      CellsSmall q.2.2 ∧ ∃ ps',
      ReadSlots nodes W.ctx w wid T (fun q => pendingPlace τ = some q) ps ps' ∧
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' ∧
      (∀ r po, q.1 = .Ok (r, po) →
        RepRep nodes q.2.2 r (forceRep (recOf nodes q.2.1 q.2.2 ps') τ) ∧
        ForcedAt nodes q.2.1 q.2.2 ps' τ po) ∧
      (∀ e, q.1 = .Err e → ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes q.2.2 e ⟨Ψ, x⟩ ∧
        Unfin q.2.1 ps' ⟨Ψ, x⟩) ⦄ := by
  unfold eval.query.world.World.force_rep
  cases ht with
  | @ready _ v x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    refine spec_bind (with_call (rep_of_outcome_spec hw (OutcomeRep.val hv))) ?_
    rintro r ⟨make,hr⟩
    refine (spec_ok _).mpr ⟨fun plan C fund =>
      .ready hc make (fund.ready (givenCounts hf h hw plan).1 hr make),
      hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw (h.rep), h,
      fun r' po e => ?_, fun e he => ?_⟩
    · injection e with e
      injection e with e1 e2
      subst e1 e2
      refine ⟨?_, fun _ _ => rfl, fun _ _ e => (nomatch e)⟩
      show RepRep nodes heap r (RecordJoin.ofOutcome (.val x))
      rw [← QuerySearch.aRep_ofOutcome_eq]; exact hr
    · cases he
  | @pending _ e f x Φ hc he hf' =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Φ, x⟩ := ⟨hf', he⟩
    step with with_call (rep_source_L E h64 hf hwe hw hcs h hp (hU x Φ rfl) hroom) as
      ⟨r, W1, heap1, repCall, source, hcs1, ps1, recalled, hst, hmem, hl, hok, herr, _⟩
    have growth := recalled.readSlots (S := fun q => pendingPlace (.pending x Φ) = some q) rfl
      hst.ctx hst.wf hl.rep hl.choose_spec.fams
    cases r with
    | Ok v =>
      rw [branch_ok', bind_ok]
      obtain ⟨a, hra, haF⟩ := hok v rfl
      have hnd : ps1.Nodup := hst.1.rep.table.2.1
      have hrec : recOf nodes W1 heap1 ps1 ⟨Φ, x⟩ = a := recOf_eq hnd haF
      refine (spec_ok _).mpr ⟨fun plan C fund => by
        obtain ⟨rc,call,eq,child⟩ := source v rfl
        exact .hit hc ⟨repCall,rc,call,eq,fund.copy (child plan)⟩,
        hcs1, ps1, growth, hst, hl, fun r' po e' => ?_, fun e' he' => ?_⟩
      · injection e' with e'
        injection e' with e1 e2
        subst e1 e2
        refine ⟨?_, fun _ e => (nomatch e), fun x' Ψ' e => ?_⟩
        · show RepRep nodes heap1 v (recOf nodes W1 heap1 ps1 ⟨Φ, x⟩).rep
          rw [hrec]; exact hra
        · cases e
          exact ⟨_, rfl, placeRep_mono (nodesMono_refl nodes) hst.1.ext hp, a, haF⟩
      · cases he'
    | Err e' =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok]
      refine (spec_ok _).mpr ⟨fun _ _ _ => .miss hc repCall,
        hcs1, ps1, growth, hst, hl, fun r' po e'' => (nomatch e''),
        fun e'' he'' => ?_⟩
      injection he'' with he''
      subst he''
      obtain ⟨rfl, hu⟩ := herr e' rfl
      exact ⟨x, Φ, rfl, placeRep_mono (nodesMono_refl nodes) hst.1.ext hp, hu⟩

/-! ## `by_elements` -/

/-- The invariant of the loop of `by_elements` in the ledger: `ByInv` with the world ledger in place
of the bound on the load, and the heap small. -/
abbrev ByInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (list : eval.query.table.Record) (rep0 : eval.query.table.Rep) (reads0 : eval.query.table.IdSet)
    (ts : List Thunk) (A0 : ARep) (S0 : Place → Prop)
    (x : WTup (eval.heap.Heap × eval.query.table.Rep × eval.query.table.IdSet × Usize)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (rep : eval.query.table.Rep) (reads : eval.query.table.IdSet) (i : Usize),
    x = tup W (heap, rep, reads, i) ∧ i.val ≤ ts.length ∧
    RuleBudget P A N reads0 (fun C => ByPrefix C list W0 heap0 rep0 reads0 i.val W heap rep reads) ∧
    ReadSlots nodes W0.ctx w wid T (· ∈ pendingPlaces ts) ps0 ps ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 W heap ps ∧ CellsSmall heap ∧
    WL nodes P A N U heapB w wid T rs W heap ps ∧
    (∃ C, RepRep nodes heap rep C ∧
      ARep.Same C (joinForced (recOf nodes W heap ps) (ts.take i.val) A0)) ∧
    (∀ σ ∈ pendingPlaces (ts.take i.val), ∃ a, FinRec nodes W heap ps σ a) ∧
    PlacesOf ps reads (fun σ => S0 σ ∨ σ ∈ pendingPlaces (ts.take i.val))

/-- **What `by_elements` gives in the ledger**: `ByPost` with the world ledger in place of the
bound on the load, and the heap small. -/
def ByPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (list : eval.query.table.Record) (rep0 : eval.query.table.Rep) (reads0 : eval.query.table.IdSet)
    (ts : List Thunk) (A0 : ARep) (S0 : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet) : Prop :=
  RuleBudget P A N reads0 (fun C => ByWork C list W0 heap0 rep0 reads0 q) ∧
  CellsSmall q.2.2.1 ∧ ∃ ps', ReadSlots nodes W0.ctx w wid T (· ∈ pendingPlaces ts) ps0 ps' ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T rs q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () →
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧
        ARep.Same C (joinForced (recOf nodes q.2.1 q.2.2.1 ps') ts A0)) ∧
      (∀ σ ∈ pendingPlaces ts, ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      PlacesOf ps' q.2.2.2.2 (fun σ => S0 σ ∨ σ ∈ pendingPlaces ts)) ∧
    (∀ e, q.1 = .Err e → (∃ C S, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ PlacesOf ps' q.2.2.2.2 S) ∧
      ∃ σ ∈ pendingPlaces ts, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ)

set_option maxHeartbeats 600000 in
/-- **The loop of `by_elements` in the ledger.** -/
theorem by_elements_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (h0 : WL nodes P A N U heapB w wid T rs W0 heap0 ps0)
    (list : eval.query.table.Record) {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes heap0 i t) (list.elems.items.val.map (·.val)) ts)
    (hU : ∀ σ ∈ pendingPlaces ts, σ ∈ U.places)
    {rep0 : eval.query.table.Rep} {A0 : ARep} (hA0 : RepRep nodes heap0 rep0 A0)
    {reads0 : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps0 reads0 S0)
    (hroom : 8 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.by_elements_loop W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 list rep0 reads0 0#usize
      ⦃ ByPostL nodes P A N U heapB w wid T rs W0 heap0 ps0 list rep0 reads0 ts A0 S0 ⦄ := by
  have hlen : list.elems.items.val.length = ts.length := by
    have := hts.length_eq; simpa using this
  have hmax := alloc.vec.Vec.len_ineq list.elems.items
  have h0rep : WorldRep nodes heap0 W0 w wid ps0 T := h0.rep
  unfold eval.query.world.World.by_elements_loop
  apply loop.spec_decr_nat
    (measure := fun q => ts.length + 1 - (wx q).2.2.2.val)
    (inv := ByInvL nodes P A N U heapB w wid T rs W0 heap0 ps0 list rep0 reads0 ts A0 S0)
  · rintro x ⟨W1, heap1, ps1, rep1, reads1, i, rfl, hi, trace, prior, hS1, hcs1, hl1, ⟨C1, hC1, hC1s⟩, hfin1,
      hrd1⟩
    dsimp only [tup]
    unfold eval.query.world.World.by_elements_loop.body
    by_cases hlt : i < alloc.vec.Vec.len list.elems.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < ts.length := by
        have : i.val < list.elems.items.val.length := by simpa using hlt
        omega
      obtain ⟨t, τ, ht, hτ, htτ⟩ := forall₂_getElem?_both hts (i := i.val)
        (by rw [List.length_map]; omega)
      simp only [List.getElem?_map] at ht
      obtain ⟨u, hu, rfl⟩ : ∃ u, list.elems.items.val[i.val]? = some u ∧ u.val = t := by
        cases e : list.elems.items.val[i.val]? with
        | none => rw [e] at ht; cases ht
        | some u => rw [e] at ht; cases ht; exact ⟨u, rfl, rfl⟩
      rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr hu, bind_ok]
      have hτ1 : ThunkRep nodes heap1 u.val τ := heapExtends_thunk hS1.1.ext htτ
      have hUτ : ∀ x Ψ, τ = .pending x Ψ → (⟨Ψ, x⟩ : Place) ∈ U.places := by
        rintro x Ψ rfl
        refine hU _ ?_
        simp only [pendingPlaces, List.mem_filterMap]
        exact ⟨_, List.mem_of_getElem? hτ, rfl⟩
      step with with_call (force_rep_L E h64 hf hwe hS1.1.wf hcs1 hl1 hτ1 hUτ (by omega)) as
        ⟨r2, W2, heap2, forceCall, made, hcs2, ps2, forced, hS2, hl2, hok, herr⟩
      have turn := forced.map (R := (· ∈ pendingPlaces ts))
        (fun _ eq => List.mem_filterMap.mpr ⟨τ,List.mem_of_getElem? hτ,eq⟩)
      have covered := prior.trans (hS1.ctx ▸ turn)
      have hext : HeapExtends heap1 heap2 := hS2.1.ext
      have hL2 := wl_load hl2 hS2.1.wf hf
      unfold wlR at hL2
      cases r2 with
      | Ok val =>
        obtain ⟨r3, po⟩ := val
        obtain ⟨hr3, hpo⟩ := hok r3 po rfl
        rw [branch_ok', bind_ok]
        dsimp only
        have hC1' : RepRep nodes heap2 rep1 C1 := repRep_mono hext hC1
        have hsz1 := repSize_le hC1'
        have hsz2 := repSize_le hr3
        have hroomJ : C1.size + (forceRep (recOf nodes W2 heap2 ps2) τ).size + 2 ≤ Usize.max := by
          omega
        refine spec_bind (with_call (rep_join_spec eqvV (eqvV_iff hS2.1.wf) hC1' hr3 hroomJ)) ?_
        intro rep2 ⟨joined, C2, hC2, hC2s⟩
        have combine (plan : P.queryRoom A N ≤ roomCap) (B) (fund : BufferFunding B) :
            RuleJoin B rep1 r3 rep2 :=
          ⟨joined,fund.join (givenCounts hf hl2 hS2.wf plan).1 hC1' hr3 hC2 joined⟩
        have hagree : ∀ σ ∈ pendingPlaces (ts.take i.val),
            recOf nodes W1 heap1 ps1 σ = recOf nodes W2 heap2 ps2 σ := by
          intro σ hσ
          obtain ⟨a, ha⟩ := hfin1 σ hσ
          exact ((recOf_stable hS2.keepsR hext hS2.1.pre hS1.1.rep.table.2.1
            hS2.1.rep.table.2.1 ha).2).symm
        have hfin2 : ∀ σ ∈ pendingPlaces (ts.take i.val), ∃ a, FinRec nodes W2 heap2 ps2 σ a :=
          fun σ hσ => by
            obtain ⟨a, ha⟩ := hfin1 σ hσ
            exact ⟨a, (recOf_stable hS2.keepsR hext hS2.1.pre hS1.1.rep.table.2.1
              hS2.1.rep.table.2.1 ha).1⟩
        have htake := take_succ_of hτ
        have hJ : ARep.Same C2 (joinForced (recOf nodes W2 heap2 ps2) (ts.take (i.val + 1)) A0) := by
          rw [htake, joinForced_snoc, ← joinForced_congr _ _ hagree]
          exact ARep.Same.trans' hC2s (ARep.Same.join' eqvV hC1s (ARep.Same.refl _))
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        cases po with
        | none =>
          have hτr : ∀ x Ψ, τ ≠ .pending x Ψ := fun x Ψ e => by
            obtain ⟨p, hp, -⟩ := hpo.2 x Ψ e; cases hp
          have hpp : pendingPlaces (ts.take (i.val + 1)) = pendingPlaces (ts.take i.val) := by
            rw [htake, pendingPlaces_snoc]
            cases τ with
            | ready v => simp [pendingPlace]
            | pending x Ψ => exact absurd rfl (hτr x Ψ)
          simp only [bind_ok]
          show (do
            let i7 ← i + 1#usize
            ok (cont (tup W2 (heap2, rep2, reads1, i7)))) ⦃ _ ⦄
          rw [hi2, bind_ok, spec_ok]
          refine ⟨⟨W2, heap2, ps2, rep2, reads1, i2, rfl, by omega, ?_, covered, hS1.trans hS2,
            hcs2, hl2, ⟨C2, hC2, by rw [hi2']; exact hJ⟩,
            by rw [hi2', hpp]; exact hfin2, ?_⟩, ?_⟩
          · intro plan B fund initial
            rw [hi2']
            have prev := trace plan B fund initial
            exact .next prev hu forceCall (made plan B fund) (combine plan B fund) rfl prev.stored
          · rw [hi2', hpp]; exact placesOf_mono hS2.1.pre hrd1
          · show ts.length + 1 - i2.val < ts.length + 1 - i.val
            omega
        | some p2 =>
          obtain ⟨x, Ψ, rfl⟩ : ∃ x Ψ, τ = .pending x Ψ := by
            cases τ with
            | ready v => cases hpo.1 v rfl
            | pending x Ψ => exact ⟨x, Ψ, rfl⟩
          obtain ⟨p, hp, hpr, a, ha⟩ := hpo.2 x Ψ rfl
          cases hp
          have hpp : pendingPlaces (ts.take (i.val + 1)) =
              pendingPlaces (ts.take i.val) ++ [⟨Ψ, x⟩] := by
            rw [htake, pendingPlaces_snoc]; rfl
          dsimp only
          step with with_call (id_hit_L hf hwe hS2.1.wf hl2 hpr (hUτ x Ψ rfl) (by omega)) as
            ⟨r7, lookup, ps3, hit, hS3, hid3, hl3⟩
          obtain ⟨j,atJ,_⟩ := finRec_fin ha
          have same : ps3 = ps2 := hit (List.mem_of_getElem? atJ)
          obtain ⟨i7, W3⟩ := r7
          dsimp only at hS3 hid3 hl3 ⊢
          have hL3 := wl_load hl3 hS2.1.wf hf
          unfold wlR at hL3
          have hrd2 := placesOf_mono (hS2.1.pre.trans hS3.1.pre) hrd1
          have hins : (do
              let (_, reads2) ← eval.query.table.IdSet.insert reads1 i7
              ok (W3, reads2) : Result _) ⦃ r => (∃ flag, reads1.insert i7 = ok (flag,r.2)) ∧ r.1 = W3 ∧
                PlacesOf ps3 r.2 (fun ρ => (S0 ρ ∨ ρ ∈ pendingPlaces (ts.take i.val)) ∨
                  ρ = ⟨Ψ, x⟩) ⦄ :=
            spec_bind (with_call (placesOf_insert hrd2 hid3 (by omega))) fun r h =>
              (spec_ok _).mpr ⟨⟨r.1,h.1⟩,rfl,h.2⟩
          show (do
            let (self1, reads1) ← (do
              let (_, reads2) ← eval.query.table.IdSet.insert reads1 i7
              ok (W3, reads2) : Result _)
            let i7 ← i + 1#usize
            ok (cont (tup self1 (heap2, rep2, reads1, i7)))) ⦃ _ ⦄
          refine spec_bind hins ?_
          rintro ⟨W3', reads2⟩ ⟨⟨flag,inserted⟩,e3, hrd3⟩
          dsimp only at e3 hrd3
          subst W3'
          show (do
            let i7 ← i + 1#usize
            ok (cont (tup W3 (heap2, rep2, reads2, i7)))) ⦃ _ ⦄
          rw [hi2, bind_ok, spec_ok]
          have hagree3 : ∀ σ ∈ pendingPlaces (ts.take (i.val + 1)),
              recOf nodes W2 heap2 ps2 σ = recOf nodes W3 heap2 ps3 σ := by
            intro σ hσ
            have hF2 : ∃ a, FinRec nodes W2 heap2 ps2 σ a := by
              rw [hpp] at hσ
              rcases List.mem_append.mp hσ with hσ | hσ
              · exact hfin2 σ hσ
              · simp only [List.mem_singleton] at hσ; subst hσ; exact ⟨a, ha⟩
            obtain ⟨a', ha'⟩ := hF2
            exact ((recOf_stable hS3.keepsR (heapExtends_refl _) hS3.1.pre
              hS2.1.rep.table.2.1 hS3.1.rep.table.2.1 ha').2).symm
          refine ⟨⟨W3, heap2, ps3, rep2, reads2, i2, rfl, by omega, ?_, (by rw [same]; exact covered), (hS1.trans hS2).trans hS3,
            hcs2, hl3, ⟨C2, hC2, ?_⟩, fun σ hσ => ?_, ?_⟩, ?_⟩
          · intro plan B fund initial
            rw [hi2']
            have prev := trace plan B fund initial
            exact .next prev hu forceCall (made plan B fund) (combine plan B fund)
              ⟨i7,flag,lookup,inserted⟩
              (fund.insert prev.stored inserted hrd3 (givenCounts hf hl3 hS3.wf plan).2)
          · rw [hi2', ← joinForced_congr _ _ hagree3]; exact hJ
          · rw [hi2'] at hσ
            rw [hpp] at hσ
            have hF2 : ∃ a, FinRec nodes W2 heap2 ps2 σ a := by
              rcases List.mem_append.mp hσ with hσ | hσ
              · exact hfin2 σ hσ
              · simp only [List.mem_singleton] at hσ; subst hσ; exact ⟨a, ha⟩
            obtain ⟨a', ha'⟩ := hF2
            exact ⟨a', (recOf_stable hS3.keepsR (heapExtends_refl _) hS3.1.pre
              hS2.1.rep.table.2.1 hS3.1.rep.table.2.1 ha').1⟩
          · rw [hi2', hpp]
            refine (show PlacesOf ps3 reads2 _ from hrd3).imp fun xs hxs => ⟨hxs.1, hxs.2.1,
              fun σ => ?_⟩
            rw [← hxs.2.2 σ]
            simp only [List.mem_append, List.mem_singleton]
            exact or_assoc.symm
          · show ts.length + 1 - i2.val < ts.length + 1 - i.val
            omega
      | Err e =>
        obtain ⟨x, Ψ, rfl, hpe, unfinished⟩ := herr e rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨fun plan B fund initial => .miss (trace plan B fund initial) hu forceCall (made plan B fund),
          hcs2, ps2, covered, hS1.trans hS2, hl2, fun h => (nomatch h), fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        refine ⟨⟨_,_,repRep_mono hS2.1.ext hC1,placesOf_mono hS2.1.pre hrd1⟩,⟨Ψ, x⟩, ?_, hpe, unfinished⟩
        have hm : Thunk.pending x Ψ ∈ ts := List.mem_of_getElem? hτ
        simp only [pendingPlaces, List.mem_filterMap]
        exact ⟨_, hm, rfl⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = ts.length := by
        have : ¬ i.val < list.elems.items.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hC1s hfin1 hrd1
      exact ⟨fun plan B fund initial => .done (by rw [hlen, ← hie]; exact trace plan B fund initial),
        hcs1, ps1, prior, hS1, hl1, fun _ => ⟨⟨C1, hC1, hC1s⟩, hfin1, hrd1⟩, fun e he => (nomatch he)⟩
  · refine ⟨W0, heap0, ps0, rep0, reads0, 0#usize, rfl, by simp, (fun _ _ _ initial => .start initial),
      (fun _ mem => .inl mem), ReadStep.refl hw0 h0rep, hcs0, h0,
      ⟨A0, hA0, by simpa [joinForced] using ARep.Same.refl A0⟩, by simp [pendingPlaces], ?_⟩
    simpa [pendingPlaces] using hS0

/-- **`World::by_elements` in the ledger.** -/
theorem by_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WL nodes P A N U heapB w wid T rs W heap ps)
    (list : eval.query.table.Record) {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes heap i t) (list.elems.items.val.map (·.val)) ts)
    (hU : ∀ σ ∈ pendingPlaces ts, σ ∈ U.places)
    {rep : eval.query.table.Rep} {A0 : ARep} (hA : RepRep nodes heap rep A0)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS : PlacesOf ps reads S0)
    (hroom : 8 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.by_elements W heap list rep reads
      ⦃ ByPostL nodes P A N U heapB w wid T rs W heap ps list rep reads ts A0 S0 ⦄ := by
  unfold eval.query.world.World.by_elements
  exact by_elements_loop_L E h64 hf hwe hw hcs h list hts hU hA hS hroom

/-! ## `element_rules` and `pick_rules` -/

/-- **What a rule function of `compute` gives in the ledger**: `RulePost` with the world ledger in
place of the bound on the load, and the heap small. -/
def RulePostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (F : (Place → ARec) → ARep) (Rd Fin : (Place → ARec) → List Place) (S0 : Place → Prop)
    (Er : (Place → ARec) → Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps', ReadSlots nodes W0.ctx w wid T (Er (recOf nodes q.2.1 q.2.2.1 ps')) ps0 ps' ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T rs q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () →
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ ARep.Same C (F (recOf nodes q.2.1 q.2.2.1 ps'))) ∧
      (∀ σ ∈ Fin (recOf nodes q.2.1 q.2.2.1 ps'), ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      PlacesOf ps' q.2.2.2.2 (fun σ => S0 σ ∨ σ ∈ Rd (recOf nodes q.2.1 q.2.2.1 ps'))) ∧
    (∀ e, q.1 = .Err e → (∃ C S, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ PlacesOf ps' q.2.2.2.2 S) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      Er (recOf nodes q.2.1 q.2.2.1 ps') σ)

/-- **The places `element_rules` gives ids to or recalls at `π`**: the list place of an element
binder bound to a pending thunk, and the places of the pending elements of every exact record of
it (`by_elements`). -/
def ElemTouch (w : World) (π σ : Place) : Prop :=
  elemList? π = some σ ∨
    ∃ lp a, elemList? π = some lp ∧ ARec.Rep w lp a ∧ σ ∈ pendingPlaces a.elems

/-- **`element_rules` in the ledger** (`element_rules_R` without a bound on the load): `elementRep`,
the reads `elemReads`, the list place and the places of its pending elements finished; on `Err`,
the list place or the place of one of its pending elements, not finished. -/
theorem element_rules_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WL nodes P A N U heapB w wid T rs W heap ps) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {rep : eval.query.table.Rep} {A0 : ARep}
    (hA : RepRep nodes heap rep A0) {reads : eval.query.table.IdSet} {S0 : Place → Prop}
    (hS : PlacesOf ps reads S0) (hU : ∀ σ, ElemTouch w π σ → σ ∈ U.places)
    (hroom : 8 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.element_rules W heap p rep reads ⦃ q => RuleBudget P A N reads (fun C => ElementWork C W heap p rep reads q) ∧
      RulePostL nodes P A N U heapB w wid T
      rs W heap ps (fun R => elementRep R π A0) (fun R => elemReads R π)
      (fun R => (elemList? π).toList ++ elemReads R π) S0
      (fun R σ => elemList? π = some σ ∨ σ ∈ elemReads R π) q ⦄ := by
  have h0rep : WorldRep nodes heap W w wid ps T := h.rep
  have hL0 := wl_load h hw hf
  unfold wlR at hL0
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.World.element_rules
  step with with_call (is_element_spec hN hw (by omega) hp) as ⟨b,active, hb⟩
  by_cases hbt : b = true
  · have hel := hb.mp hbt
    simp only [hbt, ↓reduceIte]
    obtain ⟨k, hk, hpos⟩ := hel
    dsimp only at hk hpos
    subst hk
    step with with_call (parts_empty_spec nodes heap) as ⟨pp,empty,hpp⟩
    have hszA := repSize_le hA
    step with with_call (rep_join_spec eqvV (eqvV_iff hw) hA (top_empty_rep hpp)
      (by rw [topR_size]; omega)) as ⟨rep1,joined, C1, hC1, hC1s⟩
    obtain ⟨u, hu, hku⟩ := exprRep_binder_node hp.2
    rw [node_index_usize W.ctx p (hN ▸ hu), bind_ok]
    dsimp only
    have hkl : u.val < Φ.binders.length := by
      have := (List.getElem?_eq_some_iff.mp hpos).1
      simp only [Frame.positions, List.length_map] at this
      simp only [Frame.binders, List.length_map]
      rw [hku.1]; exact this
    obtain ⟨t, ht, τ, hτ, htτ⟩ := s1_frame_binder_some heap hw hp.1 u hkl
    rw [ht, bind_ok]
    dsimp only
    rw [hku.1] at hτ
    step with with_call (pending_place_spec htτ) as ⟨o,pend, ho1, ho2⟩
    have promote (plan : P.queryRoom A N ≤ roomCap) (B) (fund : BufferFunding B) :=
      fund.top (givenCounts hf h hw plan).1 hA empty (top_empty_rep hpp) joined hC1
    cases τ with
    | ready v =>
      rw [ho1 v rfl] at pend ⊢
      simp only [spec_ok]
      have hnone := elemList_ready hτ
      refine ⟨fun plan B fund _ => ⟨true,hbt ▸ active,rep1,u,t,none,
          promote plan B fund,hN ▸ hu,ht,pend,rfl⟩,
        hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw h0rep, h, fun _ => ⟨⟨C1, hC1, ?_⟩, ?_, ?_⟩,
        fun e he => (nomatch he)⟩
      · have hel' : (⟨Φ, .binder k⟩ : Place).IsElement := ⟨k, rfl, hpos⟩
        simp only [elementRep, hnone, hel', ↓reduceIte]
        exact hC1s
      · simp [hnone, elemReads]
      · exact placesOf_iff hS (fun σ => by simp [hnone, elemReads])
    | pending l Ψ =>
      obtain ⟨lp, rfl, hlp⟩ := ho2 l Ψ rfl
      dsimp only
      have hsome := elemList_of hpos hτ
      step with with_call (recall_source_L E h64 hf hwe hw hcs h hlp (hU _ (Or.inl hsome)) (by omega)) as
        ⟨r, W1, heap1,recallCall,source, hcs1, ps1, recalled, hS1, hmem1, hl1, hok1, herr1, hfin1⟩
      have fromList {S : Place → Prop} (source : S ⟨Ψ,l⟩) :=
        recalled.readSlots source hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
      cases r with
      | Err e =>
        obtain ⟨rfl, hu1⟩ := herr1 e rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨fun plan B fund _ => ⟨true,hbt ▸ active,rep1,u,t,some e,
          promote plan B fund,hN ▸ hu,ht,pend,⟨_,_,_,recallCall,rfl⟩⟩,
        hcs1, ps1, fromList (.inl hsome), hS1, hl1, fun h => (nomatch h), fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        exact ⟨⟨_,_,repRep_mono hS1.1.ext hC1,placesOf_mono hS1.1.pre hS⟩,⟨Ψ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, Or.inl hsome⟩
      | Ok val =>
        obtain ⟨a, hra, har, hFa⟩ := hok1 val rfl
        rw [branch_ok', bind_ok]
        dsimp only
        have hts := recordRep_elems hra
        refine spec_mono (with_call (by_elements_L E h64 hf hwe hS1.1.wf hcs1 hl1 val hts
          (fun σ hσ => hU σ (Or.inr ⟨_, a, hsome, har, hσ⟩))
          (repRep_mono hS1.1.ext hC1) (placesOf_mono hS1.1.pre hS) hroom)) ?_
        rintro ⟨r2, W2, heap2, rep2, reads2⟩ ⟨byCall,byWork,hcs2, ps2, pending, hS2, hl2, hok2, herr2⟩
        dsimp only at hS2 hl2 hok2 herr2 hcs2 ⊢
        have hnd1 := hS1.1.rep.table.2.1
        have hnd2 := hS2.1.rep.table.2.1
        obtain ⟨hF2, -⟩ := recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hnd1 hnd2 hFa
        have hRa : recOf nodes W2 heap2 ps2 ⟨Ψ, l⟩ = a := recOf_eq hnd2 hF2
        have hel' : (⟨Φ, .binder k⟩ : Place).IsElement := ⟨k, rfl, hpos⟩
        refine ⟨fun plan B fund initial => ⟨true,hbt ▸ active,rep1,u,t,some lp,
          promote plan B fund,hN ▸ hu,ht,pend,⟨_,_,_,recallCall,fund.copy (source plan val rfl),true,rfl,rep1,rfl,
          byCall,byWork plan B fund initial⟩⟩,
        hcs2, ps2, (fromList (.inl hsome)).trans (hS1.ctx ▸ pending.map
          (fun q mem => .inr (by simpa only [elemReads,hsome,hRa] using mem))), hS1.trans hS2, hl2, fun hO => ?_, fun e he => ?_⟩
        · obtain ⟨⟨C, hC, hCs⟩, hfin, hrd⟩ := hok2 hO
          refine ⟨⟨C, hC, ?_⟩, ?_, ?_⟩
          · simp only [elementRep, hsome, hel', ↓reduceIte, hRa]
            exact ARep.Same.trans' hCs (joinForced_same _ _ hC1s)
          · intro σ hσ
            simp only [hsome, Option.toList_some, elemReads, hRa, List.mem_append,
              List.mem_singleton] at hσ
            rcases hσ with rfl | hσ
            · exact ⟨a, hF2⟩
            · exact hfin σ hσ
          · simpa only [elemReads, hsome, hRa] using hrd
        · obtain ⟨buffers,σ, hσ, hpe, hu⟩ := herr2 e he
          exact ⟨buffers,σ, hpe, hu, Or.inr (by simp only [elemReads, hsome, hRa]; exact hσ)⟩
  · have hbf : b = false := by simpa using hbt
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hnone : elemList? ⟨Φ, x⟩ = none := by
      cases e : elemList? ⟨Φ, x⟩ with
      | none => rfl
      | some lp => exact absurd (hb.mpr (elemList_isElement e)) hbt
    have hne : ¬ (⟨Φ, x⟩ : Place).IsElement := fun h' => hbt (hb.mpr h')
    refine ⟨fun _ _ _ _ => ⟨false,hbf ▸ active,rfl⟩,
        hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw h0rep, h, fun _ => ⟨⟨A0, hA, ?_⟩, ?_, ?_⟩,
      fun e he => (nomatch he)⟩
    · simp only [elementRep, hnone, hne, ↓reduceIte]; exact ARep.Same.refl _
    · simp [hnone, elemReads]
    · exact placesOf_iff hS (fun σ => by simp [hnone, elemReads])

/-- **The places `pick_rules` gives ids to or recalls at `π`**: the list it picks from, and the
places of the pending elements of every exact record of it that is `Top`. -/
def PickTouch (w : World) (π σ : Place) : Prop :=
  (∃ l, π.expr.picksFrom? = some l ∧ σ = ⟨π.frame, l⟩) ∨
    ∃ l a, π.expr.picksFrom? = some l ∧ ARec.Rep w ⟨π.frame, l⟩ a ∧ a.rep.isTop = true ∧
      σ ∈ pendingPlaces a.elems

/-- **`pick_rules` in the ledger** (`pick_rules_R` without a bound on the load): `pickRep`, the
reads `pickReads`, the list place and the places of the pending elements of a `Top` list finished;
on `Err`, the list place or the place of one of its pending elements, not finished. -/
theorem pick_rules_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WL nodes P A N U heapB w wid T rs W heap ps) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {rep : eval.query.table.Rep} {A0 : ARep}
    (hA : RepRep nodes heap rep A0) {reads : eval.query.table.IdSet} {S0 : Place → Prop}
    (hS : PlacesOf ps reads S0) (hU : ∀ σ, PickTouch w π σ → σ ∈ U.places)
    (hroom : 8 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.pick_rules W heap p rep reads ⦃ q => RuleBudget P A N reads (fun C => PickWork C W heap p rep reads q) ∧
      RulePostL nodes P A N U heapB w wid T
      rs W heap ps (fun R => pickRep R π A0) (fun R => pickReads R π)
      (fun R => (π.expr.picksFrom?.map fun l => (⟨π.frame, l⟩ : Place)).toList ++ pickReads R π) S0
      (fun R σ => (∃ l, π.expr.picksFrom? = some l ∧ σ = ⟨π.frame, l⟩) ∨ σ ∈ pickReads R π) q ⦄ := by
  have h0rep : WorldRep nodes heap W w wid ps T := h.rep
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.World.pick_rules
  rw [s1_node_index W.ctx p n (hN ▸ hn), bind_ok]
  step with with_call hpk as ⟨o,pickCall, ho⟩
  rcases ho with ⟨rfl, hnone⟩ | ⟨u, l, rfl, hsome, hl⟩
  · simp only [spec_ok]
    refine ⟨fun _ _ _ _ => ⟨n,none,hN ▸ hn,pickCall,rfl⟩,
        hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw h0rep, h, fun _ => ⟨⟨A0, hA, ?_⟩, ?_, ?_⟩,
      fun e he => (nomatch he)⟩
    · simp only [pickRep]; rw [hnone]; exact ARep.Same.refl _
    · simp [hnone, pickReads]
    · exact placesOf_iff hS (fun σ => by simp [hnone, pickReads])
  · dsimp only
    have hlp : PlaceRep nodes heap { p with expr := u } ⟨Φ, l⟩ := ⟨hp.1, hl⟩
    step with with_call (recall_source_L E h64 hf hwe hw hcs h hlp (hU _ (Or.inl ⟨l, hsome, rfl⟩)) (by omega)) as
      ⟨r, W1, heap1,recallCall,source, hcs1, ps1, recalled, hS1, hmem1, hl1, hok1, herr1, hfin1⟩
    have fromList {S : Place → Prop} (source : S ⟨Φ,l⟩) :=
      recalled.readSlots source hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun _ _ _ _ => ⟨n,some u,hN ▸ hn,pickCall,⟨_,_,_,recallCall,rfl⟩⟩,
        hcs1, ps1, fromList (.inl ⟨l,hsome,rfl⟩), hS1, hl1, fun h => (nomatch h), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact ⟨⟨_,_,repRep_mono hS1.1.ext hA,placesOf_mono hS1.1.pre hS⟩,⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, Or.inl ⟨l, hsome, rfl⟩⟩
    | Ok val =>
      obtain ⟨a, hra, har, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      have hnd1 := hS1.1.rep.table.2.1
      have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hnd1 hFa
      have hL1 := wl_load hl1 hS1.1.wf hf
      unfold wlR at hL1
      step with with_call (rep_is_top_spec hra.1) as ⟨b,topCall, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have htop : a.rep.isTop = true := (isTop_iff _).mpr (hb.mp hbt)
        step with with_call (parts_empty_spec nodes heap1) as ⟨pp,empty,hpp⟩
        have hA1 := repRep_mono hS1.1.ext hA
        have hszA := repSize_le hA1
        step with with_call (rep_join_spec eqvV (eqvV_iff hS1.1.wf) hA1 (top_empty_rep hpp)
          (by rw [topR_size]; omega)) as ⟨rep1,joined, C1, hC1, hC1s⟩
        have hts := recordRep_elems hra
        refine spec_mono (with_call (by_elements_L E h64 hf hwe hS1.1.wf hcs1 hl1 val hts
          (fun σ hσ => hU σ (Or.inr ⟨l, a, hsome, har, htop, hσ⟩)) hC1
          (placesOf_mono hS1.1.pre hS) hroom)) ?_
        rintro ⟨r2, W2, heap2, rep2, reads2⟩ ⟨byCall,byWork,hcs2, ps2, pending, hS2, hl2, hok2, herr2⟩
        dsimp only at hS2 hl2 hok2 herr2 hcs2 ⊢
        have hnd2 := hS2.1.rep.table.2.1
        obtain ⟨hF2, -⟩ := recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hnd1 hnd2 hFa
        have hRa : recOf nodes W2 heap2 ps2 ⟨Φ, l⟩ = a := recOf_eq hnd2 hF2
        refine ⟨fun plan B fund initial => ⟨n,some u,hN ▸ hn,pickCall,⟨_,_,_,recallCall,fund.copy (source plan val rfl),true,topCall.trans (congrArg ok hbt),rep1,
          fund.top (givenCounts hf hl1 hS1.wf plan).1 hA1 empty (top_empty_rep hpp) joined hC1,
          byCall,byWork plan B fund initial⟩⟩,
        hcs2, ps2, (fromList (.inl ⟨l,hsome,rfl⟩)).trans (hS1.ctx ▸ pending.map
          (fun q mem => .inr (by simpa only [pickReads,hsome,hRa,htop,↓reduceIte] using mem))), hS1.trans hS2, hl2, fun hO => ?_, fun e he => ?_⟩
        · obtain ⟨⟨C, hC, hCs⟩, hfin, hrd⟩ := hok2 hO
          refine ⟨⟨C, hC, ?_⟩, ?_, ?_⟩
          · simp only [pickRep, hsome, hRa, htop, ↓reduceIte]
            exact ARep.Same.trans' hCs (joinForced_same _ _ hC1s)
          · intro σ hσ
            simp only [hsome, Option.map_some, Option.toList_some, pickReads, hRa, htop,
              ↓reduceIte, List.mem_append, List.mem_singleton] at hσ
            rcases hσ with rfl | hσ
            · exact ⟨a, hF2⟩
            · exact hfin σ hσ
          · simpa only [pickReads, hsome, hRa, htop, ↓reduceIte] using hrd
        · obtain ⟨buffers,σ, hσ, hpe, hu⟩ := herr2 e he
          exact ⟨buffers,σ, hpe, hu, Or.inr (by
            simp only [pickReads, hsome, hRa, htop, ↓reduceIte]; exact hσ)⟩
      · have hbf : b = false := by simpa using hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hntop : a.rep.isTop = false := by
          cases e : a.rep.isTop
          · rfl
          · exact absurd (hb.mpr ((isTop_iff _).mp e)) hbt
        refine ⟨fun plan B fund _ => ⟨n,some u,hN ▸ hn,pickCall,⟨_,_,_,recallCall,fund.copy (source plan val rfl),false,topCall.trans (congrArg ok hbf),rfl⟩⟩,
        hcs1, ps1, fromList (.inl ⟨l,hsome,rfl⟩), hS1, hl1, fun _ => ⟨⟨A0, repRep_mono hS1.1.ext hA, ?_⟩, ?_, ?_⟩,
          fun e he => (nomatch he)⟩
        · simp only [pickRep, hsome, hRa1, hntop, Bool.false_eq_true, ↓reduceIte]
          exact ARep.Same.refl _
        · intro σ hσ
          simp only [hsome, Option.map_some, Option.toList_some, pickReads, hRa1, hntop,
            Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton,
            List.not_mem_nil, or_false] at hσ
          subst hσ
          exact ⟨a, hFa⟩
        · exact placesOf_iff (placesOf_mono hS1.1.pre hS) (fun σ => by
            simp [pickReads, hsome, hRa1, hntop])

end Lemma.Link.QueryWorld
