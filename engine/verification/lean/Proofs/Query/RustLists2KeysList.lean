module

public import Proofs.Query.RustLists2KeysSpan
public import Proofs.Query.RustLists2Run
public import Proofs.Query.RustLists2One
public import Proofs.Query.RustLists2Room

/-! **`keys_of_list_spec`**, `keys_of_list` of `astep/lists.rs` (lines
609 to 678) over the one list of a pinned list place, in a query world, with the records of the
places not given hidden (`R ρ` empty off `gv`).

The loop over the elements (`elems_loop_spec`): its error is the error, the gathered rep unchanged.
Not every element has a choice: nothing (`keyed_list_none'`). Else the list and the reads of the
run are read (`keyed_list_reads'`); a `Top` place among them gives `Top` (`keyed_top_exact`);
else a violation among them gives the final rep (`keyed_final_exact'`), and with every span full,
one choice per element, the outcome of the one row (`keyed_values_one_spec`, `kOut_one`); a span
that is empty leaves no rows (`kOut_none`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep

theorem size_empty : ARep.empty.size = 0 := rfl
theorem size_topR : topR.size = 0 := rfl
theorem size_final : (ARep.plain true AParts.empty).size = 0 := rfl

/-- A pool entry stands for an entry of the run. -/
theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {a : α} (ha : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b' l' m' hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b', List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- The cells `keys_of_list` adds over the list `ts` at most: the cells of its elements
(`elemGrow`, `elems_loop_spec`) and those of the keyed value of its rows (`Kd2OutGrowth`, at most
`2` and one per item of the flat rows, `kd2OutGrowth_rows1_le`). The keyed value is made only when
every element has one choice (the spans full), so the flat rows are one row per element, the
instance and at most `κ` key values (`flat_rows1_len_K`, `keyPlaces_len_le_kappa`). -/
def keyedListGrow (P : Program) (Rp : Place → ARep) (ts : List Thunk) : Nat :=
  (ts.map (elemGrow P Rp)).sum + 2 + (1 + Room.κ P) * ts.length

/-- **What `keys_of_list` looked up when it ends `Ok`** (determinism): the loop over the
elements stopped at `k`, the end of the list or an element with no choice and no violation (`every`
false), and every element before `k` had what it looked up given (`ElemLooked`). -/
def KeysDone (gv : List Place) (R : Place → ARec) (P : Program) (ts : List Thunk) : Prop :=
  ∃ k ≤ ts.length, (k = ts.length ∨ keysEvery P (repOf R) (ts.take k) = false) ∧
    ∀ t ∈ ts.take k, ElemLooked gv R P t

open Lemma.eval.query.astep Lemma.eval.query.astep.lists

abbrev ListResult := core.result.Result Unit eval.outcome.Place × eval.heap.Heap × Gathered

def keyFinal (b : Bool) (g : Gathered) : Result Gathered :=
  if b then do let r ← final_rep; g.join_rep r else ok g

def KeyStages (P : Program) (R : Place → ARep) (ts : List Thunk)
    (heap : eval.heap.Heap) (a : At) (v : Usize) (b : Bool) (g : Gathered) (r : ListResult) :=
  ∃ n h run need, lists.length heap v = ok n ∧ n.val = ts.length ∧
    keys_of_list_loop0 heap a.ctx.program a.ctx.annotations a.ctx.tables a.ctx.request
      a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
      a.look.reps a.look.limit a.place a.rho v n freshKeyRun none 0#usize = ok (h,run,need) ∧
    ElementVisits P a v n R ts heap (h,run,need) ∧
    Grew a.ctx.program.exprs.nodes.val heap h (keyedListGrow P R ts) ∧
    match need with
    | some q => r = (.Err q,h,g)
    | none => ∃ k starts,
      KeyRunRep a.ctx.program.exprs.nodes.val h run (KR.empty.elems P R (ts.take k)) ∧
      run.starts.push run.pool.len = ok starts ∧
      if run.every then ∃ g1 g2, g.read a.rho = ok g1 ∧ keys_of_list_loop1 g1 run.reads 0#usize = ok g2 ∧
        if run.any_top then ∃ t, top_rep = ok t ∧ g2.join_rep t = ok r.2.2 ∧ r.2.1 = h
        else ∃ g3 spans full, keyFinal run.any_violation g2 = ok g3 ∧
          keys_of_list_loop2 n starts run.pool (alloc.vec.Vec.new _) true 0#usize = ok (spans,full) ∧
          SpanVisits n starts run.pool (spans,full) ∧
          if full then ∃ count, count ≤ ts.length * 2^20 ∧
            keyed_values h a run.pool.deref spans.deref b g3 = ok r.2 ∧
            ProductData h a run.pool.deref spans.deref b g3 count r.2.1 r.2.2 ∧ HeapExtends h r.2.1
          else r.2 = (h,g3)
      else r.2 = (h,g)

/-- The scan reserves the frames of the elements and the flat row of the result.
Each key contributes at most the program key width and the declared key limit. -/
def KeyScanRoom (P : Program) (h : eval.heap.Heap) (R : Place → ARep) (ts : List Thunk) : Prop :=
  h.cells.val.length + (ts.map (elemGrow P R)).sum +
    ts.length * (1 + min (Room.κ P) (2 ^ 20)) + 4 ≤ Usize.max ∧
  (ts.map (elemReads P R)).sum + 3 ≤ Usize.max ∧
  (ts.map fun t => (elemVals R t).length).sum < Usize.max

theorem KeyScanRoom.of_wide {P : Program} {h : eval.heap.Heap} {R : Place → ARep} {ts : List Thunk}
    (word : Usize.max = 2 ^ 64 - 1)
    (cells : h.cells.val.length + (ts.map (elemGrow P R)).sum ≤ 2 ^ 58)
    (reads : (ts.map (elemReads P R)).sum ≤ 2 ^ 56)
    (pool : (ts.map fun t => (elemVals R t).length).sum ≤ 2 ^ 56)
    (len : ts.length ≤ 2 ^ 30) : KeyScanRoom P h R ts := by
  have bound := Nat.mul_le_mul len (Nat.add_le_add_left (min_le_right (Room.κ P) (2 ^ 20)) 1)
  unfold KeyScanRoom
  omega

/-- The request-specific heap and record charges already cover a full keyed scan. -/
theorem KeyScanRoom.of_room {P : Program} {A : Annotations} {N cells base : Nat}
    {h : eval.heap.Heap} {l : Expr} {R : Place → ARep} {ts : List Thunk}
    (plan : P.queryRoom A N cells base ≤ 2 ^ 29)
    (heap : h.cells.val.length ≤ base + Room.Hq P A N cells)
    (count : KeyedCount P A N l ts R) (positive : 1 ≤ Room.κ P) :
    KeyScanRoom P h R ts := by
  have heapCharge : (base + Room.Hq P A N cells) * Room.bCell ≤ P.queryRoom A N cells base := by
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  have readCharge : Room.tableBytes (max (max (Room.rrmax P A N) (Room.elmax P A N))
      (max (Room.famax P A N) (Room.vmax P A N))) ≤ P.queryRoom A N cells base := by
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  obtain ⟨o, ho, kind, -, len, values⟩ := count
  have reads := Room.rrOne_le_rrmax ho
  have keyed := rrOne_keyed P A N kind
  have costs := keys_sum_le P R ts
  have vals := Nat.mul_le_mul_left (Room.κ P) values
  have many := Nat.le_mul_of_pos_left (ts.map fun t => (elemVals R t).length).sum positive
  have enough := Nat.le_mul_of_pos_left (Room.len o.al) (Nat.succ_pos (Room.κ P))
  rw [Nat.succ_eq_add_one, Nat.add_comm (Room.κ P) 1] at enough
  have flat := Nat.mul_le_mul (Nat.add_le_add_left (min_le_left (Room.κ P) (2 ^ 20)) 1) len
  rw [Nat.mul_comm (Room.κ P) (o.kidW P A N 0).ei] at vals
  have word : 2 ^ 30 ≤ Usize.max := by scalar_tac
  unfold Room.bCell at heapCharge
  unfold Room.tableBytes Room.bUsize at readCharge
  unfold KeyScanRoom
  rw [elemGrow_sum, elemReads_sum, Nat.mul_comm ts.length]
  omega

/-- **`keys_of_list`** over the one list `v` of a pinned list place `⟨Φ, l⟩`. -/
theorem keys_of_list_spec (hraise : KdRaiseAllR) (atc : eval.query.astep.lists.At)
    {heap : eval.heap.Heap} {w : World} {A : Annotations}
    (hn : WfExprs atc.ctx.program.exprs.nodes.val) (hpe : PureEnvR atc.ctx heap w.ctx)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep atc.ctx.program.exprs.nodes.val heap atc.look.reps gv R)
    (hW : QWorld w A) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hgd : ∀ ρ ∈ gv, GoodP w A ρ)
    (hnd : ∀ ρ ∈ gv, (R ρ).rep.parts.lists.Nodup ∧ (R ρ).rep.parts.insts.Nodup ∧
      (R ρ).rep.parts.other.Nodup)
    (hhid : ∀ ρ, ρ ∉ gv → (R ρ).rep = ARep.empty)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {Φ : Ir.Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hts : v.asList? = some ts)
    {vI : Usize} (hv : ValueRep atc.ctx.program.exprs.nodes.val heap vI.val v)
    (hΦ : FrameRep atc.ctx.program.exprs.nodes.val heap atc.place.frame.val Φ)
    (hrho : PlaceRep atc.ctx.program.exprs.nodes.val heap atc.rho ⟨Φ, l⟩)
    (hKP : ∀ t ∈ ts, (∀ ρ ∈ t.reads, ρ ∈ gv) →
      ∀ u ∈ elemVals (repOf R) t, ∀ j, u = .inst j → ∃ ps, keyPlaces w.ctx.prog j = some ps)
    (hkey : ∀ j ps, keyPlaces w.ctx.prog j = some ps → ps.length ≤ 2 ^ 20)
    (hlast : ∀ r ∈ rows1 w.ctx.prog (repOf R) ts, KeyRangeLast r.2)
    (room : KeyScanRoom w.ctx.prog heap (repOf R) ts)
    (hlen30 : ts.length ≤ 2 ^ 30)
    {g : eval.query.astep.Gathered}
    (hg : GatheredRep atc.ctx.program.exprs.nodes.val heap g ARep.empty [] false) :
    eval.query.astep.lists.keys_of_list heap atc vI b g ⦃ r =>
      KeyStages w.ctx.prog (repOf R) ts heap atc vI b g r ∧
      Grew atc.ctx.program.exprs.nodes.val heap r.2.1 (keyedListGrow w.ctx.prog (repOf R) ts) ∧
      (∀ q, r.1 = .Err q → r.2.2 = g ∧ ∃ i t, ts[i]? = some t ∧
        (KR.empty.elems w.ctx.prog (repOf R) (ts.take i)).every = true ∧
        (∀ t' ∈ ts.take i, ElemLooked gv R w.ctx.prog t') ∧
        ElemErr atc.ctx.program.exprs.nodes.val r.2.1 gv R w.ctx.prog t q) ∧
      (r.1 = .Ok () → ∃ C rds any,
        GatheredRep atc.ctx.program.exprs.nodes.val r.2.1 r.2.2 C rds any ∧
        Exact (Clo (StepOut w ⟨Φ, x⟩)) C ∧
        (∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
        C.size ≤ 1) ∧
      (r.1 = .Ok () → KeysDone gv R w.ctx.prog ts) ⦄ := by
  classical
  set nodes := atc.ctx.program.exprs.nodes.val with hnodes
  have hw : WfHeap nodes heap := hpe.2.2.1
  obtain ⟨hcellsG, hreadsN, hpoolN⟩ := room
  have hmin : 2 ^ 30 + 8 ≤ Usize.max := by scalar_tac
  have hxb' : x = .unique l ∨ x = .index l := by
    rcases hxb with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  unfold eval.query.astep.lists.keys_of_list
  refine spec_bind (QueryWorld.with_call (length_spec vI hv hts)) ?_
  rintro n ⟨len,hnl⟩
  have hRq : (fun p => (R p).rep) = repOf R := rfl
  have hEL := elems_loop_spec atc hn hpe hrr hsz hv hts hnl hKP
    (by rw [hRq]; omega) (by rw [hRq]; omega) (by rw [hRq]; omega)
    (by omega)
  refine spec_bind (QueryWorld.with_call hEL) ?_
  rintro ⟨heap1, run, need⟩ ⟨scan,visits, k, hk, hgrew, hnone, hsome⟩
  dsimp only at hgrew hnone hsome ⊢
  rw [hRq] at hgrew hnone hsome
  have hx1 := hgrew.1
  have hw1 : WfHeap nodes heap1 := hgrew.2.1
  have hGk : ((ts.take k).map (elemGrow w.ctx.prog (repOf R))).sum ≤ (ts.map (elemGrow w.ctx.prog (repOf R))).sum := by
    rw [List.map_take]
    have := List.sum_take_add_sum_drop (ts.map (elemGrow w.ctx.prog (repOf R))) k
    omega
  have grew : Grew nodes heap heap1 (keyedListGrow w.ctx.prog (repOf R) ts) :=
    hgrew.mono (by unfold keyedListGrow; omega)
  cases need with
  | some q =>
    simp only [Std.uncurry_apply_pair]
    rw [spec_ok]
    dsimp only
    refine ⟨⟨n,heap1,run,_,len,hnl,scan,visits,grew,rfl⟩,grew, fun q' hq' => ?_, fun h => (by cases h),
      fun h => (by cases h)⟩
    cases hq'
    exact ⟨rfl, hsome q rfl⟩
  | none =>
  obtain ⟨hrun, hkk, hlk⟩ := hnone rfl
  have hdone : KeysDone gv R w.ctx.prog ts := ⟨k, hk, by
    rcases hkk with h | h
    · exact Or.inl h
    · right
      rw [← (elems_fields w.ctx.prog (repOf R) (ts.take k)).1]
      exact h, hlk⟩
  simp only [Std.uncurry_apply_pair]
  have hsl : run.starts.val.length < Usize.max := by
    have h1 : run.starts.val.length = (KR.empty.elems w.ctx.prog (repOf R) (ts.take k)).starts.length := by
      rw [← hrun.2.2.2.2.1]; simp
    rw [h1, (elems_len w.ctx.prog (repOf R) (ts.take k)).2.2]
    simp only [List.length_take]
    omega
  obtain ⟨v1, hv1e, hv1⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec run.starts (alloc.vec.Vec.len run.pool) hsl)
  rw [hv1e, bind_ok]
  have hevr : run.every = (KR.empty.elems w.ctx.prog (repOf R) (ts.take k)).every := hrun.2.2.2.1
  have runBefore := hrun
  cases hev : run.every with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    dsimp only
    refine ⟨⟨n,heap1,run,_,len,hnl,scan,visits,grew,k,v1,runBefore,hv1e,by simp [hev]⟩,
      grew, fun q h => (by cases h), fun _ => ?_, fun _ => hdone⟩
    have hR := keyLookP_rep hEx hlk
    have hne : keysEvery w.ctx.prog (repOf R) (ts.take k) = false := by
      rw [← (elems_fields w.ctx.prog (repOf R) (ts.take k)).1, ← hevr, hev]
    obtain ⟨t, ht, hnot⟩ : ∃ t ∈ ts.take k, ¬ KeyOK w t := by
      by_contra hc
      have := (keysEvery_iff' hR).mpr fun t ht => by_contra fun hn => hc ⟨t, ht, hn⟩
      rw [hne] at this
      cases this
    obtain ⟨hso, hrd⟩ := keyed_list_none' hxb hpin hts (List.mem_of_mem_take ht) hnot
    refine ⟨ARep.empty, [], false, gatheredRep_mono hx1 hg,
      exact_congr (clo_congr fun o => ⟨False.elim, fun h => absurd h (hso o)⟩) exact_empty,
      fun ρ => ⟨fun h => by simp at h, fun h => absurd h (hrd ρ)⟩, by simp [size_empty]⟩
  | true =>
  simp only [↓reduceIte]
  have hkt : k = ts.length := by
    rcases hkk with h | h
    · exact h
    · rw [← hevr, hev] at h; cases h
  subst hkt
  rw [List.take_of_length_le (le_refl _)] at hrun hlk hgrew hevr
  set S := KR.empty.elems w.ctx.prog (repOf R) ts with hS
  obtain ⟨hFev, hFtop, hFviol, hFreads, hFpool, hFstarts⟩ := elems_fields w.ctx.prog (repOf R) ts
  have hR := keyLookP_rep hEx hlk
  have hevS : keysEvery w.ctx.prog (repOf R) ts = true := by rw [← hFev, ← hevr, hev]
  have hrr1 := readRepsRep_mono hx1 hrr
  have hrho1 : PlaceRep nodes heap1 atc.rho ⟨Φ, l⟩ := placeRep_mono (nodesMono_refl _) hx1 hrho
  have hg1 := gatheredRep_mono hx1 hg
  -- read the list place
  refine spec_bind (QueryWorld.with_call (gathered_read_spec hn hw1 hg1 hrho1 (by simp; omega))) ?_
  rintro g1 ⟨read,hg1', -⟩
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg1'
  -- read the reads of the run
  have hrl := (elems_len w.ctx.prog (repOf R) ts).1
  refine spec_bind (QueryWorld.with_call (reads_loop_spec hn hw1 hrun.1 hg1' (by simp [hS]; omega))) ?_
  rintro g2 ⟨reads,hg2, -⟩
  set rds := readsAdd [⟨Φ, l⟩] S.reads with hrds
  have hrdsW : ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
    intro ρ
    rw [keyed_list_reads' hR hxb hpin hts ρ, hrds, mem_readsAdd, List.mem_singleton, hFreads,
      elems_reads_iff hR ρ]
    simp [hevS]
  have htopr : run.any_top = keysAnyTop w.ctx.prog (repOf R) ts := by rw [hrun.2.1, hFtop]
  have hviolr : run.any_violation = keysAnyViolation w.ctx.prog (repOf R) ts := by rw [hrun.2.2.1, hFviol]
  cases htop : run.any_top with
  | true =>
    simp only [↓reduceIte]
    refine spec_bind (QueryWorld.with_call (top_rep_spec nodes heap1)) ?_
    rintro r ⟨top,hr⟩
    refine spec_bind (QueryWorld.with_call (gathered_join_rep_spec hw1 hg2 hr (by rw [size_empty, size_topR]; omega)
      exact_empty topR_exact)) ?_
    rintro g3 ⟨join,C, hg3, hC, hCs⟩
    rw [spec_ok]
    dsimp only
    refine ⟨⟨n,heap1,run,_,len,hnl,scan,visits,grew,ts.length,v1,runBefore,hv1e,?_⟩,
        grew, fun q h => (by cases h), fun _ => ⟨C, rds, true, hg3, ?_, hrdsW,
      by rw [size_empty, size_topR] at hCs; omega⟩, fun _ => hdone⟩
    · simp only [hev,↓reduceIte]
      refine ⟨g1,g2,read,reads,?_⟩
      simp only [htop,↓reduceIte]
      exact ⟨r,top,join,trivial⟩
    have hT : keysAnyTop w.ctx.prog (repOf R) ts = true := by rw [← htopr, htop]
    exact keyed_top_exact hxb' ((keyed_list_present' hR hxb hpin hts).mpr ⟨hevS, hT⟩) hC
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hTf : keysAnyTop w.ctx.prog (repOf R) ts = false := by rw [← htopr, htop]
  have hrows := keyed_list_rows' hR hxb hpin hts hTf
  refine spec_bind (Pₘ := fun g3 => keyFinal run.any_violation g2 = ok g3 ∧ ∃ C1 T any1,
      GatheredRep nodes heap1 g3 C1 rds any1 ∧ Exact (Clo T) C1 ∧ C1.size = 0 ∧
      ∀ o, T o ↔ (keysAnyViolation w.ctx.prog (repOf R) ts = true ∧ StepOut w ⟨Φ, x⟩ o ∧ o.NoValue)) ?_ ?_
  · refine spec_mono (QueryWorld.with_call (P := fun g3 => ∃ C1 T any1,
        GatheredRep nodes heap1 g3 C1 rds any1 ∧ Exact (Clo T) C1 ∧ C1.size = 0 ∧
        ∀ o, T o ↔ (keysAnyViolation w.ctx.prog (repOf R) ts = true ∧ StepOut w ⟨Φ, x⟩ o ∧ o.NoValue)) ?_) (fun _ h => h)
    cases hvl : run.any_violation with
    | true =>
      simp only [↓reduceIte]
      refine spec_bind (final_rep_spec nodes heap1) ?_
      intro r hr
      have hVt : keysAnyViolation w.ctx.prog (repOf R) ts = true := by rw [← hviolr, hvl]
      refine spec_mono (gathered_join_rep_spec hw1 hg2 hr
        (by rw [size_empty, size_final]; omega) exact_empty
        (keyed_final_exact' hR hxb hpin hts hevS hTf hVt)) ?_
      rintro g3 ⟨C, hg3, hC, hCs⟩
      refine ⟨C, _, true, hg3, hC, by rw [size_empty, size_final] at hCs; omega, fun o => ?_⟩
      simp [RecordJoin.Union, hVt]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hVf : keysAnyViolation w.ctx.prog (repOf R) ts = false := by rw [← hviolr, hvl]
      exact ⟨ARep.empty, fun _ => False, false, hg2, exact_empty, size_empty, fun o => by simp [hVf]⟩
  rintro g3 ⟨finalCall,C1, T, any1, hg3, hC1, hC1s, hT⟩
  -- the pool, the starts and the spans
  have hpoolR : List.Forall₂ (ChoiceRep nodes heap1) run.pool.val
      (ts.flatMap (elemEs w.ctx.prog (repOf R))) := by
    rw [← hFpool]; exact hrun.2.2.2.2.2
  have hplen : run.pool.val.length = (ts.flatMap (elemEs w.ctx.prog (repOf R))).length :=
    hpoolR.length_eq
  have hvals : List.Forall₂ (fun (ch : eval.query.astep.lists.Choice) e => ch.values = e.2.2)
      run.pool.val (ts.flatMap (elemEs w.ctx.prog (repOf R))) := hpoolR.imp fun _ _ h => h.2.2
  have hstarts : v1.val.map (·.val) = startsAll (elemEs w.ctx.prog (repOf R)) ts := by
    rw [hv1, List.map_append, hrun.2.2.2.2.1, hFstarts]
    unfold startsAll
    simp [hplen]
  have hv1l : v1.val.length = ts.length + 1 := by
    have := congrArg List.length hstarts
    rw [List.length_map, startsAll_length] at this
    exact this
  have hmono : ∀ i (h : i + 1 < v1.val.length), v1.val[i].val ≤ v1.val[i + 1].val := by
    intro i h
    rw [getElem_val_of_map hstarts i (by omega), getElem_val_of_map hstarts (i + 1) h]
    exact startsAll_mono _ ts (by omega) (by omega)
  have hPP : ∀ i (h : i < v1.val.length), v1.val[i].val ≤ run.pool.val.length := by
    intro i h
    rw [getElem_val_of_map hstarts i h, hplen]
    exact startsAll_le _ ts (by omega)
  refine spec_bind (QueryWorld.with_call (spans_loop_spec n v1 run.pool (by omega) hmono hPP)) ?_
  rintro ⟨spans, full⟩ ⟨spanCall,spanVisits,hfull, hspans⟩
  dsimp only at hfull hspans
  rw [hstarts] at hfull hspans
  have hTt : ∀ t ∈ ts, elemTop (repOf R) t = false := by
    intro t ht
    cases h : elemTop (repOf R) t with
    | false => rfl
    | true =>
      have : keysAnyTop w.ctx.prog (repOf R) ts = true :=
        List.any_eq_true.mpr ⟨t, ht, by simp [h]⟩
      rw [hTf] at this
      cases this
  have hcells1 := hgrew.2.2.1
  cases hf : full with
  | false =>
    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    dsimp only
    refine ⟨⟨n,heap1,run,_,len,hnl,scan,visits,grew,ts.length,v1,runBefore,hv1e,?_⟩,
        grew, fun q h => (by cases h), fun _ => ⟨C1, rds, any1, hg3, ?_,
      hrdsW, by omega⟩, fun _ => hdone⟩
    · simp only [hev,↓reduceIte]
      refine ⟨g1,g2,read,reads,?_⟩
      simp only [htop,Bool.false_eq_true,↓reduceIte]
      rw [hf] at spanCall spanVisits
      exact ⟨g3,spans,false,finalCall,spanCall,spanVisits,rfl⟩
    obtain ⟨k, hk, hsp⟩ : ∃ k < n.val, spanOf (startsAll (elemEs w.ctx.prog (repOf R)) ts)
        run.pool.val k = [] := by
      by_contra hc
      have := hfull.mpr fun k hk he => hc ⟨k, hk, he⟩
      rw [hf] at this
      cases this
    have hk' : ts[k]? = some ts[k] := List.getElem?_eq_getElem (by omega)
    have hno := kOut_none (c := w.ctx) (Φ := Φ) (b := b) hk' (span_nil_none hvals hk' hsp)
    refine exact_congr (clo_congr fun o => ?_) hC1
    rw [hT o]
    constructor
    · intro h; exact h.2.1
    · intro h
      rcases (hrows o).mp h with h | h
      · exact h
      · exact absurd h (hno o)
  | true =>
  simp only [Std.uncurry_apply_pair, ↓reduceIte]
  have hne := hfull.mp hf
  have h1E : ∀ t ∈ ts, (elemEs w.ctx.prog (repOf R) t).length ≤ 1 := fun t ht =>
    le_trans (elemEs_len_le _ _ t) (elemVals_len_le_one' hW hEx hgd hnd hhid (hTt t ht))
  have hone' : ∀ t ∈ ts, ∃ e, elemEs w.ctx.prog (repOf R) t = [e] ∧ e.2.2 = true := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact span_one hvals (List.getElem?_eq_getElem hi) (hne i (by omega)) (h1E _ ht)
  have hone := onePick_of hW hEx hgd hnd hhid hone'
  have hl1 : ∀ t ∈ ts, (elemEs w.ctx.prog (repOf R) t).length = 1 := fun t ht => by
    obtain ⟨e, he, -⟩ := hone' t ht
    simp [he]
  have hplen1 : run.pool.val.length = ts.length := by rw [hplen, flatMap_one_len hl1]
  have hids : idsOf spans.val = (List.range run.pool.val.length).map fun k => [k] := by
    unfold idsOf
    rw [hspans hf, hplen1, ← hnl]
    refine List.map_congr_left fun k hk => ?_
    exact span_range hvals hone' (by rw [List.mem_range] at hk; omega)
  -- the keys
  let width := min (Room.κ w.ctx.prog) (2 ^ 20)
  have keyWidth : ∀ j ps, keyPlaces w.ctx.prog j = some ps → ps.length ≤ width :=
    fun j ps h => le_min (keyPlaces_len_le_kappa h) (hkey j ps h)
  have hkeys : ∀ ch ∈ run.pool.val, ch.keys.val.length ≤ width := by
    intro ch hch
    obtain ⟨e, he, hce⟩ := forall₂_mem_left hpoolR hch
    obtain ⟨t, -, het⟩ := List.mem_flatMap.mp he
    obtain ⟨-, hk, -, -⟩ := mem_filterMap_choiceE.mp het
    rw [hce.2.1.length_eq]
    exact keyWidth _ _ hk
  let KVv : eval.outcome.Place → alloc.vec.Vec Usize := fun q =>
    if h : ∃ v, eval.query.astep.lists.key_values_of atc q = ok v then h.choose
    else alloc.vec.Vec.new Usize
  have hKVall : ∀ ch ∈ run.pool.val, ∀ q ∈ ch.keys.val,
      eval.query.astep.lists.key_values_of atc q = ok (KVv q) ∧ (KVv q).val.length = 1 ∧
      ∀ q', PlaceRep nodes heap1 q q' →
        List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap1 i.val x) (KVv q).val
          (repOf R q').valuesR ∧ (repOf R q').valuesR.length = 1 := by
    intro ch hch q hq
    obtain ⟨e, he, hce⟩ := forall₂_mem_left hpoolR hch
    obtain ⟨t, ht, het⟩ := List.mem_flatMap.mp he
    obtain ⟨e', he', hv'⟩ := hone t ht
    have hee : e = e' := by rw [he'] at het; simpa using het
    subst hee
    obtain ⟨p, hp, hqp⟩ := forall₂_mem_left hce.2.1 hq
    have h1 := hv' p hp
    have hpg : p ∈ gv := by
      by_contra hpn
      have h0 := hhid p hpn
      simp [repOf, h0, ARep.valuesR, ARep.empty, AParts.empty] at h1
    have hnt : (R p).rep.isTop = false := by
      cases hr : (R p).rep with
      | top => simp [repOf, hr, ARep.valuesR] at h1
      | single => rfl
      | plain => rfl
    obtain ⟨vv, hvv, hF⟩ := spec_imp_exists (key_values_of_spec hn hw1 hrr1 hqp hpg hnt
      (by have := hsz p hpg; omega))
    have hex : ∃ v, eval.query.astep.lists.key_values_of atc q = ok v := ⟨vv, hvv⟩
    have hK : KVv q = vv := by
      have hc : (ok vv : Result (alloc.vec.Vec Usize)) = ok hex.choose := hvv.symm.trans hex.choose_spec
      simp only [KVv, hex, ↓reduceDIte]
      rw [ok.injEq] at hc
      exact hc.symm
    refine ⟨by rw [hK]; exact hvv, by rw [hK, hF.length_eq]; exact h1, fun q' hq' => ?_⟩
    have := placeRep_eq hqp hq'
    subst this
    rw [hK]
    exact ⟨hF, h1⟩
  -- the row
  set xs := FKeyed.flat (rows1 w.ctx.prog (repOf R) ts) with hxs
  have hxsR : List.Forall₂ (ValueRep nodes heap1) (oneRow run.pool.val spans.val KVv) xs := by
    rw [hxs, flat_rows1]
    exact oneRow_rep KVv hpoolR hids fun ch hch q hq q' hq' => (hKVall ch hch q hq).2.2 q' hq'
  have bounded : xs.length ≤ ts.length * (1 + width) := by
    rw [hxs]
    exact flat_rows1_len_K _ keyWidth h1E
  have hxl : xs.length ≤ 2 ^ 51 := by
    have := flat_rows1_len hkey h1E
    have h2 : ts.length * (1 + 2 ^ 20) ≤ 2 ^ 30 * (1 + 2 ^ 20) := Nat.mul_le_mul_right _ hlen30
    rw [hxs]
    omega
  have hparse := rows1_parse w.ctx.prog (repOf R) ts
  have hr1l : (rows1 w.ctx.prog (repOf R) ts).length = ts.length := by
    rw [rows1_length, flatMap_one_len hl1]
  have hKdG := kd2OutGrowth_rows1_le w.ctx Φ b (repOf R) ts
  rw [← hxs] at hKdG
  have hdp : (alloc.vec.Vec.deref run.pool).val = run.pool.val := by simp [alloc.vec.Vec.deref]
  have hds : (alloc.vec.Vec.deref spans).val = spans.val := by simp [alloc.vec.Vec.deref]
  have hkvl : (oneKVs run.pool.val spans.val KVv).length ≤ ts.length * width := by
    unfold oneKVs
    rw [oneChosen_range hids]
    refine le_trans (flatMap_len_le _ width _ fun c hc => ?_) (by rw [List.length_range, hplen1])
    have hc' : c < run.pool.val.length := List.mem_range.mp hc
    rw [poolKeys_eq hc', List.length_map]
    exact hkeys _ (List.getElem_mem hc')
  have hspl : spans.val.length = ts.length := by
    have := congrArg List.length hids
    rw [idsOf_length, List.length_map, List.length_range, hplen1] at this
    exact this
  have raw : ts.length + ts.length * width = ts.length * (1 + width) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [← raw] at hcellsG
  refine spec_bind (QueryWorld.with_call (keyed_values_one_spec hraise heap1 atc (alloc.vec.Vec.deref run.pool)
    (alloc.vec.Vec.deref spans) b g3 w.ctx Φ xs KVv (hpe.grew hgrew)
    (frameRep_mono (nodesMono_refl _) hx1 hΦ) ?_ ?_ ?_ ?_ ?_ (by rw [hdp, hds]; exact hxsR) hxl ?_ ?_ ?_ ?_
    (rows1_some w.ctx Φ b (repOf R) ts) hg3 hC1 (by rw [hC1s]; omega))) ?_
  · simp only [hds]
    intro s hs
    have hm : s.val.map (·.val) ∈ idsOf spans.val := List.mem_map.mpr ⟨s, hs, rfl⟩
    rw [hids] at hm
    obtain ⟨k, -, hk⟩ := List.mem_map.mp hm
    have := congrArg List.length hk
    simp only [List.length_cons, List.length_nil, List.length_map] at this
    omega
  · simp only [hds, hdp]
    intro s hs c hc
    have hm : s.val.map (·.val) ∈ idsOf spans.val := List.mem_map.mpr ⟨s, hs, rfl⟩
    rw [hids] at hm
    obtain ⟨k, hk, hks⟩ := List.mem_map.mp hm
    have hcm : c.val ∈ s.val.map (·.val) := List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [← hks, List.mem_singleton] at hcm
    rw [hcm]
    exact List.mem_range.mp hk
  · simp only [hds, hdp]
    intro s _ c _ hc q hq
    exact (hKVall _ (List.getElem_mem hc) q hq).1
  · simp only [hds, hdp]
    intro s _ c _ hc q hq
    exact (hKVall _ (List.getElem_mem hc) q hq).2.1
  · rw [hds, hdp, hspl]
    omega
  · intro rl hrl
    rw [hparse] at hrl
    cases hrl
    omega
  · intro rl hrl
    rw [hparse] at hrl
    cases hrl
    have := kdReqs_len_le b (rows1 w.ctx.prog (repOf R) ts)
    rw [← hxs] at this
    omega
  · omega
  · intro rl hrl
    rw [hparse] at hrl
    cases hrl
    exact hlast
  rintro ⟨heap2, g4⟩ ⟨productCall,productData, hgr2, O, hO, C, hg4, hC, hCs⟩
  simp only [Std.uncurry_apply_pair]
  rw [spec_ok]
  dsimp only
  have hxsK : xs.length ≤ ts.length * (1 + Room.κ w.ctx.prog) := by
    rw [hxs]
    exact flat_rows1_len_K _ (fun _ _ hk => keyPlaces_len_le_kappa hk) h1E
  have hxsK' : xs.length ≤ (1 + Room.κ w.ctx.prog) * ts.length := by
    rw [Nat.mul_comm]; exact hxsK
  refine ⟨⟨n,heap1,run,_,len,hnl,scan,visits,grew,ts.length,v1,runBefore,hv1e,?_⟩,
      (hgrew.trans hgr2).mono (by unfold keyedListGrow; omega), fun q h => (by cases h), fun _ => ⟨C, rds, true, hg4,
    ?_, hrdsW, by omega⟩, fun _ => hdone⟩
  · simp only [hev,↓reduceIte]
    refine ⟨g1,g2,read,reads,?_⟩
    simp only [htop,Bool.false_eq_true,↓reduceIte]
    rw [hf] at spanCall spanVisits
    refine ⟨g3,spans,true,finalCall,spanCall,spanVisits,_,?_,productCall,productData,hgr2.1⟩
    rw [hdp,hds]; exact hkvl.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have hk1 : ∀ t ∈ ts, (elemInsts (repOf R) t).length ≤ 1 := fun t ht =>
    elemInsts_len_le_one hW hEx hgd hnd hhid (hTt t ht)
  have hk2 : ∀ t ∈ ts, ∀ j ∈ elemInsts (repOf R) t, ∀ ps, keyPlaces w.ctx.prog j = some ps →
      ∀ p ∈ ps, (repOf R p).values ≠ [] → (repOf R p).values.length ≤ 1 :=
    fun _ _ _ _ _ _ p _ _ => values_len_le_one' hW hEx hgd hnd hhid p
  refine exact_congr (clo_congr fun o => ?_) hC
  have hKO : KOut w.ctx Φ b (repOf R) ts o ↔ o = O := by
    rw [kOut_one hone hk1 hk2 o, ← hxs, hO, Option.some.injEq]
    exact eq_comm
  simp only [RecordJoin.Union]
  rw [hT o]
  constructor
  · rintro (h | h)
    · exact h.2.1
    · exact (hrows o).mpr (Or.inr (hKO.mpr h))
  · intro h
    rcases (hrows o).mp h with h | h
    · exact Or.inl h
    · exact Or.inr (hKO.mp h)

end Lemma.Link.QueryLists
