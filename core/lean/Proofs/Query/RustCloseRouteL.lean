module
public import Proofs.Query.RustCloseNodeOfL
public import Proofs.Query.RustCloseRoute
public import Proofs.Query.RoomLedgerWalkRoute

/-! Route B, layer 6 (rd-run-20): **`Machine::route` in the ledger** (`route_specL`). `canonical_of`
in the ledger (`canonical_of_specLF`), the path of the edge (`path_of_specL`) and the node
(`node_of_specL`); the keys they intern are objects of the universe (`hUρ`, and the innermost root
of the canonical place, a root of a covered table: `hTC`, `done_cover`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool} {G : List Key → Prop}

/-- **The keys `route` interns for the read `ρ` from a node whose root is `b` long**, besides the
innermost root of its canonical place (a root of the table, `TabCover`, rd-run-21): the parts of the
path of `ρ` after the root of the node up to its innermost root (the path of the edge), objects of
the universe or charged against the table `T`. -/
def RouteCover (U : Univ) (T : List Key) (b : Nat) (ρ : Place) : Prop :=
  0 < b → ∀ n, RootAt ρ.frame.instance.path n → (∀ m, RootAt ρ.frame.instance.path m → m ≤ n) →
    KeysCover U T ((ρ.frame.instance.path.drop b).take (n - b))

/-- A route covered against a table is covered against every table that extends it. -/
theorem RouteCover.mono {U : Univ} {T T' : List Key} {b : Nat} {ρ : Place}
    (h : RouteCover U T b ρ) (hp : T <+: T') : RouteCover U T' b ρ :=
  fun hb n h1 h2 => (h hb n h1 h2).mono (U.robjMono _ _ hp)

/-- The nonempty-base route keys at the table returned by canonicalizing the read. -/
def RouteAfter (U : Univ) (w : World) (G : List Key → Prop) (T : List Key) (b : Nat)
    (ρ : Place) : Prop :=
  ∀ T' π', T <+: T' → G T' → Done w T' ρ π' → RouteCover U T' b ρ

theorem RouteAfter.prefix {U : Univ} {T T' : List Key} {b : Nat} {ρ : Place}
    (h : RouteAfter U w G T b ρ) (hp : T <+: T') : RouteAfter U w G T' b ρ :=
  fun Tf π' hf => h Tf π' (hp.trans hf)

/-- **`Machine::route`** of a read `ρ` asked for, from the node `node` whose root is a prefix of
its path: in a step of the world, its canonical place `π'`, and the closure after one
`RouteStep`; the roots of the nodes stay fixed and each node with an entry has the innermost root
of its entry. The room: four times the bound of `canonical_of` (the heap after it holds the paths
of `ρ` and `π'`; `path_of` and `node_of` add at most three times that). -/
theorem route_specL (E : Demand.Env w A L) (hwe : WfExprs nodes) (hsite : SiteSpec nodes ctx w)
    (hGM : ∀ T, G T → GoodMet w T) (hTC : ∀ T, G T → TabCover Λ.U w T)
    {Ask : List Key → Place → Prop}
    {vals : List eval.request.ReqVal} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {M : eval.query.machine.Machine}
    {a : AClosed} {node : Usize} {q : eval.outcome.Place} {ρ : Place}
    (hW : MWorldL nodes Λ ctx w wid G W heap ps T) (h : MachRep vals heap ps M a) (hE : EntryBase a)
    (hFx : NodesFixed w T a) (hn : node.val < a.nodes)
    (hu : Used a node.val ∨ a.base node.val = [])
    (hp : PlaceRep nodes heap q ρ)
    (hpre : a.base node.val <+: ρ.frame.instance.path)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask ρ) (hA : Ask T ρ)
    (hUρ : RouteAfter Λ.U w G T (a.base node.val).length ρ)
    (hroomN : a.nodes + 1 < Usize.max) (hroomI : M.nodes.entries.val.length + 2 ≤ Usize.max)
    (hroomE : M.edge_index.entries.val.length + 2 ≤ Usize.max)
    (hroomV : M.out.edges.val.length < Usize.max) (hroomW : M.work.val.length < Usize.max) :
    eval.query.machine.Machine.route M W heap node q ⦃ r => ∃ ps' T' π' a',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ PrivateKeep W heap r.2.1 r.2.2 ∧ Done w T' ρ π' ∧ π' ∈ ps' ∧
      (∃ c : Nat, ps'[c]? = some π' ∧ r.2.1.finished.val[c]? = some true) ∧
      MachRep vals r.2.2 ps' r.1 a' ∧ EntryBase a' ∧ NodesFixed w T' a' ∧ RouteStep a node.val ρ π' a' ∧
      WorkStep M.work.val r.1.work.val a a' ∧ WorkMet ps' M.work.val r.1.work.val a a' ∧
      AExt a a' ∧
      r.1.out.closure = M.out.closure ∧ r.1.out.givens = M.out.givens ∧ r.1.classes = M.classes ∧
      r.1.nodes.entries.val.length ≤ M.nodes.entries.val.length + 1 ∧
      r.1.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + 1 ∧
      r.1.out.edges.val.length ≤ M.out.edges.val.length + 1 ∧
      RouteWork M W heap node q r.1 ∧ ∃ id, EnsureProduction nodes W.ctx w wid G ps ps' T T' id ρ ⦄ := by
  have hfxN : ∀ {T' : List Key}, NodesFixed w T' a →
      FixedIn w T' (a.base node.val).length (a.base node.val) ∧
        (a.base node.val = [] ∨ RootAt (a.base node.val) (a.base node.val).length) := by
    intro T' hF'
    rcases hu with hu | hb
    · exact hF' _ hn hu
    · rw [hb]; exact ⟨fixedIn_zero T' [], Or.inl rfl⟩
  unfold eval.query.machine.Machine.route
  have hlt : node.val < M.out.contexts.val.length := by rw [h.out.nodes]; exact hn
  obtain ⟨x, hx⟩ : ∃ x, M.out.contexts.val[node.val]? = some x :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨hxb, hxl, hxe⟩ := h.out.ctx _ x hx
  rw [vec_index_ok hx, bind_ok]
  step with placeCopy hW.wf hp (closeCells hW) as ⟨segs, copy, hsegs⟩
  have baseCopy : node ≠ 0#usize → ∃ base, SegmentSpace heap x.base base := by
    intro ne
    obtain ⟨v,_,space,_⟩ := spec_imp_exists (segmentSpace hW.wf hxb (closeCells hW))
    exact ⟨v,space⟩
  have hseg' : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val ρ.frame.instance.path := by
    simpa [alloc.vec.Vec.deref] using hsegs
  have hck : (if (node != 0#usize) = true then (do
      let base ← eval.cells.path_segments heap x.base
      let b ← eval.query.canon.starts_with (alloc.vec.Vec.deref base) (alloc.vec.Vec.deref segs)
      massert (b = true)) else ok ()) = ok () := by
    split
    · obtain ⟨base, hb, hbr, -⟩ := spec_imp_exists
        (Encode.path_segments_spec heap hW.wf x.base _ hxb)
      rw [hb, bind_ok]
      obtain ⟨b, hb2, hbv⟩ := spec_imp_exists (starts_with_spec
        (pre := alloc.vec.Vec.deref base) (segs := alloc.vec.Vec.deref segs)
        (by simpa [alloc.vec.Vec.deref] using hbr) hseg')
      rw [hb2, bind_ok]
      subst hbv
      simp [massert, hpre]
    · rfl
  rw [hck, bind_ok]
  have hpl : ρ.frame.instance.path.length ≤ heap.cells.val.length := placeRep_path_le hW.wf hp
  have hwl0 := hW.small_le
  step with (with_call (innermost_root_spec (segs := alloc.vec.Vec.deref segs) hseg'
    (by simp [alloc.vec.Vec.deref]; rw [hsegs.length_eq]; omega))) as
    ⟨len, rootCall, hl0, hlr, hlmax⟩
  step with (with_call (canonical_of_allocationsLF hwe hens hW hp hA)) as
    ⟨c1, W1, heap1, canonCall, ps1, T1, π', hst, hc1, hdone, hcan, hfc1, memo, allocatedId, produced, ensured⟩
  have hG1 : GoodMet w T1 := hGM _ hst.state.run
  have hFx1 : NodesFixed w T1 a := nodesFixed_T_mono hst.tpre hFx
  have hbl : (a.base node.val).length = x.base_len.val := hxl.symm
  have hge : x.base_len.val ≤ len.val := by
    rcases (hfxN hFx).2 with h0 | hr0
    · rw [← hbl, h0]; simp
    · rw [← hbl]
      exact hlmax _ ((ElemProvP.rootAt_pre hpre le_rfl).2 hr0)
  have hnlt : ¬ len < x.base_len := by
    intro hlt'
    have : len.val < x.base_len.val := hlt'
    omega
  simp only [hnlt, not_false_eq_true, massert, ↓reduceIte, bind_ok]
  have hnd1 : ps1.Nodup := hst.state.rep.table.2.1
  have hwl1 := hst.stateL.small_le
  have hp1 : PlaceRep nodes heap1 q ρ := placeRep_mono (nodesMono_refl nodes) hst.ext hp
  have hpl1 : ρ.frame.instance.path.length ≤ heap1.cells.val.length := placeRep_path_le hst.state.wf hp1
  have hM1 : MachRep vals heap1 ps1 M a := machRep_ps_mono hst.pre (machRep_mono hst.ext h)
  by_cases heq : len = x.base_len
  · -- the read is in the node: its own canonical place
    simp only [heq, ↓reduceIte]
    have hinn : Innermost ρ.frame.instance.path (a.base node.val).length := by
      rw [hbl, ← heq]
      by_cases hz : len.val = 0
      · exact Or.inl ⟨hz, hl0 hz⟩
      · exact Or.inr ⟨hlr hz, hlmax⟩
    have hdρ : Done w T1 ρ ρ := done_local E hG1 (hfxN hFx1).1 hpre hinn
    have hπ' : π' = ρ := done_unique hdone hdρ
    subst hπ'
    have hmem : π' ∈ ps1 := List.mem_of_getElem? hc1
    step with world_id_spec hwe hst.state.wf hst.state.rep hp1 (by omega) as
      ⟨i, W2, ps2, hps2, hid2, hrep2, hpad, hpre2⟩
    have hps2e : ps2 = ps1 := by
      rcases hps2 with e | ⟨hn', -⟩
      · exact e
      · exact absurd hmem hn'
    subst hps2e
    have hW2 : W2 = W1 := QueryWorld.padded_zero (by simpa using hpad)
    subst hW2
    have hi : i = c1 := usize_ext ((List.Nodup.getElem?_inj
      (List.getElem?_eq_some_iff.mp hid2).1 hnd1).mp (hid2.trans hc1.symm))
    subst hi
    simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
    step with (with_call (meet_spec hM1 hnd1 hn hc1 (by omega) hroomW)) as ⟨M', meetCall, hM', meetWrites, hsame, hwork⟩
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsame
    exact ⟨ps2, T1, π', cMeet a node.val π', hst, memo, hdρ, hmem, ⟨_, hc1, hfc1⟩, hM',
      entryBase_meet hE _ _,
      nodesFixed_meet hFx1 _ _ (Or.inr (hfxN hFx1)), Or.inl ⟨hinn, rfl, rfl⟩, workStep_meet hn hwork,
      workMet_meet hn hc1 hwork, aExt_meet a _ _, s1, s4, s6,
      by rw [s5]; omega, by rw [s7]; omega, by rw [s3]; omega,
      ⟨meetWrites,x,segs,hx,copy,baseCopy,len,_,_,_,rootCall,canonCall,.inl ⟨heq,meetCall⟩⟩,allocatedId,produced⟩
  · -- the read enters a deeper region
    simp only [heq, ↓reduceIte]
    have hlt' : x.base_len.val < len.val := by
      have : len.val ≠ x.base_len.val := fun h' => heq (usize_ext h')
      omega
    have hlz : len.val ≠ 0 := by omega
    have hrl := hlr hlz
    have hll : len.val ≤ ρ.frame.instance.path.length := hrl.le_length
    step with (with_call (alloc.vec.Vec.index_Range_spec segs { start := x.base_len, «end» := len }
      (by simp; omega) (by simp; rw [hsegs.length_eq]; exact hll))) as ⟨s1, sliceCall, hs1v, hs1l⟩
    set P := (ρ.frame.instance.path.drop (a.base node.val).length).take
      (len.val - (a.base node.val).length) with hPdef
    have hs1 : List.Forall₂ SegRep s1.val P := by
      rw [hs1v, hPdef, hbl]
      simpa [List.slice] using List.forall₂_take (len.val - x.base_len.val)
        (List.forall₂_drop x.base_len.val hsegs)
    have hs1len : s1.val.length ≤ ρ.frame.instance.path.length := by
      rw [hs1.length_eq, hPdef]; simp
    step with (with_call (path_of_route_L hst.stateL hp1 (a.base node.val).length len.val s1 hs1 (by omega)
      (fun hb => hUρ T1 π' hst.tpre hst.state.run hdone hb len.val hrl hlmax))) as
      ⟨path, heap2, pathCall, hpath, hst2⟩
    have hext2 := hst2.ext
    have hw2 := hst2.stateL.wf
    have hπp : π'.frame.instance.path.length ≤ heap1.cells.val.length :=
      table_path_le hst.state.wf hst.state.rep.table hc1
    have hsite1 : SiteSpec nodes W1.ctx w := by rw [hst.state.hctx]; exact hsite
    have hT2 : PlaceTableRep nodes heap2 W1.table ps1 := (worldRep_mono hext2 hst.state.rep).table
    step with (with_call (node_of_specL (machRep_mono hext2 hM1) hE (hst.trans hst2).stateL hsite1 hc1
      (done_rooted hG1 hdone ⟨_, hrl⟩) (done_root_site E hG1 hdone)
      (fun n hn _ => done_cover hG1 (hTC _ hst.state.run) hdone n hn)
      hroomN hroomI)) as
      ⟨t, M1, W2, heap3, nodeCall, hW2e, hst3', region, hsg, hcl, hne, a1, hMa1, hE1, ha1, ht, hte,
        hinn1, hl1, hb1⟩
    have hext3 := hst3'.ext
    have hw3 := hst3'.stateL.wf
    subst hW2e
    obtain ⟨g1, g2, g3, g4, g5⟩ := hsg
    have hP3 : PathRep heap3 path.val P := pathRep_mono hext3 hpath
    step with (with_call (insert_spec M1.edge_index (node, path, t) (alloc.vec.Vec.len M1.out.edges) hMa1.edgesWf
      (fun _ => by rw [g4]; exact hroomE))) as ⟨b, kt, edgeCall, hins, hkt⟩
    have hklen : kt.entries.val.length ≤ M.edge_index.entries.val.length + 1 := by
      rw [← g4]
      rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
      · rw [he]; simp
      · rw [he]; omega
    have hst3 : MStepL nodes Λ ctx w wid G W heap ps T W2 heap3 ps1 T1 :=
      hst.trans (hst2.trans hst3')
    have ha1n : a.nodes ≤ a1.nodes := by rcases ha1 with rfl | e <;> [exact le_rfl; (rw [e]; simp [cNode])]
    have hFxa1 : NodesFixed w T1 a1 := by
      rcases ha1 with rfl | e
      · exact hFx1
      · rw [e]
        refine nodesFixed_node hFx1 ?_ ?_ _
        · obtain ⟨s, hfx, hr⟩ := done_fixed hG1 hdone
          have hroot : RootAt (Place.path π') (a1.base t.val).length := by
            rcases hinn1 with ⟨h0, -⟩ | ⟨hr', -⟩
            · exact absurd h0 hl1
            · exact hr'
          have := fixedIn_take hfx (hr _ hroot)
          rw [← hb1] at this
          exact this
        · right
          rcases hinn1 with ⟨h0, -⟩ | ⟨hr', -⟩
          · exact absurd h0 hl1
          · have hle : (a1.base t.val).length ≤ (π'.frame.instance.path.take
                (a1.base t.val).length).length := by
              simp; exact hr'.le_length
            have := (ElemProvP.rootAt_pre (List.take_prefix (a1.base t.val).length
              π'.frame.instance.path) hle).1 hr'
            rw [← hb1] at this
            exact this
    have hfin : ∀ (v : alloc.vec.Vec eval.query.machine.Edge),
        v.val = (if b then M1.out.edges.val ++ [⟨node, path, t⟩] else M1.out.edges.val) →
        MachRep vals heap3 ps1 { M1 with out := { M1.out with edges := v }, edge_index := kt }
          (cEdge a1 (node.val, P, t.val)) := fun v hv => machRep_edge hMa1 hw3 hP3 hins hkt hv
    have hnode1 : node.val < a1.nodes := by omega
    have hrest : ∀ (v : alloc.vec.Vec eval.query.machine.Edge),
        v.val = (if b then M1.out.edges.val ++ [⟨node, path, t⟩] else M1.out.edges.val) →
        (if b then M1.out.edges.push ⟨node,path,t⟩ else ok M1.out.edges) = ok v →
        v.val.length ≤ M.out.edges.val.length + 1 →
        eval.query.machine.Machine.meet
          { M1 with out := { M1.out with edges := v }, edge_index := kt } t c1 ⦃ r => ∃ ps' T' π'' a',
          MStepL nodes Λ ctx w wid G W heap ps T W2 heap3 ps' T' ∧ PrivateKeep W heap W2 heap3 ∧ Done w T' ρ π'' ∧ π'' ∈ ps' ∧
          (∃ c : Nat, ps'[c]? = some π'' ∧ W2.finished.val[c]? = some true) ∧
          MachRep vals heap3 ps' r a' ∧ EntryBase a' ∧ NodesFixed w T' a' ∧
          RouteStep a node.val ρ π'' a' ∧ WorkStep M.work.val r.work.val a a' ∧
          WorkMet ps' M.work.val r.work.val a a' ∧ AExt a a' ∧
          r.out.closure = M.out.closure ∧ r.out.givens = M.out.givens ∧ r.classes = M.classes ∧
          r.nodes.entries.val.length ≤ M.nodes.entries.val.length + 1 ∧
          r.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + 1 ∧
          r.out.edges.val.length ≤ M.out.edges.val.length + 1 ∧
          RouteWork M W heap node q r ∧ ∃ id, EnsureProduction nodes W.ctx w wid G ps ps' T T' id ρ ⦄ := by
      intro v hv pushCall hvl
      have hMe := hfin v hv
      refine spec_mono (with_call (meet_spec hMe hnd1 (by simp [cEdge]; exact ht) hc1 (by omega)
        (by simp; rw [g5]; exact hroomW))) ?_
      rintro M' ⟨meetCall,hM',meetWrites, ⟨s1', s2', s3', s4', s5', s6', s7'⟩, hwork⟩
      refine ⟨ps1, T1, π', cMeet (cEdge a1 (node.val, P, t.val)) t.val π', hst3, memo.extend (heapExtends_trans hext2 hext3), hdone,
        List.mem_of_getElem? hc1, ⟨_, hc1, hfc1⟩, hM', ?_, ?_, ?_, ?_, ?_, ?_,
        by rw [s1']; exact g1, by rw [s4']; exact g3, by rw [s6']; exact hcl,
        by rw [s5']; exact hne, by rw [s7']; exact hklen, by rw [s3']; exact hvl,
        ⟨(region.1.trans (.edge edgeCall hv)).trans meetWrites,x,segs,hx,copy,baseCopy,
          len,c1,W2,heap1,rootCall,canonCall,
          .inr ⟨heq,s1,path,heap2,t,M1,heap3,_,sliceCall,Machine.GlobalBytes.pathBuilt pathCall (closeCells hst2.stateL),nodeCall,region,
            ⟨.edge edgeCall hv,b,kt,v,edgeCall,pushCall,rfl⟩,meetCall,meetWrites⟩⟩,
        allocatedId,produced⟩
      · exact entryBase_meet (a := cEdge a1 (node.val, P, t.val)) hE1 t.val π'
      · exact nodesFixed_meet (nodesFixed_edge hFxa1 _) t.val π' (Or.inl (Or.inr (by simp [cEdge, hte])))
      · refine Or.inr ⟨len.val, a1, t.val, by omega, Or.inr ⟨hrl, hlmax⟩, ha1, ht, hte, rfl⟩
      · have hw' := workStep_meet (M := { M1 with out := { M1.out with edges := v }, edge_index := kt })
          (by simp [cEdge]; exact ht) hwork
        rw [show ({ M1 with out := { M1.out with edges := v }, edge_index := kt } :
          eval.query.machine.Machine).work = M.work from g5] at hw'
        refine workStep_congr hw' ?_
        rw [pcount_edge]
        rcases ha1 with rfl | e
        · rfl
        · rw [e, pcount_node]
      · have hw' := workMet_meet (ps := ps1)
          (by simp [cEdge]; exact ht) hc1 hwork
        rw [show ({ M1 with out := { M1.out with edges := v }, edge_index := kt } :
          eval.query.machine.Machine).work = M.work from g5] at hw'
        refine workMet_trans ?_ hw' (aExt_meet _ _ _)
        rcases ha1 with rfl | e
        · exact workMet_edge _ _ _ _
        · rw [e]
          exact workMet_trans (workMet_node _ _ _ _ _) (workMet_edge _ _ _ _) (aExt_edge _ _)
      · refine AExt.trans ?_ (aExt_meet _ _ _)
        rcases ha1 with rfl | e
        · exact aExt_edge _ _
        · rw [e]
          exact (aExt_node _ _ _).trans (aExt_edge _ _)
    cases b with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨v, hv, hvv⟩ := QuerySearch.vpush_ok M1.out.edges
        (⟨node, path, t⟩ : eval.query.machine.Edge) (by rw [g2]; exact hroomV)
      rw [hv, bind_ok]
      refine spec_bind (hrest v (by simpa using hvv) hv (by rw [hvv, g2]; simp)) ?_
      intro M' hM'
      rw [spec_ok]
      exact hM'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine spec_bind (hrest M1.out.edges (by simp) rfl (by rw [g2]; omega)) ?_
      intro M' hM'
      rw [spec_ok]
      exact hM'

end Lemma.Link.QueryClose
