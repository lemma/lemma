module
public import Proofs.Query.CloseScans
public import Proofs.Query.RustCloseGivenL
public import Proofs.Query.RustCloseVisitLoop
public import Proofs.Query.RoomLedgerEntryOrigin

/-! Route B, layer 6 (rd-run-20): **the loop of `Machine::visit` over the reads of a record, in the
ledger** (`visit_loop_specL`): `follows` (`follows_specL`) and `route` (`route_specL`) of each read;
no room on the world, the keys `route` interns covered (`RouteCover`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool} {G : List Key → Prop}

/-- **The loop of `Machine::visit`** over the reads of the record `r`, from the node `node`: in a
step of the world, the closure grown from `a0` (`AExt`, `WorkMet`), and each read that follows routed
(`RoutedR`) to its canonical place, finished. -/
theorem visit_loop_specL (E : Demand.Env w A L) (hwe : WfExprs nodes) (hsite : SiteSpec nodes ctx w)
    (hGM : ∀ T, G T → GoodMet w T) (hTC : ∀ T, G T → TabCover Λ.U w T)
    {Ask : List Key → Place → Prop} {vals : List eval.request.ReqVal}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    {M0 : eval.query.machine.Machine} {a0 : AClosed} {kind : ClosureKind} {node : Usize}
    (hW : MWorldL nodes Λ ctx w wid G W0 heap0 ps0 T0) (hk : KindRep M0.out.closure kind)
    (h : MachRep vals heap0 ps0 M0 a0) (hE : EntryBase a0) (hFx : NodesFixed w T0 a0)
    (hn : node.val < a0.nodes) (hu : Used a0 node.val) (hcl0 : Clean a0) (hei0 : EntryIn a0)
    {π : Place} (hπ : π ∈ a0.places node.val)
    (hinn : Innermost (Place.path π) (a0.base node.val).length) (horig : EntryOrigins w T0 a0)
    (r : eval.query.table.Record)
    (hrd : ∀ u ∈ r.reads.items.val, ∃ ρ, ps0[u.val]? = some ρ ∧
      EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask ρ ∧
      (∀ T', T0 <+: T' → Ask T' ρ) ∧ a0.base node.val <+: ρ.frame.instance.path ∧
      RouteAfter Λ.U w G T0 (a0.base node.val).length ρ ∧ MayReadOwn w π ρ)
    (hroomN : a0.nodes + r.reads.items.val.length + 1 < Usize.max)
    (hroomI : M0.nodes.entries.val.length + r.reads.items.val.length + 2 ≤ Usize.max)
    (hroomE : M0.edge_index.entries.val.length + r.reads.items.val.length + 2 ≤ Usize.max)
    (hroomV : M0.out.edges.val.length + r.reads.items.val.length < Usize.max)
    (hroomW : M0.work.val.length + r.reads.items.val.length < Usize.max) :
    eval.query.machine.Machine.visit_loop M0 W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 node r 0#usize ⦃ res => ∃ M' W' heap' ps' T' a',
      res = (M', tup W' (heap', r.global)) ∧
      MStepL nodes Λ ctx w wid G W0 heap0 ps0 T0 W' heap' ps' T' ∧ PrivateKeep W0 heap0 W' heap' ∧
      OwnScan node r.reads.items.val M0 W0 heap0 r.reads.items.val.length M' W' heap' ∧
      VisitCalls nodes ctx w wid G (MayReadOwn w π) ps0 T0 ps' T' ∧
      MachRep vals heap' ps' M' a' ∧ EntryBase a' ∧ NodesFixed w T' a' ∧
      WorkMet ps' M0.work.val M'.work.val a0 a' ∧ AExt a0 a' ∧
      a'.nodes ≤ a0.nodes + r.reads.items.val.length ∧
      M'.work.val.length ≤ M0.work.val.length + r.reads.items.val.length ∧
      M'.out.closure = M0.out.closure ∧ M'.out.givens = M0.out.givens ∧ M'.classes = M0.classes ∧
      M'.nodes.entries.val.length ≤ M0.nodes.entries.val.length + r.reads.items.val.length ∧
      M'.edge_index.entries.val.length ≤
        M0.edge_index.entries.val.length + r.reads.items.val.length ∧
      M'.out.edges.val.length ≤ M0.out.edges.val.length + r.reads.items.val.length ∧
      Clean a' ∧ EntryIn a' ∧ EntryOrigins w T' a' ∧ LoopNew w kind r.reads.items.val ps0 node.val a0 T' ps' W' a' ∧
      (∀ e ∈ a'.edges, e ∈ a0.edges ∨ ∃ u ∈ r.reads.items.val, ∃ ρ, ps0[u.val]? = some ρ ∧
        Closure.Follows w kind ρ ∧ ∃ π', Done w T' ρ π' ∧ RouteEdge a' node.val ρ π' e) ∧
      ∀ u ∈ r.reads.items.val, ∀ ρ, ps0[u.val]? = some ρ → Closure.Follows w kind ρ →
        ∃ π', Done w T' ρ π' ∧ (∃ c : Nat, ps'[c]? = some π' ∧ W'.finished.val[c]? = some true) ∧
          RoutedR a' node.val ρ π' ⦄ := by
  set n := r.reads.items.val.length with hnd
  unfold eval.query.machine.Machine.visit_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.machine.Machine × WTup (eval.heap.Heap × Usize) =>
      n - (wx q.2).2.val)
    (inv := fun q => ∃ (W1 : eval.query.world.World) (heap1 : eval.heap.Heap) (i : Usize)
      (ps1 : List Place) (T1 : List Key) (a1 : AClosed),
      q.2 = tup W1 (heap1, i) ∧ i.val ≤ n ∧
      MStepL nodes Λ ctx w wid G W0 heap0 ps0 T0 W1 heap1 ps1 T1 ∧ PrivateKeep W0 heap0 W1 heap1 ∧
      OwnScan node r.reads.items.val M0 W0 heap0 i.val q.1 W1 heap1 ∧
      VisitCalls nodes ctx w wid G (MayReadOwn w π) ps0 T0 ps1 T1 ∧
      MachRep vals heap1 ps1 q.1 a1 ∧ EntryBase a1 ∧ NodesFixed w T1 a1 ∧
      WorkMet ps1 M0.work.val q.1.work.val a0 a1 ∧ AExt a0 a1 ∧
      a1.nodes ≤ a0.nodes + i.val ∧ q.1.work.val.length ≤ M0.work.val.length + i.val ∧
      q.1.out.closure = M0.out.closure ∧ q.1.out.givens = M0.out.givens ∧
      q.1.classes = M0.classes ∧
      q.1.nodes.entries.val.length ≤ M0.nodes.entries.val.length + i.val ∧
      q.1.edge_index.entries.val.length ≤ M0.edge_index.entries.val.length + i.val ∧
      q.1.out.edges.val.length ≤ M0.out.edges.val.length + i.val ∧
      Clean a1 ∧ EntryIn a1 ∧ EntryOrigins w T1 a1 ∧
      LoopNew w kind (r.reads.items.val.take i.val) ps0 node.val a0 T1 ps1 W1 a1 ∧
      (∀ e ∈ a1.edges, e ∈ a0.edges ∨ ∃ u ∈ r.reads.items.val.take i.val, ∃ ρ, ps0[u.val]? = some ρ ∧
        Closure.Follows w kind ρ ∧ ∃ π', Done w T1 ρ π' ∧ RouteEdge a1 node.val ρ π' e) ∧
      ∀ u ∈ r.reads.items.val.take i.val, ∀ ρ, ps0[u.val]? = some ρ → Closure.Follows w kind ρ →
        ∃ π', Done w T1 ρ π' ∧ (∃ c : Nat, ps1[c]? = some π' ∧ W1.finished.val[c]? = some true) ∧
          RoutedR a1 node.val ρ π')
  · rintro ⟨M1, q⟩ ⟨W1, heap1, i, ps1, T1, a1, hq, hil, hst, memo, scan, history, hM1, hE1, hFx1, hWM, hAE, ha1n,
      hwk, hcl, hgv, hcs, hne, hee, hve, hcl1, hei1, hor1, hnew, hedg, hdone⟩
    dsimp only at hq hM1 hWM hwk hcl hgv hcs hne hee hve
    subst hq
    simp only [tup]
    unfold eval.query.machine.Machine.visit_loop.body
    have hn1 : node.val < a1.nodes := lt_of_lt_of_le hn hAE.nodes
    have hu1 : Used a1 node.val := used_ext hAE hn hu
    have hb1 : a1.base node.val = a0.base node.val := (hAE.old _ hn).1
    by_cases hlt : i < alloc.vec.Vec.len r.reads.items
    · have hlt' : i.val < n := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨u, hu'⟩ : ∃ u, r.reads.items.val[i.val]? = some u :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hu', bind_ok]
      have humem : u ∈ r.reads.items.val := List.mem_of_getElem? hu'
      obtain ⟨ρ, hρ0, hens, hAsk, hpre, hcov, hown⟩ := hrd u humem
      have hρ1 : ps1[u.val]? = some ρ := getElem?_of_prefix hst.pre hρ0
      have htake : r.reads.items.val.take (i.val + 1) = r.reads.items.val.take i.val ++ [u] := by
        rw [List.take_add_one, hu']; rfl
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      replace hi1v : i1.val = i.val + 1 := by simpa using hi1v
      have hk1 : KindRep M1.out.closure kind := by rw [hcl]; exact hk
      refine spec_bind (with_call (placeTable_place_spec hst.state.rep.table hρ1)) ?_
      rintro qp ⟨placeCall,hqp, -⟩
      refine spec_bind (with_call (follows_specL (M := M1) (W := W1) hk1 hwe hens hst.stateL hqp
        (hAsk T1 hst.tpre))) ?_
      rintro ⟨b, W2, heap2⟩ ⟨followCall,ps2, T2, hst2, keep2, hb, followOrigin⟩
      dsimp only at hst2 hb
      have hist2 := history.advance hst.tpre hst.state.run hst2.tpre hst2.pre hown followOrigin
      have hst12 := hst.trans hst2
      have hM1' : MachRep vals heap2 ps2 M1 a1 := machRep_ps_mono hst2.pre (machRep_mono hst2.ext hM1)
      have hFx1' : NodesFixed w T2 a1 := nodesFixed_T_mono hst2.tpre hFx1
      cases b with
      | false =>
        simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [hi1, bind_ok, spec_ok]
        refine ⟨⟨W2, heap2, i1, ps2, T2, a1, rfl, by omega, hst12, memo.trans keep2,
          by rw [hi1v]; exact .next scan hu' placeCall followCall keep2 ⟨rfl,rfl,rfl⟩, hist2, hM1', hE1, hFx1',
          workMet_ps_mono hst2.pre hWM, hAE, by omega, (by dsimp only; omega), hcl, hgv, hcs,
          (by dsimp only; omega), (by dsimp only; omega), (by dsimp only; omega), hcl1, hei1,
          entryOrigins_noNew hor1 hst2.tpre (AExt.refl a1) (fun _ hlo hhi => by omega),
          loopNew_mono (fun u hu => by rw [hi1v, htake]; exact List.mem_append_left _ hu)
            hst2.tpre hst2.pre hst2.keeps hnew, ?_, ?_⟩, ?_⟩
        · intro e he
          rcases hedg e he with h1 | ⟨u', hu', ρ', e1, e2, π'', e3, e4⟩
          · exact Or.inl h1
          · exact Or.inr ⟨u', by rw [hi1v, htake]; exact List.mem_append_left _ hu', ρ', e1, e2,
              π'', done_prefix hst2.tpre e3, e4⟩
        · intro v hv σ hσ hf
          rw [hi1v, htake] at hv
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨π', hd, ⟨c, hc1, hc2⟩, hrt⟩ := hdone v hv σ hσ hf
            exact ⟨π', done_prefix hst2.tpre hd, ⟨c, getElem?_of_prefix hst2.pre hc1,
              fin_keep hst2.keeps hc2⟩, hrt⟩
          · simp only [List.mem_singleton] at hv
            subst hv
            rw [hρ0] at hσ
            cases hσ
            exact absurd (hb.mpr hf) (by simp)
        · dsimp only; omega
      | true =>
        simp only [Std.uncurry_apply_pair, ↓reduceIte]
        refine spec_bind (with_call (route_specL E hwe hsite hGM hTC hst2.stateL hM1' hE1 hFx1' hn1 (Or.inl hu1)
          (placeRep_mono (nodesMono_refl nodes) hst2.ext hqp) (by rw [hb1]; exact hpre) hens
          (hAsk T2 hst12.tpre) (by rw [hb1]; exact hcov.prefix hst12.tpre) (by omega) (by omega) (by omega)
          (by omega) (by omega))) ?_
        rintro ⟨M3, W3, heap3⟩ ⟨routeCall,ps3, T3, π', a3, hst3, keep3, hd3, -, hfin3, hM3, hE3, hFx3, hRS,
          hWS, hWM3, hAE3, c1, c2, c3, c4, c5, c6, routeWork, routeProduced⟩
        dsimp only at hst3 hd3 hfin3 hM3 hFx3 hWM3 c1 c2 c3 c4 c5 c6 hWS
        rw [hi1]
        simp only [Std.uncurry_apply_pair, bind_ok, spec_ok]
        have hwkS : M3.work.val.length ≤ M1.work.val.length + 1 := by
          rcases hWS with ⟨e, -⟩ | ⟨y, e, -⟩ <;> rw [e] <;> simp
        have hn3 := routeStep_nodes hRS
        refine ⟨⟨W3, heap3, i1, ps3, T3, a3, rfl, by omega, hst12.trans hst3, (memo.trans keep2).trans keep3,
          by rw [hi1v]; exact .next scan hu' placeCall followCall keep2 ⟨routeCall,routeWork,keep3⟩,
          hist2.advance hst12.tpre hst2.state.run hst3.tpre hst3.pre hown (.inr (hst2.state.hctx ▸ routeProduced)), hM3, hE3, hFx3,
          workMet_trans (workMet_ps_mono (hst2.pre.trans hst3.pre) hWM) hWM3 hAE3,
          hAE.trans hAE3, by omega, by omega, by rw [c1]; exact hcl, by rw [c2]; exact hgv,
          by rw [c3]; exact hcs, by omega, by omega, by omega, routeStep_clean hRS hn1 hcl1,
          routeStep_entryIn hRS hei1,
          entryOrigins_route hor1 (hst2.tpre.trans hst3.tpre) hAE3 hn1
            ((hAE.old _ hn).2.2.subset hπ) (by rwa [hb1]) hown hd3 hE3 hRS, ?_, ?_, ?_⟩, ?_⟩
        · intro m σ hm hσ
          have hp13 := hst2.pre.trans hst3.pre
          have ht13 := hst2.tpre.trans hst3.tpre
          rcases routeStep_new hRS m σ hσ with h1 | ⟨hσπ, hcase⟩
          · have hm1 : m < a1.nodes := by
              by_contra hc
              rw [hcl1 m (by omega)] at h1
              simp at h1
            rcases hnew m σ hm1 h1 with h2 | ⟨u', hu', ρ', e1, e2, e3, ⟨c, hc1, hc2⟩, e5⟩
            · exact Or.inl h2
            · refine Or.inr ⟨u', by rw [hi1v, htake]; exact List.mem_append_left _ hu', ρ', e1, e2,
                done_prefix ht13 e3, ⟨c, getElem?_of_prefix hp13 hc1,
                  fin_keep hst3.keeps (fin_keep hst2.keeps hc2)⟩, ?_⟩
              rcases e5 with e5 | ⟨e5, lbl, hl⟩
              · exact Or.inl e5
              · right
                rw [(hAE3.old m hm1).2.1]
                exact ⟨e5, lbl, hAE3.edges.subset hl⟩
          · subst hσπ
            refine Or.inr ⟨u, by rw [hi1v, htake]; simp, ρ, hρ0, hb.mp rfl, hd3, hfin3, ?_⟩
            rcases hcase with ⟨hmn, hπρ, hinn⟩ | ⟨-, he⟩
            · left
              rw [hb1] at hinn
              exact ⟨hmn, hπρ, hinn⟩
            · exact Or.inr he
        · intro e he
          rcases routeStep_edges hRS hn1 e he with h1 | h1
          · rcases hedg e h1 with h2 | ⟨u', hu', ρ', e1, e2, π'', e3, e4⟩
            · exact Or.inl h2
            · exact Or.inr ⟨u', by rw [hi1v, htake]; exact List.mem_append_left _ hu', ρ', e1, e2,
                π'', done_prefix (hst2.tpre.trans hst3.tpre) e3, routeEdge_ext hAE3 hn1 e4⟩
          · exact Or.inr ⟨u, by rw [hi1v, htake]; simp, ρ, hρ0, hb.mp rfl, π', hd3, h1⟩
        · intro v hv σ hσ hf
          rw [hi1v, htake] at hv
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨π'', hd, ⟨c, hc1, hc2⟩, hrt⟩ := hdone v hv σ hσ hf
            exact ⟨π'', done_prefix (hst2.tpre.trans hst3.tpre) hd,
              ⟨c, getElem?_of_prefix (hst2.pre.trans hst3.pre) hc1,
                fin_keep hst3.keeps (fin_keep hst2.keeps hc2)⟩, routedR_ext hAE3 hn1 hrt⟩
          · simp only [List.mem_singleton] at hv
            subst hv
            rw [hρ0] at hσ
            cases hσ
            exact ⟨π', hd3, hfin3, routeStep_routedR hRS hn1⟩
        · omega
    · have hge : n ≤ i.val := by
        have : ¬ i.val < n := by simpa using hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      have hi : i.val = n := by omega
      rw [hi] at ha1n hwk hne hee hve hdone hnew hedg
      rw [List.take_length] at hdone hnew hedg
      exact ⟨M1, W1, heap1, ps1, T1, a1, rfl, hst, memo, by rw [← hi]; exact scan, history, hM1, hE1, hFx1, hWM, hAE, ha1n, hwk, hcl,
        hgv, hcs, hne, hee, hve, hcl1, hei1, hor1, hnew, hedg, hdone⟩
  · exact ⟨W0, heap0, 0#usize, ps0, T0, a0, rfl, by simp, MStepL.refl hW, PrivateKeep.refl W0 heap0, .start, (fun _ initial _ => initial),
      h, hE, hFx, workMet_refl _ _ _, AExt.refl _, by simp, by simp, rfl, rfl, rfl, by simp,
      by simp, by simp, hcl0, hei0, horig, fun n σ hn hσ => Or.inl ⟨hn, hσ⟩, fun e he => Or.inl he,
      by simp⟩

end Lemma.Link.QueryClose
