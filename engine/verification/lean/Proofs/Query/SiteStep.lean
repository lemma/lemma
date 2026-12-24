module
public import Proofs.Query.SiteLink

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph
open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec
open plan.occurrences.Direct.Insts
section Loop

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
  {ends : eval.query.graph.Ends} {r : Nat} {sel : Nat → Nat → Prop}
  {b0 : eval.query.graph.GraphBuilder}


theorem site_label_spec {w : eval.query.graph.SiteWalk} {b b4 : eval.query.graph.GraphBuilder}
    {d x l : Usize} (hI4 : WInv E L ends r sel b0 w b4)
    (hg4 : Grows r w w b b4)
    (hsel4 : sel d.val l.val → ∃ y, EnR b4 y ∧
        (x.val, SegPat.label l.val, y) ∈ (builderGraph b4).edges)
    (hn4 : b4.nodes.val ≤ b.nodes.val + 1)
    (he4 : b4.edges.val.length ≤ b.edges.val.length + 1)
    (hp4 : b4.pats.val.length ≤ b.pats.val.length + 1)
    (space : b.nodes.val + 4 ≤ Usize.max) :
    eval.query.graph.SiteWalk.try_after_label Lemma_irEvalTableIndexBuffer
      w.after b4 x l () ⦃ t => ∃ a : Usize, t.1 = .Ok a ∧
      let q := (t.2.1,t.2.2.1,a)
      WInv E L ends r sel b0 { w with after := q.1 } q.2.1 ∧
      Grows r w { w with after := q.1 } b q.2.1 ∧ AfR q.1 x.val l.val q.2.2.val ∧
      (sel d.val l.val → ∃ y, EnR q.2.1 y ∧
        (x.val, SegPat.label l.val, y) ∈ (builderGraph q.2.1).edges) ∧
      q.2.1.nodes.val ≤ b.nodes.val + 2 ∧ q.2.1.edges.val.length ≤ b.edges.val.length + 1 ∧
      q.2.1.pats.val.length ≤ b.pats.val.length + 1 ⦄ := by
  have hcnt4 := hI4.count
  unfold eval.query.graph.SiteWalk.try_after_label
  refine spec_bind (get_spec w.after (x, l, 0#usize) hI4.wf_af) ?_
  intro o ho
  cases o with
  | some a2 =>
    simp only [Option.map_some] at ho
    simp only [spec_ok]
    exact ⟨a2,rfl,hI4, hg4, ho.symm, hsel4, by omega, he4, hp4⟩
  | none =>
    simp only [Option.map_none] at ho
    obtain ⟨⟨a2, b6⟩, hfr, ha2, hn6, hl6, -, hpp6, hpk6, hee6, hek6, hen6⟩ :=
      spec_imp_exists (fresh_spec b4 (by omega))
    simp only at ha2 hn6 hl6 hpp6 hpk6 hee6 hek6 hen6
    obtain ⟨⟨added, kt⟩, hins, hIns, hwkt⟩ := spec_imp_exists
      (insert_spec w.after (x, l, 0#usize) a2 hI4.wf_af (fun _ => by omega))
    simp only [hfr,Lemma_irEvalTableIndexBuffer.remember,hins,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    obtain ⟨hI6, haf6, hafm6, hgr6, hEn6⟩ :=
      after_insert_inv hI4 ha2 hn6 hl6 hpp6 hpk6 hee6 hek6 hen6 hIns hwkt ho.symm
    refine ⟨a2,rfl,hI6, hg4.trans ⟨fun _ _ h => h, hafm6, fun z hz => (hEn6 z).mpr hz,
      fun e he => by rw [hgr6]; exact he, fun _ h => h, fun _ _ h => Or.inl h⟩,
      haf6, fun hs => ?_, by omega, by rw [hee6]; exact he4, by rw [hpp6]; exact hp4⟩
    obtain ⟨z, hz, hin⟩ := hsel4 hs
    exact ⟨z, (hEn6 z).mpr hz, by rw [hgr6]; exact hin⟩

theorem site_link_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (hI : WInv E L ends r sel b0 w b) (h0 : 0 < b0.nodes.val) {d x f : Usize}
    {v : alloc.vec.Vec (eval.heap.Seg × Usize)} (hv : E.val[d.val]? = some v)
    (hdw : NodeOf r (AtR w.at) d.val x.val)
    {seg : eval.heap.Seg} (hmem : (seg,f) ∈ v.val) (hfE : f.val < E.val.length)
    (hnp : ∀ k, seg ≠ .Position k) (hLd : LdR L f.val)
    (hb : b.nodes.val + 8 ≤ Usize.max / 2 ∧ b.edges.val.length + 8 ≤ Usize.max / 2 ∧
          b.pats.val.length + 8 ≤ Usize.max / 2) :
    w.try_link Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _)
      ctx b d x (seg,f) () ⦃ t => t.1 = .Ok () ∧ let q := (t.2.1,t.2.2.1)
        WInv E L ends r sel b0 q.1 q.2 ∧ Grows r w q.1 b q.2 ∧
        EntryDone L sel d.val x.val q.1 q.2 (seg, f) ∧ q.2.nodes.val ≤ b.nodes.val + 3 ∧
        q.2.edges.val.length ≤ b.edges.val.length + 3 ∧
        q.2.pats.val.length ≤ b.pats.val.length + 3 ∧
        q.1.stack.val.length + w.at.entries.val.length =
          w.stack.val.length + q.1.at.entries.val.length ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  have hcnt := hI.count
  have hstl := hI.stack_len
  unfold eval.query.graph.SiteWalk.try_link
  cases seg with
  | Position k => exact absurd rfl (hnp k)
  | Application nm =>
    have hEd : EdR E d.val (.application nm.val) f.val :=
      ⟨v, hv, _, hmem, rfl, Or.inl ⟨nm, rfl, rfl⟩⟩
    obtain ⟨⟨z, w1, b1, ⟨⟩⟩, hno, y, eq, hI1, hat1, hy1, haf1, hatm1, hst1, hfr1, hn1, hee1, hpp1, hl1,
      hgr1, -, -, hbal1⟩ := spec_imp_exists (node_of_spec hI f hfE ⟨by omega, by omega, by omega⟩)
    simp only at hI1 hat1 hy1 haf1 hatm1 hst1 hfr1 hn1 hee1 hpp1 hl1 hgr1 hbal1
    change z = .Ok y at eq
    subst z
    simp only [hno, bind_ok, uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨⟨ad, b2⟩, hed, hI2, hin2, hkeep2, hn2, hl2, hel2, hpl2⟩ := spec_imp_exists
      (edge_walk_spec hI1 (x := x) (y := y)
        (hI1.node_lt h0 (nodeOf_mono hatm1 hdw)) hy1 (.Application nm)
        (Or.inl ⟨d.val, nodeOf_mono hatm1 hdw, Or.inl ⟨nm.val, f.val, hEd, hLd, rfl, hat1⟩⟩)
        ⟨by rw [hpp1]; omega, by rw [hee1]; omega⟩)
    simp only at hI2 hin2 hkeep2 hn2 hl2 hel2 hpl2
    simp only [direct_edge_call hed, bind_ok, uncurry, spec_ok]
    refine ⟨trivial,hI2, ⟨hatm1, fun _ _ _ h => by rw [haf1]; exact h,
      fun z hz => by unfold EnR at hz ⊢; rw [hl2, hl1]; exact hz,
      fun e he => hkeep2 e (by rw [hgr1]; exact he), hst1, hfr1⟩,
      fun _ => ⟨fun nm' hnm' => ?_, fun l hl => by simp at hl⟩,
      by rw [hn2]; omega, by rw [hee1] at hel2; omega, by rw [hpp1] at hpl2; omega, hbal1⟩
    simp only [eval.heap.Seg.Application.injEq] at hnm'
    subst hnm'
    exact ⟨y.val, hat1, hin2⟩
  | Label l =>
    have hEd : EdR E d.val (.label l.val) f.val :=
      ⟨v, hv, _, hmem, rfl, Or.inr ⟨l, rfl, rfl⟩⟩
    refine spec_bind (end_edge_walk_spec hI h0 hdw hEd hLd hp hT hsel
      ⟨by omega,by omega,by omega⟩) ?_
    rintro ⟨r4,b4,⟨⟩⟩ ⟨eq,hI4,hg4,hsel4,hn4,he4,hp4⟩
    change r4 = .Ok () at eq
    subst r4
    dsimp only at hI4 hg4 hsel4 hn4 he4 hp4
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (site_label_spec hI4 hg4 hsel4 hn4 he4 hp4 (by omega)) ?_
    rintro ⟨r5, kt, b5, ⟨⟩⟩ ⟨a1,eq,hI5, hg5, haf5, hsel5, hn5, he5, hp5⟩
    change r5 = .Ok a1 at eq
    subst r5
    simp only [uncurry,bind_ok]
    simp only at hI5 hg5 haf5 hsel5 hn5 he5 hp5
    have hd5 : NodeOf r (AtR ({ w with after := kt } : eval.query.graph.SiteWalk).at)
        d.val x.val := hdw
    obtain ⟨⟨ad, b6⟩, hed, hI6, hin6, hkeep6, hn6, hl6, hel6, hpl6⟩ := spec_imp_exists
      (edge_walk_spec hI5 (x := x) (y := a1) (hI5.node_lt h0 hd5)
        (hI5.af_lt _ _ _ haf5).2 (.Label l)
        (Or.inl ⟨d.val, hd5, Or.inr ⟨l.val, f.val, hEd, hLd, rfl, Or.inr haf5⟩⟩)
        ⟨by omega, by omega⟩)
    simp only at hI6 hin6 hkeep6 hn6 hl6 hel6 hpl6
    simp only [direct_edge_call hed, bind_ok, uncurry]
    have hcnt6 := hI6.count
    have hstl6 := hI6.stack_len
    have hn6' : b6.nodes.val = b5.nodes.val := by rw [hn6]
    simp only at hcnt6 hstl6
    obtain ⟨⟨z, w7, b7, ⟨⟩⟩, hno,y,eq,hI7, hat7, hy7, haf7, hatm7, hst7, hfr7, hn7, hee7, hpp7,
      hl7, hgr7, -, -, hbal7⟩ := spec_imp_exists (node_of_spec hI6 f hfE
        ⟨by omega, by show w.at.entries.val.length + 2 ≤ Usize.max; omega,
          by show w.stack.val.length + 1 < Usize.max; omega⟩)
    simp only at hI7 hat7 hy7 haf7 hatm7 hst7 hfr7 hn7 hee7 hpp7 hl7 hgr7 hbal7
    change z = .Ok y at eq
    subst z
    simp only [hno, bind_ok, uncurry]
    have haf7' : AfR w7.after x.val l.val a1.val := by rw [haf7]; exact haf5
    obtain ⟨⟨ad', b8⟩, hed8, hI8, hin8, hkeep8, hn8, hl8, hel8, hpl8⟩ := spec_imp_exists
      (edge_walk_spec hI7 (x := a1) (y := y) (hI7.af_lt _ _ _ haf7').2 hy7
        .AnyPosition
        (Or.inr ⟨x.val, l.val, d.val, f.val, haf7', rfl, nodeOf_mono hatm7 hd5, hEd,
          hLd, hat7⟩)
        ⟨by rw [hpp7]; omega, by rw [hee7]; omega⟩)
    simp only at hI8 hin8 hkeep8 hn8 hl8 hel8 hpl8
    simp only [direct_edge_call hed8, bind_ok, uncurry, spec_ok]
    have hEn68 : ∀ z, EnR b6 z → EnR b8 z := fun z hz => by
      unfold EnR at hz ⊢; rw [hl8, hl7]; exact hz
    have hEn58 : ∀ z, EnR b5 z → EnR b8 z := fun z ⟨n, hn, hnz⟩ =>
      hEn68 z ⟨n, by rw [hl6]; exact hn, hnz⟩
    have hn8' : b8.nodes.val = b7.nodes.val := by rw [hn8]
    have hg58 : ∀ e ∈ (builderGraph b5).edges, e ∈ (builderGraph b8).edges :=
      fun e he => hkeep8 e (by rw [hgr7]; exact hkeep6 e he)
    have hg68 : ∀ e ∈ (builderGraph b6).edges, e ∈ (builderGraph b8).edges :=
      fun e he => hkeep8 e (by rw [hgr7]; exact he)
    refine ⟨trivial,hI8, hg5.trans ⟨hatm7, fun _ _ _ h => by rw [haf7]; exact h, hEn58, hg58,
      hst7, hfr7⟩, fun _ => ⟨fun nm hnm => by simp at hnm, fun l' hl' => ?_⟩,
      by omega, by rw [hee7] at hel8; omega, by rw [hpp7] at hpl8; omega, hbal7⟩
    simp only [eval.heap.Seg.Label.injEq] at hl'
    subst hl'
    refine ⟨fun hs => ?_, a1.val, y.val, haf7', hat7, hg68 _ hin6, hin8⟩
    obtain ⟨z, hz, hin⟩ := hsel5 hs
    exact ⟨z, hEn58 z hz, hg58 _ hin⟩

end Loop
end Lemma.Link.QueryGraph
