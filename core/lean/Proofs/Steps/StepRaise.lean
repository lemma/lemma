module
public import Proofs.Steps.PureIntern
public import Proofs.Steps.GivenAccess

/-! Package S1: `raise` of `core/src/eval/outcomes.rs`: the violation that a rule raises in a
frame (`Ctx.raise`): its subject and its source are interned. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_spec_exists_pair {α β : Type} {x : Result (α × β)} {p : α → β → Prop}
    (h : x ⦃ a b => p a b ⦄) : ∃ a b, x = ok (a, b) ∧ p a b := by
  obtain ⟨⟨a, b⟩, hr, hp⟩ := s1_spec_exists (p := uncurry' p) h
  exact ⟨a, b, hr, by simpa [uncurry'] using hp⟩

theorem s1_one_id (a : Usize) : eval.copies.one_id a ⦃ r => r.val = [a] ⦄ := by
  unfold eval.copies.one_id
  step*

theorem s1_frame_owner {nodes : List ir.program.Node} (heap : eval.heap.Heap) {f : Usize}
    {Φ : Frame} (h : FrameRep nodes heap.cells.val f.val Φ) :
    eval.cells.frame_owner heap f ⦃ o => OptNatRep o Φ.owner ⦄ := by
  cases h with
  | @mk _ j bs o I bl ol hc hj hb ho =>
    unfold eval.cells.frame_owner
    rw [given_index_cell heap f _ hc]
    simpa [spec_ok, Frame.owner] using ho

theorem s1_about_find (ctx : eval.context.Ctx) (d label : Usize) :
    eval.context.Ctx.about ctx d label ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = (D.members.val.find? (fun m => decide (m.label = label))).map (·.about) ⦄ := by
  unfold eval.context.Ctx.about
  have hi := given_member_index ctx d label
  step with hi as ⟨o, ho⟩
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at ho
    subst ho
    simp [spec_ok]
  | some D =>
    rw [hD] at ho
    have hd : d.val < ctx.program.definitions.val.length := (List.getElem?_eq_some_iff.mp hD).1
    have hDe : ctx.program.definitions.val[d.val] = D := (List.getElem?_eq_some_iff.mp hD).2
    cases o with
    | none =>
      have : D.members.val.findIdx? (fun m => decide (m.label = label)) = none := by
        simpa using ho.symm
      have hf : D.members.val.find? (fun m => decide (m.label = label)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        have := List.findIdx?_eq_none_iff.mp this x hx
        simpa using this
      simp [spec_ok, hf]
    | some k =>
      have hk : D.members.val.findIdx? (fun m => decide (m.label = label)) = some k.val := by
        simpa using ho.symm
      obtain ⟨hkl, hpk, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
      step*
      subst d1_post
      subst m_post
      subst hDe
      have hf : ctx.program.definitions.val[d.val].members.val.find?
          (fun m => decide (m.label = label)) = some (ctx.program.definitions.val[d.val].members.val[k.val]) := by
        apply List.find?_eq_some_iff_getElem.mpr
        refine ⟨hpk, k.val, hkl, rfl, ?_⟩
        intro j hj
        simpa using hbefore j hj
      simp [hf]

theorem s1_about {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (d l : Usize) :
    eval.context.Ctx.about ctx d l ⦃ r =>
      OptNatRep r (match P.definitions[d.val]? with
        | none => none
        | some D => (D.member l.val).map (·.about)) ⦄ := by
  apply spec_mono (s1_about_find ctx d l)
  intro r hr
  have h1 := given_forall₂_getElem? hp.1 d.val
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at h1 hr
    cases hP : P.definitions[d.val]? with
    | none => simp [hr, OptNatRep]
    | some D => rw [hP] at h1; simp at h1
  | some Dr =>
    rw [hD] at h1 hr
    cases hP : P.definitions[d.val]? with
    | none => rw [hP] at h1; simp at h1
    | some D =>
      rw [hP] at h1
      have hm := given_forall₂_find? (p := fun m => decide (m.label = l))
        (q := fun m => decide (m.label = l.val)) h1.1 (by
          intro x y hxy
          have h2 := hxy.1.1
          simp only [decide_eq_decide]
          constructor
          · intro h; rw [← h2, h]
          · intro h; exact UScalar.eq_of_val_eq (by omega))
      simp only [Ir.Definition.member]
      rw [hr]
      cases hf1 : Dr.members.val.find? (fun m => decide (m.label = l)) <;>
        cases hf2 : D.members.find? (fun m => decide (m.label = l.val)) <;>
        simp_all [OptNatRep]
      exact hm.2.2.1

def S1Encl (b : eval.heap.Bind) : eval.heap.Enclosing := ⟨b.operator, b.position⟩

theorem s1_enclosing_loop (binds : alloc.vec.Vec eval.heap.Bind)
    (acc : alloc.vec.Vec eval.heap.Enclosing) (i : Usize) (hi : i.val ≤ binds.val.length)
    (hk : acc.val.length ≤ i.val) :
    eval.cells.frame_enclosing_loop binds acc i
      ⦃ r => r.val = acc.val ++ (binds.val.drop i.val).map S1Encl ⦄ := by
  unfold eval.cells.frame_enclosing_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec eval.heap.Enclosing × Usize) =>
      binds.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ binds.val.length ∧ q.1.val.length ≤ q.2.val ∧
      q.1.val ++ (binds.val.drop q.2.val).map S1Encl =
        acc.val ++ (binds.val.drop i.val).map S1Encl)
  · rintro ⟨kp, j⟩ ⟨hj, hl, hq⟩
    simp only at hj hl hq ⊢
    unfold eval.cells.frame_enclosing_loop.body
    by_cases hlt : j < alloc.vec.Vec.len binds
    · have hlt' : j.val < binds.val.length := by
        have := alloc.vec.Vec.len_val binds
        scalar_tac
      simp only [hlt, ↓reduceIte]
      have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Bind)
          binds j = ok (binds.val[j.val]) := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hlt']
      rw [hix]
      simp only [bind_ok]
      have hlen : kp.val.length < Usize.max := by
        have : binds.val.length ≤ Usize.max := binds.property
        omega
      step as ⟨kp', hkp'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, by rw [hkp']; simp; omega, ?_, by scalar_tac⟩
      rw [hj', hkp', ← hq, List.drop_eq_getElem_cons hlt']
      simp only [List.map_cons, List.append_assoc, List.singleton_append, S1Encl]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = binds.val.length := by
        have := alloc.vec.Vec.len_val binds
        scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hi, hk, rfl⟩

theorem s1_binds_encl {nodes : List ir.program.Node} {cells : List eval.heap.Cell} :
    ∀ {bs : List eval.heap.Bind} {bl : List ((Thunk × Nat) × Expr)},
    BindsRep nodes cells bs bl →
      List.Forall₂ (EnclosingRep nodes) (bs.map S1Encl) (bl.map fun x => (x.2, x.1.2))
  | [], bl, h => by cases h; exact .nil
  | b :: xs, bl, h => by
    cases h with
    | cons ht hj he hr => exact .cons ⟨he, hj⟩ (s1_binds_encl hr)

theorem s1_frame_enclosing {nodes : List ir.program.Node} (heap : eval.heap.Heap) {f : Usize}
    {Φ : Frame} (h : FrameRep nodes heap.cells.val f.val Φ) :
    eval.cells.frame_enclosing heap f ⦃ r =>
      List.Forall₂ (EnclosingRep nodes) r.val Φ.enclosing ⦄ := by
  cases h with
  | @mk _ j bs o I bl ol hc hj hb ho =>
    unfold eval.cells.frame_enclosing
    rw [given_index_cell heap f _ hc]
    simp only [bind_ok]
    have := s1_enclosing_loop bs (alloc.vec.Vec.new eval.heap.Enclosing) 0#usize (by simp)
      (by simp [alloc.vec.Vec.new])
    refine spec_mono this (fun r hr => ?_)
    have h2 := s1_binds_encl hb
    simp only [alloc.vec.Vec.new] at hr
    rw [hr]
    simpa [Frame.enclosing, Frame.operators, Frame.positions, Frame.bound, List.zip_map'] using h2

theorem s1_encl_range {nodes : List ir.program.Node} {en : List eval.heap.Enclosing}
    {bl : List (Expr × Nat)} (h : List.Forall₂ (EnclosingRep nodes) en bl) :
    ∀ e ∈ en, e.operator.val < nodes.length := by
  intro e he
  obtain ⟨y, hy⟩ := s1_forall₂_mem h he
  exact s1_expr_lt hy.1

/-- The subject of a violation raised in a frame (`Ctx.subject`). -/
theorem s1_subject {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep nodes heap.cells.val frame.val Φ) :
    eval.outcomes.subject ctx heap frame ⦃ s heap' =>
      ∃ cell, S1Interned nodes heap cell s heap' ∧ S1CellSmall heap'.cells.val.length cell ∧
        SubjectRep nodes heap'.cells.val s.val (c.subject Φ) ⦄ := by
  subst hnodes
  unfold eval.outcomes.subject
  step with gv_frame_instance hfr as ⟨j, hj⟩
  step with gv_instance_path hj as ⟨path, hpath⟩
  step with gv_instance_definition hj as ⟨d, hd⟩
  step with s1_frame_owner heap hfr as ⟨o, ho⟩
  have rest : ∀ member : Option Usize, OptNatRep member (c.about Φ) →
      (do
        let enclosing ← eval.cells.frame_enclosing heap frame
        eval.heap.Heap.intern heap (eval.heap.Cell.Subject path member enclosing)) ⦃ s heap' =>
        ∃ cell, S1Interned ctx.program.exprs.nodes.val heap cell s heap' ∧
          S1CellSmall heap'.cells.val.length cell ∧
          SubjectRep ctx.program.exprs.nodes.val heap'.cells.val s.val (c.subject Φ) ⦄ := by
    intro member hmr
    step with s1_frame_enclosing heap hfr as ⟨en, hen⟩
    obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf hwe (.Subject path member en)
      (by
        intro x hx
        simp only [cellParts, List.mem_singleton] at hx
        subst hx
        exact Lists.path_lt hpath)
      (by simp [CellValid]) (by
        simp only [CellInRange]
        exact s1_encl_range hen) hroom
    rw [hi]
    simp only [spec_ok]
    exact ⟨_, hint, by simp [S1CellSmall], .mk hint.2.2.1 (Lists.pathMono hint.1 hpath) hmr hen⟩
  cases o with
  | none =>
    simp only [bind_ok]
    apply rest
    have : Φ.owner = none := by cases hh : Φ.owner <;> simp_all [OptNatRep]
    simp [Ctx.about, this, OptNatRep]
  | some l =>
    obtain ⟨m, hm, hmr⟩ := s1_spec_exists (s1_about hp d l)
    simp only [hm, bind_ok]
    apply rest
    obtain ⟨ol, hol, hl⟩ : ∃ ol, Φ.owner = some ol ∧ NatRep l ol := by
      cases hh : Φ.owner <;> simp_all [OptNatRep]
    have hdv : d.val = Φ.instance.definition := hd.1
    rw [hdv, hl.1] at hmr
    cases hD : c.prog.definitions[Φ.instance.definition]? <;> simp_all [Ctx.about, OptNatRep]

theorem s1_values_lt {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {l : List Nat}
    {ws : List Value} (h : List.Forall₂ (ValueRep nodes cells) l ws) :
    ∀ j ∈ l, j < cells.length := by
  intro j hj
  obtain ⟨y, hy⟩ := s1_forall₂_mem h hj
  exact Lists.value_lt hy

theorem s1_reqParts_lt {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {req : eval.heap.Req} {rr : Requirement} (h : ReqRep nodes cells req rr) :
    ∀ j ∈ reqParts req, j < cells.length := by
  intro j hj
  cases req <;> cases rr <;> simp only [ReqRep] at h <;> first
    | (simp [reqParts] at hj; done)
    | (simp only [reqParts, List.mem_singleton] at hj; subst hj; exact Lists.value_lt h)
    | (simp only [reqParts] at hj; exact s1_values_lt h.2 j hj)
    | (simp only [reqParts] at hj; exact s1_values_lt h j hj)
    | (simp only [reqParts, List.mem_append] at hj
       rcases hj with hj | hj
       · exact s1_values_lt h.1 j hj
       · exact s1_values_lt h.2 j hj)

theorem s1_req_valid {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {req : eval.heap.Req} {rr : Requirement} (h : ReqRep nodes cells req rr) (s : Usize) :
    CellValid (.Source s req) := by
  cases req <;> cases rr <;> simp only [ReqRep] at h <;> first
    | (simp [CellValid]; done)
    | (simp only [CellValid]; exact h.2.2.1)

/-- `Ctx.raise`: the violation of one source, in a frame. -/
theorem s1_raise {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hsm : CellsSmall heap) {frame : Usize}
    {Φ : Frame} (hfr : FrameRep nodes heap.cells.val frame.val Φ) {req : eval.heap.Req}
    {rr : Requirement} (hreq : ReqRep nodes heap.cells.val req rr) :
    eval.outcomes.raise ctx heap frame req ⦃ o heap' =>
      HeapExtends heap heap' ∧ WfHeap nodes heap'.cells.val ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 2 ∧ CellsSmall heap' ∧
      OutcomeRep nodes heap'.cells.val o (c.raise Φ rr) ⦄ := by
  unfold eval.outcomes.raise eval.outcomes.source
  obtain ⟨s, heap1, hs, cell, hint, hsmall, hsr⟩ := s1_spec_exists_pair
    (s1_subject hp hnodes hwf hwe (by omega) hfr)
  rw [hs]
  simp only [bind_ok]
  have hwf1 := hint.2.1
  have hext := hint.1
  have hreq1 := Lists.reqMono hext hreq
  have hsm1 := s1_small_of_interned hsm hint hsmall
  obtain ⟨id, heap2, hi, hint2⟩ := s1_intern hwf1 hwe (.Source s req)
    (by
      intro x hx
      simp only [cellParts, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Lists.subject_lt hsr
      · exact s1_reqParts_lt hreq1 x hx)
    (s1_req_valid hreq1 s) (by simp [CellInRange]) (by have := hint.2.2.2.1; omega)
  obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_id id)
  simp [hi, hv]
  have hl1 := hint.2.2.2.1
  have hl2 := hint2.2.2.2.1
  refine ⟨hext.trans hint2.1, hint2.2.1, by omega, s1_small_of_interned hsm1 hint2 (by simp [S1CellSmall]), ?_⟩
  have hsrc : SourceRep nodes heap2.cells.val id.val ⟨c.subject Φ, rr⟩ :=
    .mk hint2.2.2.1 (Lists.subjectMono hint2.1 hsr) (Lists.reqMono hint2.1 hreq1)
  have : OutcomeRep nodes heap2.cells.val (.Violation v) (.violation [⟨c.subject Φ, rr⟩] (by simp)) :=
    .violation (by simp) (by simpa [ids, hvl] using List.Forall₂.cons hsrc .nil)
  exact this

end Lemma.Link
