module
public import Generated.Funs
public import Proofs.CommonRust
public import Proofs.Steps.PureIntern
public import Proofs.Steps.GivenAccess

/-! `raise` of `engine/src/core/eval/outcomes.rs`: the violation that a rule raises in a
frame (`Ctx.raise`): its subject and its source are interned. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir

theorem s1_frame_owner {nodes : List ir.program.Node} (heap : eval.heap.Heap) {f : Usize}
    {Φ : Frame} (h : FrameRep nodes heap f.val Φ) :
    eval.cells.frame_owner heap f ⦃ o => OptNatRep o Φ.owner ⦄ := by
  cases h with
  | @root _ j o I ol hc hj ho =>
    unfold eval.cells.frame_owner
    rw [given_index_cell heap f _ hc]
    simpa [spec_ok, Frame.owner] using ho
  | @cons _ j p o b I bl ol t n e hc hj ho =>
    unfold eval.cells.frame_owner
    rw [given_index_cell heap f _ hc]
    simpa [spec_ok, Frame.owner] using ho

theorem s1_about_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d label : Usize) :
    eval.context.Ctx.about ctx d label ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = (D.members.val.find? (fun m => decide (m.label = label))).map (·.about) ⦄ :=
  TableSpec.about_find hT d label

theorem s1_about {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d l : Usize) :
    eval.context.Ctx.about ctx d l ⦃ r =>
      OptNatRep r (match P.definitions[d.val]? with
        | none => none
        | some D => (D.member l.val).map (·.about)) ⦄ := by
  apply spec_mono (s1_about_find hT d l)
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

/-- A binder of a frame cell and what the Lean reads: the thunk, the position and the operator. -/
def S1BindRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (b : eval.heap.Bind)
    (x : (Thunk × Nat) × Expr) : Prop :=
  ThunkRep nodes heap b.thunk.val x.1.1 ∧ WordRep b.position x.1.2 ∧ ExprRep nodes b.operator.val x.2

/-- A frame of a heap whose parts lie below their cells has fewer binders than its id. -/
theorem s1_frame_bound_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hb : ∀ i c, heap.cells.val[i]? = some c → ∀ j ∈ cellParts heap c, j < i) (i : Nat) :
    ∀ {Φ : Frame}, FrameRep nodes heap i Φ → Φ.bound.length ≤ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro Φ h
    cases h with
    | root => simp [Frame.bound]
    | @cons _ j p o b I bl ol t n e hc hj ho ht hn he hp =>
      have hlt := hb i _ hc p.val (by simp [cellParts])
      have := ih p.val hlt hp
      simp only [Frame.bound, List.length_cons] at this ⊢
      omega

/-- `frame_binds` walks the chain of the frame cells and pushes the binders, the nearest first. -/
theorem s1_frame_binds_loop {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hb : ∀ i c, heap.cells.val[i]? = some c → ∀ j ∈ cellParts heap c, j < i) (i : Nat) :
    ∀ {Φ : Frame}, FrameRep nodes heap i Φ →
    ∀ (f : Usize) (acc : alloc.vec.Vec eval.heap.Bind), f.val = i →
      acc.val.length + Φ.bound.length < Usize.max →
      eval.cells.frame_binds_loop heap acc f false ⦃ r =>
        ∃ bs, r.val = acc.val ++ bs ∧ List.Forall₂ (S1BindRep nodes heap) bs Φ.bound ⦄ := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro Φ h
    cases h with
    | @root _ j o I ol hc hj ho =>
      intro f acc hf _
      subst hf
      unfold eval.cells.frame_binds_loop
      unfold loop
      simp only [eval.cells.frame_binds_loop.body, given_index_cell heap f _ hc, bind_ok]
      unfold loop
      simp [Frame.bound]
    | @cons _ j p o b I bl ol t n e hc hj ho ht hn he hp =>
      intro f acc hf hlen
      subst hf
      simp only [Frame.bound, List.length_cons] at hlen
      unfold eval.cells.frame_binds_loop
      unfold loop
      simp only [eval.cells.frame_binds_loop.body, Bool.false_eq_true, ↓reduceIte,
        given_index_cell heap f _ hc, bind_ok]
      obtain ⟨acc', hpush, hacc'⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec acc b (by omega))
      rw [hpush]
      simp only [bind_ok]
      have hplt : p.val < f.val := hb _ _ hc p.val (by simp [cellParts])
      have := ih p.val hplt hp p acc' rfl
        (by rw [hacc']; simp only [List.length_append, List.length_singleton, Frame.bound]; omega)
      unfold eval.cells.frame_binds_loop at this
      refine spec_mono this (fun r hr => ?_)
      obtain ⟨bs, hbs, hf2⟩ := hr
      exact ⟨b :: bs, by simp [hbs, hacc'], .cons ⟨ht, hn, he⟩ hf2⟩

/-- `frame_binds`: the binders of a frame, the nearest first. -/
theorem s1_frame_binds {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Usize}
    {Φ : Frame} (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length < Usize.max)
    (h : FrameRep nodes heap f.val Φ) :
    eval.cells.frame_binds heap f ⦃ r => List.Forall₂ (S1BindRep nodes heap) r.val Φ.bound ⦄ := by
  have hle := s1_frame_bound_le hwf.2.1 f.val h
  have hlt := Lemma.Link.FrameRep.lt h
  unfold eval.cells.frame_binds
  refine spec_mono (s1_frame_binds_loop hwf.2.1 f.val h f (alloc.vec.Vec.new eval.heap.Bind) rfl
    (by simp [alloc.vec.Vec.new]; omega)) (fun r hr => ?_)
  obtain ⟨bs, hbs, hf⟩ := hr
  simpa [hbs, alloc.vec.Vec.new] using hf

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

theorem s1_binds_encl {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ {bs : List eval.heap.Bind} {bl : List ((Thunk × Nat) × Expr)},
    List.Forall₂ (S1BindRep nodes heap) bs bl →
      List.Forall₂ (EnclosingRep nodes) (bs.map S1Encl) (bl.map fun x => (x.2, x.1.2))
  | [], bl, h => by cases h; exact .nil
  | b :: xs, bl, h => by
    cases h with
    | cons hx hr => exact .cons ⟨hx.2.2, hx.2.1⟩ (s1_binds_encl hr)

theorem s1_frame_enclosing {nodes : List ir.program.Node} (heap : eval.heap.Heap) {f : Usize}
    {Φ : Frame} (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length < Usize.max)
    (h : FrameRep nodes heap f.val Φ) :
    eval.cells.frame_enclosing heap f ⦃ r =>
      List.Forall₂ (EnclosingRep nodes) r.val Φ.enclosing ⦄ := by
  unfold eval.cells.frame_enclosing
  step with s1_frame_binds hwf hroom h as ⟨bs, hbs⟩
  have := s1_enclosing_loop bs (alloc.vec.Vec.new eval.heap.Enclosing) 0#usize (by simp)
    (by simp [alloc.vec.Vec.new])
  refine spec_mono this (fun r hr => ?_)
  have h2 := s1_binds_encl hbs
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]
  simpa [Frame.enclosing, Frame.operators, Frame.positions, Frame.bound, List.zip_map'] using h2

theorem s1_encl_range {nodes : List ir.program.Node} {en : List eval.heap.Enclosing}
    {bl : List (Expr × Nat)} (h : List.Forall₂ (EnclosingRep nodes) en bl) :
    ∀ e ∈ en, e.operator.val < nodes.length := by
  intro e he
  obtain ⟨y, hy⟩ := s1_forall₂_mem h he
  exact Lemma.Link.ExprRep.lt hy.1

/-- The subject of a violation raised in a frame (`Ctx.subject`). -/
theorem s1_subject {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep nodes heap frame.val Φ) :
    eval.outcomes.subject ctx heap frame ⦃ s heap' =>
      ∃ d, S1Interned nodes heap d s heap' ∧ DraftSmall heap.cells.val.length d ∧
        SubjectRep nodes heap' s.val (c.subject Φ) ⦄ := by
  subst hnodes
  unfold eval.outcomes.subject
  step with gv_frame_instance hfr as ⟨j, hj⟩
  step with gv_instance_path hj as ⟨path, hpath⟩
  step with gv_instance_definition hj as ⟨d, hd⟩
  step with s1_frame_owner heap hfr as ⟨o, ho⟩
  have rest : ∀ member : Option Usize, OptNatRep member (c.about Φ) →
      (do
        let enclosing ← eval.cells.frame_enclosing heap frame
        eval.heap.Heap.intern heap (eval.heap.Draft.Subject path member
          (alloc.vec.Vec.deref enclosing))) ⦃ s heap' =>
        ∃ d, S1Interned ctx.program.exprs.nodes.val heap d s heap' ∧ DraftSmall heap.cells.val.length d ∧
          SubjectRep ctx.program.exprs.nodes.val heap' s.val (c.subject Φ) ⦄ := by
    intro member hmr
    step with s1_frame_enclosing heap hwf (by omega) hfr as ⟨en, hen⟩
    obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf
      (.Subject path member (alloc.vec.Vec.deref en)) (fun _ => hwe)
      (by
        intro x hx
        simp only [draftParts, List.mem_singleton] at hx
        subst hx
        exact Lemma.Link.PathRep.lt hpath)
      trivial (by
        simp only [DraftInRange]
        simpa [Lemma.Proofs.deref_val] using s1_encl_range hen) trivial hroom
    rw [hi]
    simp only [spec_ok]
    obtain ⟨cl, hc, hv⟩ := hint.2.2.1
    have hlen : en.val.length ≤ heap.cells.val.length := by
      have h1 := List.Forall₂.length_eq hen
      have h2 := s1_frame_bound_le hwf.2.1 _ hfr
      have h3 := hfr.lt
      simp only [Frame.enclosing, Frame.operators, Frame.positions, List.length_zip,
        List.length_map, min_self] at h1
      omega
    exact ⟨_, hint, by simpa [DraftSmall, Lemma.Proofs.deref_val] using hlen,
      (subjectRep_iff_view hc hv).mpr
      ⟨Lemma.Link.HeapSpec.pathRep_mono hint.1 hpath, hmr, by rw [Lemma.Proofs.deref_val]; exact hen⟩⟩
  cases o with
  | none =>
    simp only [bind_ok]
    apply rest
    have : Φ.owner = none := by cases hh : Φ.owner <;> simp_all [OptNatRep]
    simp [Ctx.about, this, OptNatRep]
  | some l =>
    obtain ⟨m, hm, hmr⟩ := s1_spec_exists (s1_about hp hT d l)
    simp only [hm, bind_ok]
    apply rest
    obtain ⟨ol, hol, hl⟩ : ∃ ol, Φ.owner = some ol ∧ NatRep l ol := by
      cases hh : Φ.owner <;> simp_all [OptNatRep]
    have hdv : d.val = Φ.instance.definition := hd.1
    rw [hdv, hl.1] at hmr
    cases hD : c.prog.definitions[Φ.instance.definition]? <;> simp_all [Ctx.about, OptNatRep]

theorem s1_values_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {l : List Nat}
    {ws : List Value} (h : List.Forall₂ (ValueRep nodes heap) l ws) :
    ∀ j ∈ l, j < heap.cells.val.length := by
  intro j hj
  obtain ⟨y, hy⟩ := s1_forall₂_mem h hj
  exact Lemma.Link.ValueRep.lt hy

theorem s1_requirementMono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (he : HeapExtends h h') {r : eval.heap.Requirement} {q : Requirement}
    (hr : Lists.RequirementRep nodes h r q) : Lists.RequirementRep nodes h' r q := by
  cases r <;> cases q <;> simp only [Lists.RequirementRep] at hr ⊢
  case Shape.shape => exact hr
  case StepPositive.stepPositive => exact Lemma.Link.HeapSpec.heapExtends_value he hr
  case InsideDomain.insideDomain => exact ⟨hr.1, Lemma.Link.HeapSpec.heapExtends_values he hr.2⟩
  case WithinExactLimit.withinExactLimit => exact hr
  case PrecisionEnough.precisionEnough => exact ⟨hr.1, Lemma.Link.HeapSpec.heapExtends_values he hr.2⟩
  case ScalePositive.scalePositive => exact hr
  case CountWhole.countWhole => exact Lemma.Link.HeapSpec.heapExtends_value he hr
  case Match.match_ => exact Lemma.Link.HeapSpec.heapExtends_values he hr
  case KeyContainsValue.keyContainsValue => exact Lemma.Link.HeapSpec.heapExtends_value he hr
  case KeysDistinct.keysDistinct => exact Lemma.Link.HeapSpec.heapExtends_values he hr
  case Stated.stated => exact ⟨hr.1, Lemma.Link.HeapSpec.heapExtends_values he hr.2⟩

/-- `req_draft`: the draft of a requirement that a rule builds stands for what the requirement
stands for, its ids lie in the heap, its number is valid and its keys fit. -/
theorem s1_req_draft {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.heap.Requirement} {q : Requirement} (h : Lists.RequirementRep nodes heap r q) :
    ∃ rd, eval.heap.req_draft r = ok rd ∧ ReqDraftRep nodes heap rd q ∧
      (∀ j ∈ reqDraftParts rd, j < heap.cells.val.length) ∧
      (∀ s, DraftValid heap (.Source s rd)) ∧ (∀ s, KeysFit (.Source s rd)) := by
  have hids : ∀ {v : alloc.vec.Vec Usize} {ws : List Value},
      List.Forall₂ (ValueRep nodes heap) (ids v) ws →
      List.Forall₂ (ValueRep nodes heap) ((alloc.vec.Vec.deref v).val.map (·.val)) ws ∧
        ∀ j ∈ (alloc.vec.Vec.deref v).val.map (·.val), j < heap.cells.val.length := by
    intro v ws hv
    rw [Lemma.Proofs.deref_val]
    exact ⟨hv, s1_values_lt hv⟩
  cases r <;> cases q <;> simp only [Lists.RequirementRep] at h
  all_goals simp only [eval.heap.req_draft, number_draft_eq, bind_ok, ok.injEq, exists_eq_left',
    ReqDraftRep, reqDraftParts, DraftValid, KeysFit]
  case Present.present => exact ⟨trivial, by simp, fun _ => trivial, fun _ => trivial⟩
  case Shape.shape => exact ⟨h, by simp, fun _ => trivial, fun _ => trivial⟩
  case DivisorNotZero.divisorNotZero => exact ⟨trivial, by simp, fun _ => trivial, fun _ => trivial⟩
  case StepPositive.stepPositive =>
    exact ⟨h, by simpa using Lemma.Link.ValueRep.lt h, fun _ => trivial, fun _ => trivial⟩
  case InsideDomain.insideDomain =>
    exact ⟨⟨h.1, (hids h.2).1⟩, (hids h.2).2, fun _ => trivial, fun _ => trivial⟩
  case WithinExactLimit.withinExactLimit => exact ⟨h, by simp, fun _ => trivial, fun _ => trivial⟩
  case PrecisionEnough.precisionEnough =>
    exact ⟨⟨h.1, (hids h.2).1⟩, (hids h.2).2, fun _ => trivial, fun _ => trivial⟩
  case ScalePositive.scalePositive =>
    exact ⟨⟨h.1, h.2.1, _, rfl, h.2.2.1, h.2.2.2⟩, by simp, fun _ => ⟨_, rfl, h.2.2.1⟩,
      fun _ => trivial⟩
  case ListNotEmpty.listNotEmpty => exact ⟨trivial, by simp, fun _ => trivial, fun _ => trivial⟩
  case CountWhole.countWhole =>
    exact ⟨h, by simpa using Lemma.Link.ValueRep.lt h, fun _ => trivial, fun _ => trivial⟩
  case Match.match_ => exact ⟨(hids h).1, (hids h).2, fun _ => trivial, fun _ => trivial⟩
  case KeyContainsValue.keyContainsValue =>
    exact ⟨h, by simpa using Lemma.Link.ValueRep.lt h, fun _ => trivial, fun _ => trivial⟩
  case KeysDistinct.keysDistinct =>
    exact ⟨(hids h).1, (hids h).2, fun _ => trivial, fun _ => trivial⟩
  case Stated.stated =>
    exact ⟨⟨h.1, (hids h.2).1⟩, (hids h.2).2, fun _ => trivial, fun _ => trivial⟩

/-- The lists of ids of a requirement draft are as long as the lists of values it stands for. -/
theorem s1_req_draft_small {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rd : eval.heap.ReqDraft} {q : Requirement} (h : ReqDraftRep nodes heap rd q)
    (hq : ReqSmall q) : ∀ k ∈ reqDraftIdLens rd, k ≤ heapRoom := by
  cases rd <;> cases q <;> simp only [ReqDraftRep] at h <;>
    simp only [reqDraftIdLens, List.not_mem_nil, false_imp_iff, imp_true_iff, List.mem_singleton,
      forall_eq] <;> simp only [ReqSmall, reqValueLens, List.mem_singleton, forall_eq] at hq
  all_goals first
    | (have := List.Forall₂.length_eq h.2; simp only [List.length_map] at this; omega)
    | (have := List.Forall₂.length_eq h; simp only [List.length_map] at this; omega)

/-- `Ctx.raise`: the violation of one source, in a frame: the subject, the source and the
violation cell of the source. -/
theorem s1_raise {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) (hsm : CellsSmall heap) {frame : Usize}
    {Φ : Frame} (hfr : FrameRep nodes heap frame.val Φ) {req : eval.heap.Requirement}
    {rr : Requirement} (hreq : Lists.RequirementRep nodes heap req rr) (hrs : ReqSmall rr) :
    eval.outcomes.raise ctx heap frame req ⦃ o heap' =>
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧ CellsSmall heap' ∧
      OutcomeRep nodes heap' o (c.raise Φ rr) ⦄ := by
  unfold eval.outcomes.raise eval.outcomes.source
  obtain ⟨s, heap1, hs, d, hint, hsmall, hsr⟩ := s1_spec_exists_pair
    (s1_subject hp hT hnodes hwf hwe (by omega) hfr)
  rw [hs]
  simp only [bind_ok]
  have hwf1 := hint.2.1
  have hext := hint.1
  have hreq1 := s1_requirementMono hext hreq
  have hsm1 := s1_small_of_interned hsm hint hsmall
  have hl1 := hint.2.2.2.1
  obtain ⟨rd, hrd, hrdr, hrdp, hrdv, hrdk⟩ := s1_req_draft hreq1
  simp only [hrd, bind_ok]
  obtain ⟨id, heap2, hi, hint2⟩ := s1_intern hwf1 (.Source s rd) (fun h => False.elim h)
    (by
      intro x hx
      simp only [draftParts, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Lemma.Link.SubjectRep.lt hsr
      · exact hrdp x hx)
    (hrdv s) trivial (hrdk s) (by omega)
  have hl2 := hint2.2.2.2.1
  obtain ⟨cl, hc, hcv⟩ := hint2.2.2.1
  obtain ⟨rd2, hrd2, hrdr2, -⟩ := s1_req_draft (s1_requirementMono hint2.1 hreq1)
  simp only [hrd, ok.injEq] at hrd2
  subst hrd2
  have hsrc : SourceRep nodes heap2 id.val ⟨c.subject Φ, rr⟩ :=
    (sourceRep_iff_view hc hcv).mpr ⟨Lemma.Link.HeapSpec.heapExtends_subject hint2.1 hsr,
      hrdr2⟩
  have hsl : (Array.to_slice (Array.make 1#usize [id])).val = [id] := rfl
  obtain ⟨vi, heap3, hvi, hext3, hwf3, hl3, hsr3, hsm3, -⟩ :=
    HeapSpec.intern_violation_spec heap2 (Array.to_slice (Array.make 1#usize [id])) hint2.2.1
      (by omega) (ss := [⟨c.subject Φ, rr⟩]) (by rw [hsl]; exact .cons hsrc .nil) (by rw [hsl]; simp)
  have hfinal : HeapExtends heap heap3 ∧ WfHeap nodes heap3 ∧
      heap3.cells.val.length ≤ heap.cells.val.length + 3 ∧ CellsSmall heap3 ∧
      OutcomeRep nodes heap3 (.Violation vi) (c.raise Φ rr) :=
    ⟨HeapSpec.heapExtends_trans (HeapSpec.heapExtends_trans hext hint2.1) hext3, hwf3,
      by omega, hsm3 (s1_small_of_interned hsm1 hint2 (s1_req_draft_small hrdr2 hrs)), .violation (by simp) hsr3⟩
  simpa [hi, hvi, HeapSpec.lift_ok] using hfinal

end Lemma.Link
