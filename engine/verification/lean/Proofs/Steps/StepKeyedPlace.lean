module
public import Proofs.Steps.KeyedPlaces
public import Proofs.Steps.PureIntern
public import Proofs.Steps.ListsOperand
public import Proofs.Steps.PureGets
public import Proofs.ListKeys

/-! The places of the key of an instance that the rule of `unique` and `index` reads, one
at a time. A place that the memo has is made without a new cell: the heap has the frame already
(`key_place_char`, `get_found`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

/-- The memo gives an outcome to a place only when it has an entry of the place. -/
theorem get_found (memo : eval.outcome.Memo) (p : eval.outcome.Place)
    (hx : MemoIndexAgrees memo) :
    eval.reads.get memo p ⦃ r => ∀ o, r = some o →
      ∃ e ∈ memo.entries.val, e.place.frame = p.frame ∧ e.place.expr = p.expr ⦄ := by
  unfold eval.reads.get
  obtain ⟨o, ho, hf⟩ := spec_imp_exists (MemoSpec.index_of_spec memo p hx)
  rw [ho, bind_ok]
  cases o with
  | none => simp [core.option.Option.map_none, spec_ok]
  | some f =>
    obtain ⟨e, he, hep⟩ := hf
    simp only [core.option.Option.map_some,
      eval.reads.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOutcome,
      eval.reads.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOutcome.call_once]
    have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Entry)
        memo.entries f = ok e := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, he]
    simp only [hix, bind_ok, bind_tc_ok, spec_ok]
    intro o' _
    exact ⟨e, List.mem_of_getElem? he, ((MemoSpec.place_eq_iff _ _).mp hep)⟩

/-- A place that an entry of the memo has is a place of the heap: its frame is a cell of it. -/
theorem memo_frame_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (hm : MemoReads nodes heap memo es)
    {e : eval.outcome.Entry} (he : e ∈ memo.entries.val) :
    e.place.frame.val < heap.cells.val.length := by
  have hl := hm.1.1
  clear hm
  generalize memo.entries.val = E at hl he
  induction hl with
  | nil => simp at he
  | cons hr _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Lemma.Link.FrameRep.lt hr.1.1
    · exact ih he

theorem kd_make_frame_cases {nodes : List ir.program.Node} (heap : eval.heap.Heap) (inst : Usize)
    (owner : Option Usize) (I : Instance) (ol : Option Nat)
    (hwf : WfHeap nodes heap) (hlen : heap.cells.val.length + 2 ≤ Usize.max)
    (hI : InstanceRep nodes heap inst.val I) (ho : OptNatRep owner ol) :
    eval.cells.make_frame heap inst owner ⦃ r => Grew nodes heap r.2 1 ∧
      FrameRep nodes r.2 r.1.val (.mk I [] ol) ∧
      (r.2 = heap ∨ (r.2.cells.val.length = heap.cells.val.length + 1 ∧
        r.1.val = heap.cells.val.length)) ⦄ := by
  obtain ⟨f, heap', hf, hint, hfr⟩ := s1_make_frame hwf hlen inst I hI owner ol ho
  rw [hf]
  refine (spec_ok _).mpr ⟨⟨hint.1, hint.2.1, hint.2.2.2.1,
    fun hs => s1_small_of_interned hs hint trivial⟩, hfr, ?_⟩
  rcases hint.2.2.2.2.1 with h | ⟨c', h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨by rw [h1]; simp, h2⟩

/-- The place of the member at a position of the key of an instance: when the member is missing the
rule fails; otherwise the place, and the heap grows by at most the frame, which it has already, and
which is the cell that it makes, when it makes one. -/
theorem key_place_direct (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (i m : Usize)
    (I : Instance) (D : Definition) (hpe : PureEnv ctx heap c)
    (hI : InstanceRep ctx.program.exprs.nodes.val heap i.val I)
    (hD : c.prog.definitions[I.definition]? = some D) (hm : m.val < D.key.length) :
    (D.member D.key[m.val] = none ∧ ∃ e, eval.keyed.try_key_place plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer ctx heap i m () = .fail e) ∨
    eval.keyed.try_key_place plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer ctx heap i m () ⦃ result => ∃ r : eval.outcome.Place × eval.heap.Heap,
      result = (.Ok r.1,r.2,()) ∧ ∃ md, D.member D.key[m.val] = some md ∧
      Grew ctx.program.exprs.nodes.val heap r.2 1 ∧
      (r.2 = heap ∨ (r.2.cells.val.length = heap.cells.val.length + 1 ∧
        r.1.frame.val = heap.cells.val.length)) ∧
      PlaceRep ctx.program.exprs.nodes.val r.2 r.1 ⟨I.frame D.key[m.val], md.expr⟩ ⦄ := by
  obtain ⟨hP, -, hwf, -, hroomH, hsm, hT⟩ := hpe
  have hroom : heap.cells.val.length + 2 ≤ Usize.max := by have := hroomH.slack; omega
  unfold eval.keyed.try_key_place
  cases hI with
  | @mk _ dd pp args dl kk al hcell hd hpath hs ha =>
    have h3 : eval.cells.instance_definition heap i ⦃ r => r = dd ⦄ := by
      rw [given_instance_definition heap i dd pp args hcell]
      exact (spec_ok _).mpr rfl
    have hI' : InstanceRep ctx.program.exprs.nodes.val heap i.val (.mk dl kk al) :=
      InstanceRep.mk hcell hd hpath hs ha
    obtain ⟨d', hd'r, hd'⟩ := spec_imp_exists h3
    subst hd'
    rw [hd'r]
    simp only [Std.bind_ok]
    obtain ⟨o1, ho1r, ho1⟩ := spec_imp_exists (kd_definition_spec ctx c.prog d' hP)
    rw [ho1r]
    simp only [Std.bind_ok]
    have hdl : d'.val = dl := hd.1
    rw [hdl] at ho1
    have hD' : c.prog.definitions[dl]? = some D := hD
    rw [hD'] at ho1
    obtain ⟨rd, hrd, hkl, hdlt, hrdeq⟩ := ho1
    subst hrd
    simp only
    have hkey : List.Forall₂ NatRep rd.key.val D.key := by
      have h1 := given_forall₂_getElem? hP.1 dl
      rw [hD'] at h1
      rw [List.getElem?_eq_getElem hdlt] at h1
      rw [hrdeq] at h1
      exact h1.2.1
    have hlen : m.val < rd.key.val.length := by rw [hkey.length_eq]; exact hm
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) rd.key m =
        ok rd.key.val[m.val] := Lemma.Machine.scan_vec_index_ok _ _ _ (List.getElem?_eq_getElem hlen)
    rw [hidx]
    simp only [Std.bind_ok]
    obtain ⟨hh, hlabr⟩ := kd_forall₂_getElem hkey (j := m.val) hlen
    obtain ⟨o, hor, ho⟩ := spec_imp_exists (kd_member_expr_spec ctx c.prog hP hT d' rd.key.val[m.val])
    rw [hor]
    simp only [Std.bind_ok]
    rw [hdl, hD'] at ho
    dsimp only at ho
    have hlabv : rd.key.val[m.val].val = D.key[m.val] := hlabr.1
    rw [hlabv] at ho
    cases hmem : D.member D.key[m.val] with
    | none =>
      rw [hmem] at ho
      subst ho
      left
      exact ⟨rfl, .panic, rfl⟩
    | some md =>
      right
      rw [hmem] at ho
      obtain ⟨e, rfl, he⟩ := ho
      simp only
      obtain ⟨⟨fr, h2⟩, hr2, hg, hpp, hcs⟩ := spec_imp_exists
        (kd_make_frame_cases heap i (some rd.key.val[m.val]) (.mk dl kk al) (some D.key[m.val]) hwf
          hroom hI' hlabr)
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
        hr2, Std.bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
      exact (spec_ok _).mpr ⟨⟨⟨fr,e⟩,h2⟩, rfl, md, rfl, hg, hcs, hpp, he⟩

theorem key_place_char (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (i m : Usize)
    (I : Instance) (D : Definition) (hpe : PureEnv ctx heap c)
    (hI : InstanceRep ctx.program.exprs.nodes.val heap i.val I)
    (hD : c.prog.definitions[I.definition]? = some D) (hm : m.val < D.key.length) :
    (D.member D.key[m.val] = none ∧ ∃ e, eval.keyed.key_place ctx heap i m = .fail e) ∨
    eval.keyed.key_place ctx heap i m ⦃ r => ∃ md, D.member D.key[m.val] = some md ∧
      Grew ctx.program.exprs.nodes.val heap r.2 1 ∧
      (r.2 = heap ∨ (r.2.cells.val.length = heap.cells.val.length + 1 ∧
        r.1.frame.val = heap.cells.val.length)) ∧
      PlaceRep ctx.program.exprs.nodes.val r.2 r.1 ⟨I.frame D.key[m.val], md.expr⟩ ⦄ := by
  unfold eval.keyed.key_place
  rcases key_place_direct ctx heap c i m I D hpe hI hD hm with ⟨absent,e,failed⟩ | call
  · exact .inl ⟨absent,e,by simp [failed]⟩
  obtain ⟨_,result,⟨q,h⟩,rfl,post⟩ := spec_imp_exists call
  rw [result]
  right
  simp only [Std.bind_ok,uncurry]
  exact (spec_ok _).mpr post

/-- The number of members of the key of an instance. -/
theorem key_len_char (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (P : Program)
    (hp : ProgramRep ctx.program P) (inst : Usize) (I : Instance)
    (hI : InstanceRep ctx.program.exprs.nodes.val heap inst.val I) :
    (P.definitions[I.definition]? = none ∧ ∃ e, eval.keyed.key_len ctx heap inst = .fail e) ∨
    ∃ D, P.definitions[I.definition]? = some D ∧
      eval.keyed.key_len ctx heap inst ⦃ r => r.val = D.key.length ⦄ := by
  unfold eval.keyed.key_len
  cases hI with
  | @mk _ dd pp args dl kk al hcell hd hpath hs ha =>
    have h3 : eval.cells.instance_definition heap inst ⦃ r => r = dd ⦄ := by
      rw [given_instance_definition heap inst dd pp args hcell]
      exact (spec_ok _).mpr rfl
    obtain ⟨d', hd'r, hd'⟩ := spec_imp_exists h3
    subst hd'
    rw [hd'r]
    simp only [Std.bind_ok]
    obtain ⟨o1, ho1r, ho1⟩ := spec_imp_exists (kd_definition_spec ctx P d' hp)
    rw [ho1r]
    simp only [Std.bind_ok]
    have hdl : d'.val = dl := hd.1
    rw [hdl] at ho1
    cases hPD : P.definitions[dl]? with
    | none =>
      rw [hPD] at ho1
      subst ho1
      left
      exact ⟨by simpa [Instance.definition] using hPD, .panic, rfl⟩
    | some D =>
      right
      rw [hPD] at ho1
      obtain ⟨rd, hrd, hkl, hdlt, hrdeq⟩ := ho1
      subst hrd
      refine ⟨D, by simpa [Instance.definition] using hPD, ?_⟩
      have hkey : List.Forall₂ NatRep rd.key.val D.key := by
        have h1 := given_forall₂_getElem? hp.1 dl
        rw [hPD] at h1
        rw [List.getElem?_eq_getElem hdlt] at h1
        rw [hrdeq] at h1
        exact h1.2.1
      simp only [spec_ok]
      simp [alloc.vec.Vec.len, hkey.length_eq]

end Lemma.Proofs
