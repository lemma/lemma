module
public import Proofs.Steps.GivenPathReadSound
public import Proofs.Steps.GivenPathReadSite
public import Proofs.Machine.PrefixSup
public import Proofs.Steps.ListsIntern
public import Proofs.Steps.GrowSite

/-! Package F2-C1: `path_read` of a path that the request makes (`PathClass::Made`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The first place that a reading in an extension of the memo needs, in another extension of the
memo that agrees with it up to there. -/
theorem gv_first_missing {M M1 M2 : Memo} (h1 : ∀ x v, M x = some v → M1 x = some v)
    (h2 : ∀ x v, M x = some v → M2 x = some v) {rs rs0 pre post : List Place} {q : Place}
    (hd : ReadsDiv M1 M2 rs rs0) (hrs0 : rs0 = pre ++ q :: post)
    (hpre : ∀ r ∈ pre, M r ≠ none) :
    ∃ pre' post', rs = pre' ++ q :: post' ∧ ∀ r ∈ pre', M r ≠ none := by
  rcases hd with rfl | ⟨w, a, b, hw1, hw2, x, hx, hne⟩
  · exact ⟨pre, post, hrs0, hpre⟩
  · have hxn : M x = none := by
      cases hMx : M x with
      | none => rfl
      | some v => exact absurd (by rw [h1 x v hMx, h2 x v hMx]) hne
    rw [hw2] at hrs0
    rcases List.append_eq_append_iff.mp hrs0 with ⟨a', hpre', hb⟩ | ⟨c', hw, hd'⟩
    · exfalso
      have : x ∈ pre := by rw [hpre']; exact List.mem_append_left _ hx
      exact hpre x this hxn
    · cases c' with
      | nil =>
        exfalso
        simp only [List.append_nil] at hw
        subst hw
        exact hpre x hx hxn
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at hd'
        obtain ⟨rfl, -⟩ := hd'
        exact ⟨pre, c'' ++ a, by rw [hw1, hw]; simp, hpre⟩


/-- What `path_read` gives, whenever it ends: a `PathRead` of the memo, and no other. -/
def PrSound (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry) (k : Key)
    (r : core.result.Result ((alloc.vec.Vec eval.outcome.Place) × eval.outcome.Outcome)
      eval.outcome.Place) (heap' : eval.heap.Heap) : Prop :=
  HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
    match r with
    | .Ok (rs, o) =>
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
          PathRead c (Memo.ofEntries es) k o' rs'
    | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp

/-- `PrSound` with the growth of the heap (three cells for each part of the key and three more), the
cells small, and no cell besides the objects of the factor (`factorObjs`) when the key is the path of
a site (sl-run-16: then the instances the walk finds are those `instPath` walks to, `iOk_of_site`). -/
def PrSoundG (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry) (k : Key)
    (r : core.result.Result ((alloc.vec.Vec eval.outcome.Place) × eval.outcome.Outcome)
      eval.outcome.Place) (heap' : eval.heap.Heap) : Prop :=
  PrSound ctx heap c es k r heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 3 * k.length + 3 ∧
    (CellsSmall heap → CellsSmall heap') ∧
    ((∃ d, c.evidence.site k = some d) → ∀ S : List RoomLedger.SObj,
      (∀ x ∈ RoomCount.factorObjs c k, x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap heap')

/-- What `path_read` gives for every `PathRead` of an extension of the memo: the places and the
outcome when the memo has every place that it reads, and otherwise the first place that it reads
that the memo has not. -/
def PrComplete (ctx : eval.context.Ctx) (c : Ctx) (es : List Entry)
    (k : Key)
    (run : Result ((core.result.Result ((alloc.vec.Vec eval.outcome.Place) × eval.outcome.Outcome)
      eval.outcome.Place) × eval.heap.Heap)) : Prop :=
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    PathRead c M' k o' rs' →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', run = .ok (.Ok (rs, o), heap') ∧
        DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ p heap' πp, run = .ok (.Err p, heap') ∧
        PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
        ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

theorem gv_made_sound (hSegs : GvPathSegments) (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap q.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max) (hM : c.PathMade k) :
    ∀ r heap', eval.given.path_read ctx heap memo q .Made = .ok (r, heap') →
      PrSoundG ctx heap c es k r heap' := by
  intro r heap' hr
  have hIOk : (∃ d, c.evidence.site k = some d) → IOk c (Memo.ofEntries es) k := by
    rintro ⟨d, hd⟩
    obtain ⟨-, -, -, -, hSet, -, hAns⟩ := hE
    exact iOk_of_site hSet hAns ((Ctx.sitesRight c k d).mp hd) hM
  unfold eval.given.path_read at hr
  obtain ⟨⟨ia, heap1⟩, hia, hr⟩ := gv_bind_elim hr
  obtain ⟨⟨hext, hlen, hwf, hnodes⟩, hsm, hgr⟩ := gv_instance_at_sound_small hSegs hApp hE hq hroom _ hia
  simp only [uncurry] at hr
  cases ia with
  | Need p =>
    simp only [ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨⟨hext, hwf, hnodes⟩, by simp only at hlen; omega, hsm, fun hs S hS =>
      hgr (hIOk hs) S fun x hx => hS x (walkObjs_sub_factorObjs c k x hx)⟩
  | Found j reads =>
    obtain ⟨I, rs'', hI, hrs, hat, -⟩ := hnodes
    obtain ⟨⟨i1, heap2⟩, hvi, hr⟩ := gv_bind_elim hr
    obtain ⟨⟨i1', heap2'⟩, hvi', hgrew, hvr⟩ :=
      gv_spec_ok (Lists.value_inst_spec heap1 j I hwf (by simp only at hlen; omega) hI)
    have hpe : (i1, heap2) = (i1', heap2') := by
      have := hvi.symm.trans hvi'
      simpa using this
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    simp only [uncurry] at hr
    simp only [ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hrs' := gv_placesRep_ext hgrew.1 hrs
    refine ⟨⟨(HeapSpec.heapExtends_trans hext hgrew.1), hgrew.2.1, ⟨rs'', .val (.inst I), hrs', .val hvr⟩, ?_⟩,
      by have := hgrew.2.2.1; simp only at hlen this ⊢; omega, fun hc => hgrew.2.2.2 (hsm hc),
      fun hs S hS => grow_trans (hgr (hIOk hs) S fun x hx => hS x (walkObjs_sub_factorObjs c k x hx))
        (spec_at (Apply.value_inst_grow heap1 j I hwf (by simp only at hlen; omega) hI
          (hS _ (inst_mem_factorObjs (hIOk hs k [] I rs'' (by simp) hat)))) hvi).2.2⟩
    intro rs' o' ⟨hrs2, ho2⟩
    obtain rfl := Lists.placesFun hrs' hrs2
    obtain rfl := Lists.outcomeFun (.val hvr) ho2
    exact PathRead.inst hat hM

theorem gv_made_complete (hSegs : GvPathSegments) (hApp : GvApplication)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {q : Usize} {k : Key}
    (hE : StepEnvCore ctx heap c L memo es) (hq : PathRep heap q.val k)
    (hroom : heap.cells.val.length + 3 * k.length + 8 < Usize.max) (hM : c.PathMade k) :
    PrComplete ctx c es k (eval.given.path_read ctx heap memo q .Made) := by
  intro M' rs' o' hext hpr
  cases hpr with
  | missing hi hm hD hmm hg hb hr hq' h =>
    exfalso
    obtain ⟨n, hn, -⟩ := hM _ _ _ _ hq'
    rw [hr] at hn
    simp at hn
  | inst hia hmade =>
    obtain ⟨⟨s, heap1⟩, hrun, hext1, hlen1, hwf1, hnodes⟩ :=
      gv_spec_ok (gv_instance_at_need hSegs hApp hE hq hroom hext hia)
    cases s with
    | Found j reads =>
      obtain ⟨I, rs'', hI, hrs, hat⟩ := hnodes
      have hat' : InstanceAt c M' k I rs'' := by
        have := hat.readFrom.mono hext
        exact InstanceAt.of_readFrom this
      obtain ⟨e1, e2⟩ := InstanceAt.fun hat' hia
      subst e1; subst e2
      refine ⟨fun _ => ?_, fun hn => absurd (fun r hr => hat.in_memo r hr) hn⟩
      obtain ⟨⟨i1, heap2⟩, hvi, hgrew, hvr⟩ :=
        gv_spec_ok (Lists.value_inst_spec heap1 j I hwf1 (by simp only at hlen1; omega) hI)
      refine ⟨reads, .Val i1, heap2, ?_, gv_placesRep_ext hgrew.1 hrs, .val hvr⟩
      unfold eval.given.path_read
      simp only [hrun, bind_ok, uncurry, hvi]
    | Need p =>
      obtain ⟨⟨πp, hπ⟩, hall⟩ := hnodes
      obtain ⟨⟨hnone, M'', rs0, hext'', hM'', pre0, post0, hrs0, hnotin, hpre0⟩, rs1, hrs1, hmem⟩ :=
        hall πp hπ
      obtain ⟨-, rfl⟩ := InstanceAt.fun hrs1 hia
      refine ⟨fun hall' => absurd hnone (hall' _ hmem), fun _ => ?_⟩
      obtain ⟨pre, post, hsplit, hpre⟩ :=
        gv_first_missing hext hext'' (InstanceAt.div hia hM'') hrs0 hpre0
      refine ⟨p, heap1, πp, ?_, hπ, pre, post, ?_, hnone, hpre⟩
      · unfold eval.given.path_read
        simp only [hrun, bind_ok, uncurry]
      · exact hsplit

end Lemma.Link
