module
public import Proofs.Steps.GivenAmountDefs

/-! Package F2-C2: `read_factor`, what an amount reads of the path of one factor: `classify`, then
`path_read` of a path that is made or may yet be made, or the violation `shape` of the amount. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `path_read` of a classified path that is read, as a `ReadW`. -/
theorem am_read_cls (H : AmHyps)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {Φ : Frame} {Tm : Ty}
    (hE : StepEnvCore ctx heap c L memo es)
    (hcs : CellsSmall heap) {q : Usize} {k : Key} (hq : PathRep heap.cells.val q.val k)
    (hroom : heap.cells.val.length + 8 * (k.length + 3) < Usize.max)
    (cls : eval.given.PathClass) (hcr : ClassRep c heap.cells.val cls k)
    (hmp : c.PathMade k ∨ c.PathPending k) :
    (∀ r heap', eval.given.path_read ctx heap memo q cls = .ok (r, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 3 * k.length + 3 ∧
      match r with
      | .Ok (rs, o) =>
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
            ReadW c (Memo.ofEntries es) (c.raise Φ (.shape Tm)) k o' rs'
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp) ∧
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      ReadW c M' (c.raise Φ (.shape Tm)) k o' rs' →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.given.path_read ctx heap memo q cls = .ok (.Ok (rs, o), heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ p heap' πp, eval.given.path_read ctx heap memo q cls = .ok (.Err p, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp ∧
          ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none) := by
  obtain ⟨hp1, hp2⟩ := H.pathRead ctx heap c L memo es q k cls hE hq hcr hmp hroom
  refine ⟨?_, ?_⟩
  · intro r heap' hrun
    obtain ⟨hext, hwf, hres⟩ := hp1 r heap' hrun
    obtain ⟨hg, hcs'⟩ := H.pathReadGrow ctx heap c L memo es q k cls hE hq hcr hmp hcs hroom r heap'
      hrun
    refine ⟨hext, hwf, hcs', hg, ?_⟩
    rcases r with ⟨rs, o⟩ | p
    · obtain ⟨hex, hall⟩ := hres
      exact ⟨hex, fun rs' o' hd => Or.inl ⟨hmp, hall rs' o' hd⟩⟩
    · exact hres
  · intro M' rs' o' hM hrw
    have hpath : PathRead c M' k o' rs' := by
      rcases hrw with ⟨_, hp⟩ | ⟨hw, _, _⟩
      · exact hp
      · exact absurd hmp hw
    exact hp2 M' rs' o' hM hpath

/-- What `read_factor` gives is a `ReadW` of the memo (and no other), and for every extension of
the memo and every `ReadW` of it, it gives the places and the outcome of it when the memo has every
place that it reads, and otherwise the first place that it reads that the memo has not. -/
theorem am_read_factor (H : AmHyps)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {Φ : Frame} {I : Instance}
    {l : Nat} {Tm : Ty}
    (hE : StepEnvCore ctx heap c L memo es)
    (hS : SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l Tm)
    (hcs : CellsSmall heap) {q : Usize} {k : Key} (hq : PathRep heap.cells.val q.val k)
    (hroom : heap.cells.val.length + 8 * (k.length + 3) < Usize.max) :
    (∀ r heap', eval.given.read_factor ctx heap memo s q = .ok (r, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 3 * k.length + 3 ∧
      match r with
      | .Ok (rs, o) =>
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
            ReadW c (Memo.ofEntries es) (c.raise Φ (.shape Tm)) k o' rs'
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp) ∧
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      ReadW c M' (c.raise Φ (.shape Tm)) k o' rs' →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.given.read_factor ctx heap memo s q = .ok (.Ok (rs, o), heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ p heap' πp, eval.given.read_factor ctx heap memo s q = .ok (.Err p, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp ∧
          ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none) := by
  obtain ⟨cls, heap1, hcl, hext1, hwf1, hcr⟩ :=
    H.classify ctx heap c L memo es q k hE hq hroom
  have hh1 : heap1 = heap := H.classifyGrow ctx heap c L memo es q k hE hq hcs hroom cls heap1 hcl
  rw [hh1] at hcl hcr
  cases cls with
  | Wrong =>
    have hcr' : ¬ (c.PathMade k ∨ c.PathPending k) := hcr
    have hrf : eval.given.read_factor ctx heap memo s q = (do
        let (o, heap2) ← eval.outcomes.raise ctx heap s.frame (eval.heap.Req.Shape s.ty)
        ok (core.result.Result.Ok (alloc.vec.Vec.new eval.outcome.Place, o), heap2)) := by
      unfold eval.given.read_factor
      rw [hcl]
      simp [gv_copy_ty]
    have hroom2 : heap.cells.val.length + 2 < Usize.max := by omega
    obtain ⟨o, heap2, hraise, hext, hlen, hcs2, hwf2, hrep⟩ := H.raise ctx heap c s.frame Φ
      (.Shape s.ty) (.shape Tm) ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1⟩ hS.1 hS.2.2.2.2.2
      hroom2 hcs
    rw [hrf, hraise]
    simp only [bind_ok]
    refine ⟨?_, ?_⟩
    · intro r heap' h
      change ok (core.result.Result.Ok (alloc.vec.Vec.new eval.outcome.Place, o), heap2) =
        ok (r, heap') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hext, hwf2, hcs2, by omega, ?_⟩
      refine ⟨⟨[], _, .nil, hrep⟩, fun rs' o' hd => ?_⟩
      obtain ⟨hrs, hro⟩ := hd
      have hrs' : rs' = [] := List.forall₂_nil_left_iff.mp hrs
      exact Or.inr ⟨hcr', Lists.outcomeFun hro hrep, hrs'⟩
    · intro M' rs' o' hM hrw
      rcases hrw with ⟨hmp, _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd hmp hcr'
      · exact ⟨fun _ => ⟨_, o, heap2, rfl, .nil, hrep⟩, fun hn => absurd (by simp) hn⟩
  | Made =>
    have hrf : eval.given.read_factor ctx heap memo s q =
        eval.given.path_read ctx heap memo q eval.given.PathClass.Made := by
      unfold eval.given.read_factor
      rw [hcl]
      simp
    rw [hrf]
    exact am_read_cls H hE hcs hq hroom _ hcr (Or.inl hcr)
  | Pending b lb =>
    have hrf : eval.given.read_factor ctx heap memo s q =
        eval.given.path_read ctx heap memo q (eval.given.PathClass.Pending b lb) := by
      unfold eval.given.read_factor
      rw [hcl]
      simp
    rw [hrf]
    have hcr0 := hcr
    obtain ⟨q', l', j, rest, -, -, -, -, -, hpp⟩ := hcr0
    exact am_read_cls H hE hcs hq hroom _ hcr (Or.inr hpp)

end Lemma.Link
