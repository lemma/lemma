module
public import Proofs.Steps.GivenAmountDefs

/-! `read_factor`, what an amount reads of the path of one factor: what is known of the path, then
`path_read` of a path that is made or may yet be made, or the violation `shape` of the amount. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `path_read` of a known path that is read, as a `ReadW`. -/
theorem am_read_cls (H : AmHyps)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {Φ : Frame} {Tm : Ty}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hcs : CellsSmall heap) {k : Key}
    (hroom : heap.cells.val.length + 3 < Usize.max)
    (kp : eval.given.KnownPath) (hrd : kp.reads.val.length < Usize.max)
    (hkr : KnownPathRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) True kp k)
    (hmp : c.PathMade k ∨ c.PathPending k) :
    (∀ r heap', eval.given.path_read ctx heap memo kp = .ok (r, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧
      match r with
      | .Ok (rs, o) =>
        rs.val.length ≤ kp.reads.val.length + 1 ∧
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
            ReadW c (Memo.ofEntries es) (c.raise Φ (.shape Tm)) k o' rs'
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp) ∧
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      ReadW c M' (c.raise Φ (.shape Tm)) k o' rs' →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.given.path_read ctx heap memo kp = .ok (.Ok (rs, o), heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ p heap' πp, eval.given.path_read ctx heap memo kp = .ok (.Err p, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
          ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none) := by
  have hroom2 : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨hp1, hp2⟩ := H.pathRead ctx heap c memo es kp k hE hPd hkr hmp hroom2 hrd
  refine ⟨?_, ?_⟩
  · intro r heap' hrun
    obtain ⟨hext, hwf, hres⟩ := hp1 r heap' hrun
    obtain ⟨hg, hcs', hlen⟩ := H.pathReadGrow ctx heap c memo es kp k hE hPd hkr hmp hroom2 hrd hcs r
      heap' hrun
    refine ⟨hext, hwf, hcs', by omega, ?_⟩
    rcases r with ⟨rs, o⟩ | p
    · obtain ⟨hex, hall⟩ := hres
      exact ⟨hlen rs o rfl, hex, fun rs' o' hd => Or.inl ⟨hmp, hall rs' o' hd⟩⟩
    · exact hres
  · intro M' rs' o' hM hrw
    have hpath : PathRead c M' k o' rs' := by
      rcases hrw with ⟨_, hp⟩ | ⟨hw, _, _⟩
      · exact hp
      · exact absurd hmp hw
    exact hp2 M' rs' o' hM hpath

/-- What `read_factor` gives is a `ReadW` of the memo (and no other), and for every extension of
the memo and every `ReadW` of it, it gives the places and the outcome of it when the memo has every
place that it reads, and otherwise the first place that it reads that the memo has not. The places
are at most those known to be read on the path, and one more. -/
theorem am_read_factor (H : AmHyps)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {Φ : Frame} {I : Instance}
    {l : Nat} {Tm : Ty}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hcs : CellsSmall heap) {q : Usize} {k : Key}
    {kp : eval.given.KnownPath} (hkp : eval.given.KnownPaths.of known q = .ok kp)
    (hkr : KnownPathRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) True kp k)
    (hroom : heap.cells.val.length + 3 < Usize.max) (hrd : kp.reads.val.length < Usize.max) :
    (∀ r heap', eval.given.read_factor ctx heap memo known s q = .ok (r, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧
      match r with
      | .Ok (rs, o) =>
        rs.val.length ≤ kp.reads.val.length + 1 ∧
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
            ReadW c (Memo.ofEntries es) (c.raise Φ (.shape Tm)) k o' rs'
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp) ∧
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      ReadW c M' (c.raise Φ (.shape Tm)) k o' rs' →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.given.read_factor ctx heap memo known s q = .ok (.Ok (rs, o), heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ p heap' πp, eval.given.read_factor ctx heap memo known s q = .ok (.Err p, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
          ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none) := by
  have hcr : ClassRep c heap kp.class k := hkr.2.1
  cases hcl : kp.class with
  | Wrong =>
    rw [hcl] at hcr
    have hcr' : ¬ (c.PathMade k ∨ c.PathPending k) := hcr
    have hrf : eval.given.read_factor ctx heap memo known s q = (do
        let (o, heap2) ← eval.outcomes.raise ctx heap s.frame (eval.heap.Requirement.Shape s.ty)
        ok (core.result.Result.Ok (alloc.vec.Vec.new eval.outcome.Place, o), heap2)) := by
      unfold eval.given.read_factor
      rw [hkp]
      simp [hcl, HeapSpec.copy_ty_ok]
    obtain ⟨o, heap2, hraise, hext, hlen, hcs2, hwf2, hrep⟩ := H.raise ctx heap c s.frame Φ
      (.Shape s.ty) (.shape Tm) ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hE.2.1.2.2.2.2⟩ hS.1 hS.2.2.2.2.2
      (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]) hroom hcs
    rw [hrf, hraise]
    simp only [bind_ok]
    refine ⟨?_, ?_⟩
    · intro r heap' h
      change ok (core.result.Result.Ok (alloc.vec.Vec.new eval.outcome.Place, o), heap2) =
        ok (r, heap') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hext, hwf2, hcs2, hlen, ?_⟩
      refine ⟨by simp [alloc.vec.Vec.new], ⟨[], _, .nil, hrep⟩, fun rs' o' hd => ?_⟩
      obtain ⟨hrs, hro⟩ := hd
      have hrs' : rs' = [] := List.forall₂_nil_left_iff.mp hrs
      exact Or.inr ⟨hcr', Lists.outcomeFun hro hrep, hrs'⟩
    · intro M' rs' o' hM hrw
      rcases hrw with ⟨hmp, _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd hmp hcr'
      · exact ⟨fun _ => ⟨_, o, heap2, rfl, .nil, hrep⟩, fun hn => absurd (by simp) hn⟩
  | Made =>
    rw [hcl] at hcr
    have hrf : eval.given.read_factor ctx heap memo known s q =
        eval.given.path_read ctx heap memo kp := by
      unfold eval.given.read_factor
      rw [hkp]
      simp [hcl]
    rw [hrf]
    exact am_read_cls H hE hPd hcs hroom kp hrd hkr (Or.inl hcr)
  | Pending b lb =>
    rw [hcl] at hcr
    have hrf : eval.given.read_factor ctx heap memo known s q =
        eval.given.path_read ctx heap memo kp := by
      unfold eval.given.read_factor
      rw [hkp]
      simp [hcl]
    rw [hrf]
    obtain ⟨q', l', j, rest, -, -, -, -, -, hpp⟩ := hcr
    exact am_read_cls H hE hPd hcs hroom kp hrd hkr (Or.inr hpp)

end Lemma.Link
