module
public import Proofs.ExecutionMeasureRanges

/-! The two ranges of a measured heap cell are acquired in order.
A hit returns immediately, even when neither table can grow. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {id : Usize} {bound : Nat}
    {ds : Slice (Usize × I64)}

theorem StrictHost.measured (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (valid : WfHeap nodes h)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {r : math.rationals.Rational} (good : Rational.Valid r)
    (intern : h.intern (.Amount (numDraft r) (.Dimension ds)) = ok (id,out)) :
    ∃ writes, MeasuredCost bound ds.val.length writes ∧ ∃ next,
      (h.try_amount host r (.Dimension ds) state = ok (.Ok id,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_amount host r (.Dimension ds) state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  have ordinary := intern
  unfold heap.Heap.intern at ordinary
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp ordinary
  simp only [heap.Heap.try_amount,number_draft_eq,bind_ok,heap.Heap.try_measured,find]
  cases hit with
  | some k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨[],.hit,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | none =>
    have few := valid.inv.few
    have nd := few.2.2.1
    have nw := few.2.1
    obtain ⟨a,c,storage⟩ := b.dimChunks h ds.len here paid
    have charge : PayloadWrites bound ds.val.length 16
        (rangeWrites a c b.header b.dimStride h.dims ds.len) :=
      .range b.magnitudes.headerSize b.dimBytes (nd.trans small) (by simp)
    obtain ⟨⟨decision,v,mid⟩,reserve,same,status⟩ :=
      spec_imp_exists (try_chunk storage here paid width (by omega))
    change v = h.dims at same
    subst v
    simp only [reserve,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases decision with
    | Err reason =>
      refine ⟨_,.dimensionOnly charge,mid,.inr ⟨reason,?_,status⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok dimensions =>
      obtain ⟨ready,active,grants⟩ := status
      cases r with
      | Small x =>
        obtain ⟨cs,rc,t,finish⟩ :=
          b.measured_space width active grants few room small intern find ready .none
        refine ⟨_,.insert charge .empty rc,t,?_⟩
        rw [List.append_nil,← List.append_assoc]
        rcases finish with ⟨h1,h2,h3,start,publish,noWords,done,alive,pass⟩ |
            ⟨reason,denied,failure⟩
        · change ok h2 = ok h3 at noWords
          obtain rfl := ok_injective noWords
          refine .inl ⟨?_,alive,pass⟩
          simp only [start,bind_ok,uncurry]
          change Std.bind (attachDimension h1 dimensions) (fun dst =>
            Std.bind (dst.insert_new (.Amount (numDraft (.Small x)) (.Dimension ds)))
              (fun r => ok (core.result.Result.Ok r.1,r.2,t))) = _
          simp only [publish,bind_ok,done]
        · refine .inr ⟨reason,?_,failure⟩
          simp [numDraft,denied,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      | Large parts =>
        obtain ⟨count,sum,length,le⟩ := large_count good
        have range : WordRange (.Amount (numDraft (.Large parts)) (.Dimension ds)) count :=
          .measured ds parts.negative _ _ length
        obtain ⟨g,cap,a1,c1,chunks,_⟩ := b.magnitudes.payload (h := h)
          (word_payload range) active grants room
        have wordsCharge : PayloadWrites bound 2048 4
            (rangeWrites a1 c1 b.header 4#usize h.words count) :=
          .range b.magnitudes.headerSize b.magnitudes.itemSize (nw.trans small) le
        obtain ⟨⟨decideWords,w,after⟩,prepareWords,same,statusWords⟩ :=
          spec_imp_exists (try_chunk (chunks find) active grants width (by omega))
        change w = h.words at same
        subst w
        simp only [numDraft,sum,lift,bind_ok,prepareWords,uncurry]
        cases decideWords with
        | Err reason =>
          refine ⟨_,.magnitudeOnly charge wordsCharge,after,.inr ⟨reason,?_,?_⟩⟩
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          · rw [← List.append_assoc]; exact statusWords
        | Ok words =>
          obtain ⟨digits,active',grants'⟩ := statusWords
          obtain ⟨cs,rc,t,finish⟩ :=
            b.measured_space width active' grants' few room small intern find ready (.words range digits)
          refine ⟨_,.insert charge wordsCharge rc,t,?_⟩
          simp only [← List.append_assoc]
          rcases finish with ⟨h1,h2,h3,start,publish,attach,done,alive,pass⟩ |
              ⟨reason,denied,failure⟩
          · refine .inl ⟨?_,alive,pass⟩
            simp only [start,bind_ok,uncurry]
            change Std.bind (attachDimension h1 dimensions) (fun dst =>
              Std.bind (attachWords dst words) (fun both =>
                Std.bind (both.insert_new (.Amount (numDraft (.Large parts)) (.Dimension ds)))
                  (fun r => ok (core.result.Result.Ok r.1,r.2,t)))) = _
            simp only [publish,bind_ok,attach,done]
          · refine .inr ⟨reason,?_,failure⟩
            simp [denied,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Ir.Execution
