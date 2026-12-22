module
public import Proofs.ExecutionRatio
public import Proofs.Steps.GivenCloseSupplied

/-! Storage for a conversion depends on the actual exponents and the
dimension carried by that expression or supplied amount. A conversion
with no supplied number stops at the product of the unit factors. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {bound count stride length : Nat} {ks : List Int}

abbrev ConversionCost (bound stride count length : Nat) (ks : List Int) :=
  UnitWrites (UnitSizeWrites stride count ks.length)
    (fun events => UnitProductWrites ks events ∨ SuppliedProductWrites ks events)
    (fun events => MeasuredCost bound length events ∨ ScalarWrites bound events)
    (StrictWrites bound 0)

theorem ConversionCost.layout {bits work events}
    (record : ConversionCost bound stride count length ks events) (le : bound ≤ work)
    (bytes : stride ≤ 64) (sizes : ks.length * 64 < 2 ^ (bits - 1))
    (dim : max 65536 length * 16 < 2 ^ (bits - 1))
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  have product : ∀ {xs}, UnitProductWrites ks xs ∨ SuppliedProductWrites ks xs →
      Addressable bits xs := by
    rintro xs (steps | steps) <;> exact steps.layout (by omega)
  cases record with
  | readOnly r => exact r.layout bytes sizes (by omega)
  | arithmetic r p => exact (r.layout bytes sizes (by omega)).append (product p)
  | value r p v =>
    refine ((r.layout bytes sizes (by omega)).append (product p)).append ?_
    cases v with
    | inl payload => exact payload.layout (by omega) dim
    | inr scalar => exact scalar.layout le cells items
  | violation r p fault =>
    exact ((r.layout bytes sizes (by omega)).append (product p)).append
      (fault.layout le (by omega) (by omega) (by omega))

theorem StrictHost.read_sizes (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {vs : Slice Usize} {xs : List Value}
    (values : ValuesRep nodes h vs xs) (count : Usize) :
    ∃ r events, SizesRep xs count.val r ∧ UnitSizeWrites b.rationalSize.val vs.val.length count.val events ∧
      units.try_sizes_of
          (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer math.rationals.Rational)
          (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) h vs count () =
        ok (.Ok r,()) ∧
      ∃ next,
        let call := units.try_sizes_of
          (plan.premises.TableBuffer.Blanket math.rationals.Rational host)
          (plan.premises.TableBuffer.Blanket U32 host) h vs count state
        (call = ok (.Ok r,next) ∧ live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
        ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ events) reason := by
  obtain ⟨r,events,meaning,cost,read⟩ := sizes_of_checked values count b.rationalSize.val
  refine ⟨r,events,meaning,cost,CopyTrace.direct_ok (read (prior := [])
    (CopyTrace.direct_fresh math.rationals.Rational b.rationalSize.val)
    (CopyTrace.direct_fresh U32 4) trivial),?_⟩
  obtain ⟨next,okCall | ⟨reason,failed,bytes,bad⟩⟩ :=
    read (state := state) (prior := prior) (CopyTrace.checked_fresh b.sizeValues width)
      (CopyTrace.checked_fresh b.magnitudes.fresh width) ⟨here,paid⟩
  · exact ⟨next,.inl okCall⟩
  · refine ⟨next,.inr ⟨reason,failed,?_⟩⟩
    rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

/-- Only the completed product enters the heap. The failed operator
is kept intact for the caller's exact-limit violation. -/
theorem conversion_product {xs : List Value} {sizes : alloc.vec.Vec math.rationals.Rational}
    {exps : Slice I64} (read : SizesRep xs (Slice.len exps).val (some sizes))
    (source : Option math.rationals.Rational)
    (valid : ∀ n ∈ source, Rational.Valid n) :
    let powers := exps.val.map (·.val)
    ∃ result events, (match result with
      | units.Product.Done n => Rational.Valid n
      | units.Product.Fails _ => True) ∧
      (UnitProductWrites powers events ∨ SuppliedProductWrites powers events) ∧
      LimbResult (fun slot s =>
        units.try_calculate slot s source (alloc.vec.Vec.deref sizes) exps)
        result events := by
  dsimp only
  unfold SizesRep at read
  cases eq : qsOf xs (Slice.len exps).val with
  | none => rw [eq] at read; exact read.elim
  | some qs =>
    rw [eq] at read
    obtain ⟨_,length⟩ := qsOf_eq_some.mp eq
    have factors : List.Forall₂ (fun (n : math.rationals.Rational) (q : ℚ) =>
        Rational.Valid n ∧ Rational.toQ n = q ∧ q ≠ 0) (alloc.vec.Vec.deref sizes).val qs := by
      rw [Lemma.Proofs.deref_val]
      exact read.imp (fun _ _ h => ⟨h.1,h.2.1,ne_of_gt h.2.2⟩)
    have len : qs.length = (exps.val.map (·.val)).length := by
      rw [List.length_map,length,Slice.len_val]
    cases source with
    | none =>
      obtain ⟨one,start,good,_⟩ := rationals_one_ok
      obtain ⟨r,events,rep,cost,run⟩ := unit_product_checked _ exps qs _ factors rfl len one good
      refine ⟨r,events,?_,.inl cost,?_⟩
      · cases r with
        | Done n => exact rep.1
        | Fails _ => trivial
      · simp only [units.try_calculate,start,bind_ok]; exact run
    | some n =>
      obtain ⟨r,events,rep,cost,run⟩ := supplied_product_checked n _ exps qs _ (valid n (by simp))
        factors rfl len
      refine ⟨r,events,?_,.inr cost,run⟩
      cases r with
      | Done n => exact rep.1
      | Fails _ => trivial

theorem StrictHost.converted_value (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (valid : WfHeap nodes h)
    (room : h.cells.val.length + 2 ≤ Usize.max)
    {r : math.rationals.Rational} {id : Usize} (good : Rational.Valid r)
    {measure : heap.MeasDraft} (ds : Slice (Usize × I64))
    (kind : measure = .Ratio ∨ measure = .Dimension ds)
    (intern : h.intern (.Amount (numDraft r) measure) = ok (id,out)) :
    ∃ writes, (MeasuredCost h.cells.val.length ds.val.length writes ∨
      ScalarWrites h.cells.val.length writes) ∧ ∃ next,
      (h.try_amount host r measure state = ok (.Ok id,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_amount host r measure state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  rcases kind with rfl | rfl
  · obtain ⟨_,cost,run⟩ := b.ratio_amount width here paid valid room le_rfl good intern
    exact ⟨_,.inr cost,run⟩
  · obtain ⟨_,cost,run⟩ := b.measured width here paid valid room le_rfl good intern
    exact ⟨_,.inl cost,run⟩

end Lemma.Ir.Execution
