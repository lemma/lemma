module
public import Proofs.Steps.RigidStep
public import Proofs.SizeOut

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open QueryTwo

variable {w : World} {A : Annotations} {L : Limits} {Φ : Frame} {m u : Nat} {v : Value}

/-- The size expression has no surface typing rule. Its row supplies the type,
and the size check supplies strict positivity. -/
theorem typed_size_factor (H : Hyp w A L) (good : GoodP w A ⟨Φ,.sizeOf m u⟩)
    {M : Memo} {rs : List Place} (step : Step w.ctx M ⟨Φ,.sizeOf m u⟩ rs (.val v))
    (typed : ∀ p ∈ rs, M p = some (.val v) → OutAll w A p v) :
    ∃ x, scaleFactor v = some x := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,frame,_⟩,_⟩ := good
  have inst := (frameW_inv frame).2.1
  cases step with
  | sizeOf hf defn size read out =>
    obtain ⟨q,mag,pos,eq⟩ := Lemma.Ir.sizeOut_val out
    rw [eq] at read
    obtain ⟨t,r,tab,row,measure,_,rfl⟩ := Definition.size_spec size
    have ty := ((H.setup.planned.haccepted.htyped.2.2 _ _ defn).2.2 t tab r row).1
    have fr : FrameTyW w.ctx.prog A Φ ⟨Φ.instance.definition,[]⟩ [] := by
      exact hf.symm ▸ frameW_size inst
    have val := typed _ (by simp) read _ _ _ _ ⟨Occ.size defn tab row,fr⟩ _ ty
    unfold Program.sizeTy at val
    split at val <;> cases val with
    | scalar h =>
      clear * - h mag pos
      cases v <;> simp_all [Value.OfElem, Value.magnitude, Value.countMagnitude, scaleFactor]
      rw [← mag] at pos; exact_mod_cast pos

/-- If the row could be missing, the size lookup would pass on its missing
source. A pinned size therefore uses the typed value of a pinned row. -/
theorem pinned_size_factor (H : Hyp w A L) (good : GoodP w A ⟨Φ,.sizeOf m u⟩)
    (may : MayOut w ⟨Φ,.sizeOf m u⟩ (.val v))
    (closed : ¬ MayBePresent w ⟨Φ,.sizeOf m u⟩) :
    ∃ x, scaleFactor v = some x := by
  rcases classify may with hp | ⟨M,rs,step,reads⟩
  · exact (closed hp).elim
  have rank := (Rank.ranked_world H).step good step reads
  cases step with
  | keys hx => rcases hx with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h
  | step hs he hc _ =>
    apply typed_size_factor H good hs
    intro p mem get
    apply pinned_typed H p (rank p mem).1 v (reads p mem _ get)
    rintro ⟨o,possible,present⟩
    cases o with
    | val => simp [Outcome.HasPresent,Outcome.sources] at present
    | violation S hn =>
      cases hs with
      | sizeOf hf defn size _ _ =>
        obtain rfl := List.mem_singleton.mp mem
        apply closed
        refine ⟨_,.step (.step (.sizeOf (M := fun _ => some (.violation S hn))
          hf defn size rfl rfl) he hc trivial) ?_,present⟩
        intro r hr o eq
        obtain rfl := List.mem_singleton.mp hr
        cases eq
        exact possible

end Lemma.Ir.QueryDepthW.TS
