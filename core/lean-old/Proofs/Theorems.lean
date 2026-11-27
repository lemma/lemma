import Proofs.Answers
import Proofs.Approximations
import Proofs.Determinism
import Proofs.Dimensions
import Proofs.Laws
import Proofs.ListKeys
import Proofs.Needed
import Proofs.Owners
import Proofs.Required
import Proofs.SweepLaw
import Specification.Theorems

/-! A theorem for every proposition of `Specification`: its name is that of the proposition in lower
case. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Theorems

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Proofs

/-! ## Answers of the functions -/

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

theorem obtained (h : Obtained p limits request answer) :
    ∃ outlets, AnswerOf p limits request { answer with outlets := outlets } := by
  cases h with
  | eval h hi ha => exact ⟨answer.outlets, eval_answer h hi ha⟩
  | sweep h hi ha => exact sweep_answers h hi ha

/-- Every request value of an answer of the functions is read. -/
theorem obtained_read (h : Obtained p limits request answer) :
    ∃ outlets, AnswerOf p limits request { answer with outlets := outlets } ∧
      GivenRead p { answer with outlets := outlets } := by
  cases h with
  | eval h hi ha => exact ⟨answer.outlets, eval_answer h hi ha, eval_givenRead h hi ha⟩
  | sweep h hi ha =>
    obtain ⟨outlets, hA⟩ := sweep_answers h hi ha
    obtain ⟨answer', ha', hs, -⟩ := Proofs.sweep_exists h hi
    obtain rfl : answer' = answer := by
      rw [ha, ok.injEq] at ha'; exact ha'.symm
    exact ⟨outlets, hA, hA.swept_givenRead hs.2⟩

theorem read_from {outlets : alloc.vec.Vec Usize} {i j : Nat} :
    ReadFrom { answer with outlets := outlets } i j ↔ ReadFrom answer i j := by
  constructor <;> intro h
  · induction h with
    | self => exact .self
    | read he hr hj _ ih => exact .read he hr hj ih
  · induction h with
    | self => exact .self
    | read he hr hj _ ih => exact .read he hr hj ih

theorem awaited {outlets : alloc.vec.Vec Usize} {i : Nat} {n : Place × Lack}
    (h : Awaited p request { answer with outlets := outlets } i n) : Awaited p request answer i n := by
  obtain ⟨j, e, node, hj, h⟩ := h
  exact ⟨j, e, node, read_from.mp hj, h⟩

theorem reads_key {outlets : alloc.vec.Vec Usize} {i : Nat} {key : Place}
    (h : ReadsKey { answer with outlets := outlets } i key) : ReadsKey answer i key := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, read_from.mp hj, h⟩

theorem rooted {outlets : alloc.vec.Vec Usize} {φ : Usize} {root : Root} {w : Usize}
    (h : RootAt p { answer with outlets := outlets } φ root w) : RootAt p answer φ root w := by
  cases h with
  | own h => exact .own h
  | field h1 h2 h3 h4 => exact .field h1 h2 h3 h4
  | ready h1 h2 h3 => exact .ready h1 h2 h3
  | place h1 h2 h3 h4 => exact .place h1 h2 h3 h4

theorem denoted {outlets : alloc.vec.Vec Usize} {φ : Usize} {path : Path} {w : Usize}
    (h : PathAt p { answer with outlets := outlets } φ path w) : PathAt p answer φ path w := by
  unfold PathAt at h ⊢
  generalize path.labels.val = labels at h ⊢
  induction h with
  | root h => exact .root (rooted h)
  | field _ h1 h2 h3 ih => exact .field ih h1 h2 h3

/-! ## 0. Answering -/

theorem plan_law : PlanLaw := Proofs.plan_law
theorem intake_law : IntakeLaw := Proofs.intake_law
theorem eval_law : EvalLaw := Proofs.eval_law
theorem sweep_law : SweepLaw := Proofs.sweep_law

/-! ## 1. Type soundness -/

theorem frames_typed : FramesTyped := by
  intro p limits request answer h i frame hf
  obtain ⟨_, h⟩ := obtained h
  exact h.frames_typed hf

theorem places_typed : PlacesTyped := by
  intro p limits request answer h e he
  obtain ⟨_, h⟩ := obtained h
  exact h.place_valid he

theorem outcomes_typed : OutcomesTyped := by
  intro p limits request answer h e he
  obtain ⟨_, h⟩ := obtained h
  exact h.typed he

theorem values_unowned : ValuesUnowned := by
  intro p limits request answer h e he node hn m hm ho v hv owner hw
  obtain ⟨_, h⟩ := obtained h
  exact h.unowned he hn hm ho hv hw

theorem values_owned_by : ValuesOwnedBy := by
  intro p limits request answer h e he node hn m path hm ho v hv owner hw
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨w, hw, hp⟩ := h.owned_by he hn hm ho hv hw
  exact ⟨w, hw, denoted hp⟩

theorem elements_owned_by : ElementsOwnedBy := by
  intro p limits request answer h e he node hn m path hm ho es v hes hv owner hw
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨w, hw, hp⟩ := h.element_owned_by he hn hm ho hes hv hw
  exact ⟨w, hw, denoted hp⟩

theorem place_elements_owned_by : PlaceElementsOwnedBy := by
  intro p limits request answer h e he node hn m path hm ho es hes x hx hmem v hv owner hw
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨w, hw, hp⟩ := h.place_element_owned_by he hn hm ho hes hx hmem hv hw
  exact ⟨w, hw, denoted hp⟩

theorem owner_declares : OwnerDeclares := by
  intro p limits request answer h e he node hn m hm v hv w hw
  obtain ⟨_, h⟩ := obtained h
  exact h.owner_declares he hn hm hv hw

theorem keep_owner : KeepOwner := by
  intro p limits request answer h e he node hn op es j ht q F owner ho x hx a ha hp q' F' owner' ho'
  obtain ⟨_, h⟩ := obtained h
  exact h.keep_owner he hn ht ho hx ha hp ho'

theorem quantity_scales : QuantityScales := by
  intro p limits request answer h e he node hn q ht r hr x hx
  obtain ⟨_, h⟩ := obtained h
  exact h.quantity_scales he hn ht hr hx

theorem magnitude_scales : MagnitudeScales := by
  intro p limits request answer h e he node hn m ht r hr x hx
  obtain ⟨_, h⟩ := obtained h
  exact h.magnitude_scales he hn ht hr hx

theorem given_scales : GivenScales := by
  intro p limits request answer h e he node hn x ht r hr y hy
  obtain ⟨_, h⟩ := obtained h
  exact h.given_scales he hn ht hr hy

theorem magnitude_found : MagnitudeFound := by
  intro p limits request answer h e he node hn m ht unit declarers hu hs y hy hp q F owner ho
  obtain ⟨_, h⟩ := obtained h
  exact h.magnitude_found he hn ht hu hs hy hp ho

/-! ## 2. The answer exists, and nothing else is evaluated -/

theorem sweep_exists : SweepExists := fun _ _ _ _ _ _ h hi => Proofs.sweep_exists h hi

theorem eval_needed : EvalNeeded := fun _ _ _ _ _ _ _ h hi ha _ hl => Proofs.eval_needed h hi ha hl

theorem eval_reached : EvalReached := fun _ _ _ _ _ _ _ h hi ha _ hl => Proofs.eval_reached h hi ha hl

theorem sweep_reached : SweepReached := fun _ _ _ h _ hl => Proofs.sweep_reached h hl

/-! ## 3. Determinism -/

theorem accepted_once : AcceptedOnce :=
  fun _ _ _ _ _ _ _ _ _ _ h h' hi hi' => Proofs.accepted_once h h' hi hi'

theorem determinism : Specification.Determinism := by
  intro p limits limits' request A A' h h' e he e' he' hp
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨_, h'⟩ := obtained h'
  exact Lemma.Determinism.determinism p request _ _ h.premises h.good h'.good e he e' he' hp

theorem swept_agree : SweptAgree := by
  intro p limits limits' request A A' h h' hs hs'
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨_, h'⟩ := obtained h'
  exact Proofs.swept_agree h.premises h.good h'.good hs hs'

/-! ## 4. Provenance -/

theorem veto_source : VetoSource := by
  intro p limits request answer h i e he m hm
  obtain ⟨_, h, hr⟩ := obtained_read h
  obtain ⟨j, e', node, hj, hrest⟩ := Lemma.Provenance.veto_source h.isAnswer (h.unbound hr) he hm
  exact ⟨j, e', node, read_from.mp hj, hrest⟩

theorem wait_source : WaitSource := by
  intro p limits request answer h i e he N hN
  obtain ⟨_, h, hr⟩ := obtained_read h
  obtain ⟨hne, hs⟩ := h.need_source hr he hN
  exact ⟨hne, fun n hn => awaited (hs n hn)⟩

theorem wait_read : WaitRead := by
  intro p limits request answer h i e he hg N hN n hn
  obtain ⟨_, h, hr⟩ := obtained_read h
  exact reads_key (h.need_read hr he hg hN n hn)

theorem results_wait : ResultsWait := by
  intro p rk limits plan sent request answer h hi ha n hn e he N hN
  have hA := eval_answer h hi ha
  have hr := eval_givenRead h hi ha
  obtain ⟨hne, hs⟩ := hA.need_source hr he hN
  exact ⟨hne, fun x hx => ⟨hs x hx,
    hA.need_read hr he (outlet_noGiven hA.isAnswer hA.premises hn he) hN x hx⟩⟩

theorem swept_wait : SweptWait := by
  intro p limits request answer h hs n hn e he N hN
  obtain ⟨_, h⟩ := obtained h
  have hr := h.swept_givenRead hs
  obtain ⟨hne, hx⟩ := h.need_source hr he hN
  exact ⟨hne, fun x hm => ⟨awaited (hx x hm),
    reads_key (h.need_read hr he (h.swept_noGiven hs hn he) hN x hm)⟩⟩

/-! ## 5. Explanation faithfulness -/

theorem rule_reads : RuleReads :=
  fun _ _ _ _ _ _ _ _ _ _ _ ho hl h h' hd => Proofs.Explanation.rule_reads ho hl h h' hd

theorem explained : Explained := by
  intro p limits request answer h β i e he hx
  obtain ⟨_, h⟩ := obtained h
  exact h.explained he fun j e node hj => hx j e node (read_from.mp hj)

/-! ## 6. Dimension soundness -/

theorem one_family : OneFamily := by
  intro p limits request answer h e he node hn ht
  obtain ⟨_, h⟩ := obtained h
  exact h.one_family he hn ht

theorem range_family : RangeFamily := by
  intro p limits request answer h e he v a b hv hr F G hF hG
  obtain ⟨_, h⟩ := obtained h
  exact h.range_family he hv hr hF hG

/-! ## 7. Stability -/

theorem stability : Specification.Stability := Lemma.Stability.stability

theorem answers_stable : AnswersStable := by
  intro p limits request request' answer answer' h h' hm e he e' he' hp hat
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨_, h'⟩ := obtained h'
  exact h.stable h' ⟨hm.instant, hm.awaited⟩ he he' hp hat

/-! ## 8. The approximate functions -/

theorem sqrt_approximates : SqrtApproximates := fun kind _ h => Proofs.sqrt_approximates kind h
theorem sin_approximates : SinApproximates := fun kind _ h => Proofs.sin_approximates kind h
theorem cos_approximates : CosApproximates := fun kind _ h => Proofs.cos_approximates kind h
theorem tan_approximates : TanApproximates := fun kind _ h => Proofs.tan_approximates kind h
theorem asin_approximates : AsinApproximates := fun kind _ h => Proofs.asin_approximates kind h
theorem acos_approximates : AcosApproximates := fun kind _ h => Proofs.acos_approximates kind h
theorem atan_approximates : AtanApproximates := fun kind _ h => Proofs.atan_approximates kind h
theorem log_approximates : LogApproximates := fun kind _ h => Proofs.log_approximates kind h
theorem exp_approximates : ExpApproximates := fun kind _ h => Proofs.exp_approximates kind h

theorem power_approximates : PowerApproximates :=
  fun kind _ _ hx hy => Proofs.power_approximates kind hx hy

/-! ## 9. List keys -/

theorem keys_contain : KeysContain := by
  intro p limits request answer h e he es ho k hk
  obtain ⟨_, h⟩ := obtained h
  exact h.keys_contain he ho hk

theorem keys_distinct : KeysDistinct := by
  intro p limits request answer h e he es ho i j a b vs hi hj ha hb
  obtain ⟨_, h⟩ := obtained h
  exact h.keys_distinct he ho hi hj ha hb

theorem lookup_finds : LookupFinds := by
  intro p limits request answer h e he node hn operands ht v ho
  obtain ⟨_, h⟩ := obtained h
  exact h.lookup_finds he hn ht ho

theorem index_holds : IndexHolds := by
  intro p limits request answer h e he node hn each ht hop v ho
  obtain ⟨_, h⟩ := obtained h
  exact h.index_holds he hn ht hop ho

end Lemma.Theorems
