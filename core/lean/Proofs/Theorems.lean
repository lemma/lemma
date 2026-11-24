import Proofs.Answers
import Proofs.Approximations
import Proofs.ChangePoints
import Proofs.Determinism
import Proofs.Dimensions
import Proofs.Laws
import Proofs.ListKeys
import Proofs.Needed
import Proofs.OpenKeys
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
  | segment h hi hc hg => exact segment_answers h hi hc hg

theorem demands {outlets : alloc.vec.Vec Usize} {i j : Nat}
    (h : Provenance.Demands { answer with outlets := outlets } i j) :
    Provenance.Demands answer i j := by
  induction h with
  | refl => exact .refl
  | step he hr hd hj _ ih => exact .step he hr hd hj ih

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

theorem sweep_exists : SweepExists := fun _ _ _ _ _ h hi => Proofs.sweep_exists h hi

theorem segment_exists : SegmentExists :=
  fun _ _ _ _ _ _ _ _ h hi hc hg => Proofs.segment_exists h hi hc hg

theorem eval_needed : EvalNeeded := fun _ _ _ _ _ _ h hi ha _ hl => Proofs.eval_needed h hi ha hl

theorem eval_reached : EvalReached := fun _ _ _ _ _ _ h hi ha _ hl => Proofs.eval_reached h hi ha hl

theorem sweep_reached : SweepReached := fun _ _ _ h _ hl => Proofs.sweep_reached h hl

/-! ## 3. Determinism -/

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

/-! ## 4. Veto provenance -/

theorem veto_source : VetoSource := by
  intro p limits request answer h i e he r hr hk
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨j, e', node, hd, hrest⟩ := Lemma.Provenance.veto_source h.isAnswer he hr hk
  exact ⟨j, e', node, demands hd, hrest⟩

theorem missing_source : MissingSource := by
  intro p limits request answer h i e he K hK
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨hn, S, hS, hd, hk⟩ := h.missing he hK
  exact ⟨hn, S, hS, fun j hj => ⟨demands (hd j hj).1, (hd j hj).2⟩, hk⟩

theorem missing_required : MissingRequired := by
  intro p limits request answer h i e he hg K hK k hk
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨hr, j, hd, hj⟩ := h.required he hg hK k hk
  exact ⟨hr, j, demands hd, hj⟩

theorem results_required : ResultsRequired :=
  fun _ _ _ _ _ _ h hi ha _ hn _ he _ hK k hk =>
    (eval_answer h hi ha).results_required hn he hK k hk

theorem swept_required : SweptRequired := by
  intro p limits request answer h hs n hn e he K hK k hk
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨hr, j, hd, hj⟩ := h.swept_required hs hn he hK k hk
  exact ⟨hr, j, demands hd, hj⟩

/-! ## 5. Explanation faithfulness -/

theorem rule_demand : RuleDemand :=
  fun _ _ _ _ _ _ _ _ _ _ _ ho hl h h' hd => Proofs.Explanation.rule_demand ho hl h h' hd

theorem explained : Explained := by
  intro p limits request answer h β i e he hx
  obtain ⟨_, h⟩ := obtained h
  exact h.explained he fun j e node hj => hx j e node (by
    induction hj with
    | self => exact .self
    | step _ hd ih => exact .step ih hd)

/-! ## 6. Dimension soundness -/

theorem one_family : OneFamily := by
  intro p limits request answer h e he node hn ht
  obtain ⟨_, h⟩ := obtained h
  exact h.one_family he hn ht

theorem range_family : RangeFamily := by
  intro p limits request answer h e he v a b hv hr F G hF hG
  obtain ⟨_, h⟩ := obtained h
  exact h.range_family he hv hr hF hG

/-! ## 7. Stability, and the open and asked keys -/

theorem stability : Specification.Stability := Lemma.Stability.stability

theorem answers_stable : AnswersStable := by
  intro p limits request request' answer answer' owners owners' φ h h' ho ho' hx e he e' he' hp
  obtain ⟨_, h⟩ := obtained h
  obtain ⟨_, h'⟩ := obtained h'
  exact h.stable h' ho ho' hx he he' hp

theorem keys : Keys := by
  intro p limits request answer h e he
  obtain ⟨_, h⟩ := obtained h
  exact h.keys he

theorem open_required : OpenRequired := by
  intro p limits request answer h e he hg k hk
  obtain ⟨_, h⟩ := obtained h
  exact h.open_required he hg k hk

theorem results_open : ResultsOpen :=
  fun _ _ _ _ _ _ h hi ha _ hn _ he k hk => (eval_answer h hi ha).results_open hn he k hk

theorem swept_open : SweptOpen := by
  intro p limits request answer h hs n hn e he k hk
  obtain ⟨_, h⟩ := obtained h
  exact h.swept_open hs hn he k hk

/-! ## 8. Change points -/

theorem nothing_changes : NothingChanges := Proofs.Constancy.nothing_changes

theorem intake_at_instant : IntakeAtInstant :=
  fun _ _ _ _ _ _ h hi hs => Proofs.intake_atInstant h hi hs

theorem nothing_changes_between : NothingChangesBetween :=
  fun _ _ _ _ _ _ _ _ _ _ h hi hc hg hs ho hle hlt =>
    Proofs.nothing_changes_between h hi hc hg hs ho hle hlt

theorem results_between : ResultsBetween :=
  fun _ _ _ _ _ _ _ _ _ _ h hi hc hg hs ho hle hlt =>
    Proofs.results_between h hi hc hg hs ho hle hlt

/-! ## 9. The approximate functions -/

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

/-! ## 10. List keys -/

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
