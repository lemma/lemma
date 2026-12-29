module
public import Proofs.Simulation.Guard
public meta import Proofs.Simulation.Transfer
import all Generated.Funs
import all Proofs.Query.Contract
import all Proofs.Query.StableWideVisit
import all Proofs.Query.StableWideRead
import all Proofs.Query.StableWideFormRead
import all Proofs.Query.StableWideProject
import all Proofs.Query.SizeGlobal
import all Proofs.Query.StableWidePush
import all Proofs.Query.StableWideCompute
import all Proofs.Query.SizeGlobalWalk
import all Proofs.Query.StableWideStep
import all Proofs.Query.StableWideRound
import all Proofs.Query.SizeClose
import all Proofs.Query.SizeSelect
import all Proofs.Query.StableWideSolve
import all Proofs.Query.QueryWork
import all Proofs.Query.RustWorldNew
import all Proofs.Query.PendingSolution
import all Proofs.Query.DependencyCall
import all Proofs.Query.ClosureFollow
import all Proofs.Query.ClosureDirect
import all Proofs.Query.WorldRounds
import all Proofs.Query.DirectCompute
import all Proofs.Query.RuleNamed
import all Proofs.Query.FollowAlone
import all Proofs.Query.WalkCalls
import all Proofs.Query.DirectLate
import all Proofs.Query.DirectRun
import all Proofs.Query.WorldAStepRun
import all Proofs.Query.DirectOperators
import all Proofs.Query.RustSearchFold
import all Proofs.Query.RustSearchLoop
import all Proofs.Query.RustSearchRun
import all Proofs.Query.RustSearchAt
import all Proofs.Query.RustSearchFoldRule
import all Proofs.Query.DirectDispatch
import all Proofs.Query.DirectEnd
import all Proofs.Query.DispatchEquation
import all Proofs.Query.RustAStep
import all Proofs.Query.SizeListBatch
import all Proofs.Query.SizeListBase
import all Proofs.Query.RustLists1Over
import all Proofs.Query.SizeListRows
import all Proofs.Query.BodyDirect
import all Proofs.Query.RustLists1EwSpec
import all Proofs.Query.RustLists1BodySpec
import all Proofs.Query.RustSearchRule
import all Proofs.Query.RustAStepGiven
import all Proofs.Query.RustSearchProject
import all Proofs.Query.RustLists1EndSpec
import all Proofs.Query.KeyFlow
import all Proofs.Query.KeyBatchQueue
import all Proofs.Query.KeyBatchScan
import all Proofs.Query.KeyBatch
import all Proofs.Query.SizeKeyBatch
import all Proofs.Query.KeyDirectSpec
import all Proofs.Query.RustLists2KeyedSpec
import all Proofs.Query.RustLists2LookupSpec
import all Proofs.Query.WorldProject
import all Proofs.Query.WorldForce
import all Proofs.Query.RulePick
import all Proofs.Query.RuleKey
import all Proofs.Query.RuleLate
import all Proofs.Query.RuleElements
import all Proofs.Query.WorldCompute
import all Proofs.Query.WorldCompare
import all Proofs.Query.WorldEnsure
import all Proofs.Query.WorldWide
import all Proofs.Query.CloseCalls
import all Proofs.Query.CloseLoop
import all Proofs.Query.RequiredState
import all Proofs.Query.RequiredSets
import all Proofs.Query.RequiredChoice
import all Proofs.Query.RequiredFolds
import all Proofs.Query.RequiredProject
import all Proofs.Query.RequiredForm
import all Proofs.Query.RequiredAdvance
import all Proofs.Query.RequiredNeedsPush
import all Proofs.Query.RequiredLoop
import all Proofs.Query.RequiredSpec
import all Proofs.Query.SelectEntry
import all Proofs.Query.ClosureProjection
import all Proofs.Query.SelectLoop
import all Proofs.Query.GlobalDirect
import all Proofs.Query.GlobalCalm
import all Proofs.Query.GlobalChildren
import all Proofs.Query.GlobalWalk
import all Proofs.Query.GlobalReads
import all Proofs.Query.PendingRetained
import all Proofs.Query.WideRefineDirect
import all Proofs.Query.PendingRows
import all Proofs.Query.WideSetup
import all Proofs.Query.QueryRefinement
import all Proofs.Query.ContractsBase
import all Proofs.Query.Contracts
import all Proofs.Query.InspectionSwitch
import all Proofs.Query.WorkStart
import all Proofs.Query.SizeNamed
import all Proofs.Query.SizeAStep
import all Proofs.Query.SizeLists
import all Proofs.Query.SizeSearch
import all Proofs.Query.SizeSearchTree
import all Proofs.Query.SizeStep
import all Proofs.Query.SizeAStepAt
import all Proofs.Query.StableStep
import all Proofs.Query.SizeRun
import all Proofs.Query.SizeLate
import all Proofs.Query.SizeRules
import all Proofs.Query.SizeElements
import all Proofs.Query.SizeCompute
import all Proofs.Query.SizeRound
import all Proofs.Query.SizeSpare
import all Proofs.Query.SizeEnsure
import all Proofs.Bounds.Round
import all Proofs.Query.RequiredWork
import all Proofs.Query.SizeRequired
import all Proofs.Query.SizeWide
import all Proofs.Query.SizeRequiredRule
import all Proofs.Query.SizeRequiredCalls
import all Proofs.Query.SizeRequiredRead
import all Proofs.Query.SizeRequiredChoice
import all Proofs.Query.SizeRequiredForm
import all Proofs.Bounds.GuardSolution
import all Proofs.Query.ConditionSolveCall
import all Proofs.Query.ConditionStraight
import all Proofs.Query.ConditionDependencies
import all Proofs.Query.RequiredPublic

/-! The direct run of the query and of the mandatory analysis never reaches a guard that fails. The
correctness of `query` and `required` is proven again for the direct run with the two guarded calls of
`Proofs/Simulation/Guard.lean`. Only the three theorems that look inside these calls, and the facts
of a search, have a proof of their own here; the other proofs hold as they are. -/

@[expose] public section

open Lemma.Simulation

transfer Lemma.Link.QueryContract.queryCorrect_holds Lemma.Link.QueryContract.requiredCorrect_holds
    Lemma.Size.queryWork_holds Lemma.Size.requiredWork_holds
    into Lemma.Simulation.Guarded
  | Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep => searchStep
  | Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep.resume => resume
  | Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer => visitBuffer
  | Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer.visit => visit
  | Lemma.Link.QuerySearch.LoopHyp => LoopHyp
  | Lemma.Link.QuerySearch.LoopHyp.toLoopFacts => LoopHyp.toLoopFacts
  | Lemma.Link.QuerySearch.LoopHyp.node => LoopHyp.node
  | Lemma.Link.QuerySearch.LoopHyp.cursor => LoopHyp.cursor
  | Lemma.Link.QuerySearch.SearchAt.hyp => search_hyp
  | Lemma.Link.QuerySearch.search_loop1_body_spec := by
    intro L p a t r place mode reps H more hmore heap memo choices g missing seen searching cursor hx
    rw [body_guarded (H.holds hx)]
    exact Lemma.Link.QuerySearch.search_loop1_body_spec H.base hmore heap memo choices g missing
      seen searching cursor hx
  | Lemma.Size.search_body := fun p a t r reps place mode more h m c g ms seen b cur k hs =>
    body_post (Lemma.Size.search_body p a t r reps place mode more h m c g ms seen b cur k hs)
  | Lemma.Link.Follow.follow_round_spec := by
    intros
    rw [round_guarded (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)]
    exact Lemma.Link.Follow.follow_round_spec (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) _
