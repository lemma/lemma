module
public import Proofs.Reasons.ScopeDelivery
public import Proofs.Reasons.TypingPath
import Proofs.Plan.ReportsSizes

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link

namespace Cap

mutual
theorem path_short : ∀ a : Ann, ∀ ns ∈ annPaths a, ns.length < annSize a
  | .node _ _ parts, ns, h => by
    rw [annPaths,List.mem_cons] at h
    rw [annSize]
    rcases h with rfl | child
    · simp
    · have := paths_short 0 parts ns child
      omega

theorem paths_short : ∀ i (parts : List Ann), ∀ ns ∈ annPathsFrom i parts, ns.length ≤ annSizes parts
  | _, [], _, h => by simp [annPathsFrom] at h
  | i, a :: parts, ns, h => by
    rw [annPathsFrom,List.mem_append,List.mem_map] at h
    rw [annSizes]
    rcases h with ⟨suffix,inside,rfl⟩ | rest
    · rw [List.length_cons]
      have := path_short a suffix inside
      omega
    · have := paths_short (i+1) parts ns rest
      omega
end

end Cap

private theorem path_of_failure {P : Program} {A : Annotations} {d : Nat} {e : Expr}
    {a : Ann} {c : Reason} {r : plan.reports.Reason}
    (failure : P.ScopeFails A d e a c) (fit : c.WalksExpression → Ann.Fits a e)
    (rep : ReasonRep r c) (size : a.size < nodeLimit) : (reasonPath r).length < nodeLimit := by
  obtain ⟨ns,member,forms⟩ := Cap.scopeFails_mem P d e a c failure fit
  have short := Cap.path_short a ns member
  rw [Cap.cap_annSize_eq_size] at short
  rcases forms with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases r <;> simp only [ReasonRep] at rep
  all_goals
    change List.Forall₂ NatRep _ _ at rep
    exact rep.length_eq.trans_lt (short.trans size)

theorem scope_path_bound {P : Program} {A : Annotations} (fits : Annotations.Fits P A)
    {r : plan.reports.Report} {x : Report}
    (valid : x ∈ Reports P A) (rep : ReportRep r x) (kind : r.rejection = .Scope) :
    (reasonPath r.reason).length < nodeLimit := by
  obtain ⟨failure,fit,_⟩ := valid
  obtain ⟨_,eq,rep,_⟩ := rep
  rw [kind] at eq
  change Rejection.scope = x.kind at eq
  rw [← eq] at failure
  generalize x.reason = c at failure fit rep
  generalize x.spot = s at failure fit
  cases s with
  | program | definition _ =>
    obtain ⟨rfl,_⟩ := failure
    cases reason : r.reason <;> rw [reason] at rep <;> simp only [ReasonRep] at rep
    exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (by have := nodeLimit_large; omega)
  | measure _ => exact False.elim failure
  | member d l =>
    obtain ⟨D,m,defn,member,fail⟩ := failure
    obtain ⟨inside,label⟩ := member_mem_label member
    refine path_of_failure fail (fun h => fit h D m defn member) rep ?_
    rw [← label]
    exact member_tree_lt fits defn inside
  | size d mu u =>
    obtain ⟨D,t,row,defn,table,measure,item,unitName,fail⟩ := failure
    refine path_of_failure fail (fun h => fit h D t row defn table measure item unitName) rep ?_
    rw [← measure,← unitName]
    exact size_tree_lt fits defn table item

private theorem rank_of_failure {P : Program} {A : Annotations} {d : Nat} {e : Expr}
    {a : Ann} {c : Reason} {r : plan.reports.Reason}
    (failure : P.RankFails A d e a c) (rep : ReasonRep r c)
    (size : a.size < nodeLimit) : (reasonPath r).length < nodeLimit := by
  cases c <;> simp only [Program.RankFails] at failure
  have short := Cap.path_short _ _ (Cap.rankFailsAt_annPath P A failure)
  rw [Cap.cap_annSize_eq_size] at short
  cases r <;> simp only [ReasonRep] at rep
  change List.Forall₂ NatRep _ _ at rep
  exact rep.length_eq.trans_lt (short.trans size)

theorem rank_path_bound {P : Program} {A : Annotations} (fits : Annotations.Fits P A)
    {r : plan.reports.Report} {x : Report}
    (valid : x ∈ Reports P A) (rep : ReportRep r x) (kind : r.rejection = .Ranking) :
    (reasonPath r.reason).length < nodeLimit := by
  obtain ⟨failure,_,_⟩ := valid
  obtain ⟨_,eq,rep,_⟩ := rep
  rw [kind] at eq
  change Rejection.ranking = x.kind at eq
  rw [← eq] at failure
  generalize x.reason = c at failure rep
  generalize x.spot = s at failure
  cases s with
  | program | definition _ | measure _ => exact False.elim failure
  | member d l =>
    obtain ⟨D,m,defn,member,fail⟩ := failure
    obtain ⟨inside,label⟩ := member_mem_label member
    refine rank_of_failure fail rep ?_
    rw [← label]
    exact member_tree_lt fits defn inside
  | size d mu u =>
    obtain ⟨D,t,row,defn,table,measure,item,unitName,fail | ⟨rfl,_⟩⟩ := failure
    · refine rank_of_failure fail rep ?_
      rw [← measure,← unitName]
      exact size_tree_lt fits defn table item
    · cases reason : r.reason <;> rw [reason] at rep <;> simp only [ReasonRep] at rep
      exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (by have := nodeLimit_large; omega)

theorem path_suffix_layout {α : Type} {path : α → List Usize} {g : Growth} {word stride : Nat} (small : word ≤ 8)
    (rs : List α) (n : Nat)
    (paths : ∀ r ∈ rs, (path r).length < nodeLimit)
    (room : (n + rs.length) * stride < 2 ^ (Usize.numBits - 1)) :
    Addressable Usize.numBits (pathEvents path g word stride n rs) := by
  induction rs generalizing n with
  | nil => simp [pathEvents,Addressable]
  | cons r rs ih =>
    rw [pathEvents]
    apply Addressable.append
    · have slot : (n + 1) * stride < 2 ^ (Usize.numBits - 1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (by simp)) room
      exact diagnostic_layout (paths r (by simp)) g true false small slot
    · apply ih (n + 1) (fun x hx => paths x (by simp [hx]))
      rwa [show n + 1 + rs.length = n + (r :: rs).length by simp; omega]

/-- Every checked path copy and report growth of a rejected planner run
has a valid layout on a 64-bit machine, for any capacity history. -/
theorem report_writes_layout64 {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (program : P.Representable) (annotations : Annotations.Representable P A)
    (fits : P.Fits) (fitsAnn : Annotations.Fits P A) (room : DataRoom d.program d.annotations)
    (wide : Usize.numBits = 64) {word stride : Nat} (small : word ≤ 8) (size : stride ≤ 128)
    {out : alloc.vec.Vec plan.reports.Report} (g : Growth)
    (run : plan.reports d.program d.annotations = ok out) :
    Addressable Usize.numBits (reportEvents g word stride 0 out.val) := by
  unfold reportEvents
  apply path_suffix_layout small
  · obtain ⟨rs,call,sound,_⟩ := reports_proof d P A rep fits fitsAnn room
    rw [run,ok.injEq] at call
    subst rs
    intro report member
    obtain ⟨x,valid,relation⟩ := sound report member
    cases kind : report.rejection with
    | Scope => exact scope_path_bound fitsAnn valid relation kind
    | Ranking => exact rank_path_bound fitsAnn valid relation kind
    | Typing =>
      rw [typing_path_owned valid relation kind]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (by have := nodeLimit_large; omega)
  · rw [Nat.zero_add,wide]
    exact report_prefix_layout64 rep program annotations fits fitsAnn room size run (List.prefix_refl _)

end Lemma.Link
