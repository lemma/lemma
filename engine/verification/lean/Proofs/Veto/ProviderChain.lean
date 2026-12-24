module
public import Proofs.Veto.RecoveryTrace

/-! A provider may itself be a recovery. Flatten the provider order in
    the proof, retaining the actual memo entry for each provider used.
    No distinctness assumption is needed on names or expressions. -/

@[expose] public section

namespace Lemma.Ir

inductive Providers (ty : Ty) : Expr → List Expr → Prop where
  | one (x : Expr) : Providers ty x [x]
  | join {x y xs ys} (left : Providers ty x xs) (right : Providers ty y ys) :
      Providers ty (.choose x [(.isVeto x,y)] ty) (xs ++ ys)

/-- A successful value or a mixed violation ends the search immediately.
    If every provider raises a settled failure, the last failure survives. -/
inductive ProviderTrace (es : List Entry) (Φ : Frame) : List Expr → Outcome → Prop where
  | last {x a} (entry : a ∈ es) (place : a.place = ⟨Φ,x⟩) :
      ProviderTrace es Φ [x] a.outcome
  | stop {x xs a} (entry : a ∈ es) (place : a.place = ⟨Φ,x⟩)
      (halt : a.outcome.vetoStatus ≠ some true) :
      ProviderTrace es Φ (x :: xs) a.outcome
  | pass {x xs a o} (entry : a ∈ es) (place : a.place = ⟨Φ,x⟩)
      (failure : a.outcome.vetoStatus = some true) (next : ProviderTrace es Φ xs o) :
      ProviderTrace es Φ (x :: xs) o

variable {c : Ctx} {es ts : List Entry} {Φ : Frame} {ty : Ty} {x y : Expr}
  {xs ys : List Expr} {o p : Outcome} {e f : Entry}

theorem ProviderTrace.skip (left : ProviderTrace es Φ xs o) (stop : o.vetoStatus ≠ some true) :
    ProviderTrace es Φ (xs ++ ys) o := by
  induction left with
  | last entry place | stop entry place => exact .stop entry place stop
  | pass entry place failure _ ih => exact .pass entry place failure (ih stop)

theorem ProviderTrace.append (left : ProviderTrace es Φ xs o) (failure : o.vetoStatus = some true)
    (right : ProviderTrace es Φ ys p) : ProviderTrace es Φ (xs ++ ys) p := by
  induction left with
  | last entry place => exact .pass entry place failure right
  | stop _ _ no => exact (no failure).elim
  | pass entry place failed _ ih => exact .pass entry place failed (ih failure)

/-- The trace is drawn from the actual answer, including a replay that
    has no entries for unused alternatives. -/
theorem Providers.trace (chain : Providers ty x xs) (answer : IsAnswer c es)
    (entry : e ∈ es) (place : e.place = ⟨Φ,x⟩) : ProviderTrace es Φ xs e.outcome := by
  induction chain generalizing e with
  | one => exact .last entry place
  | @join x y xs ys _ _ first second =>
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp entry
    obtain ⟨_,_,_,a,_,_,found,_,loc,_,_,_,decision⟩ := answer.recovery get place
    have mem := List.mem_of_getElem? found
    have trace := first mem loc
    by_cases veto : a.outcome.vetoStatus = some true
    · obtain ⟨_,_,b,hit,atB,eq⟩ := answer.recovery_chosen entry place mem loc veto
      rw [← eq]
      exact trace.append veto (second hit atB)
    have same : e.outcome = a.outcome := by
      cases status : a.outcome.vetoStatus with
      | none =>
        rw [status] at decision
        exact decision.2
      | some b =>
        cases b
        · rw [status] at decision
          obtain ⟨_,r,_,read,atR,out⟩ := Memo.ofEntries_take decision.2
          exact out.symm.trans (explainAgrees c answer answer r (List.mem_of_getElem? read)
            a mem (atR.trans loc.symm)).1
        · exact (veto status).elim
    rw [same]
    exact trace.skip veto

/-- Two answers need agree only on overlapping provider places.
    Equality here includes the ordered sources of a violation. -/
theorem ProviderTrace.unique (answer : IsAnswer c es) (other : IsAnswer c ts)
    (left : ProviderTrace es Φ xs o) (right : ProviderTrace ts Φ xs p) : o = p := by
  have eq : ∀ {a b : Entry} {z : Expr}, a ∈ es → a.place = ⟨Φ,z⟩ →
      b ∈ ts → b.place = ⟨Φ,z⟩ → a.outcome = b.outcome :=
    fun {a b _} ma pa mb pb => (explainAgrees c answer other a ma b mb (pa.trans pb.symm)).1
  induction left generalizing p with
  | last ma pa =>
    cases right with
    | last mb pb | stop mb pb => exact eq ma pa mb pb
    | pass _ _ _ tail => cases tail
  | stop ma pa halt =>
    cases right with
    | last mb pb | stop mb pb => exact eq ma pa mb pb
    | pass mb pb denied _ => exact (halt (by rw [eq ma pa mb pb,denied])).elim
  | pass ma pa denied tail ih =>
    cases right with
    | last => cases tail
    | stop mb pb halt => exact (halt (by rw [← eq ma pa mb pb,denied])).elim
    | pass _ _ _ rest => exact ih rest

theorem Providers.regroup (left : Providers ty x xs) (right : Providers ty y xs)
    (answer : IsAnswer c es) (other : IsAnswer c ts)
    (entry : e ∈ es) (place : e.place = ⟨Φ,x⟩)
    (next : f ∈ ts) (target : f.place = ⟨Φ,y⟩) : e.outcome = f.outcome :=
  ProviderTrace.unique answer other (left.trace answer entry place) (right.trace other next target)

end Lemma.Ir
