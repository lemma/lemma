module
public import Proofs.Veto.ScalarSchedule

@[expose] public section

namespace Lemma.Ir.ScalarSchedule

open Execution.Conditions PatternWitness

variable {P : Program} {c : Ctx} {A : Annotations} {π g h x y : Place} {k : Key}
  {es : List Entry} {d : Region c} {guards : Set Place}

def Terminal (P : Program) (g : Place) : Prop :=
  ∀ q, ConditionAt P q g → q = g

/-- Two forwarding paths starting at the same place are comparable.
A name, pending argument or pending binder has only one successor. -/
theorem comparable (one : ConditionAt P g x) (two : ConditionAt P h x) :
    ConditionAt P g h ∨ ConditionAt P h g := by
  induction one with
  | here => exact .inr two
  | «name» defn member child ih =>
    cases two with
    | here => exact .inl (.name defn member child)
    | «name» other named next =>
      rw [defn] at other
      cases other
      rw [member] at named
      cases named
      exact ih next
  | argument binding child ih =>
    cases two with
    | here => exact .inl (.argument binding child)
    | argument other next =>
      rw [binding] at other
      cases other
      exact ih next
  | binder binding child ih =>
    cases two with
    | here => exact .inl (.binder binding child)
    | binder other next =>
      rw [binding] at other
      cases other
      exact ih next

theorem Terminal.through (terminal : Terminal P h) (anchor : ConditionAt P h x)
    (same : ConditionAt P g x) : ConditionAt P h g := by
  rcases comparable anchor same with later | earlier
  · exact later
  · cases terminal g earlier
    exact .here

theorem shared_terminal {a b : Place} (left : ConditionAt P a x) (endLeft : Terminal P a)
    (right : ConditionAt P b y) (endRight : Terminal P b)
    (one : ConditionAt P g x) (two : ConditionAt P g y) : a = b :=
  endRight a (endLeft.through (endLeft.through left one) (endRight.through right two))

/-- The order of the total memo witnesses termination of the forwarding
chain. No freshness or syntactic equality of test expressions is needed. -/
theorem terminal_exists (answer : IsAnswer c es) (entry : HasEntry es x) :
    ∃ h, ConditionAt c.prog h x ∧ Terminal c.prog h := by
  obtain ⟨e,mem,rfl⟩ := entry
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  clear mem
  induction i using Nat.strong_induction_on generalizing e with
  | ind i ih =>
    by_cases last : Terminal c.prog e.place
    · exact ⟨_,.here,last⟩
    unfold Terminal at last
    push Not at last
    obtain ⟨q,aligned,ne⟩ := last
    have step := answer.2 i e get
    rcases (ConditionAt.forwarding step).mp aligned with eq | ⟨active,p,read,_⟩
    · exact (ne eq.symm).elim
    obtain ⟨j,f,lt,found,loc⟩ := read_earlier answer get read
    obtain ⟨h,same,stop⟩ := ih j lt f found
    exact ⟨h,(ConditionAt.forwarding step).mpr (.inr ⟨active,p,read,loc ▸ same⟩),stop⟩

theorem Uses.forwarded (use : Uses P g π) (same : ConditionAt P h g) : Uses P h π := by
  obtain ⟨Φ,z,test,v,ty,rfl,align⟩ := use
  exact ⟨Φ,z,test,v,ty,rfl,forward same align⟩

theorem Repeated.forwarded (rep : Repeated d es g) (same : ConditionAt c.prog h g) :
    Repeated d es h := by
  obtain ⟨p,q,diff,ap,ep,up,aq,eq,uq⟩ := rep
  exact ⟨p,q,diff,ap,ep,up.forwarded same,aq,eq,uq.forwarded same⟩

theorem Uses.entry (law : TotalLaw c es) (entry : HasEntry es π)
    (use : Uses c.prog g π) : HasEntry es g := by
  obtain ⟨Φ,z,test,v,ty,rfl,align⟩ := use
  obtain ⟨e,he,loc⟩ := part_entry law entry (p := test)
    (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
  have lookup := Memo.ofEntries_of_mem law.1.1 he
  rw [loc] at lookup
  obtain ⟨_,a,get,place,_⟩ := QueryDepthW.Rank.RKA.entry_of_memo (align.read law.1 lookup)
  exact ⟨a,List.mem_of_getElem? get,place⟩

theorem covers_terminal (law : TotalLaw c es)
    (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) :
    Covers d es π guards := by
  intro g repeated
  have found : HasEntry es g := by
    obtain ⟨_,_,_,_,mem,use,_⟩ := repeated
    exact use.entry law mem
  obtain ⟨h,same,last⟩ := terminal_exists law.1 found
  exact ⟨h,Set.mem_insert_of_mem _ (cover h (repeated.forwarded same) last),same⟩

theorem terminal_complete (setup : Setup c A) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π)
    (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) :
    RefinedRequired c A π guards k ↔ RefinedRequired c A π Set.univ k := by
  exact complete setup law inside entry (covers_terminal law cover)

end Lemma.Ir.ScalarSchedule
