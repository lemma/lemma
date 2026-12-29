module
public import Proofs.Query.ConditionFastPlain
public import Proofs.Query.ConditionRequired
public import Proofs.QueryOwner

@[expose] public section

namespace Lemma.Ir.Execution.Conditions
open Lemma.Link.QueryContract InspectionScan

/-- Without conditional, projecting or final-violation forms the memo
already orders all dependencies of the accepting calculation. -/
def scanForm : Expr → Bool
  | .choose .. | .and .. | .or .. | .project .. | .violate .. | .isVeto .. | .binder .. => false
  | _ => true

variable {c : Ctx} {es : List Entry} {π ρ : Place}

def ScanMemo (es : List Entry) := ∀ p, HasEntry es p → scanForm p.expr = true

theorem ScanMemo.earlier (law : TotalLaw c es) (entry : HasEntry es π)
    (edge : Edge c.prog π ρ) : HasEntry es ρ := by
  obtain ⟨e,mem,rfl⟩ := entry
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,a,_,hit,pos⟩ := read_earlier law.1 get (edge.read (law.1.2 i _ get))
  exact ⟨a,List.mem_of_getElem? hit,pos⟩

theorem ScanMemo.edge (plain : ScanMemo es) (entry : HasEntry es π)
    (need : RequiredRule.Needs c (fun _ _ => False) π ρ) : Edge c.prog π ρ := by
  have shape := plain π entry
  cases need with
  | bound h => exact .bound h
  | «name» hd hm => exact .name hd hm
  | strict h => exact .strict h
  | _ => contradiction

theorem ScanMemo.no_probe (plain : ScanMemo es) (law : TotalLaw c es)
    (entry : HasEntry es π) : probe π.expr = false := by
  have shape := plain π entry
  obtain ⟨Φ,e⟩ := π
  cases e <;> try rfl
  case isVeto => contradiction
  case prim op xs =>
    by_contra h
    have h : negativeProbe op xs = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨rfl,x,rfl⟩ := negativeProbe_iff.mp h
    have := plain _ (ScanMemo.earlier law entry
      (.strict (x := .isVeto x) (by simp [Expr.strictParts])))
    contradiction

/-- Follow the memo backwards. Every inspected operand is earlier than its
user. Even if evaluation failed, none of these forms can imply all keys. -/
theorem ScanMemo.by_form (plain : ScanMemo es) (setup : Setup c c.ann)
    (law : TotalLaw c es) (entry : HasEntry es π) :
    CanValue c c.ann π ∧ ∀ k, RequiredByForm c c.ann π k ↔ InspectionRequired c.prog π k := by
  obtain ⟨e,mem,rfl⟩ := entry
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  clear mem
  induction i using Nat.strong_induction_on generalizing e with
  | ind i ih =>
    have step {q : Place} (edge : Edge c.prog e.place q) :
        CanValue c c.ann q ∧ ∀ k, RequiredByForm c c.ann q k ↔ InspectionRequired c.prog q k := by
      obtain ⟨j,a,lt,hit,rfl⟩ := read_earlier law.1 get (edge.read (law.1.2 i _ get))
      exact ih j lt a hit
    have mem := List.mem_of_getElem? get
    have shape := plain _ ⟨e,mem,rfl⟩
    have nz := entry_path setup law.1 law.placedIn mem
    obtain ⟨⟨Φ,x⟩,out,rs⟩ := e
    dsimp only at shape step nz ⊢
    have can : CanValue c c.ann ⟨Φ,x⟩ := by
      cases x with
      | given => exact .given fun _ _ h => (step (.bound h)).1
      | «name» => exact .name fun _ _ hd hm => (step (.name hd hm)).1
      | _ => first | contradiction | exact .strict trivial fun _ h => (step (.strict h)).1
    refine ⟨can,fun k => ⟨?_,?_⟩⟩
    · intro required
      cases required with
      | given h => exact .given h
      | bound h need => exact .bound h ((step (.bound h)).2 _ |>.mp need)
      | «name» hd hm need => exact .name hd hm ((step (.name hd hm)).2 _ |>.mp need)
      | strict h need => exact .strict h ((step (.strict h)).2 _ |>.mp need)
      | never no => exact (no can).elim
      | _ => contradiction
    · intro required
      cases required with
      | given h => exact .given h nz
      | bound h need => exact .bound h ((step (.bound h)).2 _ |>.mpr need)
      | «name» hd hm need => exact .name hd hm ((step (.name hd hm)).2 _ |>.mpr need)
      | strict h need => exact .strict h ((step (.strict h)).2 _ |>.mpr need)
      | _ => contradiction

theorem ScanMemo.required (plain : ScanMemo es) (setup : Setup c c.ann)
    (law : TotalLaw c es) (entry : HasEntry es π) :
    Required c c.ann π = InspectionRequired c.prog π := by
  let d : Region c := ⟨HasEntry es,fun h n => ScanMemo.earlier law h (plain.edge h n)⟩
  have straight : Unsplit d := by
    refine ⟨fun h => plain.no_probe law h,?_⟩
    intro x y hx choose
    have shape := plain x hx
    generalize x.expr = e at shape choose
    cases e <;> contradiction
  funext k
  exact propext ((straight.required setup law entry entry k).symm.trans
    ((plain.by_form setup law entry).2 k))

end Lemma.Ir.Execution.Conditions
