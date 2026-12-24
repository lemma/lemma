module
public import Proofs.Query.InspectionCredit
public import Proofs.WorksRuns
public import Proofs.Query.SizeSeen

@[expose] public section

namespace Lemma.Ir.Execution.Inspection

open Lemma.Size QueryDepthW QueryDepthW.Rank InspectionScan Classical

/-- Only the original frame, its captured frames, and member frames of
instances within it can be reached through unconditional operands. -/
def Scope (root : Frame) : Set Place :=
  {p | root.start.frame p.frame ∨ ∃ i owner, root.start.inst i ∧ p.frame = i.frame owner}

variable {c : Ctx} {es : List Entry} {root : Frame} {π : Place}

theorem instance_in (mem : π ∈ Scope root) : root.start.inst π.frame.instance := by
  rcases mem with frame | ⟨i,o,inside,eq⟩
  · exact Works.Within.part (y := .frame π.frame)
      (by cases π.frame; simp [Bit.parts,Frame.instance]) frame
  · rw [eq]
    exact inside

theorem scope_closed (P : Program) (start : Frame) : Closed P (Scope start) := by
  intro p q mem edge
  cases edge with
  | «name» => exact .inr ⟨_,_,instance_in mem,rfl⟩
  | strict | stated | inspect => exact mem
  | @bound Φ Ψ l fb x binding =>
    have arg := RKP.argument_mem binding
    have inside : start.start.inst Φ.instance := instance_in mem
    left
    apply Works.Within.part (y := .thunk (.pending x Ψ)) (by simp [Bit.parts])
    apply Works.Within.part (y := .inst Φ.instance) _ inside
    generalize Φ.instance = i at arg ⊢
    cases i
    exact List.mem_map.mpr ⟨_,arg,rfl⟩
  | @binder Φ Ψ i x binding =>
    rcases mem with frame | ⟨j,o,_,eq⟩
    · left
      apply Works.Within.part (y := .thunk (.pending x Ψ)) (by simp [Bit.parts])
      apply Works.Within.part (y := .frame Φ) _ frame
      have inside := List.mem_of_getElem? binding
      cases Φ
      simp only [Bit.parts,List.mem_cons,List.mem_append]
      exact .inl (.inr (List.mem_map.mpr (by
        obtain ⟨a,ma,eq⟩ := List.mem_map.mp inside
        exact ⟨a,ma,congrArg Bit.thunk eq⟩)))
    · change Φ = j.frame o at eq
      subst Φ
      simp [Frame.binders,Frame.bound,Instance.frame] at binding

theorem place_bound (setup : Setup c c.ann) (law : TotalLaw c es)
    (entry : HasEntry es π) (n : Nat) :
    cost (Scope π.frame) es n ≤ (c.possible c.ann).places c.ann π.frame.start := by
  obtain ⟨e,he,rfl⟩ := entry
  have counted := countable_possible setup (Works.entries_hold setup law e he)
  let xs := (es.take n).filter fun a => decide (a.place ∈ Scope e.place.frame)
  have unique : (xs.map Entry.place).Nodup :=
    law.1.1.sublist ((List.filter_sublist.trans (List.take_sublist n es)).map _)
  change xs.length ≤ _
  rw [← List.length_map (f := Entry.place),← List.toFinset_card_of_nodup unique,
    ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ counted.places
  intro ρ h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨part,allowed⟩ := List.mem_filter.mp ha
  have good := (CleanEntry.entry_round setup law (O := fun _ _ => False) (E := fun _ _ => False)
    (List.mem_of_mem_take part)).1
  refine ⟨Fix.good_with (w := (c.acceptingCh fun _ => False).deeper c.rowDepth)
    (Ch := chOfA c c.ann) (Fix.good_of_with
      (w := (c.acceptingCh fun _ => False).deeper c.rowDepth)
      (Ch := (Late.round c c.rowDepth (fun _ _ => False) (fun _ _ => False)).Changes) good.1),?_⟩
  rcases of_decide_eq_true allowed with frame | ⟨i,o,inside,eq⟩
  · exact .start frame
  · rw [eq]
    exact .base (.start inside) (some o)

end Lemma.Ir.Execution.Inspection
