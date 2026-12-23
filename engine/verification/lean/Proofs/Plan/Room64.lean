module
public import Proofs.Plan.TypingMachineIdx
public import Proofs.PlanRoom

/-! The data format already bounds the room of planning on a 64-bit machine. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

theorem members_le_spotNodes (P : Program) (A : Annotations) :
    (P.definitions.map fun D => D.members.length).sum ≤ Annotations.spotNodes P A := by
  unfold Annotations.spotNodes
  have members := congrArg (List.map (fun d : Definition => d.members.length))
    (List.zipIdx_map_fst 0 P.definitions)
  rw [List.map_map] at members
  rw [← members]
  apply List.sum_le_sum
  intro p _
  have h1 : p.1.members.length ≤ (p.1.members.map fun m => (A.member p.2 m.label).size).sum := by
    have := List.length_le_sum_of_one_le (p.1.members.map fun m => (A.member p.2 m.label).size)
      (by intro x hx; obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx; exact Lemma.Ir.Typing.Ann.size_pos _)
    simpa using this
  exact h1.trans (Nat.le_add_right _ _)

end Lemma.Link

namespace Lemma.Ir

theorem Meas.Named.below {m : Meas} (h : m.Named) : m.Below nameLimit := by
  cases m with
  | ratio => trivial
  | dimension d => exact fun i hi => (h.1 i hi).le

theorem RangeOf.Named.below {r : RangeOf} (h : r.Named) : r.Below nameLimit := by
  cases r with
  | number => trivial
  | measure m => exact Meas.Named.below h

theorem Part.Named.below {p : Part} (h : p.Named) : p.Below nameLimit := by
  cases p <;> first | trivial | exact Meas.Named.below h

theorem KeyPart.Named.below {p : KeyPart} (h : p.Named) : p.Below nameLimit := by
  cases p <;> exact Part.Named.below h

theorem Elem.Named.below {e : Elem} (h : e.Named) : e.Below nameLimit := by
  cases e with
  | inst s => exact fun i hi => (h i hi).le
  | row d => exact Nat.le_of_lt h
  | measure m => exact Meas.Named.below h
  | range r => exact RangeOf.Named.below h
  | _ => trivial

theorem Ty.Named.below {t : Ty} (h : t.Named) : t.Below nameLimit := by
  cases t with
  | elem e | list e => exact Elem.Named.below h
  | keyed ds ps => exact ⟨fun i hi => (h.1 i hi).le, fun p hp => KeyPart.Named.below (h.2 p hp)⟩

theorem Program.largest_le_nameLimit {P : Program} (hp : P.Representable) :
    P.largest ≤ nameLimit := by
  refine Program.largest_le (by decide) (fun D hd m hm =>
    Ty.Named.below (((hp.1.2.2.1 D hd).1 m hm).2.2.1)) ?_
  intro e he
  refine ⟨(hp.2.1.2.2.2.2.2.2.1 e he).1.le, ?_⟩
  have named := hp.1.2.2.2 e he
  cases e with
  | project _ _ _ _ => exact ⟨fun i hi => (named.2.1 i hi).le, Ty.Named.below named.2.2⟩
  | choose _ _ _ => exact Ty.Named.below named
  | violate _ _ _ => exact Ty.Named.below named.2
  | list _ _ | sum _ _ _ => exact Elem.Named.below named
  | _ => trivial

/-- Each component is bounded by the data format. Each member has at least one evidence node. -/
theorem planWork_room64 {P : Program} {A : Annotations} (hp : P.Representable)
    (ha : Annotations.Representable P A) : 64 * planWork P A < 2 ^ 64 := by
  have largest := Program.largest_le_nameLimit hp
  obtain ⟨defs, measures, -, membersFit, rows, tables, -, es, all, len⟩ := hp.2.1
  have bindings : P.rowArgumentCount ≤ nameLimit := Program.rowArgumentCount_le.mpr
    fun D hd m hm => ((membersFit D hd).2.2.2.1 m hm).2.le
  have exprs := (Program.expressions_le all).trans len.le
  have members := Lemma.Link.members_le_spotNodes P A
  have spots := ha.2.1
  unfold planWork Program.size Program.memberCount Program.rowCount Program.tableCount
  unfold nameLimit at *
  omega

open Execution

/-- On 64 bits every context of the data format has room for preparation. -/
theorem Ctx.Representable.fits64 {c : Ctx} (hc : c.Representable)
    (bits : System.Platform.numBits = 64) : c.Fits := by
  obtain ⟨hp, ha⟩ := fits_of_planWork hc.1 hc.2.1 (by
    rw [wordLimit, bits]
    exact planWork_room64 hc.1 hc.2.1)
  exact ⟨hp, ha, hc.2.2⟩

/-- The planning and list checks cannot stop for lack of indices on a 64-bit machine. -/
theorem Answering.plan_returns64 {F : Functions} {W : Works} (answers : Answering F W)
    (bits : F.machine.bits = 64) (work : W.plan = planWork)
    {P : Program} {A : Annotations} (hp : P.Representable) (ha : Annotations.Representable P A) :
    (∃ result, F.plan P A = .returned result) ∧
    (Accepted P A → ∃ found, F.lists P A = .returned found) := by
  have fit : InputFits F.machine (demand (W.plan P A)) := by simp [InputFits, demand]
  have room : Sufficient F.machine (demand (W.plan P A)) := by
    refine ⟨?_, ?_⟩
    · simpa [Addressable, demand, bits, work] using planWork_room64 hp ha
    · intro prior n rest h
      have mem : Event.allocate n ∈ demand (W.plan P A) := by rw [h]; simp
      simp [demand] at mem
  exact ⟨(answers.2.1 P A hp ha).completes fit room,
    fun accepted => (answers.2.2.1 P A hp ha accepted).completes fit room⟩

end Lemma.Ir
