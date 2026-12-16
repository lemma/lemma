module
public import Proofs.Bytes.RequestRoom
public import Proofs.Query.RustAStepAdd

/-! The search tree and its read sets share the admitted request budget.
Witness vectors are bounded by the heap encoding the initial records. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room

namespace Lemma.Link.QuerySearch

open QueryAStep HeapSpec Lemma.Ir.AbsStep Lemma.Ir.Demand

variable {A : Annotations} {N cells base Lim : Nat} {π : Place}
  {rr : eval.query.astep.ReadReps}

/-- Capacity for a concrete search with no preloaded entries. The read
bound uses the domain of the memo, independently of the number of leaves. -/
theorem loopRoom_at {L : LoopEnv}
    (cap : Lim * bCell ≤ AddressWidth.w32.roomLimit)
    (step : L.S = stepRes L.c π) (fixed : L.fixedL = []) (noSeed : L.fixedR = [])
    (reps : ReadRepsRep L.nodes L.heap0 rr L.ps L.R)
    (used : L.heap0.cells.val.length + L.T * (L.Cost + 5) + unheld L.nodes L.heap0 L.Ob ≤ Lim)
    (reads : L.D + L.Cr + 2 ≤ Usize.max) :
    LoopRoom L Lim rr := by
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  simp only [AddressWidth.roomLimit, AddressWidth.bits, bCell] at cap
  have nodes : L.T ≤ L.T * (L.Cost + 5) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨used, by omega, by omega, Or.inr ⟨doneDom_stepRes step, ?_⟩, ?_, ?_⟩
  · rw [fixed, List.length_nil]
    omega
  · rw [noSeed, List.length_nil]
    omega
  · intro r mem
    obtain ⟨_, -, rep⟩ := forall₂_mem_left reps.2 mem
    have := repLen_le rep
    omega

theorem loopRoom_of_plan {P : Program} {L : LoopEnv}
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (limit : Lim ≤ base + Hq P A N cells)
    (step : L.S = stepRes L.c π) (fixed : L.fixedL = []) (noSeed : L.fixedR = [])
    (reps : ReadRepsRep L.nodes L.heap0 rr L.ps L.R)
    (used : L.heap0.cells.val.length + L.T * (L.Cost + 5) + unheld L.nodes L.heap0 L.Ob ≤ Lim)
    (reads : L.D + L.Cr ≤ base + Hq P A N cells) :
    LoopRoom L Lim rr :=
  by
    have cap := requestHeapCharge admit
    refine loopRoom_at ((Nat.mul_le_mul_right _ limit).trans cap) step fixed noSeed reps used ?_
    have word : 4294967295 ≤ Usize.max := by scalar_tac
    simp only [AddressWidth.roomLimit, AddressWidth.bits, bCell] at cap
    omega

/-- At an ordinary site the real tree, the given records and the read
allowance are all included in the site's single search charge. -/
theorem searchRoom_at {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {gs : List Place} {R : Place → ARec} {Cr Cost : Nat} {Ob : List RoomLedger.SObj}
    (budget : base * bCell ≤ AddressWidth.w32.roomLimit)
    (wf : WfHeap ctx.program.exprs.nodes.val heap)
    (reps : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (records : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    (fin : {ρ | Demands w π ρ}.Finite) (dem : ∀ ρ ∈ gs, Demands w π ρ)
    (site : heap.cells.val.length + searchDr w π (modeOf π.expr) Cr Cost +
      unheld ctx.program.exprs.nodes.val heap Ob ≤ base) :
    let L := searchEnv ctx heap w R gs π Cr Cost Ob
    let cap := heap.cells.val.length + L.T * (Cost + 5) + unheld L.nodes heap Ob
    LoopRoom L cap rr ∧ cap ≤ base := by
  let L := searchEnv ctx heap w R gs π Cr Cost Ob
  have tree : L.T ≤ asT w π (modeOf π.expr) :=
    searchEnv_T_le_asT Cr Cost wf reps records fin dem
  have charge := Nat.mul_le_mul_right (Cost + 5) tree
  have count := gs_le_asDem fin reps.1.2.1 dem
  unfold searchDr at site
  have limit : heap.cells.val.length + L.T * (Cost + 5) +
      unheld ctx.program.exprs.nodes.val heap Ob ≤ base := by omega
  refine ⟨loopRoom_at (L := L) (π := π) ((Nat.mul_le_mul_right _ limit).trans budget)
    rfl rfl rfl reps (le_refl _) ?_, limit⟩
  change gs.length + Cr + 2 ≤ _
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  simp only [AddressWidth.roomLimit, AddressWidth.bits, bCell] at budget
  omega

theorem searchRoom_of_plan {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {gs : List Place} {R : Place → ARec} {Cr Cost : Nat} {Ob : List RoomLedger.SObj}
    (admit : w.ctx.prog.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (wf : WfHeap ctx.program.exprs.nodes.val heap)
    (reps : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (records : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    (fin : {ρ | Demands w π ρ}.Finite) (dem : ∀ ρ ∈ gs, Demands w π ρ)
    (site : heap.cells.val.length + searchDr w π (modeOf π.expr) Cr Cost +
      unheld ctx.program.exprs.nodes.val heap Ob ≤ base + Hq w.ctx.prog A N cells) :
    let L := searchEnv ctx heap w R gs π Cr Cost Ob
    let cap := heap.cells.val.length + L.T * (Cost + 5) + unheld L.nodes heap Ob
    LoopRoom L cap rr ∧ cap ≤ base + Hq w.ctx.prog A N cells :=
  searchRoom_at (requestHeapCharge admit) wf reps records fin dem site

end Lemma.Link.QuerySearch
