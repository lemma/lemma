module
public import Proofs.Query.RequiredWork

@[expose] public section
open Lemma.plan.occurrences.Direct.Insts

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b k : Nat} {rt : Rate} {nodes : List ir.program.Node}
  {c : Ctx} {gl : Nat} {π : Place} {pi : eval.outcome.Place} {wd : eval.query.world.World}
  {heap heap' : eval.heap.Heap} {ps : List Place}

open Lemma.Link.CloseLoop Lemma.Link.QueryTop Lemma.Link.RequiredLoop

theorem accepting_goes (R : Rest C ctx nodes c S wd heap ps)
    (he : HeapExtends heap heap') (hwf : WfHeap nodes heap') (hsm : CellsSmall heap')
    (cost : heap'.cells.val.length ≤ heap.cells.val.length + k) :
    Goes C ctx nodes c S P rt b gl k wd heap ps wd heap' ps := by
  have g : GStep nodes wd heap ps wd heap' ps :=
    ⟨⟨he, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩, rfl⟩
  apply g.goes (R.longer he hwf hsm)
  unfold owed wideDue held
  omega

/-- For an unchanged widening world, the least continuation charge is
the number of new heap cells, regardless of the accepting table size. -/
theorem accepting_goes_iff (R : Rest C ctx nodes c S wd heap ps)
    (he : HeapExtends heap heap') (wf : WfHeap nodes heap') (small : CellsSmall heap') :
    Goes C ctx nodes c S P rt b gl k wd heap ps wd heap' ps ↔
      heap'.cells.val.length - heap.cells.val.length ≤ k := by
  constructor
  · intro step
    have size := step.size
    unfold owes owed wideDue held at size
    omega
  · exact fun h => accepting_goes R he wf small (by omega)

/-- Reusing the whole widening allowance after a successful solve is
possible precisely when the heap gained no cells. -/
theorem accepting_zero_iff (R : Rest C ctx nodes c S wd heap ps)
    (he : HeapExtends heap heap') (wf : WfHeap nodes heap') (small : CellsSmall heap') :
    Goes C ctx nodes c S P rt b gl 0 wd heap ps wd heap' ps ↔
      heap.cells.val = heap'.cells.val := by
  rw [accepting_goes_iff R he wf small]
  constructor
  · intro charge
    have := he.1.length_le
    exact he.1.eq_of_length (by omega)
  · intro eq
    simp [eq]

/-- The accepting run starts with just the shared heap. For its peak we
reuse the widening world's place and way allowances. On return the
accepting world leaves behind at least its own place and way allowances.
The two numbers of places need not agree. -/
noncomputable def selectionReserve (c : Ctx) (π : Place) (P : Nat) : Nat :=
  min P ((c.possible c.ann).places c.ann π.frame.start) + 1

noncomputable def selectionCharge (c : Ctx) (π : Place) (P : Nat) : Nat :=
  requiredCost c π - selectionReserve c π P

theorem selectionCharge_le : selectionCharge c π P ≤ requiredCost c π := Nat.sub_le _ _

theorem widening_reserve (V : WideEnv C ctx nodes c S P rt b)
    (R : Rest C ctx nodes c S wd heap ps) :
    heap.cells.val.length + (P + 1) ≤ owes c S P rt b gl wd heap ps := by
  have bound := heap_places_le_cut (P := P) R.rep.toWorldCore V.one
  unfold owes owed wideDue
  unfold owedCut at bound
  omega

/-- Peak exhaustion and retained growth are separate obligations at
the actual call to the viability solver. -/
theorem accepting_solve {es : List Entry} {e : Entry} (hT : TotalLaw c es) (he : e ∈ es)
    (V : WideEnv C ctx wd.ctx.program.exprs.nodes.val c S P rt b)
    (R : Rest C ctx wd.ctx.program.exprs.nodes.val c S wd heap ps)
    {A : eval.query.world.World} (hc : A.ctx = requiredCtx wd.ctx) (hk : A.kind = .Accepting)
    (hA : WorldRep wd.ctx.program.exprs.nodes.val c (worldOf c .Accepting) A heap [])
    (ways : A.ways.ways.val.length = 1) (glob : A.global_sets.val = []) (prev : A.prev.val = [])
    (hp : PlaceRep wd.ctx.program.exprs.nodes.val heap pi e.place) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer A heap pi false ()) fun r =>
      OnErr r.1 (Full (owes c S P rt b gl wd heap ps + selectionCharge c e.place P)) ∧
      ∀ u, r.1 = .Ok u →
        r.2.2.1.cells.val.length - heap.cells.val.length ≤ selectionCharge c e.place P ∧
        ∀ k, Goes C ctx wd.ctx.program.exprs.nodes.val c S P rt b gl k wd heap ps wd r.2.2.1 ps ↔
          r.2.2.1.cells.val.length - heap.cells.val.length ≤ k := by
  obtain ⟨z,Q,t,hQ,E,WS,made,paid⟩ := accepting_start_at V.setup hT he V.rep V.step
    R.rep.ctx R.rep.wfCtx hc hk hA ways glob prev
  have ent := CleanEntry.entry_round V.setup hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine post_mono (post_and (post_spec (solve_core false (representable_none V.rep) V.step
      (fun _ h => by cases h; exact ⟨Q,t,E⟩) (fun _ h => by cases h; exact made) WS (by simp) hp ent.1 ent.2))
    (solve_retained false E (representable_none V.rep) V.step WS hp ent.1 ent.2 made
      (needs_within _ _))) ?_
  rintro ⟨r,A1,heap1,⟨⟩⟩ ⟨hr,err,growth⟩
  dsimp only at hr err growth ⊢
  constructor
  · have reserve := widening_reserve (gl := gl) V R
    refine err.mono fun full => full.mono (paid.trans ?_)
    unfold selectionCharge selectionReserve
    omega
  · rintro ⟨sets,root⟩ rfl
    obtain ⟨ext,wf1,small⟩ := hr.heap_extension
    refine ⟨?_,fun _ => accepting_goes_iff R ext wf1 small⟩
    have used := (growth _ rfl).trans paid
    unfold selectionCharge selectionReserve
    omega

end Lemma.Size
