module
public import Proofs.Query.DispatchChecked
public import Proofs.Query.SizeRecords
public import Proofs.Query.SizeKeyRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry : Usize}

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {π : Place} {N W L C U : Nat}


open Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin
open Lemma.Ir.Record

variable {P I bound : Nat} {Φ : Ir.Frame} {x t : Expr}

/-- The physical instance set has the same length as the represented
instance alternatives. A singleton stores no separate alternatives. -/
theorem insts_of_cap {nodes : List ir.program.Node} {r : query.table.Rep} {q : ARep}
    {n i l : Nat} (rep : RepRep nodes h r q) (cap : RepIn n h.cells.val i l r) :
    q.parts.insts.length ≤ i := by
  have parts : ∀ {p : query.table.Parts} {a : AParts}, PartsRep nodes h p a →
      p.insts.items.val.length ≤ i → a.insts.length ≤ i := by
    rintro p a ⟨-,⟨is,ids,insts⟩,-⟩ small
    rw [idSetRep_length ids,insts.length_eq] at small
    exact small
  cases r <;> cases q <;> simp only [RepRep] at rep
  · exact parts rep cap
  · simp [ARep.parts, AParts.empty]
  · exact parts rep.2 cap.1

theorem StepAt.key_charge (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (B : Bounds w₀ A S P I N W L C) (u : Thunk) (all : ∀ ρ ∈ u.reads, ρ ∈ gv) :
    2 + (elemVals (repOf R) u).length * w.ctx.prog.maxKey ≤
      elementKeys (w₀.forms A S) w.ctx.prog.maxKey := by
  unfold elementKeys
  refine Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ ?_)
  cases u with
  | ready => simp [elemVals]
  | pending e Ψ =>
    have mem := all ⟨Ψ,e⟩ (by simp [Thunk.reads])
    obtain ⟨_,_,hr⟩ := Lemma.Ir.FFold.forall₂_right_mem H.reps.reps.2 mem
    have cap := rep_caps H.reps.env.fam H.seen B H.reps.env.wf.2.2.1
      (H.sets _ mem) (H.reps.recs _ mem) hr
    simp only [elemVals,List.length_map,repOf]
    exact (insts_of_cap hr cap).trans (Nat.le_succ _)

theorem StepAt.key_length (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    {ρ : Place} {v : Value} {ts : List Thunk} (mem : ρ ∈ gv) (fixed : ¬ Late.MayBePresent w ρ)
    (may : Late.MayOut w ρ (.val v)) (list : v.asList? = some ts) : ts.length ≤ L := by
  have made := H.sets _ mem
  rw [← listLen_of_asList list]
  exact H.bounds.list (π := ρ) (H.seen.made made) (.inl
    ⟨fun h => fixed ((H.seen.top made.1).mpr h),.inl ⟨v,rfl,H.seen.out made.1 may⟩⟩)

/-- For either keyed operator the list contributes once per actual row.
Each row can expose at most the distinct instance alternatives at its operand. -/
theorem StepAt.key_room (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,x⟩ N W L C)
    (B : Bounds w₀ A S P I N W L C)
    {stride : Usize} {base fixed budget : Nat}
    (search : SearchLimits w.ctx ⟨Φ,x⟩ m.bits word place dense witness base fixed 0 N L U)
    (rows : L * elementKeys (w₀.forms A S) w.ctx.prog.maxKey ≤ budget)
    (start : h.cells.val.length + 6 * budget ≤ base) (entries : budget ≤ fixed)
    (space : 3 * U + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (places : bound * place.val < 2 ^ (m.bits - 1))
    (reps : w.ctx.prog.maxKey * stride.val < 2 ^ (m.bits - 1)) :
    KeyRoom m place stride dense witness w ⟨ctx,rr⟩ h gv R Φ t
      (elementKeys (w₀.forms A S) w.ctx.prog.maxKey) budget bound := by
  have cap := search.capacity
  refine ⟨?_,H.key_charge B,by unfold elementKeys; omega,by omega,?_,room,cells,?_,places,reps,?_,?_⟩
  · intro v ts id mem fixed may rep list
    exact (Nat.mul_le_mul_right _ (H.key_length mem fixed may list)).trans rows
  · intro ρ mem
    exact (given_size H.reps.reps ρ mem).trans (by omega)
  · exact lt_of_le_of_lt (by omega) search.items
  · intro r hr
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hr
    obtain ⟨ρ,_,rep⟩ := Lemma.Ir.forall₂_getElem? H.reps.reps.2 hi
    have count := WorldEnsure.repLen_le rep
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) search.pool
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) search.memo

/-- One allowance for a place across all retry prefixes. The seed covers
the known unit reads, the single list witness or the keyed fields. -/
structure DispatchSpace (a : ListHost host m live word place dense witness)
    (b : DispatchHost host m live word place dense witness entry π)
    (w : Late.World) (base seed N L U bound : Nat) : Prop where
  search : SearchLimits w.ctx π m.bits word place dense witness base seed 0 N L U
  count : bound + 2 ≤ Usize.max
  cells : (bound + 4) * 96 < 2 ^ (m.bits - 1)
  items : max 65536 bound * 16 < 2 ^ (m.bits - 1)
  places : bound * place.val < 2 ^ (m.bits - 1)
  strict : 2 * U * b.strict.place.val < 2 ^ (m.bits - 1)
  reps : max bound w.ctx.prog.maxKey * a.stride.val < 2 ^ (m.bits - 1)
  rows : L * a.thunk.val < 2 ^ (m.bits - 1)
  flags : L * a.flag.val < 2 ^ (m.bits - 1)
  candidates : L * a.item.val < 2 ^ (m.bits - 1)

set_option maxHeartbeats 900000 in
theorem StepAt.dispatch_space (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (B : Bounds w₀ A S P I N W L C)
    {a : ListHost host m live word place dense witness}
    {b : DispatchHost host m live word place dense witness entry π}
    {base seed budget : Nat}
    (space : DispatchSpace a b w base seed N L U bound)
    (rows : L * elementKeys (w₀.forms A S) w.ctx.prog.maxKey ≤ budget)
    (start : h.cells.val.length + 6 * budget ≤ base)
    (entries : max (P + 1) budget ≤ seed)
    (met : rr.followed.met.val.length ≤ P)
    (given : gv.length ≤ U)
    (room : 12 * U + 36 * h.cells.val.length + 18 ≤ bound)
    (junction : ∀ es, π.expr = .and es ∨ π.expr = .or es → es.length + 1 ≤ bound) :
    DispatchLayout a b w ctx rr h gv R (alloc.vec.Vec.new outcome.Place) N L U := by
  obtain ⟨Φ,x⟩ := π
  have two : L * 2 ≤ budget := (Nat.mul_le_mul_left L (show 2 ≤
      elementKeys (w₀.forms A S) w.ctx.prog.maxKey by unfold elementKeys; omega)).trans rows
  have cap := space.search.capacity
  have cell : (bound + 1) * 96 < 2 ^ (m.bits - 1) := lt_of_le_of_lt (by omega) space.cells
  have stride : bound * a.stride.val < 2 ^ (m.bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) space.reps
  have enough := space.search
  refine ⟨enough.smaller_search (by omega) (by omega),?_,?_,?_⟩
  · intro l fb eq
    exact enough.smaller_search (by omega) (by omega)
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro l e eq
      exact ⟨enough.smaller_search (by omega) (by omega),bound,by omega,by simp [alloc.vec.Vec.new]; omega,
        space.count,space.cells,space.items,space.places,space.rows,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) stride,space.flags,space.candidates⟩
    · intro first t eq
      exact ⟨bound,space.count,by omega,by omega,cell,space.places⟩
    · intro t eq
      exact ⟨_,budget,bound,H.key_room B enough rows start (by omega) (by omega)
        space.count cell space.places (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right _ _)) space.reps),
        by simp [alloc.vec.Vec.new]; omega, enough.smaller_search start (by omega)⟩
    · intro t ks eq
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) stride
    · intro es eq
      exact ⟨bound,fun ρ mem => (given_size H.reps.reps ρ mem).trans (by omega),
        junction es eq,space.count,lt_of_le_of_lt (by omega) space.items,
        lt_of_le_of_lt (by omega) cell,cell,space.places,stride⟩
  · intro e l ds ty eq
    exact ⟨bound,by omega,by omega,space.count,cell,space.places,by simpa [alloc.vec.Vec.new] using space.strict⟩

end Lemma.Size
