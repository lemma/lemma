module
public import Proofs.Plan.SizeStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Encode Lemma.Bytes

variable {word node : Usize} {g : Growth}

private theorem intern_layout64 (e : ir.program.Exprs) (a : ir.program.Node)
    (small : e.nodes.val.length < 2 * nameLimit)
    (stride : node.val ≤ 96) (width : word.val ≤ 8) :
    ∀ bytes, Event.allocate bytes ∈ internEvents g node word e a → bytes < 2 ^ 63 := by
  have n := Nat.mul_le_mul_left (e.nodes.val.length + 1) stride
  have s := Nat.mul_le_mul_left (grownSlots e.slots.val.length) width
  have lim := grownSlots_le e.slots.val.length
  unfold nameLimit at small
  intro bytes mem
  unfold internEvents indexedEvents Growth.push appendEvents freshEvents at mem
  split_ifs at mem <;> simp at mem <;> omega

private theorem trace_layout64 (wide : Usize.numBits = 64)
    (stride : node.val ≤ 96) (width : word.val ≤ 8)
    {e0 e out : ir.program.Exprs} (wf : WfExprs e0.nodes.val) (inv : NewInv e0 e)
    (valid : ∀ a ∈ e.nodes.val, NodeValid a)
    {pairs : List (Usize × Usize)} {events : List Event}
    (names : ∀ p ∈ pairs, p.1.val < nameLimit ∧ p.2.val < nameLimit)
    (small : e.nodes.val.length + pairs.length < 2 * nameLimit)
    (trace : sizeTrace g node word e pairs = some (out,events)) :
    ∀ bytes, Event.allocate bytes ∈ events → bytes < 2 ^ 63 := by
  induction pairs generalizing e events with
  | nil =>
    simp [sizeTrace] at trace
    simp [trace.2]
  | cons p tail ih =>
    obtain ⟨measure,unitName⟩ := p
    have pair := names (measure,unitName) (by simp)
    have unique := sizeOf_unique (wfExprs_new wf inv valid) pair.1 pair.2
    have max : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max,wide]
    simp only [List.length_cons] at small
    have cap : e.nodes.val.length + 2 ≤ Usize.max := by unfold nameLimit at small; omega
    let a := ir.program.Node.SizeOf measure unitName
    obtain ⟨⟨id,mid⟩,call,post,slots⟩ := spec_imp_exists (spec_and
      (exprs_intern_spec e a valid trivial inv.index unique cap)
      (exprs_intern_slots_spec e a valid trivial inv.index unique cap inv.slots))
    rw [sizeTrace] at trace
    change e.intern (.SizeOf measure unitName) = _ at call
    cases next : sizeTrace g node word mid tail with
    | none => simp [call,show okOpt (ok (id,mid)) = some (id,mid) from rfl,next] at trace
    | some result =>
      obtain ⟨finalE,rest⟩ := result
      simp [call,show okOpt (ok (id,mid)) = some (id,mid) from rfl,next] at trace
      obtain ⟨rfl,rfl⟩ := trace
      intro bytes mem
      rcases List.mem_append.mp mem with first | later
      · exact intern_layout64 e a (by omega) stride width bytes first
      have more := NewInv.intern inv ⟨measure,unitName,rfl⟩ post slots
      have len := post.length
      dsimp only at len
      exact ih (e := mid) more (post.valid valid trivial) (fun p h => names p (by simp [h]))
        (by omega) next bytes later

theorem size_layout64 {d : CtxData} {c : Ctx}
    (rep : CtxDataRep d c) (hp : c.prog.Representable)
    (wide : Usize.numBits = 64) (stride : node.val ≤ 96) (width : word.val ≤ 8) :
    ∀ bytes, Event.allocate bytes ∈ sizeStorage g node word d.program d.annotations →
      bytes < 2 ^ 63 := by
  obtain ⟨prog,wf,_,_,_,_,_,_,nodes,slots⟩ := rep
  have inv := NewInv.refl _ wf.2 slots
  have valid : ∀ n ∈ d.program.exprs.nodes.val, NodeValid n := fun n hn => by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hn
    exact wf.1.2.2 i n hi
  have rows : (defsPairs d.program.definitions.val).length < nameLimit := by
    rw [defsPairs_count prog]
    exact hp.2.1.2.2.2.2.1
  unfold sizeStorage
  split
  · split
    · rename_i trace
      exact trace_layout64 wide stride width wf.1 inv valid (defsPairs_names prog) (by omega) trace
    · simp
  · simp

end Lemma.Link.PlanRoom
