module
public import Proofs.Machine.BytesMustSets
public import Proofs.Machine.BytesCanonCalls
public import Proofs.Steps.Replay
public import Proofs.Query.RustMustParts

/-! The three append-only builders in a compute turn. Each push is
charged against the vector returned by the generated loop. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.eval.query.machine Lemma.eval.query.table Lemma.Link.QueryMust

namespace Lemma.Machine

open GlobalBytes Lemma.Link.HeapSpec

abbrev PushState (α : Type) := alloc.vec.Vec α × Usize

def PushStep {α : Type} (src : Usize → α → Prop) (x : PushState α)
    (r : ControlFlow (PushState α) (alloc.vec.Vec α)) : Prop :=
  match r with
  | .done v => v = x.1
  | .cont y => ∃ a, src x.2 a ∧ x.1.push a = ok y.1

def PushPath {α : Type} (width : Nat) (src : Usize → α → Prop)
    (body : PushState α → Result (ControlFlow (PushState α) (alloc.vec.Vec α)))
    (start : PushState α) (out : alloc.vec.Vec α) : Prop :=
  History body (fun x r => PushStep src x r ∧ x.1.val <+: out.val ∧
    GraphRoom x.1.val.length width) start out

theorem pushPath {α : Type} {width : Nat} {src : Usize → α → Prop}
    {body : PushState α → Result (ControlFlow (PushState α) (alloc.vec.Vec α))}
    {start out} (call : loop body start = ok out)
    (step : ∀ x r, body x = ok r → PushStep src x r)
    (room : GraphRoom out.val.length width) (small : width ≤ 40) :
    PushPath width src body start out := by
  have path := okHistory call step
  suffices start.1.val <+: out.val ∧ PushPath width src body start out from this.2
  clear call
  induction path with
  | @stop s t eq tag =>
    have same : t = s.1 := tag
    subst t
    exact ⟨List.prefix_refl _,.stop eq ⟨rfl,List.prefix_refl _,room⟩⟩
  | @more s u t eq tag tail ih =>
    obtain ⟨later,paid⟩ := ih room
    have pre : s.1.val <+: t.val := by
      obtain ⟨a,_,push⟩ := tag
      exact List.IsPrefix.trans ⟨[a],(Replay.vec_push_ok_val push).symm⟩ later
    exact ⟨pre,.more eq ⟨tag,pre,graphRoom (VecFits.mono room.1 pre.length_le le_rfl) small⟩ paid⟩

def WantedPath (missing wanted more : alloc.vec.Vec eval.outcome.Place) : Prop :=
  PushPath placeBytes (fun i a => missing.val[i.val]? = some a)
    (fun z => Musts.project_set_loop2.body missing z.1 z.2) (wanted,1#usize) more

theorem wantedPath {missing wanted more}
    (call : Musts.project_set_loop2 wanted missing 1#usize = ok more)
    (room : GraphRoom more.val.length placeBytes) : WantedPath missing wanted more := by
  unfold WantedPath
  refine pushPath call ?_ room (by decide)
  rintro ⟨v,i⟩ r eq
  simp only [Musts.project_set_loop2.body] at eq
  split at eq
  · obtain ⟨a,atIndex,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨next,push,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact ⟨a,QueryCanon.vec_index_eq_ok atIndex,push⟩
  · cases Result.ok_injective eq
    rfl

def GatherPath (h : eval.heap.Heap) (p : Parts) (out : alloc.vec.Vec Usize) : Prop :=
  PushPath idBytes (fun i a => ∃ v, p.insts.items.val[i.val]? = some v ∧
    eval.cells.instance_of_value h v = ok (some a))
    (fun z => insts_of_loop0.body h p z.1 z.2) (alloc.vec.Vec.new _,0#usize) out

theorem gatherPath {h p out}
    (call : insts_of_loop0 h (alloc.vec.Vec.new _) p 0#usize = ok out)
    (room : GraphRoom out.val.length idBytes) : GatherPath h p out := by
  unfold GatherPath
  refine pushPath call ?_ room (by decide)
  rintro ⟨v,i⟩ r eq
  simp only [insts_of_loop0.body] at eq
  split at eq
  · obtain ⟨id,atIndex,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨o,instanceOf,eq⟩ := (bind_eq_ok ..).mp eq
    cases o with
    | none => exact (fail_not_ok eq).elim
    | some a =>
      obtain ⟨next,push,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      exact ⟨a,⟨id,QueryCanon.vec_index_eq_ok atIndex,instanceOf⟩,push⟩
  · cases Result.ok_injective eq
    rfl

def GatheredAt (h : eval.heap.Heap) (r : Rep) (js : alloc.vec.Vec Usize) : Prop :=
  insts_of h r = ok js ∧ GraphRoom js.val.length idBytes ∧
    match r with
    | .Single _ => js.val = []
    | .Top p | .Plain _ p => GatherPath h p js

theorem gatheredAt {h r js} (call : insts_of h r = ok js) (bound : js.val.length ≤ 2^55) :
    GatheredAt h r js := by
  have room := wideRoomOf bound (show idBytes ≤ 96 by decide)
  refine ⟨call,room,?_⟩
  cases r with
  | Single => cases Result.ok_injective call; rfl
  | Top p | Plain _ p => exact gatherPath (p := p) call room

def StrictAt (n : ir.program.Node) (out : alloc.vec.Vec Usize) : Prop :=
  strict_parts n = ok out ∧ GraphRoom out.val.length idBytes ∧
    match n with
    | .Unit fs => PushPath idBytes (fun i a => ∃ f, fs.val[i.val]? = some f ∧ f.instance = a)
        (fun z => strict_parts_loop.body fs z.1 z.2) (alloc.vec.Vec.new _,0#usize) out
    | .Lookup t ks => ∃ first,
        alloc.vec.Vec.extend_from_slice core.clone.CloneUsize (alloc.vec.Vec.new Usize)
          (Array.make 1#usize [t]).to_slice = ok first ∧ GraphRoom first.val.length idBytes ∧
        first.extend_from_slice core.clone.CloneUsize ks.deref = ok out
    | _ => True

theorem strictAt {n out} (call : strict_parts n = ok out)
    (bound : out.val.length ≤ 2^28) : StrictAt n out := by
  have room := wideRoomOf (bound.trans (by decide)) (show idBytes ≤ 96 by decide)
  refine ⟨call,room,?_⟩
  cases n with
  | Unit fs =>
    refine pushPath call ?_ room (by decide)
    rintro ⟨v,i⟩ r eq
    simp only [strict_parts_loop.body] at eq
    split at eq
    · obtain ⟨f,atIndex,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨next,push,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      exact ⟨f.instance,⟨f,QueryCanon.vec_index_eq_ok atIndex,rfl⟩,push⟩
    · cases Result.ok_injective eq
      rfl
  | Lookup t ks =>
    obtain ⟨v,first,items⟩ := spec_imp_exists (extend_usize_spec (alloc.vec.Vec.new Usize)
      (Array.make 1#usize [t] (by simp)).to_slice (by simp; scalar_tac))
    simp only [strict_parts,lift,bind_ok,first] at call
    exact ⟨v,first,wideRoomOf (by simp [items]) (by decide),call⟩
  | _ => trivial

end Lemma.Machine
