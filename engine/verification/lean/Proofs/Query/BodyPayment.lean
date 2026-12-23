module

public import Proofs.Query.BodyReads
public import Proofs.Query.BodyOrder
public import Proofs.Query.ListPayment
public import Proofs.Query.SearchGatherWrites
public import Proofs.Query.ViolationWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {a : ARep} {rs πs : List Place}
    {any : Bool} {v : Slice outcome.Place} {g : Gathered}

abbrev MorePlaces := alloc.vec.Vec outcome.Place
abbrev BodyReturn (M : Type) := core.result.Result Unit query.table.Halt × heap.Heap ×
  Gathered × MorePlaces × M
abbrev BodyPostcondition := core.result.Result Unit query.table.Halt × heap.Heap ×
  Gathered × MorePlaces → Prop

/-- A body scan may queue additional misses alongside its first suspension. -/
def BodyEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (post : BodyPostcondition) (r : BodyReturn M) : Prop :=
  ListEnded m live prior (fun t => post (t.1,t.2.1,t.2.2,r.2.2.2.1))
    (r.1,r.2.1,r.2.2.1,r.2.2.2.2)

variable {post : BodyPostcondition} {more : MorePlaces}

theorem BodyEnded.prepend {xs : List Event} {r : BodyReturn M}
    (result : BodyEnded m live (prior ++ xs) post r)
    (space : Addressable m.bits xs) (paid : Passed m prior) : BodyEnded m live prior post r :=
  ListEnded.prepend result space paid

theorem BodyEnded.now {r : core.result.Result Unit query.table.Halt}
    (here : live state prior) (paid : Passed m prior) (answer : post (r,h,g,more)) :
    BodyEnded m live prior post (r,h,g,more,state) :=
  ListEnded.now here paid answer

theorem BodyEnded.refused {xs : List Event} {s : storage.Stop}
    (space : Addressable m.bits xs) (paid : Passed m prior)
    (stop : GrowthStop m (prior ++ xs) s) :
    BodyEnded m live prior post (.Err (.Stop s),h,g,more,state) :=
  ListEnded.refused space paid stop

theorem GatherResult.then_body
    {checked : Result (core.result.Result Unit storage.Stop × Gathered × M)}
    {ordinary : Result Gathered} (op : GatherResult m live prior checked ordinary)
    (paid : Passed m prior)
    {k : core.result.Result Unit storage.Stop × Gathered × M → Result (BodyReturn M)}
    (denied : ∀ s g t, k (.Err s,g,t) = ok (.Err (.Stop s),h,g,more,t))
    (next : ∀ dst t xs, live t (prior ++ xs) → Passed m (prior ++ xs) → ordinary = ok dst →
      k (.Ok (),dst,t) ⦃ BodyEnded m live (prior ++ xs) post ⦄) :
    Std.bind checked k ⦃ BodyEnded m live prior post ⦄ := by
  obtain ⟨xs,ax,t,⟨dst,call,active,grants,direct⟩ | ⟨s,g,call,stop⟩⟩ := op
  · rw [call,bind_ok]
    exact spec_mono (next _ _ _ active grants direct) fun _ done => done.prepend ax paid
  · rw [call,bind_ok,denied,spec_ok]
    exact BodyEnded.refused ax paid stop

theorem MergeHost.body_flag (b : MergeHost host m live word entry)
    (top : Bool) (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (start : 16 * 8 < 2 ^ (m.bits - 1))
    {k : core.result.Result query.table.Rep storage.Stop × M → Result (BodyReturn M)}
    (denied : ∀ s t, k (.Err s,t) = ok (.Err (.Stop s),h,g,more,t))
    (next : ∀ dst t xs, live t (prior ++ xs) → Passed m (prior ++ xs) → blankViolation top = ok dst →
      k (.Ok dst,t) ⦃ BodyEnded m live (prior ++ xs) post ⦄) :
    Std.bind (lists.violation_rep (table.IndexBuffer.Blanket host) top state) k
      ⦃ BodyEnded m live prior post ⦄ := by
  obtain ⟨xs,ax,t,⟨dst,call,active,grants,direct⟩ | ⟨s,call,stop⟩⟩ :=
    b.violation_checked top width here paid start
  · rw [call,bind_ok]
    exact spec_mono (next _ _ _ active grants direct) fun _ done => done.prepend ax paid
  · rw [call,bind_ok,denied,spec_ok]
    exact BodyEnded.refused ax paid stop

end Lemma.Ir.Execution
