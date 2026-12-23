module
public import Proofs.Query.QuantifierChecked
public import Proofs.Query.ForcedWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {look : Look}
    {seen rs : List Place} {R : Place → ARec} {w : Late.World}

abbrev ListReturn (M : Type) := core.result.Result Unit query.table.Halt × heap.Heap × Gathered × M
abbrev ListPost := core.result.Result Unit query.table.Halt × heap.Heap × Gathered → Prop

variable {post : ListPost}

theorem ListEnded.prepend {xs : List Event} {r : ListReturn M}
    (result : ListEnded m live (prior ++ xs) post r)
    (space : Addressable m.bits xs) (paid : Passed m prior) : ListEnded m live prior post r := by
  obtain ⟨ys,sy,done⟩ := result
  refine ⟨_,space.append sy,?_⟩
  rw [← List.append_assoc]
  rcases done with ok | ⟨reason,eq,stop,_⟩
  · exact .inl ok
  · have failure := stop
    rw [List.append_assoc] at failure
    exact .inr ⟨reason,eq,stop,failure.denied paid (space.append sy)⟩

theorem ListEnded.now {r : core.result.Result Unit query.table.Halt} {g : Gathered}
    (here : live state prior) (paid : Passed m prior) (answer : post (r,h,g)) :
    ListEnded m live prior post (r,h,g,state) :=
  ⟨[],by simp [Addressable],.inl ⟨by simpa using here,by simpa using paid,answer⟩⟩

theorem ListEnded.refused {xs : List Event} {s : storage.Stop} {g : Gathered}
    (space : Addressable m.bits xs) (paid : Passed m prior)
    (stop : GrowthStop m (prior ++ xs) s) :
    ListEnded m live prior post (.Err (.Stop s),h,g,state) :=
  ⟨xs,space,.inr ⟨s,rfl,stop,stop.denied paid space⟩⟩

/-- Each gather write either forwards its live state to the next operation
    or returns its refusal without executing that operation. -/
theorem GatherResult.then_list
    {checked : Result (core.result.Result Unit storage.Stop × Gathered × M)}
    {ordinary : Result Gathered}
    {k : core.result.Result Unit storage.Stop × Gathered × M → Result (ListReturn M)}
    (op : GatherResult m live prior checked ordinary) (paid : Passed m prior)
    (denied : ∀ s g t, k (.Err s,g,t) = ok (.Err (.Stop s),h,g,t))
    (next : ∀ dst t xs, live t (prior ++ xs) → Passed m (prior ++ xs) → ordinary = ok dst →
      k (.Ok (),dst,t) ⦃ ListEnded m live (prior ++ xs) post ⦄) :
    Std.bind checked k ⦃ ListEnded m live prior post ⦄ := by
  obtain ⟨xs,ax,t,⟨dst,call,active,grants,direct⟩ | ⟨s,g,call,stop⟩⟩ := op
  · rw [call,bind_ok]
    exact spec_mono (next _ _ _ active grants direct) fun _ done => done.prepend ax paid
  · rw [call,bind_ok,denied,spec_ok]
    exact ListEnded.refused ax paid stop

theorem forced_value {t : Usize} {thunk : Thunk} {r : query.table.Rep} {e : Option outcome.Place}
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (valid : ∀ ρ ∈ seen, Late.ARec.Rep w ρ (R ρ))
    (ht : ThunkRep nodes h t.val thunk) (room : 3 * h.cells.val.length + 2 ≤ Usize.max)
    (hit : lists.try_forced_of directIds h look t () = ok (.Ok (some (r,e)),())) :
    ∃ B X, RepRep nodes h r B ∧ Exact (Clo X) B ∧
      ∃ π, OptPlaceRep nodes h e π := by
  have call : directForce h look t = ok (.Ok (some (r,e)),h) := by
    simp only [directForce,hit,uncurry,bind_ok]
  cases thunk with
  | ready u =>
    have spec := forced_of_ready hw (look := look) ht
    rw [call,spec_ok] at spec
    obtain ⟨_,a,eq,rep⟩ := spec
    simp only [core.result.Result.Ok.injEq,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,_,rep,exact_clo (aRep_ofOutcome_exact (.val u)),none,trivial⟩
  | pending x Φ =>
    have spec := forced_of_pending hn hw given
      (fun ρ mem => Nat.le_trans (Nat.add_le_add_right (given_size given ρ mem) 2) room) ht
    rw [call,spec_ok] at spec
    obtain ⟨mem,_,force⟩ := spec.2.2 _ rfl
    obtain ⟨rep,p,rfl,place⟩ := force r e rfl
    exact ⟨_,_,rep,exact_clo (rep_exact (valid _ mem)),some _,place⟩

end Lemma.Ir.Execution
