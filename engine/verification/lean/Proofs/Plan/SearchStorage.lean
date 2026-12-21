module
public import Proofs.Table.AppsReach
public import Proofs.Plan.RoomStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec TableSpec eval.context

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry app : Usize} {g : SearchGrowth} {rp : ir.program.Program}

/-- An addressable search cannot stop for layout or index exhaustion. -/
theorem DiscoveryResult.supplied {out : ApplicationIndex}
    {call : Result (core.result.Result ApplicationIndex eval.storage.Stop × M)}
    {events : List Event}
    (result : DiscoveryResult m live (prior ++ events) out call)
    (passed : Passed m prior) (layout : Addressable m.bits events) :
    Supplied m live (prior ++ events) call out := by
  obtain ⟨next,h⟩ := result
  refine ⟨next,?_⟩
  rcases h with success | ⟨reason,run,stop⟩
  · exact .inl success
  cases reason with
  | Refused => exact .inr ⟨run,stop⟩
  | Index => exact False.elim stop
  | Layout =>
    obtain ⟨bytes,before,e,after,eq,fail,_⟩ := stop
    have fits := (passed_iff.mp passed).2.1.append layout
    have mem : e ∈ prior ++ events := by rw [eq]; simp
    cases e with
    | allocate n => simp [Event.check,fits.2 n mem] at fail
    | _ => simp [Event.check] at fail

def SearchHistory (rp : ir.program.Program) (word entry app : Usize) (g : SearchGrowth)
    (trail : SearchTrail) : Prop :=
  let initial := searchStart rp.exprs.nodes.len.val word.val
  ∀ (out : ApplicationIndex), application_table rp = ok out →
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
      {state : M} {prior : List Event}, SearchPlatform host m live word →
        trail.Observed host m live word entry app g (prior ++ initial) →
        live state prior → Passed m prior →
        Supplied m live (prior ++ (initial ++ trail.events g word entry app))
          (try_application_table host rp state) out

theorem search_history (okSearch : DiscoveryReady rp) (fits : SearchFits rp)
    (nodes : 64 * rp.exprs.nodes.val.length ≤ Usize.max)
    (g : SearchGrowth) (word entry app : Usize)
    (w : word.val ≤ 8) (e : entry.val ≤ 32) (a : app.val ≤ 24) :
    ∃ trail, SearchHistory rp word entry app g trail := by
  obtain ⟨out,run,S,rfl,ready,_⟩ := spec_imp_exists (application_table_binv rp okSearch)
  let n := alloc.vec.Vec.len rp.exprs.nodes
  obtain ⟨slots,clear,_,zeros⟩ := spec_imp_exists (clear_slots 16#usize)
  obtain ⟨seen,mark,_,empty⟩ := spec_imp_exists (clear_slots n)
  obtain ⟨trail,layout,execute⟩ := ready slots seen zeros
    (by simpa [n] using empty) g word entry app
  let events := trail.events g word entry app
  refine ⟨trail,?_⟩
  intro out ordinary M host m live state prior physical obs here passed
  rw [← ok_injective (run.symm.trans ordinary)]
  have first := words_layout (n := 0) (by simp) w
  have second := words_layout nodes w
  have width := physical.width
  have room : n.val * word.val < 2 ^ (m.bits - 1) := by
    rw [width,show n.val = rp.exprs.nodes.val.length from alloc.vec.Vec.len_val _]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) second
  unfold searchStart at obs
  rw [← List.append_assoc] at obs
  unfold try_application_table eval.table.KeyTable.try_new searchStart
  rw [← List.append_assoc,← List.append_assoc]
  obtain ⟨⟨decision,next,v⟩,reserve,rfl,status⟩ := spec_imp_exists
    (fresh_reserve physical.slots 16#usize here passed width (by simpa [width] using first))
  simp only [reserve,bind_ok,uncurry]
  cases decision with
  | Err reason =>
    obtain ⟨rfl,denied⟩ := status
    refine ⟨next,.inr ⟨?_,_,by simpa [n,events,List.append_assoc] using denied (freshEvents n.val word.val ++ events)⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Ok u =>
    obtain ⟨alive,pass,_⟩ := status
    obtain ⟨⟨decision,last,v⟩,reserve2,rfl,status⟩ := spec_imp_exists
      (fresh_reserve physical.slots n alive pass width room)
    dsimp only [n] at reserve2 mark
    simp only [core.result.Result.Insts.CoreOpsTry.branch,clear,bind_ok,
      reserve2,uncurry]
    cases decision with
    | Err reason =>
      obtain ⟨rfl,denied⟩ := status
      exact ⟨last,.inr ⟨by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],_,denied events⟩⟩
    | Ok val =>
      obtain ⟨alive',pass',_⟩ := status
      simp only [mark,bind_ok,eval.stacks.IdStack.new,discover]
      exact DiscoveryResult.supplied (execute physical obs alive' pass') pass' (by rw [width]; exact layout fits w e a)

structure SearchBuffers where
  growth : SearchGrowth
  stride : Usize
  size : stride.val ≤ 24

open Classical in
/-- Choose one history before quantifying over the host and its decisions.
Only applications reachable after the program checks use this history. -/
noncomputable def searchStorage (rp : ir.program.Program) (word entry : Usize)
    (buffers : SearchBuffers) : List Event :=
  if ready : DiscoveryReady rp ∧ SearchFits rp ∧ 64 * rp.exprs.nodes.val.length ≤ Usize.max ∧
      word.val ≤ 8 ∧ entry.val ≤ 32 then
    searchStart rp.exprs.nodes.len.val word.val ++
      ((search_history ready.1 ready.2.1 ready.2.2.1 buffers.growth word entry buffers.stride
      ready.2.2.2.1 ready.2.2.2.2 buffers.size).choose
      |>.events buffers.growth word entry buffers.stride)
  else []

/-- Search capacities are only required for the reachable search, after its
two fresh allocations, at the prefix of this particular invocation. -/
def SearchReady (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry : Usize) (buffers : SearchBuffers)
    (rp : ir.program.Program) (prior : List Event) : Prop :=
  ∀ (okSearch : DiscoveryReady rp) (fits : SearchFits rp)
    (nodes : 64 * rp.exprs.nodes.val.length ≤ Usize.max) (w : word.val ≤ 8) (e : entry.val ≤ 32),
    (search_history okSearch fits nodes buffers.growth word entry buffers.stride w e buffers.size).choose.Observed
      host m live word entry buffers.stride buffers.growth
      (prior ++ searchStart rp.exprs.nodes.len.val word.val)

theorem checked_applications {buffers : SearchBuffers} {out : ApplicationIndex}
    (physical : CountingHost host m live word entry)
    (search : SearchReady host m live word entry buffers rp prior)
    (here : live state prior) (passed : Passed m prior)
    (okSearch : DiscoveryReady rp) (fits : SearchFits rp)
    (nodes : 64 * rp.exprs.nodes.val.length ≤ Usize.max)
    (ordinary : application_table rp = ok out) :
    Supplied m live (prior ++ searchStorage rp word entry buffers)
      (try_application_table host rp state) out := by
  have e := physical.size.trans (Nat.mul_le_mul_left 4 physical.small)
  unfold searchStorage
  rw [dite_eq_left ⟨okSearch,fits,nodes,physical.small,e⟩]
  exact (search_history okSearch fits nodes buffers.growth word entry buffers.stride
    physical.small e buffers.size).choose_spec out ordinary ⟨physical.width,physical.words⟩
      (search okSearch fits nodes physical.small e) here passed

end Lemma.Link.PlanRoom
