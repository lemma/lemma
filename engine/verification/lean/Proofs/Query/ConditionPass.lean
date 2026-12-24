module
public import Proofs.Query.ConditionPrefix
public import Proofs.Bounds.GuardActive

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

abbrev Output (M : Type) := core.result.Result Indices storage.Stop × heap.Heap × M

def Decides (es : List Entry) (target : Place → Prop) (out : Indices) :=
  ∃ left, Counters (es.map Entry.place) out.val left ∧
    ∀ x, HasEntry es x → (left x = 0 ↔ target x)

def Returned (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (h : heap.Heap) (es : List Entry) (target : Place → Prop) (r : Output M) :=
  r.2.1 = h ∧ ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ∃ out, r.1 = .Ok out ∧ Decides es target out) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem Returned.prepend {target : Place → Prop} {writes : List Event} {call : Result (Output M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => Returned m live (prior ++ writes) h es target r ⦄) :
    call ⦃ r => Returned m live prior h es target r ⦄ := by
  refine spec_mono tail ?_
  rintro r ⟨eq,more,space,answer⟩
  rw [List.append_assoc] at answer
  exact ⟨eq,_,fit.append space,answer⟩

theorem activeTraffic_le (region : Region c) (es : List Entry) :
    activeTraffic region es ≤ traffic (es.map Entry.place) := by
  unfold activeTraffic traffic
  induction es.map Entry.place with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons,List.sum_cons] <;> omega

variable [DecidableEq Place]

set_option maxHeartbeats 650000 in
theorem pass_loop_closure {decision : Place → Prop} {i : Usize} {v : Votes} {prior : List Event} {state : M}
    (input : QueryInputs ctx h c memo es root π)
    (meaning : Closure es (inputs (gate c.prog base same b)) (allowanceAt (gate c.prog base same b))
      decision)
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (aligned : FlagsFor (es.map Entry.place) flags.val same)
    (cost : Budget host m live word slot bound)
    (small : ∀ (j : Usize) (y : Place), (es.map Entry.place)[j.val]? = some y →
      base y = false → ∀ q, (indexAt (gate c.prog base same b) (es.map Entry.place) j.val q).length +
        allowance y ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (index : i.val ≤ es.length)
    (built : Prefix (es.map Entry.place) (gate c.prog base same b) i.val v)
    (active : live state prior) (paid : Passed m prior) :
    restrict_loop (cells.FrameBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx.program ctx.annotations ctx.tables ctx.request h
      memo.entries memo.slots seeds state flags b v i ⦃ r =>
        Returned m live prior h es decision r ⦄ := by
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have entries := memo.entries.property
  have size := alloc.vec.Vec.len_val memo.entries
  simp only [alloc.vec.Vec.length] at size
  unfold restrict_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    have eq : i.val = (es.map Entry.place).length := by rw [List.length_map]; scalar_tac
    rw [eq] at built
    obtain ⟨reg,counts⟩ := built.complete
    obtain ⟨out,correct,s,status⟩ := finish input.total.1.1 reg counts meaning
      cost.merge.slots cost.width room active paid
    have fit : Addressable m.bits (freshEvents es.length word.val) := by
      by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,room]
    simp only [restrict_loop.body,lt,↓reduceIte]
    rcases status with ⟨call,here,pass⟩ | ⟨call,denied⟩
    · simp only [call,uncurry,bind_ok,spec_ok]
      exact ⟨rfl,_,fit,.inl ⟨here,pass,out,rfl,correct⟩⟩
    · simp only [call,uncurry,bind_ok,spec_ok]
      exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩
  have inside : i.val < es.length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨e,get⟩ : ∃ e, es[i.val]? = some e := ⟨_,List.getElem?_eq_getElem inside⟩
  have key : (es.map Entry.place)[i.val]? = some e.place := by simp [get]
  simp only [restrict_loop.body,lt,↓reduceIte,slice_index_ok (initial _ _ key),bind_ok]
  cases seed : base e.place with
  | true =>
    have cap : i.val < v.left.val.length := by rw [built.size,List.length_map]; exact inside
    simp only [↓reduceIte,vec_index_mut_ok (List.getElem?_eq_getElem cap),uncurry,add,bind_ok]
    have cont := built.seed key seed
    rw [← succ] at cont
    exact pass_loop_closure input meaning initial aligned cost small room (by omega) cont active paid
  | false =>
    have few := small i e.place key seed
    obtain ⟨⟨r,dst,h1,s⟩,call,eq,⟨writes,fit,status⟩,post⟩ := spec_imp_exists
      (dispatch_gate (split := ⟨flags,b⟩) input get seed aligned built.rows built.size cost few active paid)
    dsimp only at eq post status
    subst h1
    simp only [Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rcases status with ⟨here,pass,sameResult⟩ | ⟨reason,bad,stop,denied,_⟩
    · simp only [ok.injEq,Prod.mk.injEq] at sameResult
      have success := sameResult.1.symm
      have cont := built.settle key seed (post success)
      rw [← succ] at cont
      simp only [success,bind_ok,add]
      refine Returned.prepend fit ?_
      exact pass_loop_closure input meaning initial aligned cost small room (by omega) cont here pass
    · subst reason
      simp only [bad,id,bind_ok,WorldId.from_err,spec_ok]
      exact ⟨rfl,_,fit,.inr ⟨rfl,stop⟩⟩
termination_by es.length - i.val
decreasing_by all_goals omega

theorem pass_loop_rows {i : Usize} {v : Votes} {prior : List Event} {state : M}
    (input : QueryInputs ctx h c memo es root π)
    (meaning : Closure es (inputs (gate c.prog base same b)) (allowanceAt (gate c.prog base same b))
      (fun x => region.split g b x k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (aligned : FlagsFor (es.map Entry.place) flags.val same)
    (cost : Budget host m live word slot bound)
    (small : ∀ (j : Usize) (y : Place), (es.map Entry.place)[j.val]? = some y →
      base y = false → ∀ q, (indexAt (gate c.prog base same b) (es.map Entry.place) j.val q).length +
        allowance y ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (index : i.val ≤ es.length)
    (built : Prefix (es.map Entry.place) (gate c.prog base same b) i.val v)
    (active : live state prior) (paid : Passed m prior) :
    restrict_loop (cells.FrameBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx.program ctx.annotations ctx.tables ctx.request h
      memo.entries memo.slots seeds state flags b v i ⦃ r =>
        Returned m live prior h es (fun x => region.split g b x k) r ⦄ :=
  pass_loop_closure input meaning initial aligned cost small room index built active paid

theorem pass_loop {i : Usize} {v : Votes} {prior : List Event} {state : M}
    (input : QueryInputs ctx h c memo es root π)
    (meaning : Closure es (inputs (gate c.prog base same b)) (allowanceAt (gate c.prog base same b))
      (fun x => region.split g b x k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (aligned : FlagsFor (es.map Entry.place) flags.val same)
    (cost : Budget host m live word slot bound)
    (small : traffic (es.map Entry.place) ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (index : i.val ≤ es.length)
    (built : Prefix (es.map Entry.place) (gate c.prog base same b) i.val v)
    (active : live state prior) (paid : Passed m prior) :
    restrict_loop (cells.FrameBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx.program ctx.annotations ctx.tables ctx.request h
      memo.entries memo.slots seeds state flags b v i ⦃ r =>
        Returned m live prior h es (fun x => region.split g b x k) r ⦄ := by
  exact pass_loop_rows input meaning initial aligned cost (fun j y key _ q =>
    (index_space (P := c.prog) (base := base) (same := same) (b := b) key q).trans small)
    room index built active paid

omit [DecidableEq Place] in
theorem aligned_inputs (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (meaning : ∀ q, HasEntry es q → (same q = true ↔ ConditionAt c.prog g q)) :
    FlagsFor (es.map Entry.place) flags.val same := by
  intro j q get
  rw [List.getElem?_map] at get
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp get
  have inside : HasEntry es a.place := ⟨a,List.mem_of_getElem? ha,rfl⟩
  have lt : j < flags.val.length := by rw [length]; exact (List.getElem?_eq_some_iff.mp ha).1
  have iff := (marks j lt a ha).trans (meaning _ inside).symm
  rw [List.getElem?_eq_getElem lt] at iff ⊢
  simpa using iff

/-- A complete checked pass including table allocation, every edge write,
and the linear notification stack. Denial has a witness in the actual
prefix and success gives the least mandatory set for this decision. -/
theorem restricted_closure {decision : Place → Prop} {stride : Usize} (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → base q = false → region.active q)
    (closure : ∀ test : Place → Bool,
      (∀ q, HasEntry es q → (test q = true ↔ ConditionAt c.prog g q)) →
      Closure es (inputs (gate c.prog base test b)) (allowanceAt (gate c.prog base test b)) decision)
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (cost : Budget host m live word slot bound)
    (rows : FreshHost Indices host m live stride)
    (small : activeTraffic region es ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (space : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.restrict (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx h memo seeds flags b state ⦃ r =>
        Returned m live prior h es decision r ⦄ := by
  let test := fun q => decide (q ∈ ConditionAt.flags es g)
  have meaning : ∀ q, HasEntry es q → (test q = true ↔ ConditionAt c.prog g q) := by
    intro q inside
    simp only [test,decide_eq_true_eq,(ConditionAt.flags_spec input.total.1 g).2,inside,true_and]
  have count : memo.entries.len.val = es.length := input.memo.1.length_eq
  obtain ⟨v,init,s,status⟩ := create memo.entries.len rows cost.merge.slots cost.width
    (by rwa [count]) (by rwa [count]) active paid
  have fit : Addressable m.bits (freshEvents es.length stride.val ++ freshEvents es.length word.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,room,space]
  rw [count] at init
  rw [count,List.append_assoc] at status
  unfold query.conditions.restrict
  rcases status with ⟨call,here,pass⟩ | ⟨call,denied⟩
  · simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine Returned.prepend fit ?_
    exact pass_loop_closure input (closure test meaning) initial (aligned_inputs length marks meaning)
      cost (fun j y key off q => (active_index_space_of_active (same := test) (b := b) key off required q).trans small)
      room (by simp) (begin_prefix (by simpa using init)) here pass
  · simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩

theorem restricted_active {stride : Usize} (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (cost : Budget host m live word slot bound)
    (rows : FreshHost Indices host m live stride)
    (small : activeTraffic region es ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (space : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.restrict (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx h memo seeds flags b state ⦃ r =>
        Returned m live prior h es (fun x => region.split g b x k) r ⦄ := by
  refine restricted_closure (b := b) input ?_
    (fun _ aligned => region.closure input.setup input.total required aligned)
    initial length marks cost rows small room space active paid
  intro q entry off
  by_contra absent
  have yes := (required q entry).mpr (fun present => absurd present absent)
  simp [off] at yes

theorem restricted {stride : Usize} (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (cost : Budget host m live word slot bound)
    (rows : FreshHost Indices host m live stride)
    (small : traffic (es.map Entry.place) ≤ bound)
    (room : es.length * word.val < 2 ^ (m.bits - 1))
    (space : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.restrict (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) ctx h memo seeds flags b state ⦃ r =>
        Returned m live prior h es (fun x => region.split g b x k) r ⦄ := by
  exact restricted_active input required initial length marks cost rows
    ((activeTraffic_le region es).trans small) room space active paid

end Lemma.Ir.Execution.Conditions
