module
public import Proofs.Query.ConditionPass

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

abbrev Answer (M : Type) := core.result.Result Bool storage.Stop × heap.Heap × M

def Verdict (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (h : heap.Heap) (goal : Prop) (r : Answer M) :=
  r.2.1 = h ∧ ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ∃ out, r.1 = .Ok out ∧ (out = true ↔ goal)) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem Verdict.prepend {goal : Prop} {writes : List Event} {call : Result (Answer M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => Verdict m live (prior ++ writes) h goal r ⦄) :
    call ⦃ r => Verdict m live prior h goal r ⦄ := by
  refine spec_mono tail ?_
  rintro r ⟨eq,more,space,answer⟩
  rw [List.append_assoc] at answer
  exact ⟨eq,_,fit.append space,answer⟩

theorem entry_of_at {idx : Usize} (pick : (es.map Entry.place)[idx.val]? = some π) :
    HasEntry es π := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? pick)
  exact ⟨a,ha,rfl⟩

theorem Decides.read {idx : Usize} {out : Indices} {goal : Place → Prop}
    (correct : Decides es goal out) (pick : (es.map Entry.place)[idx.val]? = some π) :
    ∃ n, out.val[idx.val]? = some n ∧ (n = 0#usize ↔ goal π) := by
  obtain ⟨left,rep,exactly⟩ := correct
  have lt : idx.val < out.val.length := by
    rw [rep.size]
    exact (List.getElem?_eq_some_iff.mp pick).1
  have get := List.getElem?_eq_getElem lt
  have value := rep.value _ _ _ get pick
  refine ⟨_,get,?_⟩
  rw [← exactly _ (entry_of_at pick),← value]
  scalar_tac

variable [DecidableEq Place] {stride bit target guard : Usize}

/-- The vote capacity may use a bound specific to the rows visited in
this region. The physical counter, row and bitmap lengths still cover
every memo entry. -/
structure Ready (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word slot stride bit : Usize) (bound : Nat) (es : List Entry)
    (charge : Nat := traffic (es.map Entry.place)) : Prop where
  cost : Budget host m live word slot bound
  rows : FreshHost Indices host m live stride
  bits : FreshHost Bool host m live bit
  small : charge ≤ bound
  room : es.length * word.val < 2 ^ (m.bits - 1)
  space : es.length * stride.val < 2 ^ (m.bits - 1)
  marks : es.length * bit.val < 2 ^ (m.bits - 1)

abbrev ActiveReady (region : Region c) (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word slot stride bit : Usize) (bound : Nat) (es : List Entry) :=
  Ready host m live word slot stride bit bound es (activeTraffic region es)

omit [DecidableEq Place] in
theorem Ready.active (ready : Ready host m live word slot stride bit bound es)
    (region : Region c) : ActiveReady region host m live word slot stride bit bound es :=
  ⟨ready.cost,ready.rows,ready.bits,(activeTraffic_le region es).trans ready.small,
    ready.room,ready.space,ready.marks⟩

def Joint (c : Ctx) (π : Place) (k : Key) (g : Place) :=
  SplitRequired c c.ann g (.decision false) π k ∧ SplitRequired c c.ann g (.decision true) π k

set_option maxHeartbeats 600000 in
theorem both_calls_active (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (pick : (es.map Entry.place)[guard.val]? = some g)
    (ready : ActiveReady region host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.both (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ctx h memo seeds target guard state ⦃ r => Verdict m live prior h (Joint c π k g) r ⦄ := by
  obtain ⟨dst,size,aligned,out,next,run,t,status⟩ :=
    flag_storage input pick ready.bits ready.cost.width ready.marks active paid
  have fit : Addressable m.bits (freshEvents es.length bit.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,ready.marks]
  unfold query.conditions.both
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases status with ⟨ok1,here,pass⟩ | ⟨bad,denied⟩
  case inr =>
    simp only [ok.injEq,Prod.mk.injEq] at bad
    simp only [bad.1,bad.2,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩
  simp only [ok.injEq,Prod.mk.injEq] at ok1
  simp only [ok1.1,ok1.2,bind_ok]
  refine Verdict.prepend fit ?_
  have step := fun b {s events} (here : live s events) (pass : Passed m events) =>
    restricted_active (b := b) (flags := dst.deref) input required initial (by rwa [deref_val])
      (by rwa [deref_val]) ready.cost ready.rows ready.small ready.room ready.space here pass
  obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists (step false here pass)
  dsimp only at eq res
  subst h1
  simp only [call,uncurry,bind_ok]
  rcases res with ⟨ok2,paid2,left,rfl,answers⟩ | ⟨rfl,stop⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,stop⟩⟩
  obtain ⟨n,get,iff⟩ := answers.read atTarget
  have actual : n = 0#usize ↔ SplitRequired c c.ann g (.decision false) π k :=
    iff.trans ⟨fun hit => hit within,fun hit _ => hit⟩
  simp only [bind_ok,vec_index_ok get]
  by_cases zero : n = 0#usize
  case neg =>
    simp only [bne_iff_ne,zero,ne_eq,not_false_eq_true,↓reduceIte,spec_ok]
    exact ⟨rfl,_,space,.inl ⟨ok2,paid2,_,rfl,by simp [Joint,← actual,zero]⟩⟩
  simp only [zero,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  refine Verdict.prepend space ?_
  obtain ⟨⟨r,h2,t2⟩,call2,eq,more,room,res⟩ := spec_imp_exists (step true ok2 paid2)
  dsimp only at eq res
  subst h2
  simp only [call2,uncurry,bind_ok]
  rcases res with ⟨ok3,paid3,right,rfl,answers2⟩ | ⟨rfl,stop⟩
  · obtain ⟨n2,get2,iff2⟩ := answers2.read atTarget
    have second : n2 = 0#usize ↔ SplitRequired c c.ann g (.decision true) π k :=
      iff2.trans ⟨fun hit => hit within,fun hit _ => hit⟩
    simp only [bind_ok,vec_index_ok get2,spec_ok]
    exact ⟨rfl,_,room,.inl ⟨ok3,paid3,_,rfl,by simp [Joint,actual.mp zero,second]⟩⟩
  · simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,room,.inr ⟨rfl,stop⟩⟩

theorem both_calls (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (pick : (es.map Entry.place)[guard.val]? = some g)
    (ready : Ready host m live word slot stride bit bound es)
    (active : live state prior) (paid : Passed m prior) :
    query.conditions.both (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      ctx h memo seeds target guard state ⦃ r => Verdict m live prior h (Joint c π k g) r ⦄ := by
  exact both_calls_active within input required initial atTarget pick
    (ready.active region) active paid

end Lemma.Ir.Execution.Conditions
