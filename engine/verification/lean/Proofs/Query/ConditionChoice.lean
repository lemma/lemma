module
public import Proofs.Query.ConditionFinish

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word : Usize} {bound : Nat}

abbrev Write (M : Type) := core.result.Result Unit storage.Stop × Votes × M

def Written (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (post : Votes → Prop) (r : Write M) :=
  WorldEnded m live prior id (ok (.Ok (),r.2.1)) r ∧ (r.1 = .Ok () → post r.2.1)

theorem Written.prepend {post : Votes → Prop} {writes : List Event}
    {call : Result (Write M)} (space : Addressable m.bits writes) (paid : Passed m prior)
    (tail : call ⦃ r => Written m live (prior ++ writes) post r ⦄) :
    call ⦃ r => Written m live prior post r ⦄ :=
  spec_mono tail fun _ h => ⟨h.1.prepend space paid,h.2⟩

variable [DecidableEq Place] {places : List Place} {users : Rows} {v : Votes}
  {child parent : Usize} {x y : Place}

theorem edge_step (reg : Registered places v users) (unique : places.Nodup)
    (key : places[child.val]? = some x) (owner : places[parent.val]? = some y)
    (slots : SlotsAt Usize host m live word) (width : m.bits = Usize.numBits)
    (small : (users x).length < bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next dst,
      (Votes.edge (plan.typing.Slot.Blanket _ host) v child parent state =
        ok (.Ok (),dst,next) ∧ Registered places dst (link y users x) ∧ dst.left = v.left ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, Votes.edge (plan.typing.Slot.Blanket _ host) v child parent state =
        ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨expected,rows,same,action⟩ :=
    register_edge reg unique key owner slots width small room bytes active paid
  obtain ⟨⟨r,dst,next⟩,call,writes,fit,result⟩ := spec_imp_exists action
  refine ⟨writes,fit,next,dst,?_⟩
  rcases result with ⟨here,pass,eq⟩ | ⟨reason,eq,stop,_⟩
  · simp only [ok.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .inl ⟨call,rows,same,here,pass⟩
  · change r = .Err reason at eq
    subst r
    exact .inr ⟨reason,call,stop⟩

theorem link_bound (h : ∀ q, (users q).length + bound + 1 ≤ n) :
    ∀ q, (link y users x q).length + bound ≤ n := by
  intro q
  specialize h q
  by_cases eq : q = x
  · subst q; simp only [link,Function.update_self,List.length_cons]; omega
  · rw [link,Function.update_of_ne eq]; omega

set_option maxHeartbeats 850000 in
theorem choice (reg : Registered places v users) (unique : places.Nodup)
    (test : places[child.val]? = some x) (owner : places[parent.val]? = some y)
    {yes no : Usize} {a b : Place} (yesKey : places[yes.val]? = some a)
    (noKey : places[no.val]? = some b) (decision : Option Bool)
    (size : v.left.val.length = places.length)
    (slots : SlotsAt Usize host m live word) (width : m.bits = Usize.numBits)
    (small : ∀ q, (users q).length + 4 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    Votes.choice (plan.typing.Slot.Blanket _ host) v parent child yes no decision state ⦃ r =>
      Written m live prior (fun dst =>
        Registered places dst ((edges (Gate.choice decision.isSome (decision.getD false) x a b).inputs).foldl
          (link y) users) ∧
        dst.left = if decision.isSome then v.left else v.left.set parent 2#usize) r ⦄ := by
  unfold Votes.choice
  have fit0 : ∀ q, (users q).length + 3 + 1 ≤ bound := small
  obtain ⟨xs1,ok1,s1,d1,⟨call1,reg1,eq1,here1,pass1⟩ | ⟨reason,call1,stop⟩⟩ :=
    edge_step reg unique test owner slots width
      (by have := fit0 x; omega) room bytes active paid
  case inr =>
    simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact ⟨WorldEnded.stopped paid ok1 stop rfl,by nofun⟩
  simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine Written.prepend ok1 paid ?_
  have fit1 := link_bound (y := y) (x := x) fit0
  cases decision with
  | some value =>
    cases value
    · simp only [Bool.false_eq_true,↓reduceIte]
      obtain ⟨xs2,ok2,s2,d2,⟨call2,reg2,eq2,here2,pass2⟩ | ⟨reason,call2,stop⟩⟩ :=
        edge_step reg1 unique noKey owner slots width
          (by have := fit1 b; omega) room bytes here1 pass1
      case inr =>
        simp only [call2,
          spec_ok]
        exact ⟨WorldEnded.stopped pass1 ok2 stop rfl,by nofun⟩
      simp only [call2,spec_ok]
      exact ⟨WorldEnded.granted ok2 here2 pass2 rfl,fun _ => ⟨reg2,eq2.trans eq1⟩⟩
    · simp only [↓reduceIte]
      obtain ⟨xs2,ok2,s2,d2,⟨call2,reg2,eq2,here2,pass2⟩ | ⟨reason,call2,stop⟩⟩ :=
        edge_step reg1 unique yesKey owner slots width
          (by have := fit1 a; omega) room bytes here1 pass1
      case inr =>
        simp only [call2,
          spec_ok]
        exact ⟨WorldEnded.stopped pass1 ok2 stop rfl,by nofun⟩
      simp only [call2,spec_ok]
      exact ⟨WorldEnded.granted ok2 here2 pass2 rfl,fun _ => ⟨reg2,eq2.trans eq1⟩⟩
  | none =>
    obtain ⟨xs2,ok2,s2,d2,⟨call2,reg2,eq2,here2,pass2⟩ | ⟨reason,call2,stop⟩⟩ :=
      edge_step reg1 unique test owner slots width
        (by have := fit1 x; omega) room bytes here1 pass1
    case inr =>
      simp only [call2,uncurry,bind_ok,
        WorldId.from_err,spec_ok]
      exact ⟨WorldEnded.stopped pass1 ok2 stop rfl,by nofun⟩
    simp only [call2,uncurry,bind_ok]
    refine Written.prepend ok2 pass1 ?_
    have fit2 := link_bound (y := y) (x := x) fit1
    obtain ⟨xs3,ok3,s3,d3,⟨call3,reg3,eq3,here3,pass3⟩ | ⟨reason,call3,stop⟩⟩ :=
      edge_step reg2 unique yesKey owner slots width
        (by have := fit2 a; omega) room bytes here2 pass2
    case inr =>
      simp only [call3,uncurry,bind_ok,
        WorldId.from_err,spec_ok]
      exact ⟨WorldEnded.stopped pass2 ok3 stop rfl,by nofun⟩
    simp only [call3,uncurry,bind_ok]
    refine Written.prepend ok3 pass2 ?_
    have fit3 := link_bound (y := y) (x := a) fit2
    obtain ⟨xs4,ok4,s4,d4,⟨call4,reg4,eq4,here4,pass4⟩ | ⟨reason,call4,stop⟩⟩ :=
      edge_step reg3 unique noKey owner slots width
        (by have := fit3 b; omega) room bytes here3 pass3
    case inr =>
      simp only [call4,uncurry,bind_ok,
        WorldId.from_err,spec_ok]
      exact ⟨WorldEnded.stopped pass3 ok4 stop rfl,by nofun⟩
    simp only [call4,uncurry,bind_ok]
    refine Written.prepend ok4 pass3 ?_
    have limit := (List.getElem?_eq_some_iff.mp owner).1
    have cap : parent.val < d4.left.val.length := by rwa [eq4,eq3,eq2,eq1,size]
    simp only [vec_index_mut_ok (List.getElem?_eq_getElem cap),uncurry,bind_ok,spec_ok]
    exact ⟨WorldEnded.granted (writes := []) (by simp [Addressable]) (by simpa using here4) (by simpa using pass4) rfl,
      fun _ => ⟨reg4,by simp [eq4,eq3,eq2,eq1]⟩⟩

end Lemma.Ir.Execution.Conditions
