module
public import Proofs.Query.DecisionInputs
public import Proofs.Query.RustLists2Small

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word place : Usize} {ks : Slice Usize} {frame : Usize}
    {dv : alloc.vec.Vec outcome.Place} {kv : alloc.vec.Vec Usize}

abbrev lookupDirectSlot := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot

/-- At each key position, the place buffer grows only for a first occurrence.
The position buffer grows for every key, after the place is available. -/
theorem key_positions_loop {state : M} {prior : List Event}
    (slots : SlotsAt outcome.Place host m live place) (words : SlotsAt Usize host m live word)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (pbytes : ks.val.length * place.val < 2 ^ (m.bits - 1))
    (wbytes : ks.val.length * word.val < 2 ^ (m.bits - 1))
    (ds : alloc.vec.Vec outcome.Place) (ks' : alloc.vec.Vec Usize) (i : Usize)
    (few : ds.val.length ≤ i.val) (count : ks'.val.length = i.val)
    (ordinary : lookup_keys_loop0 (lookupDirectSlot outcome.Place) (lookupDirectSlot Usize) frame ks ()
      ds ks' i = ok (.Ok (dv,kv),())) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (lookup_keys_loop0 (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket Usize host) frame ks state ds ks' i =
          ok (.Ok (dv,kv),next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, lookup_keys_loop0 (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket Usize host) frame ks state ds ks' i =
          ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold lookup_keys_loop0 at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [lookup_keys_loop0.body] at ordinary ⊢
  by_cases done : i ≥ Slice.len ks
  · simp [done] at ordinary
    obtain ⟨rfl,rfl⟩ := ordinary
    exact ⟨[],by simp [Addressable],state,.inl ⟨by simp [done],by simpa using here,
      by simpa using paid⟩⟩
  have lt : i.val < ks.val.length := by scalar_tac
  have room : i.val < Usize.max := by scalar_tac
  simp only [done,ite_false,Std.bind_assoc] at ordinary ⊢
  obtain ⟨d,find,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  rw [find,bind_ok]
  obtain ⟨j,inc,step⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have advance (v : alloc.vec.Vec outcome.Place) (len : v.val.length ≤ j.val)
      (xs : List Event) (small : Addressable m.bits xs) (s : M)
      (active : live s (prior ++ xs)) (pass : Passed m (prior ++ xs))
      (call : ∀ dst, ks'.push d = ok dst →
        lookup_keys_loop0 (lookupDirectSlot outcome.Place) (lookupDirectSlot Usize) frame ks ()
          v dst j = ok (.Ok (dv,kv),())) :
      ∃ events, Addressable m.bits (xs ++ events) ∧ ∃ next,
        (∃ dst, plan.typing.Slot.Blanket.store host s ks' d = ok (.Ok (),next,dst) ∧
          ∃ last, lookup_keys_loop0 (plan.typing.Slot.Blanket outcome.Place host)
            (plan.typing.Slot.Blanket Usize host) frame ks next v dst j =
              ok (.Ok (dv,kv),last) ∧ live last (prior ++ (xs ++ events)) ∧
              Passed m (prior ++ (xs ++ events))) ∨
        ∃ reason, GrowthStop m (prior ++ (xs ++ events)) reason ∧
          (plan.typing.Slot.Blanket.store host s ks' d = ok (.Err reason,next,ks') ∨
          ∃ dst last, plan.typing.Slot.Blanket.store host s ks' d = ok (.Ok (),next,dst) ∧
            lookup_keys_loop0 (plan.typing.Slot.Blanket outcome.Place host)
              (plan.typing.Slot.Blanket Usize host) frame ks next v dst j =
                ok (.Err reason,last)) := by
    obtain ⟨g,t,store⟩ := words.write width active pass d (by omega : ks'.val.length < Usize.max)
    have fits : Addressable m.bits (g.push word.val ks'.val.length) :=
      Growth.push_layout g (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) wbytes)
    rcases store with ⟨dst,written,pushed,still,allowed⟩ | ⟨reason,written,stop⟩
    · have hdst := alloc.vec.Vec.push_spec ks' d (by omega)
      rw [pushed,spec_ok] at hdst
      obtain ⟨zs,ok,u,result⟩ := key_positions_loop slots words width still allowed pbytes wbytes
        v dst j len (by rw [hdst]; simp; scalar_tac) (call dst pushed)
      refine ⟨_,small.append (fits.append ok),t,?_⟩
      rw [← List.append_assoc,← List.append_assoc]
      rcases result with ⟨run,alive,paid'⟩ | ⟨reason,run,stop⟩
      · exact .inl ⟨dst,written,u,run,alive,paid'⟩
      · exact .inr ⟨reason,stop,.inr ⟨dst,u,written,run⟩⟩
    · exact ⟨_,small.append fits,t,.inr ⟨reason,by rwa [← List.append_assoc],.inl written⟩⟩
  by_cases fresh : d = alloc.vec.Vec.len ds
  · have key : ∃ x, ks.val[i.val]? = some x :=
      ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨x,hx⟩ := key
    have read : Slice.index_usize ks i = ok x := by simp [Slice.index_usize,hx]
    simp only [fresh,ite_true,read,bind_ok] at ordinary ⊢
    obtain ⟨g,s,write⟩ := slots.write width here paid (⟨frame,x⟩ : outcome.Place)
      (by omega : ds.val.length < Usize.max)
    have fits : Addressable m.bits (g.push place.val ds.val.length) :=
      Growth.push_layout g (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) pbytes)
    rcases write with ⟨v,push,eq,active,pass⟩ | ⟨reason,push,stop⟩
    case inr =>
      refine ⟨_,fits,s,.inr ⟨reason,?_,stop⟩⟩
      simp [plan.typing.Slot.Blanket,push,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have hv := alloc.vec.Vec.push_spec ds (⟨frame,x⟩ : outcome.Place) (by omega)
    rw [eq,spec_ok] at hv
    have len : v.val.length ≤ j.val := by rw [hv]; simp; scalar_tac
    subst d
    obtain ⟨ys,bill,t,rest⟩ := advance v len _ fits s active pass (by
      intro dst pushed
      simp only [lookupDirectSlot,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,eq,
        pushed,uncurry,bind_ok,inc,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      exact ordinary)
    rcases rest with ⟨dst,written,last,run,alive,allowed⟩ | ⟨reason,stop,denied|⟨dst,last,written,run⟩⟩
    · refine ⟨_,bill,last,.inl ⟨?_,alive,allowed⟩⟩
      simp only [plan.typing.Slot.Blanket,push,written,uncurry,bind_ok,inc,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact run
    · refine ⟨_,bill,t,.inr ⟨reason,?_,stop⟩⟩
      simp [plan.typing.Slot.Blanket,push,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · refine ⟨_,bill,last,.inr ⟨reason,?_,stop⟩⟩
      simp only [plan.typing.Slot.Blanket,push,written,uncurry,bind_ok,inc,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact run
  · simp only [fresh,ite_false] at ordinary ⊢
    obtain ⟨ys,bill,t,rest⟩ := advance ds (by scalar_tac) [] (by simp [Addressable]) state
      (by simpa using here) (by simpa using paid) (by
        intro dst pushed
        simp only [lookupDirectSlot,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,pushed,
          uncurry,bind_ok,inc,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
        exact ordinary)
    rcases rest with ⟨dst,written,last,run,alive,allowed⟩ | ⟨reason,stop,denied|⟨dst,last,written,run⟩⟩
    · refine ⟨_,bill,last,.inl ⟨?_,alive,allowed⟩⟩
      simp only [plan.typing.Slot.Blanket,written,uncurry,bind_ok,inc,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact run
    · refine ⟨_,bill,t,.inr ⟨reason,?_,stop⟩⟩
      simp [plan.typing.Slot.Blanket,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · refine ⟨_,bill,last,.inr ⟨reason,?_,stop⟩⟩
      simp only [plan.typing.Slot.Blanket,written,uncurry,bind_ok,inc,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact run
termination_by ks.val.length - i.val
decreasing_by scalar_tac

open Lemma.Ir.AbsStep

theorem key_positions {state : M} {prior : List Event}
    (slots : SlotsAt outcome.Place host m live place) (words : SlotsAt Usize host m live word)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (pbytes : ks.val.length * place.val < 2 ^ (m.bits - 1))
    (wbytes : ks.val.length * word.val < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {h : heap.Heap} {Φ : Ir.Frame} {es : List Expr}
    (hn : WfExprs nodes) (hΦ : FrameRep nodes h frame.val Φ)
    (hks : List.Forall₂ (fun (x : Usize) e => ExprRep nodes x.val e) ks.val es) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      lookup_keys (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket Usize host) frame ks state ⦃ r => r.2 = next ∧
        match r.1 with
        | .Ok (distinct,positions) => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            List.Forall₂ (PlaceRep nodes h) distinct.val
              ((lookupKeys es).1.map fun e => (⟨Φ,e⟩ : Place)) ∧
            positions.val.map (·.val) = (lookupKeys es).2
        | .Err reason => reason = .Refused ∧ GrowthStop m (prior ++ writes) reason ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              m.grants (prior ++ before) bytes = false ⦄ := by
  obtain ⟨result,call,dv,kv,rfl,hd,hk⟩ := spec_imp_exists (lookup_keys_spec hn hΦ hks)
  unfold lookup_keys at call ⊢
  obtain ⟨writes,space,next,run⟩ := key_positions_loop slots words width here paid pbytes wbytes
    _ _ _ (by simp) (by simp) call
  refine ⟨_,space,next,?_⟩
  rcases run with ⟨checked,active,paid'⟩ | ⟨reason,checked,stop⟩
  · rw [checked,spec_ok]
    exact ⟨rfl,active,paid',hd,hk⟩
  · obtain ⟨refused,witness⟩ := stop.denied paid space
    rw [checked,spec_ok]
    exact ⟨rfl,refused,stop,witness⟩

end Lemma.Ir.Execution
