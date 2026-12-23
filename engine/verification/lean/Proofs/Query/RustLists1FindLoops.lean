module

public import Proofs.Query.FindConditions

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem findForced_snoc (r : ARep) : ∀ (rs : List ARep) (fs : List Bool) (f : Bool),
    fs[rs.length]? = some f → findForced (rs ++ [r]) fs = findForced rs fs ++ [r.mayBool true && f]
  | [], f' :: fs, f, h => by
    simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [findForced]
  | [], [], f, h => by simp at h
  | r' :: rs, [], f, h => by simp at h
  | r' :: rs, f' :: fs, f, h => by
    simp only [List.length_cons, List.getElem?_cons_succ] at h
    simp only [List.cons_append, findForced, findForced_snoc r rs fs f h, List.cons_append]

/-- What `forced_of` gave at a condition looked at, by its rep `a` and its element `t`: nothing when
the condition may not be `true`; for a ready thunk its value; for a pending one nothing when the
rep of its place is empty, else that rep and the place. -/
def FoundRel (nodes : List ir.program.Node) (heap : eval.heap.Heap) (R : Place → ARec) (a : ARep)
    (t : Thunk) (o : Option (eval.query.table.Rep × Option eval.outcome.Place)) : Prop :=
  (a.mayBool true = false → o = none) ∧
  (a.mayBool true = true →
    (∀ u, t = .ready u → ∃ r, o = some (r, none) ∧ RepRep nodes heap r (ARep.ofOutcome (.val u))) ∧
    (∀ e Ψ, t = .pending e Ψ → (o = none ↔ (R ⟨Ψ, e⟩).rep.isEmptyB = true) ∧
      ∀ r q, o = some (r, q) → RepRep nodes heap r (R ⟨Ψ, e⟩).rep ∧
        ∃ p, q = some p ∧ PlaceRep nodes heap p ⟨Ψ, e⟩))

/-- The place that forcing the element `j` reads, when its condition may be `true`. -/
def PendAt (As : List ARep) (ts : List Thunk) (j : Nat) (ρ : Place) : Prop :=
  ∃ a e Ψ, As[j]? = some a ∧ a.mayBool true = true ∧ ts[j]? = some (.pending e Ψ) ∧ ρ = ⟨Ψ, e⟩

abbrev Candidate := Option (eval.query.table.Rep × Option eval.outcome.Place)

/-- What is known after forcing the candidates in a prefix of predicates. -/
def Candidates (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (As : List ARep) (ts : List Thunk)
    (flags : List Bool) (out : List Candidate) : Prop :=
  out.length ≤ As.length ∧
  (∀ j ρ, j < out.length → PendAt As ts j ρ → ρ ∈ gv) ∧
  flags = findForced (As.take out.length) (ts.map (forcesB R)) ∧
  ∀ (j : Nat) a t o, As[j]? = some a → ts[j]? = some t → out[j]? = some o →
    FoundRel nodes heap R a t o

theorem Candidates.push {gv : List Place} {R : Place → ARec}
    {As : List ARep} {ts : List Thunk} {flags : List Bool} {out : List Candidate}
    (c : Candidates nodes heap gv R As ts flags out)
    {a : ARep} {t : Thunk} {o : Candidate}
    (ha : As[out.length]? = some a) (ht : ts[out.length]? = some t)
    (ready : ∀ ρ, PendAt As ts out.length ρ → ρ ∈ gv)
    (flag : o.isSome = (a.mayBool true && forcesB R t)) (rep : FoundRel nodes heap R a t o) :
    Candidates nodes heap gv R As ts (flags ++ [o.isSome]) (out ++ [o]) := by
  obtain ⟨le,known,eq,held⟩ := c
  have lt := (List.getElem?_eq_some_iff.mp ha).1
  have next : As.take (out.length + 1) = As.take out.length ++ [a] := by
    rw [List.take_add_one,ha]; rfl
  have atFlag : (ts.map (forcesB R))[(As.take out.length).length]? = some (forcesB R t) := by
    simp [List.length_take,Nat.min_eq_left le,ht]
  unfold Candidates
  simp only [List.length_append,List.length_singleton]
  refine ⟨lt,?_,?_,?_⟩
  · intro j ρ hj hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with earlier | rfl
    · exact known j ρ earlier hp
    · exact ready ρ hp
  · rw [next,findForced_snoc a _ _ _ atFlag,flag,eq]
  · intro j a' t' o' h1 h2 h3
    by_cases earlier : j < out.length
    · rw [List.getElem?_append_left earlier] at h3
      exact held j a' t' o' h1 h2 h3
    have := (List.getElem?_eq_some_iff.mp h3).1
    simp only [List.length_append,List.length_singleton] at this
    obtain rfl : j = out.length := by omega
    rw [ha] at h1
    rw [ht] at h2
    simp at h3
    cases h1; cases h2; cases h3
    exact rep

def CandidatePost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (As : List ARep) (ts : List Thunk) :
    core.result.Result (alloc.vec.Vec Bool × alloc.vec.Vec Candidate) eval.query.table.Halt → Prop
  | .Err e => ∃ q k ρ, e = .Need q ∧ k < As.length ∧ PendAt As ts k ρ ∧ ρ ∉ gv ∧
      PlaceRep nodes heap q ρ ∧ ∀ j ρ', j < k → PendAt As ts j ρ' → ρ' ∈ gv
  | .Ok (flags,out) => out.val.length = As.length ∧ Candidates nodes heap gv R As ts flags.val out.val

theorem direct_force_call {look : eval.query.astep.Look} {i : Usize} {r}
    (run : directForce heap look i = ok (r,heap)) :
    eval.query.astep.lists.try_forced_of directIds heap look i () = ok (r,()) := by
  unfold directForce at run
  obtain ⟨⟨o,⟨⟩⟩,call,eq⟩ := (bind_eq_ok ..).mp run
  cases ok_injective eq
  exact call

theorem forcesB_pending (R : Place → ARec) (e : Expr) (Ψ : Ir.Frame) :
    forcesB R (.pending e Ψ) = !(R ⟨Ψ, e⟩).rep.isEmptyB := rfl

theorem candidate_force (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {As : List ARep} {ts : List Thunk} {k : Nat} {a : ARep} {t : Thunk} {i : Usize}
    (ha : As[k]? = some a) (ht : ts[k]? = some t)
    (possible : a.mayBool true = true) (rep : ThunkRep nodes heap i.val t) :
    eval.query.astep.lists.try_forced_of directIds heap look i () ⦃ r =>
      (∀ e, r.1 = .Err e → ∃ q ρ, e = .Need q ∧ PendAt As ts k ρ ∧
        ρ ∉ gv ∧ PlaceRep nodes heap q ρ) ∧
      (∀ o, r.1 = .Ok o → (∀ ρ, PendAt As ts k ρ → ρ ∈ gv) ∧
        o.isSome = (a.mayBool true && forcesB R t) ∧ FoundRel nodes heap R a t o) ⦄ := by
  cases t with
  | ready u =>
    obtain ⟨⟨result,h⟩,call,rfl,ar,rfl,har⟩ := spec_imp_exists (forced_of_ready hw (look := look) rep)
    rw [direct_force_call call,spec_ok]
    refine ⟨fun _ h => (by cases h),?_⟩
    rintro o eq
    cases eq
    refine ⟨?_,by simp [possible,forcesB],by simp [FoundRel,possible,har]⟩
    rintro ρ ⟨_,_,_,_,_,ht',_⟩
    rw [ht] at ht'
    cases ht'
  | pending e Ψ =>
    obtain ⟨⟨result,h⟩,call,rfl,err,ok⟩ := spec_imp_exists (forced_of_pending hn hw (look := look) hrr hsz rep)
    rw [direct_force_call call,spec_ok]
    constructor
    · intro reason eq
      obtain ⟨q,hq,hit,miss⟩ := err _ eq
      exact ⟨q,⟨Ψ,e⟩,hq,⟨a,e,Ψ,ha,possible,ht,rfl⟩,miss,hit⟩
    intro o eq
    obtain ⟨given,empty,result⟩ := ok o eq
    refine ⟨?_,?_,?_⟩
    · rintro ρ ⟨_,e',Ψ',_,_,ht',rfl⟩
      rw [ht] at ht'
      cases ht'
      exact given
    · rw [possible,forcesB_pending,Bool.true_and]
      cases o with
      | none => simp [empty.mp rfl]
      | some x =>
        have ne := mt empty.mpr (by simp)
        simp [Bool.eq_false_iff.mpr ne]
    · refine ⟨by simp [possible],fun _ => ⟨by simp,?_⟩⟩
      intro e' Ψ' eq
      cases eq
      exact ⟨empty,result⟩

open Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

theorem find_candidates_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {tv : Slice Usize} {ts : List Thunk}
    (ht : List.Forall₂ (fun (i : Usize) t => ThunkRep nodes heap i.val t) tv.val ts)
    {reps : Slice eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As) (hAt : As.length ≤ ts.length) :
    lists.find_candidates directIds (Lemma_irPlanTypingSlot Bool) (Lemma_irPlanTypingSlot Candidate)
      heap look tv reps () ⦃ r => CandidatePost nodes heap gv R As ts r.1 ⦄ := by
  have hlA := hr.length_eq
  have hlim := (Slice.len reps).hmax
  have len : (Slice.len reps).val = reps.val.length := Slice.len_val reps
  unfold lists.find_candidates lists.find_candidates_loop
  apply loop.spec_decr_nat
    (measure := fun x : Unit × alloc.vec.Vec Bool × alloc.vec.Vec Candidate =>
      As.length - x.2.2.val.length)
    (inv := fun x => Candidates nodes heap gv R As ts x.2.1.val x.2.2.val)
  · rintro ⟨⟨⟩,fv,dv⟩ c
    dsimp only at c ⊢
    unfold lists.find_candidates_loop.body
    have le := c.1
    have kd : (alloc.vec.Vec.len dv).val = dv.val.length := alloc.vec.Vec.len_val dv
    by_cases finished : alloc.vec.Vec.len dv ≥ Slice.len reps
    · simp only [finished,↓reduceIte,spec_ok,CandidatePost]
      change (Slice.len reps).val ≤ (alloc.vec.Vec.len dv).val at finished
      exact ⟨by omega,c⟩
    have lt : dv.val.length < As.length := by
      change ¬ (Slice.len reps).val ≤ (alloc.vec.Vec.len dv).val at finished
      omega
    obtain ⟨a,ha⟩ : ∃ a, As[dv.val.length]? = some a := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨t,htt⟩ : ∃ t, ts[dv.val.length]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨r,hrk,hra⟩ := Lemma.Link.forall₂_getElem?' hr ha
    obtain ⟨i,hik,hit⟩ := Lemma.Link.forall₂_getElem?' ht htt
    obtain ⟨b,hb,hbv⟩ := spec_imp_exists (may_bool_spec hra true)
    have hfl : fv.val.length = dv.val.length := by
      rw [c.2.2.1,findForced_length_min]; simp; omega
    have store : ∀ o : Candidate, (∀ ρ, PendAt As ts dv.val.length ρ → ρ ∈ gv) →
        o.isSome = (a.mayBool true && forcesB R t) → FoundRel nodes heap R a t o →
        ∃ fv1 dv1, alloc.vec.Vec.push fv o.isSome = ok fv1 ∧ alloc.vec.Vec.push dv o = ok dv1 ∧
          Candidates nodes heap gv R As ts fv1.val dv1.val ∧
          As.length - dv1.val.length < As.length - dv.val.length := by
      intro o known flag rel
      obtain ⟨fv1,hf,ef⟩ := Lemma.Link.gv_push_ok fv o.isSome (by scalar_tac)
      obtain ⟨dv1,hd,ed⟩ := Lemma.Link.gv_push_ok dv o (by scalar_tac)
      refine ⟨fv1,dv1,hf,hd,?_,?_⟩
      · rw [ef,ed]; exact c.push ha htt known flag rel
      · rw [ed,List.length_append,List.length_singleton]; omega
    rw [← kd] at hrk hik
    simp only [finished,↓reduceIte,typ_slice_index _ _ _ hrk,bind_ok,hb]
    cases hbv' : b with
    | false =>
      have no : a.mayBool true = false := hbv.symm.trans hbv'
      obtain ⟨fv1,dv1,hf,hd,post⟩ := store none (by
        rintro ρ ⟨a',_,_,ha',hy,_,_⟩
        rw [ha] at ha'
        cases ha'
        simp [no] at hy) (by simp [no]) (by simp [FoundRel,no])
      change alloc.vec.Vec.push fv false = ok fv1 at hf
      simp only [Bool.false_eq_true,↓reduceIte,Lemma_irPlanTypingSlot.store,
        hf,hd,bind_ok,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      exact post
    | true =>
      have yes : a.mayBool true = true := hbv.symm.trans hbv'
      have hlook : (⟨⟨look.ctx.program,look.ctx.annotations,look.ctx.tables,look.ctx.request⟩,look.reps⟩ : Look) = look := rfl
      obtain ⟨⟨res,⟨⟩⟩,run,err,ok⟩ := spec_imp_exists
        (candidate_force hn hw (look := look) hrr hsz ha htt yes (i := i) hit)
      simp only [↓reduceIte,typ_slice_index _ _ _ hik,bind_ok,hlook,run,uncurry]
      cases res with
      | Err e =>
        obtain ⟨q,ρ,miss,pend,ng,p⟩ := err e rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldEnsure.from_halt,spec_ok]
        exact ⟨q,dv.val.length,ρ,miss,lt,pend,ng,p,c.2.1⟩
      | Ok o =>
        obtain ⟨known,flag,rel⟩ := ok o rfl
        obtain ⟨fv1,dv1,hf,hd,post⟩ := store o known flag rel
        simp only [Lemma_irPlanTypingSlot.store,core.option.Option.is_some,
          hf,hd,bind_ok,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
        exact post
  · simp [Candidates,findForced]

end Lemma.Link.QueryLists
