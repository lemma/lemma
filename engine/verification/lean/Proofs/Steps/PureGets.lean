module
public import Proofs.Steps.PureReads
public import Proofs.Steps.SimpleSame
public import Proofs.Plan.TypesSame2
public import Proofs.Common
public import Proofs.CommonRust

/-! Reading the places of a rule in order: `gather`, `force`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-! ### `Gets` -/

theorem s1_gets_fun {M : Memo} {ps : List Place} {os os' : List Outcome} (h : Gets M ps os)
    (h' : Gets M ps os') : os = os' := by
  induction h generalizing os' with
  | nil => cases h'; rfl
  | cons hm _ ih =>
    cases h' with
    | cons hm' hr' =>
      rw [hm] at hm'
      cases hm'
      rw [ih hr']

theorem s1_gets_mem {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os)
    {π : Place} (hπ : π ∈ ps) : M π ≠ none := by
  induction h with
  | nil => simp at hπ
  | @cons p _ o _ hm _ ih =>
    rcases List.mem_cons.mp hπ with rfl | hπ
    · simp [hm]
    · exact ih hπ

theorem s1_gets_snoc {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os)
    {π : Place} {o : Outcome} (hm : M π = some o) : Gets M (ps ++ [π]) (os ++ [o]) := by
  induction h with
  | nil => exact .cons hm .nil
  | cons hm' _ ih => exact .cons hm' ih

theorem s1_gets_of_mem {M : Memo} : ∀ {ps : List Place}, (∀ π ∈ ps, M π ≠ none) →
    ∃ os, Gets M ps os
  | [], _ => ⟨[], .nil⟩
  | π :: ps, h => by
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (h π (by simp))
    obtain ⟨os, hos⟩ := s1_gets_of_mem (ps := ps) (fun x hx => h x (by simp [hx]))
    exact ⟨o :: os, .cons ho hos⟩

theorem s1_forall₂_getElem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} (hi : i < l.length) :
    ∃ y, m[i]? = some y ∧ R l[i] y := by
  have hlm := h.length_eq
  obtain ⟨_, hall⟩ := List.forall₂_iff_get.mp h
  have := hall i hi (by omega)
  exact ⟨m[i], by simp [hlm ▸ hi], by simpa using this⟩

/-- What `gather` gives, for the places `ps'` that the places stand for. -/
def GatherPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (M : Memo)
    (ps' : List Place) : eval.reads.Gathered → Prop
  | .Got os => ∃ os', List.Forall₂ (OutcomeRep nodes heap) os.val os' ∧ Gets M ps' os'
  | .Need q => (∃ πq, PlaceRep nodes heap q πq) ∧ ∀ πq, PlaceRep nodes heap q πq →
      ∃ pre post, ps' = pre ++ πq :: post ∧ M πq = none ∧ ∀ r ∈ pre, M r ≠ none

theorem s1_gather_loop {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : Lists.MemoReads nodes heap memo es)
    (places : Slice eval.outcome.Place) {ps' : List Place}
    (hps : List.Forall₂ (PlaceRep nodes heap) places.val ps')
    (os : alloc.vec.Vec eval.outcome.Outcome) (i : Usize) (hi : i.val ≤ places.val.length)
    (oacc : List Outcome) (hacc : List.Forall₂ (OutcomeRep nodes heap) os.val oacc)
    (hg : Gets (Memo.ofEntries es) (ps'.take i.val) oacc) (hlen : os.val.length ≤ i.val) :
    eval.reads.try_gather_loop (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      memo places () os i ⦃ r => ∃ out, r = (.Ok out, ()) ∧
      GatherPost nodes heap (Memo.ofEntries es) ps' out ∧
      ((∃ os'', Gets (Memo.ofEntries es) ps' os'') → ∃ o, out = .Got o) ⦄ := by
  have hlen' : ps'.length = places.val.length := hps.length_eq.symm
  unfold eval.reads.try_gather_loop
  apply loop.spec_decr_nat (measure := fun (q : plan.occurrences.Direct × alloc.vec.Vec eval.outcome.Outcome × Usize) =>
      places.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ places.val.length ∧ q.2.1.val.length ≤ q.2.2.val ∧
      ∃ oacc, List.Forall₂ (OutcomeRep nodes heap) q.2.1.val oacc ∧
        Gets (Memo.ofEntries es) (ps'.take q.2.2.val) oacc)
  · rintro ⟨⟨⟩, os, j⟩ ⟨hj, hl, oa, hoa, hga⟩
    simp only at hj hl ⊢
    unfold eval.reads.try_gather_loop.body
    by_cases hd : j ≥ Slice.len places
    · simp only [hd, ↓reduceIte, spec_ok]
      have : j.val = places.val.length := by have := Slice.len_val places; scalar_tac
      rw [this, ← hlen', List.take_length] at hga
      exact ⟨_,rfl,⟨oa,hoa,hga⟩,fun _ => ⟨os,rfl⟩⟩
    · have hlt : j < Slice.len places := lt_of_not_ge hd
      have hlt' : j.val < places.val.length := by have := Slice.len_val places; scalar_tac
      simp only [hd, ↓reduceIte]
      step as ⟨p, hp⟩
      obtain ⟨πi, hπi, hrep⟩ := s1_forall₂_getElem hps hlt'
      have hrep' : PlaceRep nodes heap p πi := by rw [hp]; exact hrep
      have htake : ps'.take (j.val + 1) = ps'.take j.val ++ [πi] := by
        rw [List.take_add_one, hπi]; rfl
      step with s1_get_spec hwf hwe hm hrep' as ⟨o, ho⟩
      cases o with
      | none =>
        have hM : Memo.ofEntries es πi = none := by
          cases hh : Memo.ofEntries es πi <;> simp_all [OptOutcomeRep]
        simp only [spec_ok]
        refine ⟨_,rfl,⟨⟨πi, hrep'⟩, fun πq hπq => ?_⟩, ?_⟩
        · have : πq = πi := Lists.placeFun hπq hrep'
          subst this
          refine ⟨ps'.take j.val, ps'.drop (j.val + 1), ?_, hM, fun r hr => s1_gets_mem hga hr⟩
          have hlt2 : j.val < ps'.length := by omega
          conv_lhs => rw [← List.take_append_drop j.val ps']
          rw [List.drop_eq_getElem_cons hlt2]
          have : ps'[j.val] = πq := by simpa [List.getElem?_eq_getElem hlt2] using hπi
          rw [this]
        · intro os2 hos2
          exact absurd hM (s1_gets_mem hos2 (List.mem_of_getElem? hπi))
      | some o1 =>
        obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es πi = some o' ∧
            OutcomeRep nodes heap o1 o' := by
          cases hh : Memo.ofEntries es πi <;> simp_all [OptOutcomeRep]
        have hlenv : os.val.length < Usize.max := by
          have := Slice.len_val places
          have : places.val.length ≤ Usize.max := by scalar_tac
          omega
        simp only [
          plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨os2, hos2⟩
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, by rw [hos2]; simp; omega, ⟨oa ++ [o'], ?_, ?_⟩, by scalar_tac⟩
        · rw [hos2]
          exact List.rel_append hoa (.cons hor .nil)
        · rw [hj', htake]
          exact s1_gets_snoc hga hM
  · exact ⟨hi, hlen, oacc, hacc, hg⟩

theorem s1_step_env_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnvCore ctx heap c memo es) :
    WfHeap ctx.program.exprs.nodes.val heap ∧ WfExprs ctx.program.exprs.nodes.val ∧
      Lists.MemoReads ctx.program.exprs.nodes.val heap memo es := by
  exact ⟨h.2.1.2.2.1, h.2.1.1.1, h.memoReads⟩

theorem helper_gather : Helper.gather := by
  intro ctx heap c memo es ps ps' henv hps
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv
  have hl := s1_gather_loop hwf hwe hm ps hps (alloc.vec.Vec.new eval.outcome.Outcome) 0#usize
    (by simp) [] (by simp [alloc.vec.Vec.new]) (by simp [Gets.nil, List.take_zero])
    (by simp [alloc.vec.Vec.new])
  obtain ⟨_, hr, r, rfl, hpost, hcomp⟩ := s1_spec_exists hl
  have hg : eval.reads.gather memo ps = ok r := by
    simp [eval.reads.gather,eval.reads.try_gather,hr,uncurry]
  refine ⟨?_, ?_, ?_, ⟨r, hg⟩, ?_⟩
  · intro os hos
    rw [hg] at hos
    have : r = .Got os := Result.ok_injective hos
    subst this
    exact hpost
  · intro os' hos'
    obtain ⟨o, ho⟩ := hcomp ⟨os', hos'⟩
    subst ho
    obtain ⟨os'', h1, h2⟩ := hpost
    refine ⟨o, hg, ?_⟩
    rw [s1_gets_fun hos' h2]
    exact h1
  · intro q hq
    rw [hg] at hq
    have : r = .Need q := Result.ok_injective hq
    subst this
    exact hpost.2
  · intro q hq
    rw [hg] at hq
    have : r = .Need q := Result.ok_injective hq
    subst this
    exact hpost.1

/-- The rule of a thunk (`force`) against `Forces`. -/
theorem helper_force : Helper.force := by
  intro ctx heap c memo es t T henv hT
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv
  cases hT with
  | ready hc hv =>
    rename_i v x
    have hF : eval.reads.force heap memo t = ok (.Got (alloc.vec.Vec.new eval.outcome.Place)
        (.Val v)) := by
      unfold eval.reads.force eval.reads.thunk_read
      rw [given_index_cell heap t _ hc]
      simp
    refine ⟨?_, ?_, ?_, ⟨_, hF⟩, ?_⟩
    · intro rs o h
      rw [hF] at h
      have h' := Result.ok_injective h
      injection h' with h1 h2
      subst h1 h2
      exact ⟨[], .val x, ⟨.nil, .val hv⟩, .ready⟩
    · intro rs' o' h
      cases h
      exact ⟨_, _, hF, .nil, .val hv⟩
    · intro q hq
      rw [hF] at hq
      have := Result.ok_injective hq
      cases this
    · intro q hq
      rw [hF] at hq
      have := Result.ok_injective hq
      cases this
  | pending hc he hf =>
    rename_i e f x Φ
    have hrep : PlaceRep ctx.program.exprs.nodes.val heap ({ frame := f, expr := e } :
        eval.outcome.Place) ⟨Φ, x⟩ := ⟨hf, he⟩
    obtain ⟨r, hr, hrr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hrep)
    have hForces : ∀ rs' o', Forces (Memo.ofEntries es) (.pending x Φ) rs' o' →
        rs' = [⟨Φ, x⟩] ∧ Memo.ofEntries es ⟨Φ, x⟩ = some o' := by
      intro rs' o' h
      cases h with
      | pending hM => exact ⟨rfl, hM⟩
    cases r with
    | none =>
      have hM : Memo.ofEntries es ⟨Φ, x⟩ = none := by
        cases hh : Memo.ofEntries es ⟨Φ, x⟩ <;> simp_all [OptOutcomeRep]
      have hF : eval.reads.force heap memo t = ok (.Need { frame := f, expr := e }) := by
        unfold eval.reads.force eval.reads.thunk_read
        rw [given_index_cell heap t _ hc]
        simp [hr]
      refine ⟨?_, ?_, ?_, ⟨_, hF⟩, ?_⟩
      · intro rs o h
        rw [hF] at h
        have := Result.ok_injective h
        cases this
      · intro rs' o' h
        have := (hForces rs' o' h).2
        rw [hM] at this
        cases this
      · intro q hq πq hπq
        rw [hF] at hq
        have h1 := Result.ok_injective hq
        injection h1 with h1
        subst h1
        have : πq = ⟨Φ, x⟩ := Lists.placeFun hπq hrep
        subst this
        exact ⟨x, Φ, rfl, rfl, hM⟩
      · intro q hq
        rw [hF] at hq
        have h1 := Result.ok_injective hq
        injection h1 with h1
        subst h1
        exact ⟨_, hrep⟩
    | some o1 =>
      obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es ⟨Φ, x⟩ = some o' ∧
          OutcomeRep ctx.program.exprs.nodes.val heap o1 o' := by
        cases hh : Memo.ofEntries es ⟨Φ, x⟩ <;> simp_all [OptOutcomeRep]
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_place { frame := f, expr := e })
      have hF : eval.reads.force heap memo t = ok (.Got v o1) := by
        unfold eval.reads.force eval.reads.thunk_read
        rw [given_index_cell heap t _ hc]
        simp only [hr, bind_ok]
        simp only [hv, bind_ok]
      have hdone : DoneRep ctx.program.exprs.nodes.val heap v o1 [⟨Φ, x⟩] o' :=
        ⟨by rw [hvl]; exact .cons hrep .nil, hor⟩
      refine ⟨?_, ?_, ?_, ⟨_, hF⟩, ?_⟩
      · intro rs o h
        rw [hF] at h
        have h1 := Result.ok_injective h
        injection h1 with h1 h2
        subst h1 h2
        exact ⟨_, _, hdone, by simpa using Forces.pending hM⟩
      · intro rs' o' h
        obtain ⟨h1, h2⟩ := hForces rs' o' h
        subst h1
        rw [hM] at h2
        have := Option.some.inj h2
        subst this
        exact ⟨v, o1, hF, hdone⟩
      · intro q hq
        rw [hF] at hq
        have := Result.ok_injective hq
        cases this
      · intro q hq
        rw [hF] at hq
        have := Result.ok_injective hq
        cases this

end Lemma.Link
