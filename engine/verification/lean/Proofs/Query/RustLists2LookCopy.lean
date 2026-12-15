module

public import Proofs.Query.RustLists1BodySpec
public import Proofs.Query.RustLists2Small

/-! Part C8 of goal 5 (proof plan 2.5), run 2: `rep_copy` of `astep/lists.rs`; run 4:
`reps_in_order` (it replaced `reps_copy`), the copies of the reps of given places read in order up
to and with the first empty one, which `lookup` and `choice_of` read. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.QueryWorld (branch_ok' branch_err' from_residual_err')

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- **`rep_copy`**: a copy of the rep of a given place, `Err` with the place exactly when it is not
given. -/
theorem rep_copy_lists_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {ps : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap look.reps ps R) (hsz : ∀ ρ ∈ ps, (R ρ).rep.size + 2 ≤ Usize.max)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.query.astep.lists.rep_copy look p ⦃ r =>
      (∀ q, r = .Err q ↔ q = p ∧ π ∉ ps) ∧
        ∀ x, r = .Ok x → π ∈ ps ∧ RepRep nodes heap x (R π).rep ⦄ := by
  unfold eval.query.astep.lists.rep_copy
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hp)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨fun q => ?_, fun x hx => by cases hx⟩
    have := hon.mp rfl
    constructor
    · intro hq
      cases hq
      exact ⟨rfl, this⟩
    · rintro ⟨rfl, -⟩
      rfl
  | some x =>
    obtain ⟨hin, hx⟩ := hos x rfl
    simp only
    obtain ⟨y, hy, hyr⟩ := spec_imp_exists (rep_copy_spec hx (hsz π hin))
    rw [hy, bind_ok, spec_ok]
    refine ⟨fun q => ?_, ?_⟩
    · simp only [reduceCtorEq, false_iff, not_and, not_not]
      exact fun _ => hin
    · rintro z hz
      cases hz
      exact ⟨hin, hyr⟩

/-- The sets given at the places `πs.take m` hold an outcome but maybe the last. -/
def NonEmptyBefore (R : Place → ARec) (πs : List Place) (m : Nat) : Prop :=
  ∀ j σ, πs[j]? = some σ → j + 1 < m → (R σ).rep.isEmptyB = false

/-- sl-run-9, determinism: **what `reps_in_order` looked up when it ends `Ok`**: the places up to
`m`, the end or the first whose set is empty, are given, every one before the last holding an
outcome. -/
def RIODone (ps : List Place) (R : Place → ARec) (πs : List Place) : Prop :=
  ∃ m ≤ πs.length, (∀ σ ∈ πs.take m, σ ∈ ps) ∧ NonEmptyBefore R πs m ∧
    (m = πs.length ∨ ∃ σ, πs[m - 1]? = some σ ∧ 0 < m ∧ (R σ).rep.isEmptyB = true)

/-- `RIODone` rules out the error of `reps_in_order`. -/
theorem rioDone_not_err {ps : List Place} {R : Place → ARec} {πs : List Place}
    (hD : RIODone ps R πs) {d : Nat} {σ : Place} (hd : πs[d]? = some σ) (hσ : σ ∉ ps)
    (hpre : ∀ σ' ∈ πs.take d, σ' ∈ ps ∧ (R σ').rep.isEmptyB = false) : False := by
  obtain ⟨m, hm, hin, -, hlast⟩ := hD
  have hdl : d < πs.length := (List.getElem?_eq_some_iff.mp hd).1
  by_cases hdm : d < m
  · exact hσ (hin σ (List.mem_iff_getElem?.mpr ⟨d, by
      rw [List.getElem?_take]; simp only [hdm, ↓reduceIte]; exact hd⟩))
  · rcases hlast with h | ⟨σ', hσ', hm0, he⟩
    · omega
    · have hmem : σ' ∈ πs.take d := List.mem_iff_getElem?.mpr ⟨m - 1, by
        rw [List.getElem?_take]; simp only [show m - 1 < d by omega, ↓reduceIte]; exact hσ'⟩
      have := (hpre σ' hmem).2
      rw [he] at this
      cases this

/-- **`reps_in_order`**: the copies of the reps of the places `πs` in order, up to and with the
first empty one; `Err` with the first that is not given, every place before it given with a set
that holds an outcome. -/
theorem reps_in_order_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {ps : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap look.reps ps R) (hsz : ∀ ρ ∈ ps, (R ρ).rep.size + 2 ≤ Usize.max)
    {v : Slice eval.outcome.Place} {πs : List Place}
    (hv : List.Forall₂ (PlaceRep nodes heap) v.val πs) :
    eval.query.astep.lists.reps_in_order look v ⦃ r =>
      (∀ q, r = .Err q → ∃ d σ, πs[d]? = some σ ∧ PlaceRep nodes heap q σ ∧ σ ∉ ps ∧
        ∀ σ' ∈ πs.take d, σ' ∈ ps ∧ (R σ').rep.isEmptyB = false) ∧
      ∀ xs, r = .Ok xs → ∃ m ≤ πs.length, (∀ σ ∈ πs.take m, σ ∈ ps) ∧
        List.Forall₂ (RepRep nodes heap) xs.val ((πs.take m).map fun σ => (R σ).rep) ∧
        NonEmptyBefore R πs m ∧
        (m = πs.length ∨ ∃ σ, πs[m - 1]? = some σ ∧ 0 < m ∧ (R σ).rep.isEmptyB = true) ⦄ := by
  unfold eval.query.astep.lists.reps_in_order eval.query.astep.lists.reps_in_order_loop
  have hlen := hv.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.query.table.Rep × Bool × Usize =>
      πs.length + 1 - x.2.2.val - (if x.2.1 then 1 else 0))
    (inv := fun x => x.2.2.val ≤ πs.length ∧ (∀ σ ∈ πs.take x.2.2.val, σ ∈ ps) ∧
      List.Forall₂ (RepRep nodes heap) x.1.val ((πs.take x.2.2.val).map fun σ => (R σ).rep) ∧
      NonEmptyBefore R πs x.2.2.val ∧
      (x.2.1 = true ↔ ∃ σ, πs[x.2.2.val - 1]? = some σ ∧ 0 < x.2.2.val ∧
        (R σ).rep.isEmptyB = true))
  · rintro ⟨out, em, k⟩ ⟨hk, hin, hout, hne, hem⟩
    simp only at hk hin hout hne hem ⊢
    unfold eval.query.astep.lists.reps_in_order_loop.body
    cases em with
    | true =>
      simp only [↓reduceIte, spec_ok]
      refine ⟨fun q hq => (by cases hq), fun xs hxs => ?_⟩
      cases hxs
      exact ⟨k.val, hk, hin, hout, hne, Or.inr (hem.mp rfl)⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : k < Slice.len v
    · have hlt' : k.val < πs.length := by rw [← hlen]; scalar_tac
      obtain ⟨σ, hσ⟩ : ∃ σ, πs[k.val]? = some σ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpv, hpσ⟩ := Lists.forall₂_getElem?_right hv hσ
      simp only [hlt, ↓reduceIte]
      rw [show Slice.index_usize v k = ok p by simp [Slice.index_usize, hpv], bind_ok]
      obtain ⟨r1, hr1, herr, hok⟩ := spec_imp_exists
        (rep_copy_lists_spec (look := { ctx := look.ctx, reps := look.reps, limit := look.limit })
          hn hw h hsz hpσ)
      rw [hr1, bind_ok]
      have hnek : ∀ σ' ∈ πs.take k.val, σ' ∈ ps ∧ (R σ').rep.isEmptyB = false := by
        intro σ' h'
        refine ⟨hin σ' h', ?_⟩
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h'
        have hjk : j < k.val := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          simp only [List.length_take] at this
          omega
        rw [List.getElem?_take, ite_eq_left hjk] at hj
        by_cases hlast : j + 1 < k.val
        · exact hne j σ' hj hlast
        · have hj' : j = k.val - 1 := by omega
          cases hb : (R σ').rep.isEmptyB
          · rfl
          · have := hem.mpr ⟨σ', by rw [← hj']; exact hj, by omega, hb⟩
            cases this
      cases r1 with
      | Err q =>
        obtain ⟨rfl, hq⟩ := (herr q).mp rfl
        simp only [branch_err', bind_ok, from_residual_err', spec_ok]
        refine ⟨fun q' hq' => ?_, fun xs hxs => by cases hxs⟩
        cases hq'
        exact ⟨k.val, σ, hσ, hpσ, hq, hnek⟩
      | Ok x =>
        obtain ⟨hσin, hx⟩ := hok x rfl
        simp only [branch_ok', bind_ok]
        obtain ⟨b, hbe, hb⟩ := spec_imp_exists (rep_is_empty_spec hx)
        rw [hbe, bind_ok]
        rw [isEmptyB_of hb]
        have hol : out.val.length < Usize.max := by
          have h1 := hout.length_eq
          simp only [List.length_map, List.length_take] at h1
          have : v.val.length ≤ Usize.max := by scalar_tac
          omega
        obtain ⟨out1, hpe, hout1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out x hol)
        rw [hpe, bind_ok]
        step as ⟨k1, hk1⟩
        have htk : πs.take (k.val + 1) = πs.take k.val ++ [σ] := take_succ_of hσ
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hk1, htk]
          intro σ' h'
          rcases List.mem_append.mp h' with h' | h'
          · exact hin σ' h'
          · rw [List.mem_singleton.mp h']; exact hσin
        · rw [hk1, htk, hout1, List.map_append]
          exact List.rel_append hout (.cons hx .nil)
        · intro j σ' hj hjk
          rw [hk1] at hjk
          have hj' : j < k.val := by omega
          have hm : σ' ∈ πs.take k.val := List.mem_iff_getElem?.mpr ⟨j, by
            rw [List.getElem?_take, ite_eq_left hj']; exact hj⟩
          exact (hnek σ' hm).2
        · rw [hk1]
          simp only [Nat.add_sub_cancel]
          constructor
          · intro hb'
            exact ⟨σ, hσ, by omega, hb'⟩
          · rintro ⟨σ', hσ', -, hb'⟩
            rw [hσ] at hσ'
            cases hσ'
            exact hb'
        · rw [hk1]
          cases hb' : (R σ).rep.isEmptyB <;> simp <;> omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin' : k.val = πs.length := by have := hk; scalar_tac
      refine ⟨fun q hq => (by cases hq), fun xs hxs => ?_⟩
      cases hxs
      exact ⟨k.val, hk, hin, hout, hne, Or.inl hin'⟩
  · refine ⟨by simp, by simp, by simp [alloc.vec.Vec.new], fun j σ _ hj => by simp at hj, ?_⟩
    simp

end Lemma.Link.QueryLists
