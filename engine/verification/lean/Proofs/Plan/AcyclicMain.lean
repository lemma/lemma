module
public import Proofs.Plan.AcyclicBfs
public import Proofs.Common
public import Proofs.CommonRust

/-! `Decide.acyclic`: `acyclic` of `engine/src/core/plan/scope.rs` decides `Program.Acyclic`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The loop over the definitions that the search starts from. -/
theorem ac_start_loop {n : Nat} {S : Nat → List Nat}
    (successors : alloc.vec.Vec (alloc.vec.Vec Usize)) (hs : successors.val.length = n)
    (hSucc : ∀ d, d < n → ∃ w, successors.val[d]? = some w ∧ w.val.map (·.val) = S d)
    (hSn : ∀ d, d < n → ∀ y ∈ S d, y < n) :
    plan.scope.acyclic_loop successors 0#usize ⦃ r =>
      r = true ↔ ∀ j, j < n → ¬ Relation.TransGen (fun a b => b ∈ S a) j j ⦄ := by
  unfold plan.scope.acyclic_loop
  have h := scopeA_all_loop (n := n)
    (P := fun s => ¬ Relation.TransGen (fun a b => b ∈ S a) s s)
    (plan.scope.acyclic_loop.body successors) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    simp
  · intro i hi
    unfold plan.scope.acyclic_loop.body
    have hlt : i < alloc.vec.Vec.len successors := by
      have h1 : (alloc.vec.Vec.len successors).val = n := by simpa using hs
      scalar_tac
    simp only [hlt, ↓reduceIte]
    have hsl : (alloc.vec.Vec.deref successors).val.length = n := by
      rw [Lemma.Proofs.deref_val]; exact hs
    have hsucc' : ∀ d, d < n → ∃ w, (alloc.vec.Vec.deref successors).val[d]? = some w ∧
        w.val.map (·.val) = S d := by
      intro d hd; rw [Lemma.Proofs.deref_val]; exact hSucc d hd
    have hr := ac_reached (S := S) (alloc.vec.Vec.deref successors) hsl hsucc' hSn i hi
      (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new Usize)
    step with hr as ⟨seen2,queue,hl2,_,hseen2⟩
    have hstart2 : i.val < seen2.val.length := by omega
    obtain ⟨b, hb⟩ : ∃ b, seen2.val[i.val]? = some b := ⟨_, List.getElem?_eq_getElem hstart2⟩
    rw [vec_idx i hb]
    simp only [bind_ok]
    cases b with
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨trivial, fun h => h ((hseen2 i.val hi).mp hb)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1'⟩
      refine ⟨hi1', fun h => ?_⟩
      have := (hseen2 i.val hi).mpr h
      rw [hb] at this
      cases this
  · intro i hi
    unfold plan.scope.acyclic_loop.body
    have : ¬ i < alloc.vec.Vec.len successors := by
      have : (alloc.vec.Vec.len successors).val = i.val := by simpa [hi] using hs
      scalar_tac
    simp [this]

theorem ac_app_def_lt {P : Program} {A : Annotations}
    {x : Nat × Nat × List (Nat × Expr) × Bool × Ann} (hx : x ∈ P.applications A) :
    x.1 < P.definitions.length := by
  unfold Program.applications at hx
  obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨o, -, ho⟩ := List.mem_filterMap.mp hx
  have h1 : x.1 = q.2 := by
    cases hf : o.1 with
    | apply f n args => rw [hf] at ho; simp at ho; rw [← ho]
    | _ => rw [hf] at ho; simp at ho
  rw [h1]
  have := List.mem_zipIdx_iff_getElem?.mp hq
  exact (List.getElem?_eq_some_iff.mp this).1

/-- The cycles among the first `n` definitions that the search finds are the cycles of the Lean. -/
theorem ac_iff {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (apps : Slice plan.occurrences.Application) (n : Nat)
    (hn : n = P.definitions.length)
    (happs : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A)) :
    (∀ j, j < n → ¬ Relation.TransGen (fun a b => b ∈ acSucc apps.val n a) j j) ↔ P.Acyclic A := by
  have hRn : ∀ a b, b ∈ acSucc apps.val n a → P.Applies A a b := by
    intro a b hb
    simp only [acSucc, List.mem_map, List.mem_filter, decide_eq_true_eq] at hb
    obtain ⟨app, ⟨happ, hd, hlt⟩, rfl⟩ := hb
    obtain ⟨x, hx, hrep⟩ := Lemma.Link.QuerySearch.forall₂_mem_left happs happ
    exact ⟨x, hx, by rw [← hrep.1.1]; exact hd, hrep.2.1.1.symm⟩
  have hR : ∀ a b, P.Applies A a b → a < n ∧ (b < n → b ∈ acSucc apps.val n a) := by
    rintro a b ⟨x, hx, rfl, rfl⟩
    refine ⟨by rw [hn]; exact ac_app_def_lt hx, fun hb => ?_⟩
    obtain ⟨app, happ, hrep⟩ := Lemma.Ir.FFold.forall₂_right_mem happs hx
    simp only [acSucc, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨app, ⟨happ, hrep.1.1, ?_⟩, hrep.2.1.1⟩
    rw [hrep.2.1.1]; exact hb
  have hmono : ∀ x y, Relation.TransGen (P.Applies A) x y → y < n →
      Relation.TransGen (fun a b => b ∈ acSucc apps.val n a) x y := by
    intro x y h
    induction h with
    | single hxy => intro hy; exact Relation.TransGen.single ((hR _ _ hxy).2 hy)
    | @tail b c _ hbc ih =>
      intro hc
      exact Relation.TransGen.tail (ih (hR _ _ hbc).1) ((hR _ _ hbc).2 hc)
  constructor
  · intro H d hd
    have hdn : d < n := by
      obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.mp hd
      exact (hR _ _ hy).1
    exact H d hdn (hmono d d hd hdn)
  · intro H j _ hj
    exact H j (Relation.TransGen.mono (fun a b h => hRn a b h) _ _ hj)

theorem Decide.acyclic_proof : Decide.acyclic := by
  intro rp ra P A apps hin happs
  obtain ⟨⟨hdefs, -, -⟩, -⟩ := hin
  have hnlen : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by
    rw [alloc.vec.Vec.len_val]; exact hdefs.length_eq
  have hdef : ∀ a ∈ apps.val, a.definition.val < (alloc.vec.Vec.len rp.definitions).val := by
    intro a ha
    obtain ⟨x, hx, hrep⟩ := Lemma.Link.QuerySearch.forall₂_mem_left happs ha
    rw [hnlen, hrep.1.1]
    exact ac_app_def_lt hx
  have hSn : ∀ d, d < P.definitions.length → ∀ y ∈ acSucc apps.val P.definitions.length d,
      y < P.definitions.length := by
    intro d _ y hy
    simp only [acSucc, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
    obtain ⟨app, ⟨-, -, hlt⟩, rfl⟩ := hy
    exact hlt
  have h : plan.scope.acyclic rp apps ⦃ r => r = true ↔ P.Acyclic A ⦄ := by
    unfold plan.scope.acyclic
    have hs := ac_successors rp apps (fun a ha => by
      have := hdef a ha; rwa [alloc.vec.Vec.len_val] at this)
    obtain ⟨r,run,succ1,rfl,hrep1⟩ := Lemma.Proofs.spec_imp_exists hs
    simp only [directEdges] at run
    simp only [run,bind_ok,uncurry]
    obtain ⟨hl1, hS1⟩ := hrep1
    have hnl : rp.definitions.val.length = P.definitions.length := hdefs.length_eq
    rw [hnl] at hl1 hS1
    have h2 := ac_start_loop (S := acSucc apps.val P.definitions.length) succ1 hl1 hS1 hSn
    refine spec_mono h2 ?_
    intro r hr
    rw [hr]
    exact ac_iff apps P.definitions.length rfl happs
  obtain ⟨b, hb, hiff⟩ := Lemma.Proofs.spec_imp_exists h
  exact ⟨b, hb, hiff⟩

end Lemma.Link
