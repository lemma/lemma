module
public import Proofs.Plan.AcyclicBfs

/-! `Decide.acyclic`: `acyclic` of `core/src/plan/scope.rs` decides `Program.Acyclic`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The loop over the definitions that the search starts from. -/
theorem ac_start_loop {n : Nat} {S : Nat → List Nat}
    (successors : alloc.vec.Vec (alloc.vec.Vec Usize)) (hs : successors.val.length = n)
    (hSucc : ∀ d, d < n → ∃ w, successors.val[d]? = some w ∧ w.val.map (·.val) = S d)
    (hSn : ∀ d, d < n → ∀ y ∈ S d, y < n) (nn : Usize) (hnn : nn.val = n) :
    plan.scope.acyclic_loop2 nn successors 0#usize ⦃ r =>
      r = true ↔ ∀ j, j < n → ¬ Relation.TransGen (fun a b => b ∈ S a) j j ⦄ := by
  unfold plan.scope.acyclic_loop2
  have h := scopeA_all_loop (n := n)
    (P := fun s => ¬ Relation.TransGen (fun a b => b ∈ S a) s s)
    (plan.scope.acyclic_loop2.body nn successors) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    simp
  · intro i hi
    unfold plan.scope.acyclic_loop2.body
    have hlt : i < nn := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hseen0 := ac_seen_loop nn (alloc.vec.Vec.new Bool) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
    step with hseen0 as ⟨seen, hseen⟩
    have hsl : (alloc.vec.Vec.deref successors).val.length = n := by
      rw [scopeA_deref_val]; exact hs
    have hsucc' : ∀ d, d < n → ∃ w, (alloc.vec.Vec.deref successors).val[d]? = some w ∧
        w.val.map (·.val) = S d := by
      intro d hd; rw [scopeA_deref_val]; exact hSucc d hd
    have hstart : i.val < n := hi
    have hinv0 : AcInv n seen (alloc.vec.Vec.new Usize) := by
      refine ⟨by simp [hseen, hnn], by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], ?_⟩
      intro y hy
      simp [hseen, hnn, hy, alloc.vec.Vec.new]
    have hvisit := ac_visit_loop (S := S) (alloc.vec.Vec.deref successors) hsl hsucc' hSn i hstart
      (alloc.vec.Vec.new Usize) seen (alloc.vec.Vec.new Usize) 0#usize (by simp) hinv0 (by simp)
      (by simp) (List.prefix_refl _)
    unfold plan.scope.visit_successors
    step with hvisit as ⟨seen1, stack, hi1, hv1, hv2, hv3⟩
    have hbfs := ac_bfs_loop (S := S) successors hs hSucc hSn i seen1 stack 0#usize (by simp) hi1
      hv1 (fun y hy => by
        rcases hv2 y hy with h | h
        · simp [alloc.vec.Vec.new] at h
        · exact Relation.TransGen.single h)
      (fun i' hi' => by simp at hi')
    step with hbfs as ⟨seen2, hl2, hseen2⟩
    have hstart2 : i.val < seen2.val.length := by omega
    obtain ⟨b, hb⟩ : ∃ b, seen2.val[i.val]? = some b := ⟨_, List.getElem?_eq_getElem hstart2⟩
    rw [vec_idx i hb]
    simp only [bind_ok]
    cases b with
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨trivial, fun h => h ((hseen2 i.val hstart).mp hb)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1'⟩
      refine ⟨hi1', fun h => ?_⟩
      have := (hseen2 i.val hstart).mpr h
      rw [hb] at this
      cases this
  · intro i hi
    unfold plan.scope.acyclic_loop2.body
    have : ¬ i < nn := by scalar_tac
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

theorem ac_forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {y : β} (hy : y ∈ m) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxr⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxr⟩

theorem ac_forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {x : α} (hx : x ∈ l) : ∃ y ∈ m, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hyr⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hyr⟩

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
    obtain ⟨x, hx, hrep⟩ := ac_forall₂_mem_left happs happ
    exact ⟨x, hx, by rw [← hrep.1.1]; exact hd, hrep.2.1.1.symm⟩
  have hR : ∀ a b, P.Applies A a b → a < n ∧ (b < n → b ∈ acSucc apps.val n a) := by
    rintro a b ⟨x, hx, rfl, rfl⟩
    refine ⟨by rw [hn]; exact ac_app_def_lt hx, fun hb => ?_⟩
    obtain ⟨app, happ, hrep⟩ := ac_forall₂_mem_right happs hx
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
    obtain ⟨x, hx, hrep⟩ := ac_forall₂_mem_left happs ha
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
    have h0 := ac_loop0 (alloc.vec.Vec.len rp.definitions)
      (alloc.vec.Vec.new (alloc.vec.Vec Usize)) 0#usize (by simp) (by simp) (by simp)
    step with h0 as ⟨succ0, hl0, he0⟩
    have hrep0 : AcSuccRep (alloc.vec.Vec.len rp.definitions).val
        (acSucc (apps.val.take (0#usize).val) (alloc.vec.Vec.len rp.definitions).val) succ0 := by
      refine ⟨hl0, fun d hd => ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, succ0.val[d]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨w, hw, by simp [he0 w (List.mem_of_getElem? hw), acSucc]⟩
    have h1 := ac_loop1 apps (alloc.vec.Vec.len rp.definitions) hdef succ0 0#usize (by simp) hrep0
    step with h1 as ⟨succ1, hrep1⟩
    obtain ⟨hl1, hS1⟩ := hrep1
    rw [hnlen] at hl1 hS1
    have h2 := ac_start_loop (S := acSucc apps.val P.definitions.length) succ1 hl1 hS1 hSn
      (alloc.vec.Vec.len rp.definitions) hnlen
    refine spec_mono h2 ?_
    intro r hr
    rw [hr]
    exact ac_iff apps P.definitions.length rfl happs
  obtain ⟨b, hb, hiff⟩ := scopeA_spec_ex h
  exact ⟨b, hb, hiff⟩

end Lemma.Link
