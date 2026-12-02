module
public import Proofs.Plan.RankingStep

/-! One step of the walk for a rule that pushes every part of the expression in its own scope: the
push of the parts, the evidence of the parts, the counts and the weights. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_zip_snd_forall {α : Type} {β : Type} (Q : β → Prop) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      ((∀ p ∈ l1.zip l2, Q p.2) ↔ ∀ q ∈ l2, Q q)
  | [], [], _ => by simp
  | a :: u, b :: v, h => by
    have := rk_zip_snd_forall Q u v (by simpa using h)
    simp only [List.zip_cons_cons, List.forall_mem_cons, this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem rk_child_size_le {t u : Ann} (hu : u ∈ t.parts) : u.size + 1 ≤ t.size := by
  have h1 := rkB_size_eq t
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := Ann.size) hu)
  omega

theorem rk_parts_size_le (t : Ann) : (t.parts.map Ann.size).sum + 1 = t.size := by
  have := rkB_size_eq t
  omega

theorem rk_length_le_sum (ts : List Ann) (h : ∀ u ∈ ts, 1 ≤ u.size) :
    ts.length ≤ (ts.map Ann.size).sum := by
  induction ts with
  | nil => simp
  | cons u us ih =>
    have := h u List.mem_cons_self
    have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp; omega

theorem rk_ann_size_pos (u : Ann) : 1 ≤ u.size := by
  have := rkB_size_eq u; omega

/-- The step of a rule that pushes every part of the expression with the scope of the expression
(`parts`, whose evidence `L.a.parts` is below `L.a`): the items it pushes, and the condition `X`
that the rule asks besides. -/
theorem rkNew_t_mem (L : RkI) (es : List Expr) (ts : List Ann) (aps : List Ann) {p : RkI}
    (hp : p ∈ rkNew L es ts aps) : p.t ∈ ts := by
  unfold rkNew at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (List.of_mem_zip (List.of_mem_zip hq).1).2

theorem rk_step_core {P : Program} {A : Annotations} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {item : plan.ranking.Item} {L : RkI}
    (hit : RkItemRep P rp ra item L) {stack : alloc.vec.Vec plan.ranking.Item}
    {r : Bool × alloc.vec.Vec plan.ranking.Item} (X : Prop) (parts : List Usize)
    (hmax : parts.length ≤ Usize.max)
    (hparts : List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val w.val e)
      parts L.e.parts)
    (hlt : ∀ y ∈ parts, y.val < item.expr.val)
    (hr : (r.1 = true ↔ (L.a.parts.length = parts.length ∧ ∀ q ∈ L.a.parts, Ann.Below q L.a) ∧ X) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs L.a.parts ∧
        r.2.val = stack.val ++ (parts.zip refs).map (rkMk item)))
    (hQ : Ranked P A L.Γ L.ops L.e L.a ↔
      (L.a.parts.length = L.e.parts.length ∧ (∀ q ∈ L.a.parts, Ann.Below q L.a)) ∧ X ∧
        ∀ p ∈ L.e.parts.zip L.a.parts, Ranked P A L.Γ L.ops p.1 p.2) :
    RkStep P A rp ra item L stack r := by
  have hlen : parts.length = L.e.parts.length := hparts.length_eq
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hfit, hsz⟩ := hit.2.2.2.2.2
  obtain ⟨htl, -⟩ := rkB_fits_parts hfit
  constructor
  · intro hf hRk
    obtain ⟨⟨hl, hb⟩, hX, -⟩ := hQ.mp hRk
    have := hr1.mpr ⟨⟨by omega, hb⟩, hX⟩
    rw [hf] at this
    exact absurd this (by simp)
  · intro ht
    obtain ⟨⟨hl, hb⟩, hX⟩ := hr1.mp ht
    obtain ⟨refs, hrefs, hstack⟩ := hr2 ht
    have hts := rk_fits_forall₂' hfit hsz
    have hl2 : L.e.parts.length = L.t.parts.length := htl.symm
    have hl3 : L.e.parts.length = L.a.parts.length := by omega
    refine ⟨(parts.zip refs).map (rkMk item), rkNew L L.e.parts L.t.parts L.a.parts, hstack,
      rkNew_rep item L hit hparts _ _ _ hts hrefs, ?_, ?_, ?_, ?_⟩
    · rw [rkNew_map_size L _ _ _ hl2 hl3]
      have := rk_parts_size_le L.t
      omega
    · intro q hq
      obtain ⟨hg, ho⟩ := rkNew_mem L _ _ _ hq
      have hqt := rkNew_t_mem L _ _ _ hq
      have := rk_child_size_le hqt
      rw [hg, ho]
      omega
    · have hrl : refs.length = parts.length := by rw [hrefs.length_eq]; omega
      have hmap : ((parts.zip refs).map (rkMk item)).map (fun q => wt q.expr.val) =
          parts.map (fun w => wt w.val) := by
        simp only [List.map_map]
        have : ((parts.zip refs).map ((fun q : plan.ranking.Item => wt q.expr.val) ∘ rkMk item)) =
            (parts.zip refs).map ((fun w : Usize => wt w.val) ∘ Prod.fst) := by
          apply List.map_congr_left
          intro q _
          rfl
        rw [this, ← List.map_map, List.map_fst_zip (by omega)]
      rw [hmap]
      have := wt_sum_lt item.expr.val (parts.map (·.val)) (by
        intro k hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
        exact hlt y hy) (by simpa using hmax)
      simp [List.map_map, Function.comp_def] at this
      simpa [List.map_map, Function.comp_def] using this
    · rw [hQ]
      have hnew := rkNew_ranked P A L L.e.parts L.t.parts L.a.parts hl2 hl3
      rw [hnew]
      exact ⟨fun h => h.2.2, fun h => ⟨⟨by omega, hb⟩, hX, h⟩⟩

end Lemma.Link
