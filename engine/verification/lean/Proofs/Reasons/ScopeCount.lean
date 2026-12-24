module
public import Proofs.Reasons.ScopeAdd
public import Proofs.Reasons.ScopeSpec

/-! The reasons of a spot are no more than six at each path of the evidence: a list of distinct
reasons of an expression with the evidence `a` is no longer than six times the nodes of `a`. -/

@[expose] public section

open Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- The parts of the evidence. -/
def annKids (a : Ann) : List Ann := a.parts

theorem weigh_annKids : Weigh annKids annSize where
  pos a := annSize_pos a
  kids a := by
    simp only [annKids, annSize_eq a]
    omega

/-- A walk of the evidence alone has a queue that holds every path of it, each once. -/
theorem exists_final {N : Type} (K : N → List N) (w : N → Nat) (hw : Weigh K w) (root : N) :
    ∃ L, BInv K w root L L.length := by
  have key : ∀ (m : Nat) (L : List (N × List Nat)) (next : Nat), BInv K w root L next →
      w root - next ≤ m → ∃ L', BInv K w root L' L'.length := by
    intro m
    induction m with
    | zero =>
      intro L next h hm
      by_cases hl : next < L.length
      · have hs := h.size
        have hd : L.drop next = (L.drop next).take 1 ++ (L.drop next).drop 1 := by simp
        have hne : (L.drop next) ≠ [] := by
          intro h0; have := List.drop_eq_nil_iff.mp h0; omega
        obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hne
        rw [hys] at hs
        simp only [List.map_cons, List.sum_cons] at hs
        have := hw.pos y.1
        omega
      · exact ⟨L, by have h1 := h.le; have e : next = L.length := (by omega); rw [e] at h; exact h⟩
    | succ m ih =>
      intro L next h hm
      by_cases hl : next < L.length
      · obtain ⟨it, hit⟩ : ∃ it, L[next]? = some it := ⟨L[next], List.getElem?_eq_getElem hl⟩
        have h' := h.step hw hit
        refine ih _ _ h' ?_
        have hs := h.size
        have hdrop : L.drop next = it :: L.drop (next + 1) := by
          rw [List.drop_eq_getElem_cons hl]
          have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
          rw [this]
        rw [hdrop] at hs
        simp only [List.map_cons, List.sum_cons] at hs
        have := hw.pos it.1
        omega
      · exact ⟨L, by have h1 := h.le; have e : next = L.length := (by omega); rw [e] at h; exact h⟩
  exact key _ _ _ (BInv.init K w root) le_rfl


/-- A path of the walk of the evidence and the expression is a path of the evidence. -/
theorem follow_annKids :
    ∀ (ns : List Nat) (n x : Nd), follow kidsB ns n = some x →
      follow annKids ns n.2.1 = some x.2.1
  | [], n, x, h => by cases h; rfl
  | i :: ns, n, x, h => by
    simp only [follow] at h
    cases hk : (kidsB n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      obtain ⟨e, a, b⟩ := n
      obtain ⟨p, pa, c⟩ := k
      obtain ⟨-, h2, -⟩ := (kidsB_getElem? e a b i p pa c).mp hk
      have := follow_annKids ns (p, pa, c) x h
      simp only [follow, annKids, h2, Option.bind_some]
      exact this

/-- No more distinct paths than the nodes of the evidence. -/
theorem paths_le (a : Ann) (qs : List (List Nat)) (hnd : qs.Nodup)
    (hq : ∀ q ∈ qs, (follow annKids q a).isSome) : qs.length ≤ annSize a := by
  obtain ⟨L, hI⟩ := exists_final annKids annSize weigh_annKids a
  have hfin := hI.final
  have hsub : qs ⊆ L.map Prod.snd := by
    intro q hqq
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hq q hqq)
    exact List.mem_map.mpr ⟨(y, q), (hfin.1 y q).mp hy, rfl⟩
  have hLnd : (L.map Prod.snd).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hfin.2
  have := (List.subperm_of_subset hnd hsub).length_le
  have h2 := hI.final_length
  simp only [List.length_map] at this
  omega

def tg : Reason → Nat
  | .annotationShape _ => 0
  | .unresolvedName _ => 1
  | .unknownDefinition _ => 2
  | .duplicateArgument _ => 3
  | .argumentNotGiven _ => 4
  | .applicationOpen _ => 5
  | _ => 0

def pth : Reason → List Nat
  | .annotationShape ns => ns
  | .unresolvedName ns => ns
  | .unknownDefinition ns => ns
  | .duplicateArgument ns => ns
  | .argumentNotGiven ns => ns
  | .applicationOpen ns => ns
  | _ => []

theorem path_reason_inj {c c' : Reason} (h : IsPathReason c) (h' : IsPathReason c')
    (ht : tg c = tg c') (hp : pth c = pth c') : c = c' := by
  cases c <;> simp only [IsPathReason] at h <;> cases c' <;> simp only [IsPathReason] at h' <;>
    simp_all [tg, pth]

/-- The reasons that reports stand for, each once. -/
theorem ScAre.toList {sp : plan.reports.Spot} {new : List plan.reports.Report} {Q : Reason → Prop}
    {R : Reason → Reason → Prop} (irrefl : ∀ c, ¬ R c c) (h : ScAre R sp new Q) :
    ∃ cs : List Reason, cs.Nodup ∧ (∀ c ∈ cs, Q c) ∧ cs.length = new.length := by
  obtain ⟨-, h1, -, h3⟩ := h
  let g : plan.reports.Report → Reason := fun r =>
    if hr : ∃ c, Q c ∧ ReasonRep r.reason c then hr.choose else .cycle
  have hg : ∀ r ∈ new, Q (g r) ∧ ReasonRep r.reason (g r) := by
    intro r hr
    have hex : ∃ c, Q c ∧ ReasonRep r.reason c := by
      obtain ⟨-, -, -, c, hc, hrep⟩ := h1 r hr
      exact ⟨c, hc, hrep⟩
    simp only [g, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine ⟨new.map g, ?_, ?_, by simp⟩
  · have hpw : new.Pairwise (fun r r' => g r ≠ g r') :=
      List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' heq =>
        irrefl (g r) (hrr' (g r) (g r) (hg r hr).2 (heq ▸ (hg r' hr').2))) h3
    exact List.Pairwise.map g (fun a b h => h) hpw
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact (hg r hr).1

/-- The reports are no more than six at each path of the evidence. -/
theorem scAre_length_le {sp : plan.reports.Spot} {new : List plan.reports.Report}
    {Q : Reason → Prop} {R : Reason → Reason → Prop} (irrefl : ∀ c, ¬ R c c)
    (h : ScAre R sp new Q) (a : Ann)
    (hQ : ∀ c, Q c → (follow annKids (pth c) a).isSome) : new.length ≤ 6 * annSize a := by
  obtain ⟨cs, hnd, hcs, hlen⟩ := h.toList irrefl
  have hpath : ∀ c ∈ cs, IsPathReason c := fun c hc => h.1 c (hcs c hc)
  let ps := (cs.map pth).dedup
  have hps : ps.Nodup := List.nodup_dedup _
  have hpsl : ps.length ≤ annSize a := by
    refine paths_le a ps hps (fun q hq => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hq)
    exact hQ c (hcs c hc)
  have hmap : (cs.map (fun c => (tg c, pth c))).Nodup := by
    refine List.Nodup.map_on (fun c hc c' hc' h => ?_) hnd
    simp only [Prod.mk.injEq] at h
    exact path_reason_inj (hpath c hc) (hpath c' hc') h.1 h.2
  have hsub : cs.map (fun c => (tg c, pth c)) ⊆ (List.range 6) ×ˢ ps := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
    refine List.mem_product.mpr ⟨List.mem_range.mpr ?_, List.mem_dedup.mpr (List.mem_map_of_mem hc)⟩
    have := hpath c hc
    cases c <;> simp [IsPathReason] at this <;> simp [tg]
  have := (List.subperm_of_subset hmap hsub).length_le
  simp only [List.length_map, List.length_product, List.length_range] at this
  omega

end Lemma.Link.SC
