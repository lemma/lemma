module
public import Proofs.Plan.ScopeResolves3
public import Proofs.Plan.OccSize

/-! An expression whose tree has fewer than `2^32` nodes has evidence of its shape with as many
nodes: the premise of the least type (`Decide.leastType`) holds of the expressions that
`resolves` walks. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

theorem exists_list_of_forall {α β : Type _} {R : α → β → Prop} :
    ∀ (l : List α), (∀ i (h : i < l.length), ∃ b, R l[i] b) →
      ∃ bs : List β, bs.length = l.length ∧ ∀ i (h : i < l.length) (h' : i < bs.length),
        R l[i] bs[i]
  | [], _ => ⟨[], rfl, fun i h => absurd h (by simp)⟩
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := h 0 (by simp)
    obtain ⟨bs, hl, hr⟩ := exists_list_of_forall xs (fun i hi => h (i + 1) (by simp; omega))
    refine ⟨b :: bs, by simp [hl], fun i hi hi' => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hr i (by simp at hi; omega) (by simp at hi'; omega)

theorem scopeA_Cnt.exists_ann {e : Expr} {n : Nat} (h : scopeA_Cnt e n) :
    ∃ a : Ann, Ann.Fits a e ∧ a.size = n := by
  induction h with
  | @mk e ns hl h ih =>
    have hzl : (e.parts.zip ns).length = e.parts.length := by simp [hl]
    obtain ⟨bs, hbl, hbr⟩ := exists_list_of_forall (R := fun (q : Expr × Nat) (a : Ann) =>
      Ann.Fits a q.1 ∧ a.size = q.2) (e.parts.zip ns) (fun i hi => by
        have hi1 : i < e.parts.length := by omega
        have hi2 : i < ns.length := by omega
        obtain ⟨a, ha, hs⟩ := ih i hi1 hi2
        exact ⟨a, by simpa using ha, by simpa using hs⟩)
    have hbl' : bs.length = e.parts.length := by omega
    have hget : ∀ i (h1 : i < e.parts.length) (h2 : i < bs.length),
        Ann.Fits bs[i] e.parts[i] ∧ bs[i].size = ns[i]'(by omega) := by
      intro i h1 h2
      have := hbr i (by omega) h2
      simpa using this
    refine ⟨.node 0 0 bs, ?_, ?_⟩
    · refine .node (by simpa [Ann.parts] using hbl') ?_
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zip]
      have hi' : i < bs.length := by simp at hi; omega
      have hi'' : i < e.parts.length := by simp at hi; omega
      exact (hget i hi'' hi').1
    · rw [Lemma.Ir.Typing.Ann.size_node]
      have : bs.map Ann.size = ns := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.getElem_map]
          exact (hget i (by omega) (by simpa using h1)).2
      simp [this]

theorem scopeA_fitE_of_cnt {e : Expr} {n : Nat} (h : scopeA_Cnt e n) (hn : n < nameLimit) :
    ∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit := by
  obtain ⟨a, ha, hs⟩ := h.exists_ann
  exact ⟨a, ha, by omega⟩

theorem scopeA_fitParts {es : List Expr} {ns : List Nat} (h : List.Forall₂ scopeA_Cnt es ns)
    (hn : ∀ n ∈ ns, n < nameLimit) : ∀ e' ∈ es, ∃ a : Ann, Ann.Fits a e' ∧ a.size < nameLimit := by
  induction h with
  | nil => simp
  | cons hc _ ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact scopeA_fitE_of_cnt hc (hn _ List.mem_cons_self)
    · exact ih (fun n hn' => hn n (List.mem_cons_of_mem _ hn')) e' he'

end Lemma.Link
