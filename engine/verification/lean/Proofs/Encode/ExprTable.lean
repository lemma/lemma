module
public import Proofs.Encode.ExprFunCase
public import Proofs.Encode.Table
public import Proofs.Common
public import Proofs.CommonRust

/-! The table of the expressions of a program: every expression of the program, once, with the
parts of an expression before it. It is well formed (`WfExprs`) and represents each of them. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

open Classical in
/-- The expressions of a program, once each, with the parts of an expression before it. -/
theorem exists_exprs (P : Program) (hC : P.Counted) :
    ∃ (es : List Expr) (idx : Expr → ℕ), es.Nodup ∧ es.length < nameLimit ∧
      (∀ e, e ∈ es ↔ P.HasExpr e) ∧ (∀ a ∈ es, ∃ h : idx a < es.length, es[idx a] = a) ∧
      (∀ i (h : i < es.length), idx es[i] = i) ∧ ∀ e ∈ es, ∀ p ∈ e.parts, idx p < idx e := by
  classical
  obtain ⟨_, _, _, _, _, _, _, es0, h0, hl0⟩ := hC
  let S := es0.filter fun e => decide (P.HasExpr e)
  have hS : ∀ a ∈ S, ∀ p ∈ a.parts, p ∈ S := by
    intro a ha p hp
    have ha' : P.HasExpr a := by simpa [S] using (List.mem_filter.mp ha).2
    have hp' := Lemma.Ir.hasExpr_part ha' hp
    exact List.mem_filter.mpr ⟨h0 p hp', by simpa using hp'⟩
  obtain ⟨es, idx, hnd, hlen, hmem, hget, hidx, hord⟩ :=
    exists_table Expr.parts sizeOf Lemma.Ir.parts_sizeOf_lt S hS
  refine ⟨es, idx, hnd, ?_, ?_, hget, hidx, hord⟩
  · calc es.length ≤ S.length := hlen
      _ ≤ es0.length := List.length_filter_le _ _
      _ < nameLimit := hl0
  · intro e
    rw [hmem]
    constructor
    · intro h
      simpa [S] using (List.mem_filter.mp h).2
    · intro h
      exact List.mem_filter.mpr ⟨h0 e h, by simpa using h⟩

open Classical in
/-- The table of the expressions of a program: well formed, it represents each of them, and
each of its nodes represents one of them. -/
theorem exists_exprTable (P : Program) (hN : P.Named) (hC : P.Counted)
    (hw : LabelRoom P.largest) :
    ∃ (nodes : List ir.program.Node) (f : Expr → Usize), nodes.length < nameLimit ∧ WfExprs nodes ∧
      (∀ e, P.HasExpr e → ExprRep nodes (f e).val e) ∧
      ∀ i < nodes.length, ∃ e, ExprRep nodes i e ∧ P.HasExpr e := by
  obtain ⟨es, idx, hnd, hlen, hmem, hget, hix, hord⟩ := exists_exprs P hC
  let f : Expr → Usize := fun p => uz (idx p)
  let nodes : List ir.program.Node := es.map (enc f)
  have hgood : ∀ e ∈ es, Good e := fun e he =>
    ⟨hN.2.2.2 e ((hmem e).mp he), hC.2.2.2.2.2.2.1 e ((hmem e).mp he),
      length_le_max (hC.2.2.2.2.2.2.1 e ((hmem e).mp he)).1⟩
  have hbelow : ∀ e ∈ es, e.Below P.largest := fun e he =>
    (Program.largest_spec hC).2.2 e ((hmem e).mp he)
  have hidx : ∀ p ∈ es, idx p < es.length := fun p hp => (hget p hp).1
  have hfval : ∀ p ∈ es, (f p).val = idx p := fun p hp =>
    uz_val (lt_trans (hidx p hp) hlen)
  have hnode : ∀ i (hi : i < es.length), nodes[i]? = some (enc f es[i]) := by
    intro i hi
    simp [nodes, hi]
  have hord' : ∀ i (hi : i < es.length), ∀ p ∈ es[i].parts, p ∈ es ∧ idx p < i := by
    intro i hi p hp
    have hm : es[i] ∈ es := List.getElem_mem hi
    refine ⟨(hmem p).mpr (Lemma.Ir.hasExpr_part ((hmem _).mp hm) hp), ?_⟩
    have := hord es[i] hm p hp
    rwa [hix i hi] at this
  have hR : ∀ i (hi : i < es.length), ExprRep nodes i es[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      refine rep_case nodes f i es[i] (hgood _ (List.getElem_mem hi)) (hnode i hi) ?_
        (hbelow _ (List.getElem_mem hi)) hw
      intro p hp
      obtain ⟨hpm, hlt⟩ := hord' i hi p hp
      rw [hfval p hpm]
      have h2 := ih (idx p) hlt (hidx p hpm)
      rwa [(hget p hpm).2] at h2
  have hF : ∀ i (hi : i < es.length), ∀ e', ExprRep nodes i e' → e' = es[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi e' hr
      refine fun_case nodes f i es[i] e' (hgood _ (List.getElem_mem hi)) (hnode i hi) ?_ hr
        (hbelow _ (List.getElem_mem hi)) hw
      intro p hp y hy
      obtain ⟨hpm, hlt⟩ := hord' i hi p hp
      rw [hfval p hpm] at hy
      have h2 := ih (idx p) hlt (hidx p hpm) y hy
      rwa [(hget p hpm).2] at h2
  refine ⟨nodes, f, by simpa [nodes] using hlen, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i n hn j hj
    have hi : i < es.length := by
      by_contra hcon
      have : nodes[i]? = none := by simp [nodes]; omega
      rw [this] at hn; exact absurd hn (by simp)
    rw [hnode i hi] at hn
    cases hn
    rw [nodeParts_enc f (hgood _ (List.getElem_mem hi))] at hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    obtain ⟨hpm, hlt⟩ := hord' i hi p hp
    rw [hfval p hpm]
    exact hlt
  · intro i j e hi hj
    obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hi
    obtain ⟨m, hm⟩ := Lemma.Link.ExprRep.node hj
    have hi' : i < es.length := by
      by_contra hcon
      have : nodes[i]? = none := by simp [nodes]; omega
      rw [this] at hn; exact absurd hn (by simp)
    have hj' : j < es.length := by
      by_contra hcon
      have : nodes[j]? = none := by simp [nodes]; omega
      rw [this] at hm; exact absurd hm (by simp)
    have e1 := hF i hi' e hi
    have e2 := hF j hj' e hj
    exact (List.Nodup.getElem_inj_iff hnd).mp (e1.symm.trans e2)
  · intro i n hn
    have hi : i < es.length := by
      by_contra hcon
      have : nodes[i]? = none := by simp [nodes]; omega
      rw [this] at hn; exact absurd hn (by simp)
    rw [hnode i hi] at hn
    cases hn
    have hg := hgood _ (List.getElem_mem hi)
    generalize es[i] = e at hg
    obtain ⟨hn, -, -⟩ := hg
    cases e <;> simp [enc, NodeValid]
    rename_i q
    exact (ratOf_spec (show NumSized _ from hn)).1
  · intro e he
    have hm := (hmem e).mpr he
    rw [hfval e hm]
    have h2 := hR (idx e) (hidx e hm)
    rwa [(hget e hm).2] at h2
  · intro i hi
    have hi' : i < es.length := by simpa [nodes] using hi
    exact ⟨es[i], hR i hi', (hmem _).mp (List.getElem_mem hi')⟩

end Lemma.Link.Encode
