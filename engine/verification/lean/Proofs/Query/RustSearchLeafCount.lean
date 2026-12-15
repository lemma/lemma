module

public import Proofs.Query.RustSearchLeavesF

@[expose] public section

namespace Lemma.Link.QuerySearch

open Lemma.Ir Lemma.Ir.AbsStep Classical

/-- Leaves of the same depth-limited tree used by `tsize`. -/
def leafCount (K : List LFrame → TNode Place Outcome Lbl) (fs : List LFrame) : Nat → Nat
  | 0 => 1
  | h + 1 =>
    match K fs with
    | .leaf _ => 1
    | .branch q ws => sumBelow (fun i => leafCount K (fs ++ [⟨q, ws, i⟩]) h) ws.length

theorem leafCount_leaf {K : List LFrame → TNode Place Outcome Lbl} {fs : List LFrame}
    (hl : (K fs).IsLeaf) (h : Nat) : leafCount K fs h = 1 := by
  cases h with
  | zero => rfl
  | succ h => cases hk : K fs <;> simp_all [leafCount, TNode.IsLeaf]

theorem sumBelow_bound_add {f g : Nat → Nat} (k : Nat) :
    ∀ n, (∀ i < n, f i ≤ g i + k) → sumBelow f n ≤ sumBelow g n + n * k
  | 0, _ => by simp [sumBelow]
  | n + 1, hh => by
    have := sumBelow_bound_add k n (fun i hi => hh i (by omega))
    have := hh n (by omega)
    simp only [sumBelow, Nat.succ_mul]
    omega

/-- A tree whose grandchildren are leaves has at most one internal root and one
internal node for each of the root's witnesses. -/
theorem tsize_two_reads {K : List LFrame → TNode Place Outcome Lbl} {q : Place}
    {ws : List Outcome} (hb : K [] = .branch q ws)
    (hgrand : ∀ i < ws.length, ∀ q' ws',
      K [⟨q, ws, i⟩] = .branch q' ws' → ∀ j < ws'.length,
        (K [⟨q, ws, i⟩, ⟨q', ws', j⟩]).IsLeaf) (h : Nat) :
    tsize K [] h ≤ leafCount K [] h + 1 + ws.length := by
  cases h with
  | zero => change 1 ≤ 2 + ws.length; omega
  | succ h =>
    rw [tsize_branch hb]
    simp only [leafCount, hb, List.nil_append]
    have hc (i : Nat) (hi : i < ws.length) :
        tsize K [⟨q, ws, i⟩] h ≤ leafCount K [⟨q, ws, i⟩] h + 1 := by
      cases h with
      | zero => simp [tsize, leafCount]
      | succ d =>
        cases hk : K [⟨q, ws, i⟩] with
        | leaf v => simp [tsize, leafCount, hk]
        | branch q' ws' =>
          simp only [tsize, leafCount, hk]
          rw [sumBelow_congr (g' := fun j => leafCount K
            ([⟨q, ws, i⟩] ++ [⟨q', ws', j⟩]) d) (fun j hj => by
              have hl := hgrand i hi q' ws' hk j hj
              exact (tsize_leaf hl d).trans (leafCount_leaf hl d).symm)]
          omega
    have hs := sumBelow_bound_add 1 ws.length hc
    simp only [Nat.mul_one] at hs
    omega

/-- A branch asks for a member of the reads of any total extension of its memo. -/
theorem need_read_of_extension {c : Ctx} {π : Place} {es : List Entry} {M : Memo}
    {rs : List Place} {o : Outcome} {q : Place} (he : ExtOf es M) (hs : Step c M π rs o)
    (ho : o.DimBounded) (hn : stepRes c π es = .need q) :
    q ∈ rs ∧ Memo.ofEntries es q = none := by
  have hh := stepRes_of he hs ⟨M, rs, o, he, hs, ho⟩
  cases hm : firstMissing (Memo.ofEntries es) rs with
  | none => rw [hh.1 hm] at hn; cases hn
  | some p =>
    rw [hh.2 p hm] at hn
    cases hn
    exact firstMissing_some hm

/-- The first witness exhausts the reads of a single-read rule. -/
theorem single_read_children {c : Ctx} {π : Place} {R : Place → ARec}
    {gs : List Place} {m : Mode} (ht : SearchTotal c π (SK c R gs m π) [])
    (hlen : ∀ M rs o, Step c M π rs o → rs.length ≤ 1) {q : Place} {ws : List Outcome}
    (hk : SK c R gs m π [] = .branch q ws) (i : Nat) (hi : i < ws.length) :
    (SK c R gs m π [⟨q, ws, i⟩]).IsLeaf := by
  let K := SK c R gs m π
  change (K [⟨q, ws, i⟩]).IsLeaf
  have hr := reach_snoc (.nil [] : Reach K []) hk hi
  obtain ⟨M, rs, o, he, hs, ho⟩ := ht _ hr
  have he0 : ExtOf (nodeEntries [] []) M := fun x v hv => by
    simp [nodeEntries, Memo.ofEntries] at hv
  have hq := (need_read_of_extension he0 hs ho (kindOf_branch hk).1).1
  cases hc : K [⟨q, ws, i⟩] with
  | leaf v => trivial
  | branch p vs =>
    obtain ⟨hp, hm⟩ := need_read_of_extension he hs ho (kindOf_branch hc).1
    have hqp : q ≠ p := by
      rintro rfl
      simp [nodeEntries, chosenE, List.getElem?_eq_getElem hi, Memo.ofEntries] at hm
    have hn : [q, p].Nodup := by simp [hqp]
    have hsub : [q, p] ⊆ rs := by simpa [List.cons_subset] using And.intro hq hp
    have h2 := (hn.subperm hsub).length_le
    have := hlen M rs o hs
    simp at h2
    omega

/-- With at most one read in every step, a branch's children are leaves.
The root is the only possible additional node beyond the leaf count. -/
theorem tsize_single_read {c : Ctx} {π : Place} {R : Place → ARec}
    {gs : List Place} {m : Mode} (ht : SearchTotal c π (SK c R gs m π) [])
    (hlen : ∀ M rs o, Step c M π rs o → rs.length ≤ 1) (h : Nat) :
    tsize (SK c R gs m π) [] h ≤ leafCount (SK c R gs m π) [] h + 1 := by
  let K := SK c R gs m π
  change tsize K [] h ≤ leafCount K [] h + 1
  cases h with
  | zero => change 1 ≤ 1 + 1; decide
  | succ h =>
    cases hk : K [] with
    | leaf v => simp [tsize, leafCount, hk]
    | branch q ws =>
      have child := single_read_children ht hlen hk
      simp only [tsize, leafCount, hk, List.nil_append]
      rw [sumBelow_congr (g' := fun i => leafCount K [⟨q, ws, i⟩] h)
        (fun i hi => (tsize_leaf (child i hi) h).trans (leafCount_leaf (child i hi) h).symm)]
      omega

/-- Three successive branch places would be three distinct reads of a single step.
A project or an end step has at most two. -/
theorem grandchildren_leaf_of_reads {c : Ctx} {π : Place} {R : Place → ARec}
    {ps : List Place} {m : Mode} (ht : SearchTotal c π (SK c R ps m π) [])
    (hlen : ∀ M rs o, Step c M π rs o → rs.length ≤ 2)
    {q : Place} {ws : List Outcome} (hb : SK c R ps m π [] = .branch q ws)
    (i : Nat) (hi : i < ws.length) (p : Place) (vs : List Outcome)
    (hc : SK c R ps m π [⟨q, ws, i⟩] = .branch p vs) (j : Nat) (hj : j < vs.length) :
    (SK c R ps m π [⟨q, ws, i⟩, ⟨p, vs, j⟩]).IsLeaf := by
  let K := SK c R ps m π
  let f : LFrame := ⟨q, ws, i⟩
  let g : LFrame := ⟨p, vs, j⟩
  have hr := reach_snoc (reach_snoc (.nil [] : Reach K []) hb hi) hc hj
  obtain ⟨M, rs, o, he, hs, ho⟩ := ht [f, g] hr
  have e1 : nodeEntries [] [f] = [⟨q, ws[i], []⟩] := by
    simp [f, nodeEntries, chosenE, List.getElem?_eq_getElem hi]
  have e2 : nodeEntries [] [f, g] = [⟨q, ws[i], []⟩, ⟨p, vs[j], []⟩] := by
    simp [f, g, nodeEntries, chosenE, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  have he1 : ExtOf (nodeEntries [] [f]) M := by
    rw [e1]
    rw [e2] at he
    exact fun x v hv => he x v (ofEntries_append_some (new := [⟨p, vs[j], []⟩]) hv)
  have he0 : ExtOf (nodeEntries [] []) M := fun x v hv => by simp [nodeEntries, Memo.ofEntries] at hv
  obtain ⟨hq, -⟩ := need_read_of_extension he0 hs ho (kindOf_branch hb).1
  obtain ⟨hp, hpm⟩ := need_read_of_extension he1 hs ho (kindOf_branch hc).1
  have hqp : q ≠ p := by
    rintro rfl
    simp [e1, Memo.ofEntries] at hpm
  change (K [f, g]).IsLeaf
  cases hk : K [f, g] with
  | leaf => trivial
  | branch r us =>
    obtain ⟨hr', hrm⟩ := need_read_of_extension he hs ho (kindOf_branch hk).1
    have hqr : q ≠ r := by
      rintro rfl
      simp [e2, Memo.ofEntries] at hrm
    have hpr : p ≠ r := by
      rintro rfl
      simp [e2, Memo.ofEntries, hqp] at hrm
    have hd : [q, p, r].Nodup := by simp [hqp, hqr, hpr]
    have hsub : [q, p, r] ⊆ rs := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hq
      · exact hp
      · exact hr'
    have h3 := (hd.subperm hsub).length_le
    have := hlen M rs o hs
    simp at h3
    omega

end Lemma.Link.QuerySearch
