module
public import Proofs.Query.RustSearchLeafCount
public import Proofs.Query.RustSearchTotal

/-! A condition can continue the scan only along its false witness. The
other children either stop or forward one read. Keep the concrete memo
through the scan so a repeated condition cannot split a second time. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.AbsStep Lemma.Link.QuerySearch

variable {c : Ctx} {π q : Place} {R : Place → ARec} {gs : List Place}
  {fs : List LFrame} {ws : List Outcome} {Φ : Ir.Frame} {d : Expr}
  {bs : List (Expr × Expr)} {ty : Ty}
  {K : List LFrame → TNode Place Outcome Lbl}

/-- Every further branch in this subtree still needs a read of the
remaining scan. Leaf nodes include hidden reads and empty records. -/
def ScanNeeds (K : List LFrame → TNode Place Outcome Lbl) (fs : List LFrame)
    (needs : Memo → Place → Prop) : Prop :=
  ∀ pre p ys, Reach K pre → ExtOf (nodeEntries [] fs) (Memo.ofEntries (nodeEntries [] pre)) →
    K pre = .branch p ys → needs (Memo.ofEntries (nodeEntries [] pre)) p

theorem choose_needs (total : SearchTotal c ⟨Φ,.choose d bs ty⟩ K [])
    (tree : K = SK c R gs .cond ⟨Φ,.choose d bs ty⟩) :
    ScanNeeds K [] (fun M p => CS M Φ d bs.reverse = .need p) := by
  subst K
  intro pre p ys hr ext branch
  obtain ⟨M,rs,o,ex,step,miss⟩ := stepRes_need (kindOf_branch branch).1 (total pre hr)
  cases step with
  | choose h =>
    have spec := s1_cs_chooses ex h
    cases eq : CS (Memo.ofEntries (nodeEntries [] pre)) Φ d bs.reverse with
    | stuck => rw [eq] at spec; exact spec.elim
    | done rs' o' =>
      rw [eq] at spec
      obtain ⟨rfl,rfl⟩ := spec
      rw [firstMissing_none_iff.mpr (s1_chooses_mem (s1_cs_sound _ _ _ _ _ _ eq))] at miss
      cases miss
    | need r =>
      rw [eq] at spec
      obtain ⟨a,b,rfl,missing,seen⟩ := spec
      rw [firstMissing_eq b seen missing] at miss
      cases miss
      rfl

theorem ScanNeeds.child {P : Memo → Place → Prop} (scan : ScanNeeds K fs P)
    {i : Nat} {y : Outcome} (hi : ws[i]? = some y) :
    ScanNeeds K (fs ++ [⟨q,ws,i⟩]) P := by
  intro pre p ys hr ext
  rw [nodeEntries_snoc [] fs hi] at ext
  exact scan pre p ys hr (fun r v h => ext r v (ofEntries_append_some h))

theorem scan_selected {n : Nat}
    (width : ∀ ys pre, K pre = .branch q ys → ys.length ≤ n)
    (scan : ScanNeeds K fs (fun M p => p = q ∧ M q = none))
    (hr : Reach K fs) (h : Nat) : tsize K fs h ≤ 1 + n := by
  cases h with
  | zero => simp [tsize]
  | succ h =>
    cases hk : K fs with
    | leaf => simp [tsize,hk]
    | branch p ys =>
      obtain ⟨rfl,miss⟩ := scan fs p ys hr (fun _ _ h => h) hk
      have leaf (i : Nat) (hi : i < ys.length) :
          (K (fs ++ [⟨p,ys,i⟩])).IsLeaf := by
        cases br : K (fs ++ [⟨p,ys,i⟩]) with
        | leaf => trivial
        | branch r zs =>
          have get := List.getElem?_eq_getElem hi
          obtain ⟨_,bad⟩ := scan.child (q := p) get _ _ _ (reach_snoc hr hk hi) (fun _ _ h => h) br
          rw [nodeEntries_snoc [] fs get,ofEntries_snoc_new (e := ⟨p,ys[i],[]⟩) miss] at bad
          cases bad
      rw [tsize_branch hk,sumBelow_congr (g' := fun _ => 1) (fun i hi => tsize_leaf (leaf i hi) h)]
      exact Nat.add_le_add_left ((sumBelow_le_mul (B := 1) (fun _ => le_rfl) _).trans
        (by simpa using width ys fs hk)) _

/-- If the record is already in the memo, inspect it without spending
another node. A violation ends the rule before the value is demanded. -/
theorem scan_known {x y : Expr} {z : Outcome} {n b : Nat}
    (scan : ScanNeeds K fs (fun M p => CS M Φ d ((x,y)::bs) = .need p))
    (hr : Reach K fs) (get : Memo.ofEntries (nodeEntries [] fs) ⟨Φ,x⟩ = some z)
    (width : ∀ ys pre, K pre = .branch ⟨Φ,y⟩ ys → ys.length ≤ n)
    (tail : ScanNeeds K fs (fun M p => CS M Φ d bs = .need p) →
      ∀ h, tsize K fs h ≤ b) (h : Nat) :
    tsize K fs h ≤ if z = .val (.bool true) then 1 + n else
      if z = .val (.bool false) then b else 1 := by
  split
  · rename_i eq
    subst z
    apply scan_selected width _ hr
    intro pre p ys reach ext br
    have cs := scan pre p ys reach ext br
    cases val : Memo.ofEntries (nodeEntries [] pre) ⟨Φ,y⟩ <;>
      simp [CS,ext _ _ get,val] at cs
    exact ⟨cs.symm,rfl⟩
  rename_i nt
  split
  · rename_i eq
    subst z
    apply tail _ h
    intro pre p ys reach ext br
    have cs := scan pre p ys reach ext br
    cases rest : CS (Memo.ofEntries (nodeEntries [] pre)) Φ d bs <;>
      simp [CS,ext _ _ get,rest] at cs ⊢
    exact cs
  rename_i nf
  have leaf : (K fs).IsLeaf := by
    cases hk : K fs with
    | leaf => trivial
    | branch q ws =>
      have cs := scan fs q ws hr (fun _ _ h => h) hk
      by_cases bad : z.NoValue <;> simp [CS,get,nt,nf,bad] at cs
  exact (tsize_leaf leaf h).le

/-- A nonempty condition record has one choice or exactly the three
witnesses of a changing boolean. In particular there is one false child
at most, even if the same place is tested later in the scan. -/
def CondChoices (ys : List Outcome) : Prop :=
  (∃ o, ys = [o]) ∨ ∃ o, o.NoValue ∧ ys = [o,.val (.bool true),.val (.bool false)]

theorem choose_subtree (v : Nat → Nat)
    (base : ∀ ys pre, K pre = .branch ⟨Φ,d⟩ ys → ys.length ≤ 3 + v 0)
    (body : ∀ i b, bs[i]? = some b → ∀ ys pre, K pre = .branch ⟨Φ,b.2⟩ ys →
      ys.length ≤ 3 + v (2*i+2))
    (cond : ∀ b ∈ bs, ∀ ys pre, K pre = .branch ⟨Φ,b.1⟩ ys → CondChoices ys)
    (scan : ScanNeeds K fs (fun M p => CS M Φ d bs.reverse = .need p))
    (hr : Reach K fs) (h : Nat) :
    tsize K fs h ≤ 2 * (((List.range bs.length).map fun i => 4 + v (2*i+2)).sum + 3 + v 0) := by
  induction bs using List.reverseRecOn generalizing fs h with
  | nil =>
    apply LE.le.trans (scan_selected base ?_ hr h)
    · simp; omega
    intro pre p ys reach ext br
    have cs := scan pre p ys reach ext br
    cases val : Memo.ofEntries (nodeEntries [] pre) ⟨Φ,d⟩ <;> simp [CS,val] at cs
    exact ⟨cs.symm,rfl⟩
  | append_singleton bs b ih =>
    obtain ⟨x,y⟩ := b
    have width := body bs.length (x,y) (by simp)
    have prev {frames : List LFrame} := ih (fs := frames) (fun i a ha => body i a (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).choose,ha]))
      (fun a ha => cond a (List.mem_append_left _ ha))
    let budget := ((List.range bs.length).map fun i => 4 + v (2*i+2)).sum
    let n := v (2*bs.length+2)
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at scan
    rw [List.length_append,List.length_singleton,List.range_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton]
    change _ ≤ 2 * (budget + (4+n) + 3 + v 0)
    have known {pre : List LFrame} {z : Outcome} (reach : Reach K pre)
        (sc : ScanNeeds K pre (fun M p => CS M Φ d ((x,y)::bs.reverse) = .need p))
        (get : Memo.ofEntries (nodeEntries [] pre) ⟨Φ,x⟩ = some z) (m : Nat) :
        tsize K pre m ≤ if z = .val (.bool true) then 1 + (3+n) else
          if z = .val (.bool false) then 2 * (budget + 3 + v 0) else 1 :=
      scan_known sc reach get width (fun tail k => prev tail reach k) m
    cases get : Memo.ofEntries (nodeEntries [] fs) ⟨Φ,x⟩ with
    | some z =>
      have bound := known hr scan get h
      split_ifs at bound <;> omega
    | none =>
      cases h with
      | zero => simp [tsize]; omega
      | succ h =>
        cases hk : K fs with
        | leaf => simp [tsize,hk]; omega
        | branch q ys =>
          have cs := scan fs q ys hr (fun _ _ h => h) hk
          simp [CS,get] at cs
          subst q
          have child {i : Nat} {z : Outcome} (hi : ys[i]? = some z) :=
            known (reach_snoc hr hk (List.getElem?_eq_some_iff.mp hi).choose)
              (scan.child hi) (z := z) (by
                rw [nodeEntries_snoc [] fs hi]
                exact ofEntries_snoc_new (e := ⟨⟨Φ,x⟩,z,[]⟩) get) h
          rw [tsize_branch hk]
          rcases cond (x,y) (by simp) ys fs hk with ⟨z,rfl⟩ | ⟨z,bad,rfl⟩
          · have single := child (i := 0) (z := z) rfl
            simp only [List.length_cons,List.length_nil,sumBelow,Nat.zero_add]
            split_ifs at single <;> omega
          have stop := child (i := 0) (z := z) rfl
          have take := child (i := 1) (z := .val (.bool true)) rfl
          have next := child (i := 2) (z := .val (.bool false)) rfl
          simp only [List.length_cons,List.length_nil,sumBelow,Nat.zero_add,bad (.bool true),bad (.bool false),Nat.reduceAdd,
            ↓reduceIte,Outcome.val.injEq,Value.bool.injEq,Bool.false_eq_true] at stop take next ⊢
          omega

end Lemma.Link.QueryTop
