module
public import Proofs.Steps.GivenShapeInv
public import Proofs.Steps.GivenRequest

/-! The values of a request are a function of their ids (`reqValRep_functional`), and the size of
the value of an id (`szOf`, the `cost` of its value), which the loops over a stack of values
decrease. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir

/-! ## The values of a request are a function of their ids -/

theorem reqFactorRep_functional {heap : eval.heap.Heap} {rf : eval.request.ReqFactor}
    {f g : Key × Nat × Nat × Int} (hf : ReqFactorRep heap rf f) (hg : ReqFactorRep heap rf g) :
    f = g := by
  obtain ⟨f1, f2, f3, f4⟩ := f
  obtain ⟨g1, g2, g3, g4⟩ := g
  obtain ⟨hp, hm, hu, he⟩ := hf
  obtain ⟨hp', hm', hu', he'⟩ := hg
  have e1 := given_pathRep_functional hp hp'
  have e2 : f2 = g2 := hm.1.symm.trans hm'.1
  have e3 : f3 = g3 := hu.1.symm.trans hu'.1
  have e4 : f4 = g4 := he.1.symm.trans he'.1
  subst e1 e2 e3 e4
  rfl

theorem forall₂_functional {α β : Type} {R : α → β → Prop}
    (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l : List α} {x y : List β}, List.Forall₂ R l x → List.Forall₂ R l y → x = y
  | [], _, _, .nil, .nil => rfl
  | _ :: _, _, _, .cons h1 h2, .cons h1' h2' => by
    rw [hR _ _ _ h1 h1', forall₂_functional hR h2 h2']

/-- **A request value of the table is one Lean value**: the parts of a value are earlier values
(`WfRequest`). -/
theorem reqValRep_functional {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    (hwf : ∀ i v, vals[i]? = some v → ∀ j ∈ reqValParts v, j < i) :
    ∀ (i : Nat) {x y : ReqVal}, ReqValRep vals heap i x → ReqValRep vals heap i y → x = y := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x y hx hy
    cases hx with
    | bool h =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      rfl
    | num h hv hq =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      rw [← hq, ← hq']
    | text h hp =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      rw [← hp, ← hp']
    | amount h hv hq hf =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      rw [← hq, ← hq', forall₂_functional (R := ReqFactorRep heap)
        (fun _ _ _ => reqFactorRep_functional) hf hf']
    | ratio h hv hq =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      rw [← hq, ← hq', hu']
    | range h ha hb =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      have hp := hwf i _ h
      simp only [reqValParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hp
      rw [ih _ hp.1 ha ha', ih _ hp.2 hb hb']
    | list h hi =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      have hp := hwf i _ h
      simp only [reqValParts] at hp
      have key : ∀ (l : List Nat), (∀ j ∈ l, j < i) → ∀ {a b : List ReqVal},
          List.Forall₂ (ReqValRep vals heap) l a → List.Forall₂ (ReqValRep vals heap) l b → a = b := by
        intro l hl
        induction l with
        | nil => intro a b ha hb; cases ha; cases hb; rfl
        | cons j l ihl =>
          intro a b ha hb
          cases ha with
          | cons h1 h2 =>
            cases hb with
            | cons h1' h2' =>
              rw [ih j (hl j (by simp)) h1 h1',
                ihl (fun k hk => hl k (by simp [hk])) h2 h2']
      rw [key _ hp hi hi']
    | rows h hn =>
      rcases gs_reqValRep_inv hy h with
          ⟨_, rfl, e⟩ | ⟨_, _, rfl, e, -, hq'⟩ | ⟨_, _, rfl, e, hp'⟩ |
          ⟨_, _, _, _, rfl, e, -, hq', hf'⟩ | ⟨_, _, _, _, rfl, e, -, hq', hu'⟩ |
          ⟨_, _, _, _, rfl, e, ha', hb'⟩ | ⟨_, _, rfl, e, hi'⟩ | ⟨_, _, rfl, e, hn'⟩
      all_goals cases e
      rw [← hn.1, ← hn'.1]

theorem costs_eq (xs : List ReqVal) : ReqVal.costs xs = (xs.map ReqVal.cost).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ReqVal.costs, ih]

theorem cost_pos (x : ReqVal) : 4 ≤ x.cost := by
  cases x <;> simp [ReqVal.cost] <;> omega

/-- The size of the value of an id, when the id stands for one. -/
noncomputable def szOf (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (x : Nat) : Nat :=
  if h : ∃ y, ReqValRep vals heap x y then (Classical.choose h).cost else 0

theorem szOf_eq {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    (hwf : ∀ i v, vals[i]? = some v → ∀ j ∈ reqValParts v, j < i) {x : Nat} {y : ReqVal}
    (h : ReqValRep vals heap x y) : szOf vals heap x = y.cost := by
  have he : ∃ y, ReqValRep vals heap x y := ⟨y, h⟩
  unfold szOf
  rw [dite_eq_left_of_eq_true (eq_true he), reqValRep_functional hwf x (Classical.choose_spec he) h]

theorem szOf_sum {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    (hwf : ∀ i v, vals[i]? = some v → ∀ j ∈ reqValParts v, j < i) :
    ∀ {st : List Usize} {St : List ReqVal},
      List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st St →
      (st.map fun x => szOf vals heap x.val).sum = (St.map ReqVal.cost).sum
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h1 h2 => by
    simp only [List.map_cons, List.sum_cons, szOf_eq hwf h1, szOf_sum hwf h2]

theorem reqValRep_get {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {y : ReqVal} (h : ReqValRep vals heap i y) : ∃ v, vals[i]? = some v := by
  cases h <;> exact ⟨_, by assumption⟩

end Lemma.Link.QueryWorld
