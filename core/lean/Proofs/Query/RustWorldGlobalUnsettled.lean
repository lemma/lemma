module
public import Proofs.Machine.BytesShapeTop
public import Proofs.Machine.History
public import Proofs.Query.SupplySpace
public import Proofs.Query.RustWorldRulesPrem
public import Proofs.Steps.GivenShapeTop
public import Proofs.Steps.GivenPathReadClassify
public import Proofs.Steps.GivenCloseGrow
public import Proofs.Steps.GivenCloseDims
public import Proofs.Steps.GivenCtxRanks
public import Proofs.Steps.GivenCopy
public import Proofs.Memo.Index
public import Proofs.Query.RustCanonBuild

/-! Part C9d of goal 5: `World::unsettled` and `World::unsettled_given` of `world.rs` against
`World.Unsettled`: the units that a request value names (`named`, `ReqVal.Names`), the loop of
`path_pending` over them (`Ctx.PathPending`), and the premise `UnsettledSpec` of C9b. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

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

/-! ## `named`: the units that a request value names -/

/-- An entry of `named` stands for a unit that a value names: its path, measure and unit. -/
def NamedRep (heap : eval.heap.Heap) (e : Usize × Usize × Usize) (f : Key × Nat × Nat × Int) :
    Prop :=
  PathRep heap e.1.val f.1 ∧ NatRep e.2.1 f.2.1 ∧ NatRep e.2.2 f.2.2.1

theorem names_list_iff {items : List ReqVal} {f : Key × Nat × Nat × Int} :
    ReqVal.Names (.list items) f ↔ ∃ x ∈ items, x.Names f := by
  constructor
  · intro h; cases h with | item hx h => exact ⟨_, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact .item hx h

theorem names_range_iff {a b : ReqVal} {f : Key × Nat × Nat × Int} :
    ReqVal.Names (.range a b) f ↔ a.Names f ∨ b.Names f := by
  constructor
  · intro h; cases h with
    | rangeLo h => exact .inl h
    | rangeHi h => exact .inr h
  · rintro (h | h)
    · exact .rangeLo h
    · exact .rangeHi h

theorem names_amount_iff {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {f : Key × Nat × Nat × Int} :
    ReqVal.Names (.amount n fs) f ↔ f ∈ fs := by
  constructor
  · intro h; cases h with | amount hf => exact hf
  · intro h; exact .amount h

theorem costs_eq (xs : List ReqVal) : ReqVal.costs xs = (xs.map ReqVal.cost).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ReqVal.costs, ih]

theorem cost_pos (x : ReqVal) : 4 ≤ x.cost := by
  cases x <;> simp [ReqVal.cost] <;> omega

theorem amount_len_le (n : ℚ) (fs : List (Key × Nat × Nat × Int)) :
    fs.length + 16 ≤ (ReqVal.amount n fs).cost := by
  have key : ∀ l : List (Key × Nat × Nat × Int),
      l.length ≤ (l.map fun f => 8 * (f.1.length + 3)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have := key fs
  simp only [ReqVal.cost]
  omega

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

/-- What the loop of `named` keeps: the values on the stack (`St`), the entries out each a unit
that the value names, every unit it names out or named by a value on the stack, and room. -/
def NamedInv (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (RV : ReqVal)
    (q : alloc.vec.Vec (Usize × Usize × Usize) × alloc.vec.Vec Usize) : Prop :=
  ∃ St : List ReqVal, List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) q.2.val St ∧
    q.1.val.length + (St.map ReqVal.cost).sum ≤ RV.cost ∧
    (∀ e ∈ q.1.val, ∃ f, RV.Names f ∧ NamedRep heap e f) ∧
    (∀ f, RV.Names f → (∃ e ∈ q.1.val, NamedRep heap e f) ∨ ∃ y ∈ St, y.Names f) ∧
    (∀ y ∈ St, ∀ f, y.Names f → RV.Names f)

theorem drop_map_cons {α β : Type} (f : α → β) (l : List α) (j : Nat) (h : j < l.length) :
    f l[j] :: (l.drop (j + 1)).map f = (l.drop j).map f := by
  rw [List.drop_eq_getElem_cons h, List.map_cons]

/-- The loop that copies the factors of an amount. -/
theorem named_factors_spec (fs : alloc.vec.Vec eval.request.ReqFactor)
    (out : alloc.vec.Vec (Usize × Usize × Usize)) (i : Usize) (hi : i.val ≤ fs.val.length)
    (hroom : out.val.length + fs.val.length ≤ Usize.max) :
    eval.query.world.named_loop0_loop0 out fs i ⦃ r =>
      r.val = out.val ++ (fs.val.drop i.val).map fun rf => (rf.path, rf.measure, rf.unit) ⦄ := by
  unfold eval.query.world.named_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (Usize × Usize × Usize) × Usize => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧ q.1.val.length + (fs.val.length - q.2.val) ≤
      out.val.length + (fs.val.length - i.val) ∧
      q.1.val ++ (fs.val.drop q.2.val).map (fun rf => (rf.path, rf.measure, rf.unit)) =
        out.val ++ (fs.val.drop i.val).map fun rf => (rf.path, rf.measure, rf.unit))
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    dsimp only at hj hl he ⊢
    unfold eval.query.world.named_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < fs.val.length := by simpa using hlt
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      step with alloc.vec.Vec.push_spec o _ (by omega) as ⟨o1, ho1⟩
      obtain ⟨j1, hj1e, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      rw [hj1e, bind_ok, spec_ok]
      dsimp only
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [ho1]; simp; omega
      · rw [ho1, hj1', ← he, List.append_assoc, List.singleton_append]
        exact congrArg (o.val ++ ·)
          (drop_map_cons (fun rf => (rf.path, rf.measure, rf.unit)) fs.val j.val hlt')
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hje : j.val = fs.val.length := by
        have : ¬ j.val < fs.val.length := by simpa using hlt
        omega
      rw [← he, hje, List.drop_length]
      simp
  · exact ⟨hi, le_refl _, rfl⟩

/-- The loop that pushes the items of a list, the last first. -/
theorem named_items_spec (items : alloc.vec.Vec Usize) (stack : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ items.val.length) (hroom : stack.val.length + items.val.length ≤ Usize.max) :
    eval.query.world.named_loop0_loop1 stack items i ⦃ r =>
      r.val = stack.val ++ (items.val.take i.val).reverse ⦄ := by
  unfold eval.query.world.named_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => q.2.val)
    (inv := fun q => q.2.val ≤ i.val ∧ q.1.val.length + q.2.val ≤ stack.val.length + i.val ∧
      q.1.val ++ (items.val.take q.2.val).reverse = stack.val ++ (items.val.take i.val).reverse)
  · rintro ⟨s, j⟩ ⟨hj, hl, he⟩
    dsimp only at hj hl he ⊢
    unfold eval.query.world.named_loop0_loop1.body
    by_cases hpos : j > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < j.val := by simpa using hpos
      obtain ⟨j1, hj1e, hj1v⟩ := usize_sub_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj1' : j1.val = j.val - 1 := by simpa using hj1v
      rw [hj1e, bind_ok]
      have hlt : j1.val < items.val.length := by omega
      rw [vec_index_ok (List.getElem?_eq_getElem hlt), bind_ok]
      step with alloc.vec.Vec.push_spec s _ (by omega) as ⟨s1, hs1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hs1]; simp; omega
      · rw [hs1, ← he]
        have hj : j.val = j1.val + 1 := by omega
        rw [hj, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.append_assoc]
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hj0 : j.val = 0 := by
        have : ¬ 0 < j.val := by simpa using hpos
        omega
      rw [← he, hj0]
      simp
  · exact ⟨le_refl _, le_refl _, rfl⟩

theorem reqValRep_get {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {y : ReqVal} (h : ReqValRep vals heap i y) : ∃ v, vals[i]? = some v := by
  cases h <;> exact ⟨_, by assumption⟩

/-- One round of the loop of `named`: the value `y` on top of the stack is replaced by the values
`Z`, and the entries `E` are added. -/
theorem namedInv_step {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {RV : ReqVal}
    {out out' : alloc.vec.Vec (Usize × Usize × Usize)} {st' : alloc.vec.Vec Usize}
    {St0 Z : List ReqVal} {y : ReqVal} {E : List (Usize × Usize × Usize)}
    (hSt' : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st'.val (St0 ++ Z))
    (hout' : out'.val = out.val ++ E)
    (hcost : out.val.length + ((St0 ++ [y]).map ReqVal.cost).sum ≤ RV.cost)
    (hEZ : E.length + (Z.map ReqVal.cost).sum ≤ y.cost)
    (hsound : ∀ e ∈ out.val, ∃ f, RV.Names f ∧ NamedRep heap e f)
    (hcomp : ∀ f, RV.Names f → (∃ e ∈ out.val, NamedRep heap e f) ∨ ∃ y' ∈ St0 ++ [y], y'.Names f)
    (hsub : ∀ y' ∈ St0 ++ [y], ∀ f, y'.Names f → RV.Names f)
    (hE : ∀ e ∈ E, ∃ f, y.Names f ∧ NamedRep heap e f)
    (hY : ∀ f, y.Names f → (∃ e ∈ E, NamedRep heap e f) ∨ ∃ z ∈ Z, z.Names f)
    (hZ : ∀ z ∈ Z, ∀ f, z.Names f → y.Names f) :
    NamedInv vals heap RV (out', st') := by
  have hy : ∀ f, y.Names f → RV.Names f := hsub y (by simp)
  refine ⟨St0 ++ Z, hSt', ?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hcost ⊢
    rw [hout', List.length_append]
    omega
  · intro e he
    rw [hout', List.mem_append] at he
    rcases he with he | he
    · exact hsound e he
    · obtain ⟨f, hf, hr⟩ := hE e he
      exact ⟨f, hy f hf, hr⟩
  · intro f hf
    rcases hcomp f hf with ⟨e, he, hr⟩ | ⟨y', hy', hn⟩
    · exact .inl ⟨e, by rw [hout']; exact List.mem_append_left _ he, hr⟩
    · rw [List.mem_append] at hy'
      rcases hy' with hy' | hy'
      · exact .inr ⟨y', List.mem_append_left _ hy', hn⟩
      · rw [List.mem_singleton] at hy'
        subst hy'
        rcases hY f hn with ⟨e, he, hr⟩ | ⟨z, hz, hzn⟩
        · exact .inl ⟨e, by rw [hout']; exact List.mem_append_right _ he, hr⟩
        · exact .inr ⟨z, List.mem_append_right _ hz, hzn⟩
  · intro z hz f hf
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hsub z (List.mem_append_left _ hz) f hf
    · exact hy f (hZ z hz f hf)

theorem forall₂_reverse {α β : Type} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β}, List.Forall₂ R a b → List.Forall₂ R a.reverse b.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h1 h2 => by
    simp only [List.reverse_cons]
    exact forall₂_append_one (forall₂_reverse h2) h1

theorem forall₂_append' {α β : Type} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β}, List.Forall₂ R a b →
      List.Forall₂ R c d → List.Forall₂ R (a ++ c) (b ++ d)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons h1 h2, h => .cons h1 (forall₂_append' h2 h)

/-- **`named`**: the entries are the units that the value names, each a unit it names. -/
abbrev NamedVector := alloc.vec.Vec (Usize × Usize × Usize)
abbrev NamedState := NamedVector × alloc.vec.Vec Usize

def NamedSpace (n : Nat) (z : NamedState) : Prop :=
  z.1.val.length + 4 * z.2.val.length ≤ n ∧
  Machine.GraphRoom z.1.val.length 24 ∧ Machine.GraphRoom z.2.val.length 8

abbrev NameHistory (ctx : eval.context.Ctx) (n : Nat) :=
  Machine.History (fun z : NamedState => eval.query.world.named_loop0.body ctx.request z.1 z.2)
    (fun z _ => NamedSpace n z)

/-- The stack shrinks on each pop. Its allocation can retain the high water
of any earlier state. The same cost bounds every intermediate push. -/
def NamedWork (ctx : eval.context.Ctx) (rv : Usize) (out : NamedVector) : Prop :=
  ∃ stk n, (alloc.vec.Vec.new Usize).push rv = ok stk ∧ n + 64 ≤ 2^32 ∧
    Machine.GraphRoom out.val.length 24 ∧ NameHistory ctx n (alloc.vec.Vec.new _,stk) out ∧
    Machine.GraphRoom (n / 4) 8

theorem namedRoom {m n width : Nat} (le : m ≤ n) (cost : n + 64 ≤ 2^32)
    (small : width ≤ 24 := by decide) : Machine.GraphRoom m width := by
  apply Machine.graphRoom _ (by omega)
  unfold VecFits isizeMax
  exact (Nat.mul_le_mul (show 2*m+4 ≤ 2*2^32+4 by omega) small).trans (by decide)

theorem namedHistory {ctx : eval.context.Ctx} {vals heap RV z out}
    (cost : ReqVal.cost RV + 64 ≤ 2^32)
    (hist : Machine.History (fun z : NamedState => eval.query.world.named_loop0.body ctx.request z.1 z.2)
      (fun z _ => NamedInv vals heap RV z) z out) :
    NameHistory ctx RV.cost z out ∧ Machine.GraphRoom (RV.cost / 4) 8 := by
  refine ⟨?_,namedRoom (Nat.div_le_self _ _) cost⟩
  have space (s) (h : NamedInv vals heap RV s) : NamedSpace RV.cost s := by
    obtain ⟨xs,rel,bound,-⟩ := h
    have le : 4 * xs.length ≤ (xs.map ReqVal.cost).sum := by
      clear rel bound
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        have := cost_pos x
        omega
    rw [← rel.length_eq] at le
    exact ⟨by omega,namedRoom (by omega) cost,namedRoom (by omega) cost⟩
  induction hist with
  | stop call h => exact .stop call (space _ h)
  | more call h _ ih => exact .more call (space _ h) ih

theorem named_spec (ctx : eval.context.Ctx) {heap : eval.heap.Heap}
    (hwf : WfRequest heap ctx.request) {rv : Usize} {RV : ReqVal}
    (hrv : ReqValRep ctx.request.values.val heap rv.val RV) (hcost : RV.cost + 64 ≤ 2 ^ 32) :
    eval.query.world.named ctx rv ⦃ out => NamedWork ctx rv out ∧
      (∀ e ∈ out.val, ∃ f, RV.Names f ∧ NamedRep heap e f) ∧
      (∀ f, RV.Names f → ∃ e ∈ out.val, NamedRep heap e f) ∧ out.val.length ≤ RV.cost ⦄ := by
  have hw1 := hwf.1
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  set vals := ctx.request.values.val with hvals
  unfold eval.query.world.named
  step with with_call (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) rv (by simp; omega)) as ⟨stk, push, hstk⟩
  unfold eval.query.world.named_loop0
  refine spec_mono (invariantHistory
    (measure := fun q : alloc.vec.Vec (Usize × Usize × Usize) × alloc.vec.Vec Usize =>
      (q.2.val.map fun x => szOf vals heap x.val).sum)
    (inv := NamedInv vals heap RV) (post := fun out : NamedVector =>
      (∀ e ∈ out.val, ∃ f, RV.Names f ∧ NamedRep heap e f) ∧
      (∀ f, RV.Names f → ∃ e ∈ out.val, NamedRep heap e f) ∧ out.val.length ≤ RV.cost)
    _ _ ?_ ?_) ?_
  rotate_left 2
  · rintro out ⟨hist,post⟩
    refine ⟨⟨stk,RV.cost,push,by omega,?_,?_⟩,post⟩
    · exact namedRoom post.2.2 hcost
    · clear post
      exact namedHistory hcost hist
  · rintro ⟨out, st⟩ ⟨St, hSt, hcI, hsound, hcomp, hsub⟩
    dsimp only at hSt hcI hsound hcomp hsub ⊢
    have hm0 : (st.val.map fun x => szOf vals heap x.val).sum = (St.map ReqVal.cost).sum :=
      szOf_sum hw1 hSt
    have hcp : ∀ y ∈ St, 4 ≤ y.cost := fun y _ => cost_pos y
    have hStl : 4 * St.length ≤ (St.map ReqVal.cost).sum := by
      clear hSt hcI hsound hcomp hsub hm0
      induction St with
      | nil => simp
      | cons y St ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := ih (fun z hz => hcp z (by simp [hz]))
        have := hcp y (by simp)
        omega
    have hstl : st.val.length = St.length := hSt.length_eq
    unfold eval.query.world.named_loop0.body
    have hemp : alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) := rfl
    rw [hemp, bind_ok]
    rcases List.eq_nil_or_concat st.val with hnil | ⟨S, x, hSx⟩
    · have h0 : st.length = 0 := by
        show st.val.length = 0
        rw [hnil]; rfl
      simp only [h0, decide_true, ↓reduceIte, spec_ok]
      rw [hnil] at hSt
      cases hSt
      refine ⟨hsound, fun f hf => ?_, by simpa using hcI⟩
      rcases hcomp f hf with h | ⟨y, hy, -⟩
      · exact h
      · cases hy
    · rw [List.concat_eq_append] at hSx
      have h0 : ¬ st.length = 0 := by
        show ¬ st.val.length = 0
        rw [hSx]; simp
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i, hie, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
        (by simp [alloc.vec.Vec.len]; rw [hSx]; simp)
      have hi' : i.val = S.length := by
        simp [alloc.vec.Vec.len] at hiv; rw [hiv, hSx]; simp
      rw [hie, bind_ok]
      have hxi : st.val[i.val]? = some x := by rw [hSx, hi']; simp
      rw [vec_index_ok hxi, bind_ok]
      obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
      rw [hst1, bind_ok]
      have hst1' : st1.val = S := by
        rw [hst1v, hSx, hi', resize_take _ _ _ (by simp)]
        simp
      rw [hSx] at hSt
      obtain ⟨St0, y, rfl, hSt0, hy⟩ := forall₂_snoc hSt
      obtain ⟨v, hv⟩ := reqValRep_get hy
      rw [vec_index_ok hv, bind_ok]
      have hcy := cost_pos y
      have hsum : ((St0 ++ [y]).map ReqVal.cost).sum = (St0.map ReqVal.cost).sum + y.cost := by
        simp
      have hSt0' : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st1.val
          (St0 ++ []) := by rw [hst1', List.append_nil]; exact hSt0
      have hm1 : ∀ (st' : alloc.vec.Vec Usize) (Z : List ReqVal),
          List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st'.val (St0 ++ Z) →
          (Z.map ReqVal.cost).sum < y.cost →
          (st'.val.map fun x => szOf vals heap x.val).sum <
            (st.val.map fun x => szOf vals heap x.val).sum := by
        intro st' Z h hz
        rw [szOf_sum hw1 h, hm0, hsum]
        simp only [List.map_append, List.sum_append]
        omega
      have hnone : ∀ (hn : ∀ f, ¬ y.Names f),
          NamedInv vals heap RV (out, st1) ∧
            (st1.val.map fun x => szOf vals heap x.val).sum <
              (st.val.map fun x => szOf vals heap x.val).sum := by
        intro hn
        refine ⟨namedInv_step (E := []) hSt0' (by simp) hcI (by simp) hsound hcomp hsub
          (by simp) (fun f h => absurd h (hn f)) (by simp), hm1 st1 [] hSt0' (by simp; omega)⟩
      rcases gs_reqValRep_inv hy hv with ⟨b, rfl, rfl⟩ | ⟨q, r, rfl, rfl, -, -⟩ |
        ⟨ps, w, rfl, rfl, -⟩ | ⟨n, fs, r, fv, rfl, rfl, -, -, hf⟩ |
        ⟨n, u, r, ru, rfl, rfl, -, -, -⟩ | ⟨a, b, ia, ib, rfl, rfl, ha, hb⟩ |
        ⟨items, iv, rfl, rfl, hi⟩ | ⟨n, nl, rfl, rfl, -⟩
      · simp only [spec_ok]; exact hnone (fun f h => by cases h)
      · simp only [spec_ok]; exact hnone (fun f h => by cases h)
      · simp only [spec_ok]; exact hnone (fun f h => by cases h)
      · dsimp only
        have hfl := hf.length_eq
        have hal := amount_len_le n fs
        refine spec_bind (named_factors_spec fv out 0#usize (by simp) (by
          rw [hsum] at hcI; omega)) ?_
        intro out1 hout1
        rw [spec_ok]
        refine ⟨namedInv_step (Z := []) hSt0' hout1 hcI
          (by simp; omega) hsound hcomp hsub ?_ ?_ (by simp), hm1 st1 [] hSt0' (by simp; omega)⟩
        · intro e he
          simp only [List.mem_map] at he
          obtain ⟨rf, hrf, rfl⟩ := he
          obtain ⟨k, hk1, hk2⟩ := List.getElem_of_mem (List.mem_of_mem_drop hrf)
          have hkf : k < fs.length := by rw [← hfl]; exact hk1
          have h2 := (List.forall₂_iff_get.mp hf).2 k hk1 hkf
          simp only [List.get_eq_getElem] at h2
          refine ⟨fs[k], names_amount_iff.mpr (List.getElem_mem hkf), ?_⟩
          rw [← hk2]; exact ⟨h2.1, h2.2.1, h2.2.2.1⟩
        · intro f hfn
          rw [names_amount_iff] at hfn
          obtain ⟨k, hkf, hk2⟩ := List.getElem_of_mem hfn
          have hk1 : k < fv.val.length := by rw [hfl]; exact hkf
          have h2 := (List.forall₂_iff_get.mp hf).2 k hk1 hkf
          simp only [List.get_eq_getElem] at h2
          refine .inl ⟨(fv.val[k].path, fv.val[k].measure, fv.val[k].unit), ?_, ?_⟩
          · exact List.mem_map.mpr ⟨fv.val[k], by simp, rfl⟩
          · rw [← hk2]; exact ⟨h2.1, h2.2.1, h2.2.2.1⟩
      · simp only [spec_ok]; exact hnone (fun f h => by cases h)
      · dsimp only
        have hl1 : st1.val.length + 2 ≤ Usize.max := by
          rw [hst1']
          have := hSt0.length_eq
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
            List.length_nil] at hStl hcI
          omega
        step with alloc.vec.Vec.push_spec st1 ib (by omega) as ⟨st2, hst2⟩
        step with alloc.vec.Vec.push_spec st2 ia (by rw [hst2]; simp; omega) as ⟨st3, hst3⟩
        have hF : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st3.val
            (St0 ++ [b, a]) := by
          rw [hst3, hst2, hst1', List.append_assoc]
          exact forall₂_append' hSt0 (.cons hb (.cons ha .nil))
        refine ⟨namedInv_step (E := []) hF (by simp) hcI (by simp [ReqVal.cost]; omega) hsound
          hcomp hsub (by simp) ?_ ?_, hm1 st3 [b, a] hF (by simp [ReqVal.cost]; omega)⟩
        · intro f hfn
          rcases names_range_iff.mp hfn with h | h
          · exact .inr ⟨a, by simp, h⟩
          · exact .inr ⟨b, by simp, h⟩
        · intro z hz f hfz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact names_range_iff.mpr (.inr hfz)
          · exact names_range_iff.mpr (.inl hfz)
      · dsimp only
        have hil : iv.val.length = items.length := by
          have := hi.length_eq; simpa [ids] using this
        have hcl : ReqVal.cost (.list items) = 16 + 2 * items.length +
            (items.map ReqVal.cost).sum := by
          simp only [ReqVal.cost, costs_eq]
        have hroom : st1.val.length + iv.val.length ≤ Usize.max := by
          rw [hst1', hil]
          have := hSt0.length_eq
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
            List.length_nil] at hStl hcI
          omega
        refine spec_bind (named_items_spec iv st1 (alloc.vec.Vec.len iv)
          (by simp [alloc.vec.Vec.len]) hroom) ?_
        intro st2 hst2
        rw [spec_ok]
        have hlen : (alloc.vec.Vec.len iv).val = iv.val.length := by simp [alloc.vec.Vec.len]
        rw [hlen, List.take_length] at hst2
        have hF : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) st2.val
            (St0 ++ items.reverse) := by
          rw [hst2, hst1']
          refine forall₂_append' hSt0 (forall₂_reverse ?_)
          have h3 : List.Forall₂ (fun (x : Usize) y => ReqValRep vals heap x.val y) iv.val
              items := by
            have : ids iv = iv.val.map (·.val) := rfl
            rw [this] at hi
            exact List.forall₂_map_left_iff.mp hi
          exact h3
        have hsr : (items.reverse.map ReqVal.cost).sum = (items.map ReqVal.cost).sum := by
          rw [List.map_reverse, List.sum_reverse]
        have hc2 : ([] : List (Usize × Usize × Usize)).length +
            (items.reverse.map ReqVal.cost).sum ≤ ReqVal.cost (.list items) := by
          rw [hsr, hcl]; simp only [List.length_nil]; omega
        refine ⟨namedInv_step (E := []) hF (by simp) hcI hc2 hsound hcomp hsub (by simp) ?_ ?_,
          hm1 st2 _ hF (by rw [hsr, hcl]; omega)⟩
        · intro f hfn
          obtain ⟨x, hx, h⟩ := names_list_iff.mp hfn
          exact .inr ⟨x, List.mem_reverse.mpr hx, h⟩
        · intro z hz f hfz
          exact names_list_iff.mpr ⟨z, List.mem_reverse.mp hz, hfz⟩
      · simp only [spec_ok]; exact hnone (fun f h => by cases h)
  · refine ⟨[RV], ?_, by simp, by simp, fun f hf => .inr ⟨RV, by simp, hf⟩, by simp⟩
    rw [hstk]
    exact .cons hrv .nil

/-! ## `unsettled` -/

/-- A path that the request makes passes through no row that it does not give. -/
theorem pathMade_not_pending {c : Ctx} {k : Key} (h : c.PathMade k) : ¬ c.PathPending k := by
  rintro ⟨q', l, j, rest, d, D, m, rfl, -, hnone, -⟩
  obtain ⟨n, hn, -⟩ := h q' l j rest rfl
  rw [hnone] at hn
  cases hn

/-- What a rule of the machine reads of the context (`StepEnvCore`), with the empty memo, from the
context of a world against its heap and the facts of `w`. -/
theorem stepEnvCore_of {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {w : World} {L : Limits}
    (hca : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes ctx heap w)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap ctx.request w.ctx.req)
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L) :
    ∃ memo, StepEnvCore ctx heap w.ctx L memo [] := by
  obtain ⟨memo, -, hm0, hmi⟩ := spec_imp_exists MemoSpec.new_spec
  refine ⟨memo, ⟨hca.prog, hH.ann, hreq⟩, ⟨hH.wfProg, hH.wfAnn, hH.nodes ▸ hw, hH.wfReq,
    hca.tables⟩, hrep, hδ, hset, ⟨by rw [hm0]; exact .nil, hmi⟩, by simp [MemoOk]⟩

/-- `path_pending` of a key whose class `classify` gives: pending for `Pending` only. -/
theorem path_pending_spec {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {q : Usize}
    {cls : eval.given.PathClass} (h : eval.given.classify ctx heap q = ok (cls, heap')) :
    eval.given.path_pending ctx heap q ⦃ r => r.2 = heap' ∧
      (r.1 = true ↔ ∃ b lb, cls = .Pending b lb) ⦄ := by
  unfold eval.given.path_pending
  have hc : eval.given.classify ctx heap q ⦃ x => x = (cls, heap') ⦄ := by
    rw [h]; exact (spec_ok _).mpr rfl
  step with hc as ⟨pc, h1, hpc, hh1⟩
  subst hpc hh1
  cases pc <;> rw [spec_ok] <;> simp

/-- **The loop of `unsettled`**: whether one of the units named passes through a row that the
request does not give (`path_pending`, `Ctx.PathPending`); the heap is kept (`classify` interns
nothing). -/
theorem unsettled_loop_spec {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {w : World} {L : Limits} {memo : eval.outcome.Memo}
    (hE : StepEnvCore ctx heap w.ctx L memo []) (hcs : CellsSmall heap)
    (hroom : 9 * heap.cells.val.length + 24 < Usize.max)
    (fs : alloc.vec.Vec (Usize × Usize × Usize))
    (hfs : ∀ e ∈ fs.val, ∃ k, PathRep heap e.1.val k) :
    eval.query.world.World.unsettled_loop ctx.program ctx.annotations ctx.tables ctx.request heap
      fs false 0#usize ⦃ r => r.1 = heap ∧
        (r.2 = true ↔ ∃ e ∈ fs.val, ∃ k, PathRep heap e.1.val k ∧ w.ctx.PathPending k) ⦄ := by
  have hcl := helper_classify_proof gvSite_proof gvSealed_proof
  have hgr := gvClassifyGrow_proof gvSite_proof gvSealed_proof
  unfold eval.query.world.World.unsettled_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × Bool × Usize =>
      fs.val.length + 1 - q.2.2.val + (if q.2.1 then 0 else 1))
    (inv := fun q => q.1 = heap ∧ q.2.2.val ≤ fs.val.length ∧
      (q.2.1 = true ↔ ∃ e ∈ fs.val.take q.2.2.val, ∃ k, PathRep heap e.1.val k ∧
        w.ctx.PathPending k))
  · rintro ⟨h, pend, i⟩ ⟨hh, hi, hp⟩
    dsimp only at hh hi hp ⊢
    subst h
    unfold eval.query.world.World.unsettled_loop.body
    cases pend with
    | true =>
      simp only [↓reduceIte]
      rw [spec_ok]
      obtain ⟨e, he, k, hk, hpk⟩ := hp.mp rfl
      exact ⟨rfl, iff_of_true rfl ⟨e, List.mem_of_mem_take he, k, hk, hpk⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i < alloc.vec.Vec.len fs
      · simp only [hlt, ↓reduceIte]
        have hlt' : i.val < fs.val.length := by simpa using hlt
        step with alloc.vec.Vec.index_usize_spec fs i hlt' as ⟨q, a1, a2, hqe⟩
        have he : fs.val[i.val]? = some (q, a1, a2) := by
          rw [List.getElem?_eq_getElem hlt', hqe]
        obtain ⟨k, hk⟩ := hfs _ (List.mem_of_getElem? he)
        have hkl : k.length < heap.cells.val.length :=
          lt_of_le_of_lt (pathRep_length_le hE.2.1.2.2.1 hk) hk.lt
        have hr : heap.cells.val.length + 8 * (k.length + 3) < Usize.max := by omega
        obtain ⟨cls, heap', hcls, -, -, hrep⟩ := hcl ctx heap w.ctx L memo [] q k hE hk hr
        have hh : heap' = heap := hgr ctx heap w.ctx L memo [] q k hE hk hcs hr cls heap' hcls
        subst hh
        obtain ⟨i1, hi1e, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize)
          (by have := fs.property; simp; omega)
        have hi1' : i1.val = i.val + 1 := by simpa using hi1v
        have htake : fs.val.take i1.val = fs.val.take i.val ++ [(q, a1, a2)] := by
          rw [hi1', List.take_add_one, he]; rfl
        have hfun : ∀ k', PathRep heap' q.val k' → k' = k := fun k' h' =>
          given_pathRep_functional h' hk
        have hnew : ∀ b : Bool, (b = true ↔ w.ctx.PathPending k) →
            (b = true ↔ ∃ e ∈ fs.val.take i1.val, ∃ k', PathRep heap' e.1.val k' ∧
              w.ctx.PathPending k') := by
          intro b hb
          rw [hb, htake]
          constructor
          · intro h; exact ⟨(q, a1, a2), by simp, k, hk, h⟩
          · rintro ⟨e', he', k', hk', hp'⟩
            rw [List.mem_append] at he'
            rcases he' with he' | he'
            · exact absurd (hp.mpr ⟨e', he', k', hk', hp'⟩) (by simp)
            · rw [List.mem_singleton] at he'
              subst he'
              rw [hfun k' hk'] at hp'
              exact hp'
        have hi1s : (i + 1#usize) ⦃ y => y = i1 ⦄ := by
          rw [hi1e]; exact (spec_ok _).mpr rfl
        step with path_pending_spec hcls as ⟨b, h1, hb1, hb2⟩
        subst hb1
        step with hi1s as ⟨i2, hi2⟩
        subst i2
        have hpk : (b = true ↔ w.ctx.PathPending k) := by
          rw [hb2]
          cases cls with
          | Made => exact iff_of_false (by simp) (pathMade_not_pending hrep)
          | Pending b' lb =>
            obtain ⟨-, -, -, -, -, -, -, -, -, hpk⟩ := hrep
            exact iff_of_true ⟨b', lb, rfl⟩ hpk
          | Wrong => exact iff_of_false (by simp) (fun h => hrep (.inr h))
        refine ⟨by omega, hnew b hpk, ?_⟩
        cases b <;> simp <;> omega
      · simp only [hlt, ↓reduceIte]
        rw [spec_ok]
        have hie : i.val = fs.val.length := by
          have : ¬ i.val < fs.val.length := by simpa using hlt
          omega
        rw [hie, List.take_length] at hp
        exact ⟨rfl, hp⟩
  · refine ⟨rfl, by simp, ?_⟩
    simp

/-- The growth of the heap by `World::unsettled` at a heap of `n` cells, and its room: `supplies`
(`n + 4`), the key of the member (2), and `classify` of keys shorter than the heap (none, room
`9 n + 24`). -/
def guF (n : Nat) : Nat := 18 * n + 80

/-- The first supplies test, the optional lookup and the separate named
stack of the pending scan. Every path passed to classify has segment room. -/
def ProbeTrace (W : eval.query.world.World) (h : eval.heap.Heap) (frame l : Usize)
    (ty : ir.syntax.Ty) (q : SupplyAnswer) : Prop :=
  q.2.2.cells.val.length ≤ 2^55 →
  ∃ b h1, SupplySpace W h frame l (b,W,h1) ∧
    ((b = true ∧ q = (true,W,h1)) ∨
      (b = false ∧ ∃ i path key supplied, eval.cells.frame_instance h1 frame = ok i ∧
        eval.cells.instance_path h1 i = ok path ∧
        Machine.GlobalBytes.PathWrite h1 path (.Label l) key q.2.2 ∧
        W.ctx.request.lookup key = ok supplied ∧
        match supplied with
        | none => q.1 = false
        | some rv => ∃ shaped, eval.given.shape_of_member W.ctx q.2.2 frame l ty rv = ok shaped ∧
          eval.copies.copy_ty ty = ok ty ∧
          Machine.GlobalBytes.ShapeMember W.ctx q.2.2 frame l ty rv shaped ∧
          match shaped with
          | false => q.1 = false
          | true => ∃ fs, eval.query.world.named W.ctx rv = ok fs ∧ NamedWork W.ctx rv fs ∧
            eval.query.world.World.unsettled_loop W.ctx.program W.ctx.annotations W.ctx.tables
              W.ctx.request q.2.2 fs false 0#usize = ok (q.2.2,q.1) ∧
            PathCopies q.2.2 ∧ ∀ e ∈ fs.val, ∃ k, PathRep q.2.2 e.1.val k))

/-- **`World::unsettled`**: `World.Unsettled` of the member `l` of the instance of the frame, of the
type of the member; the world is kept, the heap grows by `guF` and stays small, and by at most
`|Φ.instance.path| + 3` cells (rd-run-12: `supplies`, then one `path_push`; `classify` interns
nothing). -/
theorem unsettled_cells_held {nodes : List ir.program.Node} {w : World} {wid : Bool} {L : Limits}
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {frame l : Usize} {Φ : Frame}
    {D : Definition} {m : MemberDecl} {ty : ir.syntax.Ty}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes W.ctx heap w)
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) (hf : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty) (hl : l.val < nameLimit)
    (hroom : guF heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.unsettled W heap frame l ty ⦃ r => ProbeTrace W heap frame l ty r ∧ r.2.1 = W ∧
      HeapGrow nodes (guF heap.cells.val.length) heap r.2.2 ∧ CellsSmall r.2.2 ∧
      (r.1 = true ↔ w.Unsettled Φ l.val m.ty) ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length + normCells Φ.instance.path + 3 ∧
      NormalizedGrowth nodes heap r.2.2 Φ.instance.path 3 ∧
      ∃ i, PathRep r.2.2 i (Demand.zeroToOne Φ.instance.path) ⦄ := by
  have hwe := hH.wfExprs
  unfold guF at hroom
  unfold eval.query.world.World.unsettled
  step with with_call (supplies_cells_paid hwe hca hw hreq hkind ho hf hl (by omega) _ (.inl le_rfl)) as
    ⟨b, W1, heap1, supply, hW1,
    hg1, hcs1, hb, hcl1, normalized, j, held, _, _⟩
  obtain ⟨mid, ext, wf, fresh, post, bound⟩ := normalized
  subst W1
  have hc1 := heapGrow_cells hw hg1
  have space (cap : heap1.cells.val.length ≤ 2^55) :=
    supplySpace (w := w) hwe hca hw hf hl (by omega) supply cap
  cases b with
  | true =>
    simp only [↓reduceIte]
    rw [spec_ok]
    exact ⟨fun cap => ⟨true,heap1,space cap,.inl ⟨rfl,rfl⟩⟩,rfl, hg1.mono (by unfold guF; omega), hcs1 hcs, iff_of_true rfl (.inl (hb.mp rfl)),
      le_trans (show heap1.cells.val.length ≤ heap.cells.val.length + normCells Φ.instance.path + 2
        from hcl1) (by omega), ⟨mid, ext, wf, fresh, post, bound.trans (Nat.le_succ _)⟩, j, held⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hns : ¬ w.Supplies Φ l.val := fun h => absurd (hb.mpr h) (by simp)
    have hf1 := Lists.frameMono hg1.1 hf
    step with with_call (gv_frame_instance hf1) as ⟨i, fi, hi⟩
    step with with_call (gv_instance_path hi) as ⟨path, ip, hpath⟩
    obtain ⟨key, heap2, hpush, hst2, hkey⟩ := path_push_step (s := .Label l) (g := .label l.val) hwe
      hg1.2.1 (by omega) hpath ⟨rfl, hl⟩
    have hcs2 : CellsSmall heap2 := path_push_small hg1.2.1 (by omega) hpath hpush (hcs1 hcs)
    have hc2 := heapGrow_cells hg1.2.1 hst2
    have pushed : heap2.cells.val.length ≤ heap1.cells.val.length + 1 := by
      have := path_push_len (s := .Label l) (g := .label l.val) hwe hg1.2.1 (by omega) hpath
        ⟨rfl, hl⟩ hpush
      omega
    have hcl2 : heap2.cells.val.length ≤ heap.cells.val.length + normCells Φ.instance.path + 3 := by omega
    have growth : NormalizedGrowth nodes heap heap2 Φ.instance.path 3 :=
      ⟨mid, ext, wf, fresh, heapExtends_trans post hst2.1, by omega⟩
    rw [hpush, bind_ok]
    have hg2 : HeapGrow nodes (guF heap.cells.val.length) heap heap2 :=
      (hg1.trans hst2).mono (by unfold guF; omega)
    have hext2 := heapExtends_trans hg1.1 hst2.1
    have hreq2 := gv_requestRep_ext hext2 hreq
    have hH2 := wHeap_mono hext2 hH
    have hkeyOf : Φ.keyOf l.val = Φ.instance.path ++ [.label l.val] := rfl
    have scan (cap : heap2.cells.val.length ≤ 2^55) := space (hst2.1.1.length_le.trans cap)
    step with with_call (given_request_lookup hst2.2.1 hreq2 hkey) as ⟨o3, lookup, ho3⟩
    rcases ho3 with ⟨rfl, hnone⟩ | ⟨v, RV, rfl, hRV, hsome⟩
    · rw [spec_ok]
      refine ⟨fun cap => ⟨false,heap1,scan cap,.inr ⟨rfl,i,path,key,none,fi,ip,Machine.GlobalBytes.pathStore hpush cap,lookup,rfl⟩⟩,
        rfl, hg2, hcs2, iff_of_false (by simp) ?_, hcl2, growth, j, gv_pathRep_ext hst2.1 held⟩
      rintro (h | ⟨rv, f, hr, -⟩)
      · exact hns h
      · rw [hkeyOf, hnone] at hr
        cases hr
    · dsimp only
      obtain ⟨memo, hE⟩ := stepEnvCore_of (L := L) hca hH2 hst2.2.1 hreq2 hrep hδ hset
      have hcost : RV.cost + 64 ≤ 2 ^ 32 := hrep.2.2.2.2.1 _ RV hsome
      have hf2 := Lists.frameMono hext2 hf
      obtain ⟨rvR, hid⟩ := reqValRep_get hRV
      have hrv : ∀ rv, w.ctx.req (Φ.keyOf l.val) = some rv → rv = RV := by
        intro rv hr
        rw [hkeyOf, hsome] at hr
        exact (Option.some.inj hr).symm
      have hsh : eval.given.shape_of_member W.ctx heap2 frame l ty v ⦃ b =>
          (b = true ↔ Shape w.ctx Φ.instance.definition l.val m.ty RV) ⦄ := by
        unfold eval.given.shape_of_member
        step with gv_frame_instance hf2 as ⟨i2, hi2⟩
        step with gv_instance_definition hi2 as ⟨d2, hd2⟩
        rw [gvCopyTy_proof ty, bind_ok, Lists.vec_index_usize_ok _ _ _ hid, bind_ok]
        obtain ⟨b, hbe, hiff⟩ := gs_shape_top gvSite_proof gvSizeRow_proof gvUnitRank_proof
          gvMemberRank_proof gvFactorsDim_proof hE
          { frame := frame, «instance» := i2, definition := d2, label := l, ty := ty }
          Φ.instance l.val m.ty hd2.1 rfl ⟨D, m, hD, hm⟩ hT v.val rvR RV hRV hid hcost
        rw [hbe, spec_ok]
        exact hiff
      refine spec_bind (with_call hsh) ?_
      rintro b1 ⟨shape,hb1⟩
      have work := Machine.GlobalBytes.shapeMember ⟨w.ctx,F1.envParts hE⟩ hst2.2.1
        (memberTypeSpace hrep hD hm hT) hRV hcost shape
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [spec_ok]
        refine ⟨fun cap => ⟨false,heap1,scan cap,.inr ⟨rfl,i,path,key,some v,fi,ip,Machine.GlobalBytes.pathStore hpush cap,lookup,
          false,shape,gvCopyTy_proof ty,work,rfl⟩⟩,rfl, hg2, hcs2, iff_of_false (by simp) ?_, hcl2, growth, j, gv_pathRep_ext hst2.1 held⟩
        rintro (h | ⟨rv, f, hr, hS, -⟩)
        · exact hns h
        · rw [hrv rv hr] at hS
          exact absurd (hb1.mpr hS) (by simp)
      | true =>
        simp only [↓reduceIte]
        refine spec_bind (with_call (named_spec W.ctx hH2.wfReq hRV hcost)) ?_
        rintro fs ⟨named,history, hsound, hcomp, -⟩
        have hfs : ∀ e ∈ fs.val, ∃ k, PathRep heap2 e.1.val k := fun e he => by
          obtain ⟨f, -, hr⟩ := hsound e he
          exact ⟨f.1, hr.1⟩
        step with with_call (unsettled_loop_spec hE hcs2 (by omega) fs hfs) as ⟨heap3, pend, loopCall, h3, hpend⟩
        subst heap3
        refine ⟨fun cap => ⟨false,heap1,scan cap,.inr ⟨rfl,i,path,key,some v,fi,ip,Machine.GlobalBytes.pathStore hpush cap,lookup,
          true,shape,gvCopyTy_proof ty,work,fs,named,history,loopCall,pathCopies hst2.2.1 cap,hfs⟩⟩,
          hg2, hcs2, ?_, hcl2, growth, j, gv_pathRep_ext hst2.1 held⟩
        rw [hpend]
        constructor
        · rintro ⟨e, he, k, hk, hpk⟩
          obtain ⟨f, hfn, hr⟩ := hsound e he
          rw [given_pathRep_functional hk hr.1] at hpk
          exact .inr ⟨RV, f, by rw [hkeyOf]; exact hsome, hb1.mp rfl, hfn, hpk⟩
        · rintro (h | ⟨rv, f, hr, -, hfn, hpk⟩)
          · exact absurd h hns
          · rw [hrv rv hr] at hfn
            obtain ⟨e, he, hr'⟩ := hcomp f hfn
            exact ⟨e, he, f.1, hr'.1, hpk⟩

/-- The path length also bounds the normalization charge. -/
theorem unsettled_cells_spec {nodes : List ir.program.Node} {w : World} {wid : Bool} {L : Limits}
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {frame l : Usize} {Φ : Frame}
    {D : Definition} {m : MemberDecl} {ty : ir.syntax.Ty}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes W.ctx heap w)
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) (hf : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty) (hl : l.val < nameLimit)
    (hroom : guF heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.unsettled W heap frame l ty ⦃ r => r.2.1 = W ∧
      HeapGrow nodes (guF heap.cells.val.length) heap r.2.2 ∧ CellsSmall r.2.2 ∧
      (r.1 = true ↔ w.Unsettled Φ l.val m.ty) ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length + Φ.instance.path.length + 3 ⦄ := by
  refine spec_mono (unsettled_cells_held hrep hδ hset hca hH hw hcs hreq hkind ho hf hD hm hT hl hroom) ?_
  rintro r ⟨-, eq, grow, small, result, bound, _⟩
  have := normCells_le Φ.instance.path
  exact ⟨eq, grow, small, result, by omega⟩

/-- **`World::unsettled`** (`unsettled_cells_spec` without the count of cells). -/
theorem unsettled_spec {nodes : List ir.program.Node} {w : World} {wid : Bool} {L : Limits}
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {frame l : Usize} {Φ : Frame}
    {D : Definition} {m : MemberDecl} {ty : ir.syntax.Ty}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes W.ctx heap w)
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) (hf : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty) (hl : l.val < nameLimit)
    (hroom : guF heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.unsettled W heap frame l ty ⦃ r => r.2.1 = W ∧
      HeapGrow nodes (guF heap.cells.val.length) heap r.2.2 ∧ CellsSmall r.2.2 ∧
      (r.1 = true ↔ w.Unsettled Φ l.val m.ty) ⦄ :=
  spec_mono (unsettled_cells_spec hrep hδ hset hca hH hw hcs hreq hkind ho hf hD hm hT hl hroom)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **The premise `UnsettledSpec` of C9b holds**, at the growth `guF`, for a world whose context is
representable, at the precision of the Rust, and set up (`Setup`): the facts that `StepEnvCore`
asks of the context of `w`, which the final theorem has. -/
theorem unsettledSpec_holds {nodes : List ir.program.Node} {w : World} {wid : Bool} {L : Limits}
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L) :
    UnsettledSpec nodes w wid guF := by
  intro W heap frame d l Φ D m hca hH hw hcs hreq hkind ho hf hd hD hm hl hroom
  unfold eval.query.world.World.unsettled_given
  step with given_member hca.prog hca.tables d l as ⟨o, hom⟩
  rw [hd, hD] at hom
  dsimp only at hom
  rw [hm] at hom
  obtain ⟨mr, rfl, hmr⟩ := hom
  dsimp only
  exact unsettled_spec hrep hδ hset hca hH hw hcs hreq hkind ho hf hD hm hmr.2.1 hl hroom

end Lemma.Link.QueryWorld
