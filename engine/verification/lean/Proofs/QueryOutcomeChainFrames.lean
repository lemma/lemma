module

public import Proofs.QueryOutcomeChainBelow
public import Proofs.BoundFrames

/-! Part OE of goal 5, run 15b: **Claim B (`ChainFrames`) from a closure of the instances of a chain**.

The count of Claim B (`framesOf d` instances of each definition `d` on one chain) is counted one level
up, at the makers, over a set `S` of instances that holds the instances of the chain and the maker of
each application instance in it (`Closure`):

- every instance of `S` is the root, one of a set `T` of rows (at most `2 * N` of each definition, and
  none unless a member open to the request is a list of them), or made by an application at a good
  place (`MakesIn`) whose frame has its instance in `S`;
- two instances of `S` made at places with one slot (instance, owner, operators, expression) are one
  (`Closure.one`): one instance per maker instance and application occurrence.

Then `S` has at most `framesOf d` instances of each `d` (`card_le_framesOf`), by strong induction on
the number of the definition (`Program.dnum`, which the program's acyclicity orders: an application
is of a definition with a smaller number, `BoundProof.apply_lt`): the application instances of `d`
inject into pairs of a maker instance of a definition `p` in `S` (at most `framesOf p` of them) and a
key of an application of `d` in `p` (as many as the occurrences of `Expr.occ` that apply `d`,
`keysApply_length`), and each such occurrence counts at least `framesOf p` frames
(`BoundProof.framesOf_eq`, `occFuel_frames_ge`).

`ChainFrames` follows from the premise `ChainClosure` (`chainFrames_of_closure`): at a reached place,
every chain in what the rule takes from its frame or makes has such a closure. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open BoundProof

variable {w : World} {A : Annotations}

/-! ## The keys and the occurrences of an expression list the same expressions -/

theorem flatMap_eq_map_flatMap {α γ : Type} {xs : List α} {F : α → List γ} {k : α → Expr × Ann}
    {n : Expr × Ann → List γ} (h : ∀ x ∈ xs, F x = n (k x)) :
    xs.flatMap F = (xs.map k).flatMap n := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem map_flatMap_eq {α β γ δ ε : Type} {xs : List α} {ys : List β} {f : α → List γ}
    {g : β → List δ} {φ : γ → ε} {ψ : δ → ε} {k : α → Expr × Ann} {k' : β → Expr × Ann}
    {n : Expr × Ann → List ε} (hs : xs.map k = ys.map k') (hf : ∀ x ∈ xs, (f x).map φ = n (k x))
    (hg : ∀ y ∈ ys, (g y).map ψ = n (k' y)) :
    (xs.flatMap f).map φ = (ys.flatMap g).map ψ := by
  rw [List.map_flatMap, List.map_flatMap, flatMap_eq_map_flatMap hf, flatMap_eq_map_flatMap hg, hs]

/-- **The keys of the occurrences list the expressions of the occurrences, in order.** -/
theorem occK_exprs : ∀ (fuel : Nat) (oe : List Expr) (F : Nat) (b : Bool) (a : Ann) (e : Expr),
    (Expr.occK fuel oe a e).map (·.2.1) = (Expr.occFuel fuel F b a e).map (·.1)
  | 0, _, _, _, _, _ => rfl
  | k + 1, oe, F, b, a, e => by
    rw [Expr.occK_succ, Expr.occFuel_succ, List.map_cons, List.map_cons]
    congr 1
    exact map_flatMap_eq (n := fun x => (Expr.occFuel k 0 false x.2 x.1).map (·.1))
      (f := fun c => Expr.occK k c.2.2 c.2.1 c.1)
      (g := fun c => Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1)
      (childrenK_shape oe F b a e)
      (fun c _ => occK_exprs k c.2.2 0 false c.2.1 c.1)
      (fun c _ => (occK_exprs k [] c.2.2.1 c.2.2.2 c.2.1 c.1).symm.trans
        (occK_exprs k [] 0 false c.2.1 c.1))

/-- An expression is an application of the definition `d`. -/
def isApplyE (d : Nat) (e : Expr) : Bool :=
  match e with
  | .apply f _ _ => f = d
  | _ => false

theorem isApplyOf_eq (d : Nat) (o : Expr × Nat × Bool × Ann) : isApplyOf d o = isApplyE d o.1 := rfl

/-- The keys of the applications of `d` in the definition `p`. -/
noncomputable def keysApply (A : Annotations) (p : Nat) (D : Definition) (d : Nat) :
    List (Option Nat × List Expr × Expr) :=
  (keysOf A p D).filter fun k => isApplyE d k.2.2

/-- **The keys of the applications of `d` in `p` are as many as their occurrences.** -/
theorem keysApply_length (A : Annotations) (p : Nat) (D : Definition) (d F : Nat) :
    (keysApply A p D d).length =
      ((D.roots A p).map fun r => ((Expr.occ F r.2 r.1).filter (isApplyOf d)).length).sum := by
  unfold keysApply keysOf
  rw [List.filter_append, List.length_append]
  have h2 : ((D.tables.flatMap fun t => t.rows.map fun u => ((none : Option Nat), ([] : List Expr),
      Expr.sizeOf t.measure u.name)).filter fun k => isApplyE d k.2.2).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨t, _, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hk
    simp [isApplyE]
  rw [h2, Nat.add_zero, List.filter_flatMap, List.length_flatMap, Definition.roots, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map]
  have e1 : List.countP ((fun k : Option Nat × List Expr × Expr => isApplyE d k.2.2) ∘
      fun k : List Expr × Expr × Ann => (r.1, k.1, k.2.1)) (Expr.keysK r.2.2 r.2.1) =
      List.countP (isApplyE d) ((Expr.keysK r.2.2 r.2.1).map (·.2.1)) := by
    rw [List.countP_map]; rfl
  have e2 : List.countP (isApplyOf d) (Expr.occ F r.2.2 r.2.1) =
      List.countP (isApplyE d) ((Expr.occ F r.2.2 r.2.1).map (·.1)) := by
    rw [List.countP_map]; rfl
  rw [e1, e2, Expr.keysK, Expr.occ, occK_exprs _ [] F false]

theorem mul_length_le_sum {xs : List (Expr × Nat × Bool × Ann)} {F : Nat}
    (h : ∀ x ∈ xs, F ≤ x.2.1) : F * xs.length ≤ (xs.map (·.2.1)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [Nat.mul_succ]
    omega

/-- **Each application of `d` in `p` counts at least the frames `F` of `p`.** -/
theorem keysApply_frames_le (A : Annotations) (p : Nat) (D : Definition) (d F : Nat) :
    F * (keysApply A p D d).length ≤
      ((D.roots A p).map fun r => ((Expr.occ F r.2 r.1).filter (isApplyOf d)).map (·.2.1)).flatten.sum := by
  rw [keysApply_length A p D d F, List.sum_flatten, List.map_map]
  generalize D.roots A p = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Function.comp_apply]
    refine Nat.add_le_add (mul_length_le_sum fun x hx => ?_) ih
    exact occFuel_frames_ge _ F false r.2 r.1 x (List.mem_of_mem_filter hx)

/-- A key of an application of `d` in `p` is of an occurrence of `Expr.occ` that applies `d`. -/
theorem keysApply_occ {A : Annotations} {p : Nat} {D : Definition} {d : Nat}
    {k : Option Nat × List Expr × Expr} (hk : k ∈ keysApply A p D d) :
    ∃ r ∈ D.roots A p, ∃ o ∈ Expr.occ 0 r.2 r.1, ∃ n args, o.1 = .apply d n args := by
  unfold keysApply keysOf at hk
  obtain ⟨hk, hd⟩ := List.mem_filter.mp hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨r, hr, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    have hm : x.2.1 ∈ (Expr.keysK r.2.2 r.2.1).map (·.2.1) := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [Expr.keysK, occK_exprs _ [] 0 false] at hm
    obtain ⟨o, ho, he⟩ := List.mem_map.mp hm
    refine ⟨r.2, List.mem_map.mpr ⟨r, hr, rfl⟩, o, ho, ?_⟩
    simp only at hd
    rw [← he] at hd
    cases h : o.1 with
    | apply f n args =>
      rw [h] at hd
      simp only [isApplyE, decide_eq_true_eq] at hd
      exact ⟨n, args, by rw [hd]⟩
    | _ => rw [h] at hd; simp [isApplyE] at hd
  · obtain ⟨t, _, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hk
    simp [isApplyE] at hd

/-! ## The closure of the instances of a chain -/

/-- The instance `j` is made by the application at the good place `ρ`. -/
def MakesIn (w : World) (A : Annotations) (j : Instance) (ρ : Place) : Prop :=
  ∃ f n args, ρ.expr = .apply f n args ∧ GoodP w A ρ ∧ j = appInstW ρ.frame f n args

/-- **A closure of instances**: every instance of `S` is the root, one of the rows `T` (at most
`2 * N` of each definition, none unless a member open to the request is a list of them), or made by
an application at a good place whose frame has its instance in `S`; and two instances of `S` made at
places with one slot are one. -/
structure Closure (w : World) (A : Annotations) (N : Nat) (S T : Finset Instance) : Prop where
  rows : ∀ d, (T.filter (·.definition = d)).card ≤
    if w.ctx.prog.RequestRows A d then 2 * N else 0
  cases : ∀ j ∈ S, j = .mk w.ctx.prog.root [] [] ∨ j ∈ T ∨
    ∃ ρ, MakesIn w A j ρ ∧ ρ.frame.instance ∈ S
  one : ∀ j₁ ∈ S, ∀ j₂ ∈ S, ∀ ρ₁ ρ₂, MakesIn w A j₁ ρ₁ → MakesIn w A j₂ ρ₂ →
    slot ρ₁ = slot ρ₂ → j₁ = j₂

/-- The slot of a maker of an instance of `S`, when it has one. -/
noncomputable def makerSlot (w : World) (A : Annotations) (S : Finset Instance) (j : Instance) :
    Instance × Option Nat × List Expr × Expr :=
  if h : ∃ ρ, MakesIn w A j ρ ∧ ρ.frame.instance ∈ S then slot (Classical.choose h)
  else (j, none, [], .self)

theorem makerSlot_spec {S : Finset Instance} {j : Instance}
    (h : ∃ ρ, MakesIn w A j ρ ∧ ρ.frame.instance ∈ S) :
    ∃ ρ, MakesIn w A j ρ ∧ ρ.frame.instance ∈ S ∧ makerSlot w A S j = slot ρ := by
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  simp only [makerSlot, h, ↓reduceDIte]

/-- **A closure has at most `framesOf d` instances of each definition `d`.** -/
theorem card_le_framesOf (hsc : Scoped w.ctx.prog A) {N : Nat} {S T : Finset Instance}
    (hC : Closure w A N S T) :
    ∀ d, (S.filter (·.definition = d)).card ≤ w.ctx.prog.framesOf A N d := by
  suffices H : ∀ m d, w.ctx.prog.definitions.length - w.ctx.prog.dnum A d = m →
      (S.filter (·.definition = d)).card ≤ w.ctx.prog.framesOf A N d from
    fun d => H _ d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d hm
  rw [framesOf_eq hsc N d]
  unfold stepFrames
  let T1 : Finset Instance := if d = w.ctx.prog.root then {.mk w.ctx.prog.root [] []} else ∅
  let T2 : Finset Instance := (S.filter (·.definition = d)).filter
    fun j => ∃ ρ, MakesIn w A j ρ ∧ ρ.frame.instance ∈ S
  let T3 : Finset Instance := T.filter (·.definition = d)
  have hsub : S.filter (·.definition = d) ⊆ T1 ∪ T2 ∪ T3 := by
    intro j hj
    have hjS := (Finset.mem_filter.mp hj).1
    have hjd := (Finset.mem_filter.mp hj).2
    rcases hC.cases j hjS with rfl | hT | hM
    · have : d = w.ctx.prog.root := hjd.symm
      simp [T1, this]
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hjd⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hM⟩))
  have h1 : T1.card ≤ if d = w.ctx.prog.root then 1 else 0 := by
    by_cases h : d = w.ctx.prog.root <;> simp [T1, h]
  -- the application instances, injected into pairs of a maker instance and a key
  let Ls : List (Instance × Option Nat × List Expr × Expr) :=
    (w.ctx.prog.definitions.zipIdx).flatMap fun pD =>
      (S.filter (·.definition = pD.2)).toList.flatMap fun mI =>
        (keysApply A pD.2 pD.1 d).map fun k => (mI, k)
  have hinj : (T2.toList.map (makerSlot w A S)).Nodup := by
    refine List.Nodup.map_on (fun j₁ h₁ j₂ h₂ he => ?_) (Finset.nodup_toList T2)
    rw [Finset.mem_toList] at h₁ h₂
    obtain ⟨ρ₁, hm₁, -, hs₁⟩ := makerSlot_spec (Finset.mem_filter.mp h₁).2
    obtain ⟨ρ₂, hm₂, -, hs₂⟩ := makerSlot_spec (Finset.mem_filter.mp h₂).2
    exact hC.one j₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
      j₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 ρ₁ ρ₂ hm₁ hm₂
      (by rw [← hs₁, ← hs₂, he])
  have hsubL : T2.toList.map (makerSlot w A S) ⊆ Ls := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [Finset.mem_toList] at hj
    have hjd := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    obtain ⟨ρ, ⟨f, n, args, he, hg, hj'⟩, hρS, hs⟩ := makerSlot_spec (Finset.mem_filter.mp hj).2
    have hf : f = d := by rw [← hjd, hj']; rfl
    subst hf
    obtain ⟨-, -, p, Γ, ns, ops, a, hp, ho, -, -⟩ := (by cases hg with | mk ht _ => exact ht :
      ∃ r l, TiedW w A ρ r l)
    obtain ⟨D, hD, hk⟩ := occR_key ho
    subst hp
    rw [hs]
    refine List.mem_flatMap.mpr ⟨(D, ρ.frame.instance.definition),
      List.mem_zipIdx_iff_getElem?.mpr hD, List.mem_flatMap.mpr ⟨ρ.frame.instance, ?_,
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hk, ?_⟩, rfl⟩⟩⟩
    · rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨hρS, rfl⟩
    · simp only [he, isApplyE, decide_true]
  have hLs : Ls.length ≤ ((w.ctx.prog.definitions.zipIdx).map fun p =>
      ((p.1.roots A p.2).map fun r =>
        ((Expr.occ (w.ctx.prog.framesOf A N p.2) r.2 r.1).filter (isApplyOf d)).map
          (·.2.1)).flatten.sum).sum := by
    simp only [Ls]
    rw [List.length_flatMap]
    refine sum_le_sum_of_le fun pD hpD => ?_
    rw [List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, Finset.length_toList,
      smul_eq_mul]
    obtain ⟨D, p⟩ := pD
    have hD : w.ctx.prog.definitions[p]? = some D := List.mem_zipIdx_iff_getElem?.mp hpD
    by_cases hK : keysApply A p D d = []
    · rw [hK]
      simp
    · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hK
      obtain ⟨r, hr, o, ho, n, args, hof⟩ := keysApply_occ hk
      have hlt := BoundProof.apply_lt hsc hD hr 0 ho hof
      have hpL : p < w.ctx.prog.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
      have hpn := w.ctx.prog.dnum_lt_length hsc hpL
      have hSp := ih (w.ctx.prog.definitions.length - w.ctx.prog.dnum A p) (by omega) p rfl
      exact (Nat.mul_le_mul_right _ hSp).trans (keysApply_frames_le A p D d _)
  have h2 : T2.card ≤ ((w.ctx.prog.definitions.zipIdx).map fun p =>
      ((p.1.roots A p.2).map fun r =>
        ((Expr.occ (w.ctx.prog.framesOf A N p.2) r.2 r.1).filter (isApplyOf d)).map
          (·.2.1)).flatten.sum).sum := by
    have := (List.subperm_of_subset hinj hsubL).length_le
    rw [List.length_map, Finset.length_toList] at this
    exact this.trans hLs
  calc (S.filter (·.definition = d)).card ≤ (T1 ∪ T2 ∪ T3).card := Finset.card_le_card hsub
    _ ≤ T1.card + T2.card + T3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add h1 h2) (hC.rows d)

/-- **Claim B from a closure**: a chain whose instances are in a closure has at most `framesOf d`
instances of each definition `d`. -/
theorem framesOn_of_closure (hsc : Scoped w.ctx.prog A) {N : Nat} {S T : Finset Instance}
    (hC : Closure w A N S T) {cs : List Place} (hin : ∀ ρ ∈ cs, ρ.frame.instance ∈ S) :
    FramesOn w.ctx.prog A N cs := by
  intro d
  refine (Finset.card_le_card ?_).trans (card_le_framesOf hsc hC d)
  intro j hj
  unfold instOn at hj
  rw [List.mem_toFinset] at hj
  obtain ⟨hj, hjd⟩ := List.mem_filter.mp hj
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hj
  exact Finset.mem_filter.mpr ⟨hin ρ hρ, by simpa using hjd⟩

end OutcomeChain

namespace OutcomeReach

open OutcomeChain Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **Premise (the closures of the chains)**: at a reached place that is no unknown element and no
list operator whose list may change, for a step of its rule over outcomes of the world, the instances
of every chain in what the rule takes from its frame or makes are in a closure (`Closure`, at the row
limit of the world). -/
def ChainClosure (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => ∃ S T, Closure w A w.rowLimit S T ∧ ∀ ρ ∈ cs, ρ.frame.instance ∈ S) M π

/-- **Claim B from the closures of the chains.** -/
theorem chainFrames_of_closure (h : ChainClosure w A) : ChainFrames w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hsc := H.setup.planned.haccepted.hscope
  exact (h π M rs o hπ hel hch hs hv).imp fun cs ⟨S, T, hC, hin⟩ => framesOn_of_closure hsc hC hin

/-- **`WorldDepth` from the premises left** (run 15b): `ReachedHold` and `ChainClosure`. -/
theorem worldDepth_of_closure (hRH : ReachedHold w A) (hC : ChainClosure w A) : WorldDepth w A :=
  worldDepth_of_reachedHold hRH (chainFrames_of_closure hC)

end OutcomeReach

end Lemma.Ir
