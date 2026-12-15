module

public import Proofs.QueryOutcomeChainSlot
public import Proofs.QueryOutcomeChainReach
public import Proofs.TypeSound.P_OccB
public import Proofs.QueryOutcomeProgressGood

/-! Part OE of goal 5, run 10: **the count of one chain** (the injection of a chain into the slots
that `Program.bound` counts).

A place tied to an occurrence (`TiedW`) has a slot: the instance of its frame and the key of its
occurrence, the owner of its frame, the operators its frame binds and its expression. The keys of a
definition are listed with the occurrences of its roots (`Expr.occK`, one key for each occurrence of
`Expr.occ`, `occK_length`), and the sizes of its units (`keysOf`); every key of an occurrence is
there (`occR_key`).

A chain of tied places with one place per slot (Claim A, `OneSlot`) and at most `framesOf d`
instances of each definition `d` (Claim B, `FramesOn`) has at most `Program.bound` places
(`length_le_bound`): it is at most the number of pairs of a counted instance of `d` and a key of `d`,
and every occurrence of `d` counts at least `framesOf d` frames in `Program.bound` (a body counts
`al.total + F`, `occ_frames_ge`), every unit size of `d` exactly `framesOf d`.

`ChainRoom` follows from the premise `ChainSlots` (`chainRoom_of_chainSlots`): at a reached place,
every chain in what the rule takes from its frame or makes is of tied places, in frames from which
no place of a chain in them forks (`NoFork`, which gives Claim A, `oneSlot_of_noFork`), and with at
most `framesOf d` instances of each `d`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

/-! ## The keys of the occurrences of an expression -/

/-- The parts of an expression with their evidence and the operators around them: the body of a
list operator is inside it, every other part is where the expression is. As `Expr.children`. -/
def Expr.childrenK (oe : List Expr) (a : Ann) (e : Expr) : List (Expr × Ann × List Expr) :=
  match e.bodyOp? with
  | some _ =>
    match e.parts, a.parts with
    | [l, body], [al, ab] => [(l, al, oe), (body, ab, e :: oe)]
    | ps, qs => (ps.zip qs).map fun p => (p.1, p.2, oe)
  | none => (e.parts.zip a.parts).map fun p => (p.1, p.2, oe)

/-- The keys of every occurrence of an expression and of its parts: the operators around it, the
expression and its evidence. As `Expr.occFuel`. -/
def Expr.occK : Nat → List Expr → Ann → Expr → List (List Expr × Expr × Ann)
  | 0, _, _, _ => []
  | fuel + 1, oe, a, e =>
    (oe, e, a) :: (Expr.childrenK oe a e).flatMap fun c => Expr.occK fuel c.2.2 c.2.1 c.1

theorem Expr.occK_succ (k : Nat) (oe : List Expr) (a : Ann) (e : Expr) :
    Expr.occK (k + 1) oe a e = (oe, e, a) :: (Expr.childrenK oe a e).flatMap fun c =>
      Expr.occK k c.2.2 c.2.1 c.1 := rfl

theorem childrenK_bodyOp {oe : List Expr} {a : Ann} {e l b : Expr} {al ab : Ann}
    (hb : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab]) :
    Expr.childrenK oe a e = [(l, al, oe), (b, ab, e :: oe)] := by
  unfold Expr.childrenK
  rw [hb]
  simp only []
  rw [Expr.parts_of_bodyOp hb, hp]

theorem childrenK_shape (oe : List Expr) (F : Nat) (b : Bool) (a : Ann) (e : Expr) :
    (Expr.childrenK oe a e).map (fun c => (c.1, c.2.1)) =
      (Expr.children F b a e).map (fun c => (c.1, c.2.1)) := by
  unfold Expr.childrenK Expr.children
  cases e.bodyOp? with
  | none => simp
  | some _ =>
    simp only []
    generalize e.parts = ps
    generalize a.parts = qs
    split <;> split <;> simp_all

theorem length_flatMap_eq {α β γ δ : Type} {xs : List α} {ys : List β} {f : α → List γ}
    {g : β → List δ} {k : α → Expr × Ann} {k' : β → Expr × Ann} {n : Expr × Ann → Nat}
    (hs : xs.map k = ys.map k') (hf : ∀ x ∈ xs, (f x).length = n (k x))
    (hg : ∀ y ∈ ys, (g y).length = n (k' y)) :
    (xs.flatMap f).length = (ys.flatMap g).length := by
  rw [List.length_flatMap, List.length_flatMap]
  have h1 : xs.map (fun x => (f x).length) = (xs.map k).map n := by
    rw [List.map_map]
    exact List.map_congr_left hf
  have h2 : ys.map (fun y => (g y).length) = (ys.map k').map n := by
    rw [List.map_map]
    exact List.map_congr_left hg
  rw [h1, h2, hs]

/-- **One key for each occurrence.** -/
theorem occK_length : ∀ (fuel : Nat) (oe : List Expr) (F : Nat) (b : Bool) (a : Ann) (e : Expr),
    (Expr.occK fuel oe a e).length = (Expr.occFuel fuel F b a e).length
  | 0, _, _, _, _, _ => rfl
  | k + 1, oe, F, b, a, e => by
    rw [Expr.occK_succ, Expr.occFuel_succ, List.length_cons, List.length_cons]
    congr 1
    exact length_flatMap_eq (n := fun x => (Expr.occFuel k 0 false x.2 x.1).length)
      (f := fun c => Expr.occK k c.2.2 c.2.1 c.1)
      (g := fun c => Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1)
      (childrenK_shape oe F b a e)
      (fun c _ => occK_length k c.2.2 0 false c.2.1 c.1)
      (fun c _ => (occK_length k [] c.2.2.1 c.2.2.2 c.2.1 c.1).symm.trans
        (occK_length k [] 0 false c.2.1 c.1))

theorem childrenK_part {oe : List Expr} {a : Ann} {e : Expr} {c : Expr × Ann × List Expr}
    (h : c ∈ Expr.childrenK oe a e) : (c.1, c.2.1) ∈ e.parts.zip a.parts := by
  have hm : (c.1, c.2.1) ∈ (Expr.childrenK oe a e).map (fun c => (c.1, c.2.1)) :=
    List.mem_map.mpr ⟨c, h, rfl⟩
  rw [childrenK_shape oe 0 false a e] at hm
  obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
  rw [← he]
  exact Expr.children_part hc'

theorem childrenK_size {oe : List Expr} {a : Ann} {e : Expr} {c : Expr × Ann × List Expr}
    (h : c ∈ Expr.childrenK oe a e) : SizeOf.sizeOf c.1 < SizeOf.sizeOf e :=
  Expr.sizeOf_lt_of_mem_parts (List.of_mem_zip (childrenK_part h)).1

theorem occK_child : ∀ (n : Nat) (r : Expr) (oe : List Expr) (a : Ann)
    (x : List Expr × Expr × Ann), SizeOf.sizeOf r < n → x ∈ Expr.occK n oe a r →
    ∀ c ∈ Expr.childrenK x.1 x.2.2 x.2.1, (c.2.2, c.1, c.2.1) ∈ Expr.occK n oe a r
  | 0, r, oe, a, x, hn, h => by omega
  | k + 1, r, oe, a, x, hn, h => by
    intro c hc
    rw [Expr.occK_succ] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
      have : SizeOf.sizeOf c.1 < SizeOf.sizeOf r := childrenK_size hc
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Expr.occK_succ]
      exact List.mem_cons_self
    · obtain ⟨c1, hc1, hx⟩ := List.mem_flatMap.mp h
      have h1 := childrenK_size hc1
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c1, hc1, ?_⟩)
      exact occK_child k c1.1 _ _ x (by omega) hx c hc

/-- The keys of the occurrences of a root expression. -/
noncomputable def Expr.keysK (a : Ann) (r : Expr) : List (List Expr × Expr × Ann) :=
  Expr.occK (SizeOf.sizeOf r + 1) [] a r

theorem mem_keysK_child {r : Expr} {a : Ann} {x : List Expr × Expr × Ann} (h : x ∈ Expr.keysK a r)
    {c : Expr × Ann × List Expr} (hc : c ∈ Expr.childrenK x.1 x.2.2 x.2.1) :
    (c.2.2, c.1, c.2.1) ∈ Expr.keysK a r :=
  occK_child _ r [] a x (Nat.lt_succ_self _) h c hc

theorem keysK_length (a : Ann) (r : Expr) (F : Nat) :
    (Expr.keysK a r).length = (Expr.occ F a r).length :=
  occK_length _ [] F false a r

/-! ## The keys of a definition -/

/-- **The keys of the definition `d`**: the owner, the operators and the expression of every
occurrence of a root, and the key of the size of every unit. -/
noncomputable def keysOf (A : Annotations) (d : Nat) (D : Definition) :
    List (Option Nat × List Expr × Expr) :=
  ((D.rootsOf A d).flatMap fun r => (Expr.keysK r.2.2 r.2.1).map fun k => (r.1, k.1, k.2.1)) ++
    D.tables.flatMap fun t => t.rows.map fun u => ((none : Option Nat), ([] : List Expr),
      Expr.sizeOf t.measure u.name)

theorem keysOf_length (A : Annotations) (d : Nat) (D : Definition) (F : Nat) :
    (keysOf A d D).length = ((D.roots A d).map fun r => (Expr.occ F r.2 r.1).length).sum +
      (D.tables.map fun t => t.rows.length).sum := by
  unfold keysOf Definition.roots
  rw [List.length_append, List.length_flatMap, List.length_flatMap, List.map_map]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp, List.length_map]
    exact keysK_length _ _ F
  · simp

/-- **The key of every occurrence is a key of its definition.** -/
theorem occR_key {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) :
    ∃ D, P.definitions[d]? = some D ∧ (ow, oe, e) ∈ keysOf A d D := by
  have key : ∀ {D : Definition} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann},
      (∃ r ∈ D.rootsOf A d, r.1 = ow ∧ (oe, e, a) ∈ Expr.keysK r.2.2 r.2.1) →
        (ow, oe, e) ∈ keysOf A d D := by
    intro D oe ow e a ⟨r, hr, hro, hm⟩
    unfold keysOf
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, hm, ?_⟩⟩)
    rw [hro]
  -- the stronger statement: a key in a root, or the size of a unit
  suffices H : ∃ D, P.definitions[d]? = some D ∧
      ((∃ r ∈ D.rootsOf A d, r.1 = ow ∧ (oe, e, a) ∈ Expr.keysK r.2.2 r.2.1) ∨
        (ow = none ∧ oe = [] ∧ ∃ t ∈ D.tables, ∃ u ∈ t.rows, e = .sizeOf t.measure u.name)) by
    obtain ⟨D, hD, H⟩ := H
    refine ⟨D, hD, ?_⟩
    rcases H with H | ⟨rfl, rfl, t, ht, u, hu, rfl⟩
    · exact key H
    · unfold keysOf
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨u, hu, rfl⟩⟩)
  have hnp : ∀ {D : Definition} {x p : Expr} {oe : List Expr} {ow : Option Nat},
      p ∈ x.parts → ¬ (ow = none ∧ oe = [] ∧ ∃ t ∈ D.tables, ∃ u ∈ t.rows,
        x = .sizeOf t.measure u.name) := by
    intro D x p oe ow hp ⟨_, _, t, _, u, _, hx⟩
    subst hx
    simp [Expr.parts] at hp
  induction h with
  | @member D m hD hm =>
    refine ⟨D, hD, Or.inl ⟨(some m.label, m.expr, A.member d m.label),
      List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩), rfl, ?_⟩⟩
    unfold Expr.keysK
    rw [Expr.occK_succ]
    exact List.mem_cons_self
  | @size D t r hD ht hr =>
    refine ⟨D, hD, Or.inl ⟨(none, r.size, A.size d t.measure r.name),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩),
      rfl, ?_⟩⟩
    unfold Expr.keysK
    rw [Expr.occK_succ]
    exact List.mem_cons_self
  | @sizeOf D t r hD ht hr => exact ⟨D, hD, Or.inr ⟨rfl, rfl, t, ht, r, hr, rfl⟩⟩
  | @part Γ ns ops oe ow e p a pa ho hp hn hg ih =>
    obtain ⟨D, hD, H⟩ := ih
    rcases H with ⟨r, hr, hro, hm⟩ | H
    · refine ⟨D, hD, Or.inl ⟨r, hr, hro, ?_⟩⟩
      have hc : (p, pa, oe) ∈ Expr.childrenK oe a e := by
        unfold Expr.childrenK
        rw [hn]
        exact List.mem_map.mpr ⟨(p, pa), hp, rfl⟩
      exact mem_keysK_child hm hc
    · exact absurd H (hnp (List.of_mem_zip hp).1)
  | @operand Γ ns ops oe ow e l b a al ab ho hb hp ih =>
    obtain ⟨D, hD, H⟩ := ih
    rcases H with ⟨r, hr, hro, hm⟩ | H
    · refine ⟨D, hD, Or.inl ⟨r, hr, hro, ?_⟩⟩
      have hc : (l, al, oe) ∈ Expr.childrenK oe a e := by
        rw [childrenK_bodyOp hb hp]
        exact List.mem_cons_self
      exact mem_keysK_child hm hc
    · exact absurd H (hnp (p := l) (by rw [Expr.parts_of_bodyOp hb]; simp))
  | @body Γ ns ops oe ow e l b a al ab E ho hb hp hT T₀ hty hrb ih =>
    obtain ⟨D, hD, H⟩ := ih
    rcases H with ⟨r, hr, hro, hm⟩ | H
    · refine ⟨D, hD, Or.inl ⟨r, hr, hro, ?_⟩⟩
      have hc : (b, ab, e :: oe) ∈ Expr.childrenK oe a e := by
        rw [childrenK_bodyOp hb hp]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact mem_keysK_child hm hc
    · exact absurd H (hnp (p := l) (by rw [Expr.parts_of_bodyOp hb]; simp))
  | @fallback Γ ns ops oe ow l fb a pa f ho hp ih =>
    obtain ⟨D, hD, H⟩ := ih
    rcases H with ⟨r, hr, hro, hm⟩ | ⟨_, _, t, _, u, _, hx⟩
    · refine ⟨D, hD, Or.inl ⟨r, hr, hro, ?_⟩⟩
      have hc : (f, pa, oe) ∈ Expr.childrenK oe a (.given l fb) := by
        unfold Expr.childrenK
        have hn : (Expr.given l fb).bodyOp? = none := by simp [Expr.bodyOp?]
        rw [hn]
        exact List.mem_map.mpr ⟨(f, pa), by simpa [Expr.parts] using hp, rfl⟩
      exact mem_keysK_child hm hc
    · cases hx

/-! ## Every occurrence counts at least the frames of its definition -/

theorem children_frames_ge {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool} (h : c ∈ Expr.children F b a e) : F ≤ c.2.2.1 := by
  unfold Expr.children at h
  split at h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact le_rfl
      · exact Nat.le_add_left _ _
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
      exact le_rfl
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    exact le_rfl

theorem occFuel_frames_ge : ∀ (n : Nat) (F : Nat) (b : Bool) (a : Ann) (e : Expr)
    (x : Expr × Nat × Bool × Ann), x ∈ Expr.occFuel n F b a e → F ≤ x.2.1
  | 0, _, _, _, _, _, h => by simp [Expr.occFuel] at h
  | k + 1, F, b, a, e, x, h => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact le_rfl
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      exact (children_frames_ge hc).trans (occFuel_frames_ge k _ _ _ _ x hx)

/-- **Every occurrence counts at least the frames `F` of its definition.** -/
theorem occ_frames_ge {F : Nat} {a : Ann} {e : Expr} :
    F * (Expr.occ F a e).length ≤ ((Expr.occ F a e).map (·.2.1)).sum := by
  have h : ∀ x ∈ Expr.occ F a e, F ≤ x.2.1 := fun x hx => occFuel_frames_ge _ F false a e x hx
  generalize Expr.occ F a e = xs at h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [Nat.mul_succ]
    omega

/-! ## The count -/

/-- The instances of the definition `d` of the frames of the places of `cs`. -/
noncomputable def instOn (cs : List Place) (d : Nat) : Finset Instance :=
  ((cs.map (·.frame.instance)).filter (·.definition = d)).toFinset

/-- **At most `framesOf d` instances of each definition `d`** (Claim B). -/
def FramesOn (P : Program) (A : Annotations) (N : Nat) (cs : List Place) : Prop :=
  ∀ d, (instOn cs d).card ≤ P.framesOf A N d

/-- The slot of a place: the instance of its frame, the owner, the operators and the expression. -/
def slot (ρ : Place) : Instance × Option Nat × List Expr × Expr :=
  (ρ.frame.instance, ρ.frame.owner, ρ.frame.operators, ρ.expr)

/-- The pairs of a counted instance of a definition and a key of it. -/
noncomputable def slots (P : Program) (A : Annotations) (cs : List Place) :
    List (Instance × Option Nat × List Expr × Expr) :=
  (P.definitions.zipIdx).flatMap fun p => (instOn cs p.2).toList.flatMap fun i =>
    (keysOf A p.2 p.1).map fun k => (i, k)

theorem sum_le_sum_of_le {xs : List (Definition × Nat)} {f g : Definition × Nat → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_mul_le_sum {xs : List (Expr × Ann)} {F : Nat} :
    F * (xs.map fun r => (Expr.occ F r.2 r.1).length).sum ≤
      (xs.map fun r => ((Expr.occ F r.2 r.1).map (·.2.1)).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add occ_frames_ge ih

theorem slots_length_le {P : Program} {A : Annotations} {N : Nat} {cs : List Place}
    (hB : FramesOn P A N cs) : (slots P A cs).length ≤ P.bound A N := by
  unfold slots Program.bound
  rw [List.length_flatMap, ← List.sum_map_add]
  refine sum_le_sum_of_le fun p _ => ?_
  rw [List.length_flatMap]
  simp only [List.length_map, List.map_const', List.sum_replicate, Finset.length_toList,
    smul_eq_mul]
  rw [keysOf_length A p.2 p.1 (P.framesOf A N p.2), Nat.mul_add]
  refine Nat.add_le_add ?_ ?_
  · refine (Nat.mul_le_mul_right _ (hB p.2)).trans ?_
    exact sum_mul_le_sum
  · exact Nat.mul_le_mul_right _ (hB p.2)

variable {w : World} {A : Annotations}

/-- **The count of one chain**: a duplicate-free list of tied places with one place per slot and
at most `framesOf d` instances of each definition `d` has at most `Program.bound` places. -/
theorem length_le_bound {N : Nat} {cs : List Place} (hn : cs.Nodup)
    (ht : ∀ ρ ∈ cs, ∃ r l, TiedW w A ρ r l) (hA : OneSlot cs)
    (hB : FramesOn w.ctx.prog A N cs) : cs.length ≤ w.ctx.prog.bound A N := by
  have hinj : (cs.map slot).Nodup := by
    refine List.Nodup.map_on (fun ρ hρ σ hσ he => ?_) hn
    simp only [slot, Prod.mk.injEq] at he
    exact hA ρ hρ σ hσ he.1 he.2.1 he.2.2.1 he.2.2.2
  have hsub : cs.map slot ⊆ slots w.ctx.prog A cs := by
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r, l, d, Γ, ns, ops, a, hd, ho, -, -⟩ := ht ρ hρ
    obtain ⟨D, hD, hk⟩ := occR_key ho
    subst hd
    refine List.mem_flatMap.mpr ⟨(D, ρ.frame.instance.definition),
      List.mem_zipIdx_iff_getElem?.mpr hD, List.mem_flatMap.mpr ⟨ρ.frame.instance, ?_,
        List.mem_map.mpr ⟨_, hk, rfl⟩⟩⟩
    rw [Finset.mem_toList]
    unfold instOn
    rw [List.mem_toFinset]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ρ, hρ, rfl⟩, by simp⟩
  have := (List.subperm_of_subset hinj hsub).length_le
  rw [List.length_map] at this
  exact this.trans (slots_length_le hB)

/-! ## `ChainRoom` from the slots of the chains -/

/-- **`ChainCounts` with every bound on the chains replaced by `Q`**: every chain in what the rule
of `π` takes from its frame, or makes, satisfies `Q`. -/
def ChainsHold (Q : List Place → Prop) (M : Memo) (π : Place) : Prop :=
  match π.expr with
  | .self => ∀ cs, ChainI π.frame.instance cs → Q cs
  | .binder k => ∀ v, π.frame.binders[k]? = some (.ready v) → ∀ cs, ChainV v cs → Q cs
  | .given l _ => ∀ v, π.frame.instance.argument l = some (.ready v) → ∀ cs, ChainV v cs → Q cs
  | .apply _ _ args => ∀ a ∈ args, ∀ cs, ChainT (.pending a.2 π.frame) cs → Q cs
  | .list es _ => ∀ e ∈ es, ∀ cs, ChainT (.pending e π.frame) cs → Q cs
  | .map l b => ∀ (v : Value) (ts : List Thunk), M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        ∀ cs, ChainT (.pending b (π.frame.extend (.map l b) t (j + 1))) cs → Q cs
  | _ => True

theorem chainI_nodup' {i : Instance} {cs : List Place} (h : ChainI i cs) : cs.Nodup :=
  nodup_of_desc (chainI_desc h).2

/-- Every chain is duplicate-free and has its tails (`ChainTails`), so a bound of its length that
holds of such lists bounds `ChainCounts`. -/
theorem chainCounts_of_hold {n : Nat} {M : Memo} {π : Place} {Q : List Place → Prop}
    (h : ChainsHold Q M π) (hQ : ∀ cs, cs.Nodup → ChainTails cs → Q cs → cs.length ≤ n) :
    ChainCounts n M π := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc => hQ cs (chainI_nodup' hc) (chainI_tails hc) (h cs hc)
  | binder k =>
    exact fun v hv cs hc => hQ cs (chainV_nodup hc) (chainV_tails hc) (h v hv cs hc)
  | given l fb =>
    exact fun v hv cs hc => hQ cs (chainV_nodup hc) (chainV_tails hc) (h v hv cs hc)
  | apply f k args =>
    exact fun a ha cs hc => hQ cs (chainT_nodup hc) (chainT_tails hc) (h a ha cs hc)
  | list es ty =>
    exact fun x hx cs hc => hQ cs (chainT_nodup hc) (chainT_tails hc) (h x hx cs hc)
  | map l b =>
    exact fun v ts hm hv j t ht cs hc =>
      hQ cs (chainT_nodup hc) (chainT_tails hc) (h v ts hm hv j t ht cs hc)
  | _ => trivial

end OutcomeChain

namespace OutcomeReach

open OutcomeChain Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **Premise (the slots of the chains)**: at a reached place that is no unknown element and no
list operator whose list may change, for a step of its rule over outcomes of the world, every chain
in what the rule takes from its frame or makes is of tied places, in frames from which no place of a
chain in them forks (`NoFork`, Claim A by `oneSlot_of_noFork`), with at most `framesOf d` instances
of each definition `d` (Claim B, `FramesOn`). -/
def ChainSlots (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => (∀ ρ ∈ cs, ∃ r l, TiedW w A ρ r l) ∧ (∀ ρ ∈ cs, NoFork ρ.frame) ∧
      FramesOn w.ctx.prog A w.rowLimit cs) M π

/-- **Every reached place is good, in a frame made by the world** (`reached_made` with its
premise `ReadsGood` discharged by OE run 9's `readsGood`). -/
theorem reached_made_good {π : Place} (h : Reached w A π) :
    GoodP w A π ∧ FramesSitedProof.HoldF (Made w A) π.frame :=
  reached_made (fun π σ => readsGood π σ) h

/-- The depth limit of a world with a reached place is `Program.bound` at its row limit. -/
theorem reached_depthLimit {π : Place} (h : Reached w A π) :
    w.depthLimit = w.ctx.prog.bound A w.rowLimit := by
  obtain ⟨c, L, es, e, -, hw, -⟩ := h
  rcases hw with rfl | rfl <;> rfl

/-- **`ChainRoom` from the slots of the chains.** -/
theorem chainRoom_of_chainSlots (h : ChainSlots w A) : ChainRoom w A := by
  intro π M rs o hπ hel hch hs hv
  rw [reached_depthLimit hπ]
  exact chainCounts_of_hold (h π M rs o hπ hel hch hs hv)
    fun cs hn ht ⟨htied, hnf, hB⟩ => length_le_bound hn htied (oneSlot_of_noFork ht hnf) hB

/-- **`WorldDepth` from the slots of the chains.** -/
theorem worldDepth_of_chainSlots (h : ChainSlots w A) : WorldDepth w A :=
  worldDepth_of_chainRoom (chainRoom_of_chainSlots h)

end OutcomeReach

end Lemma.Ir
