module
public import Proofs.QueryDemand
public import Proofs.QueryRenameKeys

/-! **The sets of `must`**: the set of keys that `must` gives for a place
(`machine.rs`, `Musts::compute`), defined by well-founded recursion on `μ` in the accepting world
with the clauses of `Musts::form_set` (`formSet`, `chooseSet`) and of `strict_parts` (`mustRule`),
is exactly `Must` at every good place (`must_set_iff`), so at the place of every entry of an answer
(`must_set_entry`). A place and its canonical place have the same set (`must_canon`,
`mustSet_canon`), so the Rust computes it once per canonical place.

The recursion calls itself only on places lower in `μ`; at a good place every place its rules need
(`MustNeeds`) is good and lower (`mustNeeds_props`), so the set unfolds to its rule over the sets of
those places (`mustSet_eq`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The rule of a set -/

/-- `MustChoose` over sets, the branches in the order they are read (`Musts::choose_set` and
`branch_set` over the branches reversed): the set of the default when there is no branch; otherwise
the set of the first condition, joined with the meet of the set of its body and that of the rest. -/
noncomputable def chooseSet (S : Place → Set Key) (Φ : Frame) : List (Expr × Expr) → Expr → Set Key
  | [], d => S ⟨Φ, d⟩
  | (cond, body) :: rest, d => S ⟨Φ, cond⟩ ∪ (S ⟨Φ, body⟩ ∩ chooseSet S Φ rest d)

/-- The set by the rule of the form of a place (`Musts::form_set`), from the sets `S` of the places
it needs: the argument of a bound `given`; the key of a `given` with no argument, no fallback and no
position `0` on its path; the member of a name; the thunk of a binder not at the position `0`; the
meet over the operands of a non-empty `and` or `or`; `chooseSet` over the branches reversed; the set
of the operand of a projection, joined with the meet over the members in every instance it may be;
every key for `violate`; no key otherwise. -/
noncomputable def formSet (w : World) (S : Place → Set Key) (Φ : Frame) : Expr → Set Key
  | .given l fb =>
    match Φ.instance.argument l with
    | some (.pending e Φ') => S ⟨Φ', e⟩
    | some (.ready _) => ∅
    | none => if fb = none ∧ Segment.position 0 ∉ Φ.instance.path then {Φ.keyOf l} else ∅
  | .name l =>
    match w.ctx.prog.definitions[Φ.instance.definition]? with
    | some D =>
      match D.member l with
      | some m => S ⟨Φ.instance.frame l, m.expr⟩
      | none => ∅
    | none => ∅
  | .binder i =>
    match Φ.binders[i]? with
    | some (.pending e Φ') => if Φ.positions[i]? ≠ some 0 then S ⟨Φ', e⟩ else ∅
    | _ => ∅
  | .and es => if es = [] then ∅ else {k | ∀ p ∈ es, k ∈ S ⟨Φ, p⟩}
  | .or es => if es = [] then ∅ else {k | ∀ p ∈ es, k ∈ S ⟨Φ, p⟩}
  | .choose d bs _ => chooseSet S Φ bs.reverse d
  | .project e l _ _ =>
    S ⟨Φ, e⟩ ∪ {k | ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∀ D m,
      w.ctx.prog.definitions[j.definition]? = some D → D.member l = some m →
        k ∈ S ⟨j.frame l, m.expr⟩}
  | .violate _ _ _ => Set.univ
  | _ => ∅

/-- The set of a place from the sets `S` of the places it needs (`Musts::compute`): the set by the
rule of its form, joined with the sets of its strict parts (`strict_parts`, `union_of`). -/
noncomputable def mustRule (w : World) (S : Place → Set Key) (π : Place) : Set Key :=
  formSet w S π.frame π.expr ∪ {k | ∃ p ∈ π.expr.strictParts, k ∈ S ⟨π.frame, p⟩}

/-- **The set of `must` of a place**: its rule over the sets of the places lower in `μ`, by
well-founded recursion on `μ`. A place its rule needs that is not lower has no key; at a good place
there is none (`mustSet_eq`). -/
noncomputable def mustSet (w : World) (A : Annotations) : Place → Set Key :=
  (InvImage.wf (μ w A) wellFounded_lt).fix fun π rec =>
    mustRule w (fun σ => if h : μ w A σ < μ w A π then rec σ h else ∅) π

/-! ## Unfolding -/

theorem chooseSet_congr {S S' : Place → Set Key} {Φ : Frame} {d : Expr} (hd : S ⟨Φ, d⟩ = S' ⟨Φ, d⟩) :
    ∀ {bs : List (Expr × Expr)}, (∀ b ∈ bs, S ⟨Φ, b.1⟩ = S' ⟨Φ, b.1⟩ ∧ S ⟨Φ, b.2⟩ = S' ⟨Φ, b.2⟩) →
      chooseSet S Φ bs d = chooseSet S' Φ bs d
  | [], _ => by simp [chooseSet, hd]
  | (cond, body) :: rest, h => by
    have h0 := h (cond, body) (by simp)
    simp only [chooseSet]
    rw [h0.1, h0.2, chooseSet_congr hd fun b hb => h b (by simp [hb])]

/-- The rule of a place depends only on the sets of the places it needs. -/
theorem mustRule_congr {S S' : Place → Set Key} {π : Place}
    (h : ∀ σ, MustNeeds w π σ → S σ = S' σ) : mustRule w S π = mustRule w S' π := by
  obtain ⟨Φ, x⟩ := π
  unfold mustRule
  have hs : {k | ∃ p ∈ x.strictParts, k ∈ S ⟨Φ, p⟩} = {k | ∃ p ∈ x.strictParts, k ∈ S' ⟨Φ, p⟩} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun p => and_congr_right fun hp => by rw [h _ (.strict hp)]
  simp only at hs ⊢
  rw [hs]
  congr 1
  cases x with
  | given l fb =>
    cases ha : Φ.instance.argument l with
    | none => simp [formSet, ha]
    | some t =>
      cases t with
      | ready v => simp [formSet, ha]
      | pending e Φ' => simp [formSet, ha, h _ (.bound ha)]
  | «name» l =>
    cases hD : w.ctx.prog.definitions[Φ.instance.definition]? with
    | none => simp [formSet, hD]
    | some D =>
      cases hm : D.member l with
      | none => simp [formSet, hD, hm]
      | some m => simp [formSet, hD, hm, h _ (.name hD hm)]
  | binder i =>
    cases ht : Φ.binders[i]? with
    | none => simp [formSet, ht]
    | some t =>
      cases t with
      | ready v => simp [formSet, ht]
      | pending e Φ' =>
        by_cases hj : Φ.positions[i]? = some 0
        · simp [formSet, ht, hj]
        · simp [formSet, ht, hj, h _ (.binder ht hj)]
  | and es =>
    simp only [formSet]
    split_ifs
    · rfl
    · ext k
      simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun p => imp_congr_right fun hp => by rw [h _ (.and hp)]
  | or es =>
    simp only [formSet]
    split_ifs
    · rfl
    · ext k
      simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun p => imp_congr_right fun hp => by rw [h _ (.or hp)]
  | choose d bs ty =>
    simp only [formSet]
    refine chooseSet_congr (h _ (.choose (Or.inl rfl))) fun b hb => ?_
    have hb' : b ∈ bs := List.mem_reverse.1 hb
    exact ⟨h _ (.choose (Or.inr ⟨b, hb', Or.inl rfl⟩)), h _ (.choose (Or.inr ⟨b, hb', Or.inr rfl⟩))⟩
  | project e l ds ty =>
    simp only [formSet]
    rw [h _ .operand]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun D => forall_congr' fun m =>
      forall_congr' fun hD => forall_congr' fun hm => ?_
    rw [h _ (.member hj hD hm)]
  | _ => rfl

/-- **The set of a good place is its rule over the sets of the places it needs.** -/
theorem mustSet_eq (E : Env w A L) {π : Place} (hg : GoodP w A π) :
    mustSet w A π = mustRule w (mustSet w A) π := by
  unfold mustSet
  rw [WellFounded.fix_eq]
  refine mustRule_congr fun σ hσ => ?_
  rw [dite_eq_left_of_eq_true (eq_true (mustNeeds_props E hg hσ).2)]

/-- `chooseSet` over the branches reversed is the fold of `Musts::choose_set`: from the set of the
default, each branch in order joins the set of its condition with the meet of the set of its body
and the set so far. -/
theorem chooseSet_reverse (S : Place → Set Key) (Φ : Frame) (d : Expr) (bs : List (Expr × Expr)) :
    chooseSet S Φ bs.reverse d =
      bs.foldl (fun v b => S ⟨Φ, b.1⟩ ∪ (S ⟨Φ, b.2⟩ ∩ v)) (S ⟨Φ, d⟩) := by
  rw [← List.reverse_reverse bs, List.foldl_reverse, List.reverse_reverse]
  induction bs.reverse with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨cond, body⟩ := b
    simp only [chooseSet, List.foldr_cons, ih]

/-! ## `Must` is the set -/

variable {c : Ctx}

/-- The places that a `choose` needs, its default and the condition and body of every branch, are
good and lower. -/
theorem choose_needs (E : Env (c.accepting A L) A L) {Φ : Frame} {d : Expr}
    {bs : List (Expr × Expr)} {ty : Ty} (hg : GoodP (c.accepting A L) A ⟨Φ, .choose d bs ty⟩)
    {p : Expr} (hp : p = d ∨ ∃ b ∈ bs, p = b.1 ∨ p = b.2) :
    GoodP (c.accepting A L) A ⟨Φ, p⟩ ∧
      μ (c.accepting A L) A ⟨Φ, p⟩ < μ (c.accepting A L) A ⟨Φ, .choose d bs ty⟩ :=
  mustNeeds_props E hg (.choose hp)

mutual

/-- `Must` gives keys of the set (by induction on `Must`). -/
theorem must_mem (E : Env (c.accepting A L) A L) {π : Place} {k : Key} (h : Must c A L π k) :
    GoodP (c.accepting A L) A π → k ∈ mustSet (c.accepting A L) A π :=
  match h with
  | @MustFor.given _ _ Φ l hb hp => fun hg => by
    rw [mustSet_eq E hg]
    left
    simp [formSet, hb, hp]
  | @MustFor.bound _ _ Φ Φ' l fb e k hb h => fun hg => by
    rw [mustSet_eq E hg]
    left
    have ih := must_mem E h (mustNeeds_props E hg (.bound hb)).1
    simpa [formSet, hb] using ih
  | @MustFor.name _ _ Φ l D m k hD hm h => fun hg => by
    rw [mustSet_eq E hg]
    left
    have ih := must_mem E h (mustNeeds_props E hg (.name hD hm)).1
    have hD' : (c.accepting A L).ctx.prog.definitions[Φ.instance.definition]? = some D := hD
    simpa [formSet, hD', hm] using ih
  | @MustFor.binder _ _ Φ Φ' i e k ht hj h => fun hg => by
    rw [mustSet_eq E hg]
    left
    have ih := must_mem E h (mustNeeds_props E hg (.binder ht hj)).1
    simpa [formSet, ht, hj] using ih
  | @MustFor.strict _ _ Φ e p k hp h => fun hg => by
    rw [mustSet_eq E hg]
    right
    exact ⟨p, hp, must_mem E h (mustNeeds_props E hg (.strict hp)).1⟩
  | @MustFor.and _ _ Φ es k hne h => fun hg => by
    rw [mustSet_eq E hg]
    left
    simp only [formSet, hne, ite_false]
    exact fun p hp => must_mem E (h p hp) (mustNeeds_props E hg (.and hp)).1
  | @MustFor.or _ _ Φ es k hne h => fun hg => by
    rw [mustSet_eq E hg]
    left
    simp only [formSet, hne, ite_false]
    exact fun p hp => must_mem E (h p hp) (mustNeeds_props E hg (.or hp)).1
  | @MustFor.choose _ _ Φ d bs ty k h => fun hg => by
    rw [mustSet_eq E hg]
    left
    simp only [formSet]
    exact mustChoose_mem E h (fun b hb => ⟨(choose_needs E hg
      (Or.inr ⟨b, List.mem_reverse.1 hb, Or.inl rfl⟩)).1, (choose_needs E hg
      (Or.inr ⟨b, List.mem_reverse.1 hb, Or.inr rfl⟩)).1⟩) (choose_needs E hg (Or.inl rfl)).1
  | @MustFor.operand _ _ Φ e l ds ty k h => fun hg => by
    rw [mustSet_eq E hg]
    left
    exact Or.inl (must_mem E h (mustNeeds_props E hg .operand).1)
  | @MustFor.member _ _ Φ e l ds ty k h => fun hg => by
    rw [mustSet_eq E hg]
    left
    refine Or.inr fun j hj D m hD hm => ?_
    exact must_mem E (h j hj D m hD hm) (mustNeeds_props E hg (.member hj hD hm)).1
  | @MustFor.violate _ _ Φ g es ty k => fun hg => by
    rw [mustSet_eq E hg]
    left
    simp [formSet]
termination_by structural h

/-- `MustChoose` gives keys of `chooseSet`. -/
theorem mustChoose_mem (E : Env (c.accepting A L) A L) {Φ : Frame} {bs : List (Expr × Expr)}
    {d : Expr} {k : Key} (h : MustChoose c A L Φ bs d k) :
    (∀ b ∈ bs, GoodP (c.accepting A L) A ⟨Φ, b.1⟩ ∧ GoodP (c.accepting A L) A ⟨Φ, b.2⟩) →
      GoodP (c.accepting A L) A ⟨Φ, d⟩ →
      k ∈ chooseSet (mustSet (c.accepting A L) A) Φ bs d :=
  match h with
  | .default h => fun _ hd => must_mem E h hd
  | @MustChooseFor.cond _ _ Φ cond body d rest k h => fun hb _ =>
    Or.inl (must_mem E h (hb (cond, body) (by simp)).1)
  | @MustChooseFor.ways _ _ Φ cond body d rest k hb hr => fun hbs hd =>
    Or.inr ⟨must_mem E hb (hbs (cond, body) (by simp)).2,
      mustChoose_mem E hr (fun b hb' => hbs b (by simp [hb'])) hd⟩
termination_by structural h

end

/-- Keys of `chooseSet` are keys of `MustChoose`, when they are keys of `Must` at every place it
reads. -/
theorem chooseSet_must {Φ : Frame} {d : Expr} {k : Key}
    (hd : k ∈ mustSet (c.accepting A L) A ⟨Φ, d⟩ → Must c A L ⟨Φ, d⟩ k) :
    ∀ {bs : List (Expr × Expr)},
      (∀ b ∈ bs, (k ∈ mustSet (c.accepting A L) A ⟨Φ, b.1⟩ → Must c A L ⟨Φ, b.1⟩ k) ∧
        (k ∈ mustSet (c.accepting A L) A ⟨Φ, b.2⟩ → Must c A L ⟨Φ, b.2⟩ k)) →
      k ∈ chooseSet (mustSet (c.accepting A L) A) Φ bs d → MustChoose c A L Φ bs d k
  | [], _, h => .default (hd h)
  | (cond, body) :: rest, hb, h => by
    have h0 := hb (cond, body) (by simp)
    rcases h with h | ⟨h1, h2⟩
    · exact .cond (h0.1 h)
    · exact .ways (h0.2 h1) (chooseSet_must hd (fun b hb' => hb b (by simp [hb'])) h2)

/-- Keys of the set are keys of `Must` (by induction on `μ`). -/
theorem mem_must (E : Env (c.accepting A L) A L) (π : Place) :
    GoodP (c.accepting A L) A π → ∀ k, k ∈ mustSet (c.accepting A L) A π → Must c A L π k := by
  induction π using (InvImage.wf (μ (c.accepting A L) A) wellFounded_lt).induction with
  | _ π ih =>
    intro hg k hk
    have ihN : ∀ σ, MustNeeds (c.accepting A L) π σ → k ∈ mustSet (c.accepting A L) A σ →
        Must c A L σ k := fun σ hσ =>
      ih σ (mustNeeds_props E hg hσ).2 (mustNeeds_props E hg hσ).1 k
    rw [mustSet_eq E hg] at hk
    obtain ⟨Φ, x⟩ := π
    rcases hk with hk | ⟨p, hp, hk⟩
    swap
    · exact .strict hp (ihN _ (.strict hp) hk)
    cases x with
    | given l fb =>
      cases ha : Φ.instance.argument l with
      | none =>
        simp only [formSet, ha] at hk
        split_ifs at hk with hc
        · obtain ⟨rfl, hp⟩ := hc
          rw [Set.mem_singleton_iff.1 hk]
          exact .given ha hp
        · exact hk.elim
      | some t =>
        cases t with
        | ready v => simp [formSet, ha] at hk
        | pending e Φ' =>
          simp only [formSet, ha] at hk
          exact .bound ha (ihN _ (.bound ha) hk)
    | «name» l =>
      cases hD : (c.accepting A L).ctx.prog.definitions[Φ.instance.definition]? with
      | none => simp [formSet, hD] at hk
      | some D =>
        cases hm : D.member l with
        | none => simp [formSet, hD, hm] at hk
        | some m =>
          simp only [formSet, hD, hm] at hk
          exact .name hD hm (ihN _ (.name hD hm) hk)
    | binder i =>
      cases ht : Φ.binders[i]? with
      | none => simp [formSet, ht] at hk
      | some t =>
        cases t with
        | ready v => simp [formSet, ht] at hk
        | pending e Φ' =>
          by_cases hj : Φ.positions[i]? = some 0
          · simp [formSet, ht, hj] at hk
          · simp only [formSet, ht, ne_eq, hj, not_false_eq_true, ite_true] at hk
            exact .binder ht hj (ihN _ (.binder ht hj) hk)
    | and es =>
      simp only [formSet] at hk
      split_ifs at hk with hne
      · exact hk.elim
      · exact .and hne fun p hp => ihN _ (.and hp) (hk p hp)
    | or es =>
      simp only [formSet] at hk
      split_ifs at hk with hne
      · exact hk.elim
      · exact .or hne fun p hp => ihN _ (.or hp) (hk p hp)
    | choose d bs ty =>
      simp only [formSet] at hk
      refine .choose (chooseSet_must (ihN _ (.choose (Or.inl rfl))) (fun b hb => ?_) hk)
      have hb' : b ∈ bs := List.mem_reverse.1 hb
      exact ⟨ihN _ (.choose (Or.inr ⟨b, hb', Or.inl rfl⟩)),
        ihN _ (.choose (Or.inr ⟨b, hb', Or.inr rfl⟩))⟩
    | project e l ds ty =>
      simp only [formSet] at hk
      rcases hk with hk | hk
      · exact .operand (ihN _ .operand hk)
      · exact .member fun j hj D m hD hm => ihN _ (.member hj hD hm) (hk j hj D m hD hm)
    | violate g es ty => exact .violate
    | _ => simp [formSet] at hk

/-- **`must` is the set.** At a good place of the accepting world, the keys of `Must` are
exactly those of `mustSet`. -/
theorem must_set_iff (hS : Setup c A L) {π : Place} (hg : GoodP (c.accepting A L) A π) (k : Key) :
    Must c A L π k ↔ k ∈ mustSet (c.accepting A L) A π :=
  ⟨fun h => must_mem (env_accepting hS) h hg, mem_must (env_accepting hS) π hg k⟩

/-- **Mandatory keys at the place of an entry of an answer.** -/
theorem must_set_entry {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (k : Key) :
    Must c A L e.place k ↔ k ∈ mustSet (c.accepting A L) A e.place :=
  must_set_iff hS (answer_good_accepting hS _ hT e he) k

/-! ## Canonical places share the set -/

/-- **A place and its canonical place must have the same keys** (`must_iff` at every root
swapped). -/
theorem must_canon {ch : Key → Key} (hch : ClassChoice (c.accepting A L) ch) {s : Nat}
    {π π' : Place} (h : Canon (c.accepting A L) ch s π π') (k : Key) :
    Must c A L π k ↔ Must c A L π' k := by
  induction h with
  | stop => exact Iff.rfl
  | @swap s n π π' hf hs hr hb h ih =>
    refine Iff.trans ?_ ih
    by_cases he : ch ((Place.path π).take n) = (Place.path π).take n
    · rw [next_self he]
    · rw [next_swap he]
      obtain ⟨dd, hrr⟩ := hr he
      exact must_iff (hch.rep _ dd hrr) (oF_mono (fun k hk => hk.elim Or.inl Or.inl) (hb he)) k

/-- **A good place and its canonical place have the same set**, so `must` computes it once per
canonical place. -/
theorem mustSet_canon (hS : Setup c A L) {ch : Key → Key}
    (hch : ClassChoice (c.accepting A L) ch) {s : Nat} {π π' : Place}
    (h : Canon (c.accepting A L) ch s π π') (hg : GoodP (c.accepting A L) A π) :
    mustSet (c.accepting A L) A π = mustSet (c.accepting A L) A π' := by
  have hg' := (canon_props (env_accepting hS) hch h).1.2 hg
  ext k
  rw [← must_set_iff hS hg k, ← must_set_iff hS hg' k]
  exact must_canon hch h k

end Demand

end Lemma.Ir
