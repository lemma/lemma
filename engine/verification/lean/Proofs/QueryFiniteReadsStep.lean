module
public import Proofs.QueryFiniteReadsBase

/-! Part Fin (b) of the finite world, the rule of a good place other than a `given`: the places it
reads are its parts, the member of an instance that a part below it may be, the unit sizes of such
instances, the elements of a list that its list operand may have (at positions up to its length),
and the places and keys that forcing such an element reads. Each set is finite when the places below
it are (`finIH`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## Helpers -/

theorem finB_thunkInsts_finite (hR : RankedWorld w A) {π q : Place} (hIH : finIH w A π)
    {t : Thunk} (ht : t ∈ finBElems w A π q) : {j | ForceOut w t (.val (.inst j))}.Finite := by
  obtain ⟨ts, ⟨hq, v, hv, hl⟩, htt⟩ := ht
  exact fin_thunk_insts hR hIH hq.1 hq.2 (ElemFrom.list hv hl htt)

theorem finB_parts_finite (Φ : Frame) (e : Expr) :
    {ρ : Place | ∃ p ∈ e.parts, ρ = ⟨Φ, p⟩}.Finite := by
  refine (List.finite_toSet (e.parts.map fun p => (⟨Φ, p⟩ : Place))).subset ?_
  rintro ρ ⟨p, hp, rfl⟩
  exact List.mem_map_of_mem hp

/-- A rule all of whose reads are parts in its frame reads finitely many places. -/
theorem finB_partsOnly {Φ : Frame} {e : Expr}
    (hsub : ∀ M rs o, AStep w M ⟨Φ, e⟩ rs o → ∀ ρ ∈ rs, ∃ p ∈ e.parts, ρ = ⟨Φ, p⟩) :
    (finBReads w ⟨Φ, e⟩).Finite := by
  refine (finB_parts_finite Φ e).subset ?_
  rintro ρ ⟨M, rs, o, h, -, hρ⟩
  exact hsub M rs o h ρ hρ

theorem finB_gets_parts {Φ : Frame} {es : List Expr} {ρ : Place}
    (h : ρ ∈ es.map fun e => (⟨Φ, e⟩ : Place)) : ∃ p ∈ es, ρ = ⟨Φ, p⟩ := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

/-- The rule of a place that is no `given`, projection, pick, `unique` or `index` is its `Step`. -/
theorem finB_step_or {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place} {o : Outcome}
    (h : AStep w M ⟨Φ, e⟩ rs o) (hg : ∀ l fb, e ≠ .given l fb)
    (hp : ∀ x l ds ty, e ≠ .project x l ds ty) (hf : ∀ l, e ≠ .first l) (hl : ∀ l, e ≠ .last l)
    (hfd : ∀ l c, e ≠ .find l c) (hu : ∀ l, e ≠ .unique l) (hi : ∀ l, e ≠ .index l) :
    Step w.ctx M ⟨Φ, e⟩ rs o := by
  cases h with
  | step hs => exact hs
  | supplied => exact absurd rfl (hg _ _)
  | openReads => exact absurd rfl (hg _ _)
  | member => exact absurd rfl (hp _ _ _ _)
  | head => exact absurd rfl (hf _)
  | tail => exact absurd rfl (hl _)
  | found => exact absurd rfl (hfd _ _)
  | keys hx => rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all

/-! ## Rules that read only their parts -/

theorem finB_reads_simple {Φ : Frame} {e : Expr}
    (he : (∃ b, e = .boolean b) ∨ (∃ q, e = .number q) ∨ (∃ s, e = .text s) ∨ e = .self ∨
      (∃ f n args, e = .apply f n args) ∨ (∃ es ty, e = .list es ty) ∨
      (∃ op es, e = .prim op es) ∨ (∃ lo hi, e = .range lo hi) ∨ (∃ x, e = .lower x) ∨
      (∃ x, e = .upper x) ∨ (∃ x r, e = .member x r) ∨ (∃ es, e = .and es) ∨
      (∃ es, e = .or es) ∨ (∃ d bs ty, e = .choose d bs ty) ∨ (∃ g es ty, e = .violate g es ty) ∨
      (∃ a b, e = .append a b) ∨ (∃ l n, e = .top l n) ∨ (∃ t ks, e = .lookup t ks)) :
    (finBReads w ⟨Φ, e⟩).Finite := by
  refine finB_partsOnly fun M rs o h ρ hρ => ?_
  rcases he with ⟨b, rfl⟩ | ⟨q, rfl⟩ | ⟨s, rfl⟩ | rfl | ⟨f, n, args, rfl⟩ | ⟨es, ty, rfl⟩ |
    ⟨op, es, rfl⟩ | ⟨lo, hi, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, r, rfl⟩ | ⟨es, rfl⟩ | ⟨es, rfl⟩ |
    ⟨d, bs, ty, rfl⟩ | ⟨g, es, ty, rfl⟩ | ⟨a, b, rfl⟩ | ⟨l, n, rfl⟩ | ⟨t, ks, rfl⟩
  all_goals have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  all_goals cases hs
  all_goals first
    | (simp at hρ; done)
    | exact finB_gets_parts hρ
    | (rename_i hJ _
       exact finB_gets_parts (finB_junction_sub hJ ρ hρ))
    | (rename_i hC
       obtain ⟨p, hp, rfl⟩ := finB_chooses_sub hC ρ hρ
       refine ⟨p, ?_, rfl⟩
       simp only [Expr.parts, List.mem_cons, List.mem_flatMap, List.mem_reverse] at hp ⊢
       rcases hp with rfl | ⟨b, hb, hp⟩
       · exact Or.inl rfl
       · exact Or.inr ⟨b, hb, by rcases hp with rfl | rfl <;> simp⟩)

/-! ## Names, binders, sizes -/

theorem finB_reads_name {Φ : Frame} {l : Nat} : (finBReads w ⟨Φ, .name l⟩).Finite := by
  refine (finB_sub (s := {ρ : Place | ∃ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ ρ = ⟨Φ.instance.frame l, m.expr⟩}) ?_).subset ?_
  · rintro x ⟨D, m, hD, hm, rfl⟩ y ⟨D', m', hD', hm', rfl⟩
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    rfl
  · rintro ρ ⟨M, rs, o, h, -, hρ⟩
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | «name» hD hm _ =>
      simp only [List.mem_singleton] at hρ
      exact ⟨_, _, hD, hm, hρ⟩

theorem finB_reads_binder {Φ : Frame} {k : Nat} : (finBReads w ⟨Φ, .binder k⟩).Finite := by
  refine (Set.Finite.biUnion (fin_option Φ.binders[k]? id) fun t _ =>
    List.finite_toSet t.reads).subset ?_
  rintro ρ ⟨M, rs, o, h, -, hρ⟩
  have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  cases hs with
  | binder ht hF =>
    rw [finB_forces_reads hF] at hρ
    exact Set.mem_biUnion ⟨_, ht, rfl⟩ hρ

theorem finB_reads_sizeOf {Φ : Frame} {m u : Nat} : (finBReads w ⟨Φ, .sizeOf m u⟩).Finite := by
  refine (finB_sub (s := {ρ : Place | ∃ D e, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧
      D.size m u = some e ∧ ρ = ⟨Φ, e⟩}) ?_).subset ?_
  · rintro x ⟨D, e, hD, he, rfl⟩ y ⟨D', e', hD', he', rfl⟩
    rw [hD] at hD'
    cases hD'
    rw [he] at he'
    cases he'
    rfl
  · rintro ρ ⟨M, rs, o, h, -, hρ⟩
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs with
    | sizeOf _ hD he _ _ =>
      simp only [List.mem_singleton] at hρ
      exact ⟨_, _, hD, he, hρ⟩

/-! ## Projections -/

/-- The places of the member `l` of an instance. -/
def finBMember (P : Program) (j : Instance) (l : Nat) : Set Place :=
  {ρ | ∃ D m, P.definitions[j.definition]? = some D ∧ D.member l = some m ∧ ρ = ⟨j.frame l, m.expr⟩}

theorem finB_member_finite (P : Program) (j : Instance) (l : Nat) :
    (finBMember P j l).Finite := by
  refine finB_sub ?_
  rintro x ⟨D, m, hD, hm, rfl⟩ y ⟨D', m', hD', hm', rfl⟩
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rfl

theorem finB_reads_project (hR : RankedWorld w A) {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} (hg : GoodP w A ⟨Φ, .project e l ds ty⟩)
    (hIH : finIH w A ⟨Φ, .project e l ds ty⟩) :
    (finBReads w ⟨Φ, .project e l ds ty⟩).Finite := by
  refine ((Set.finite_singleton (⟨Φ, e⟩ : Place)).union (Set.Finite.biUnion
    (finB_insts_finite (q := ⟨Φ, e⟩) hIH) fun j _ => finB_member_finite w.ctx.prog j l)).subset ?_
  rintro ρ ⟨M, rs, o, h, hr, hρ⟩
  have hlow := fun x (hx : x ∈ rs) => finB_low hR hg h hr hx
  cases h with
  | step hs =>
    cases hs with
    | project he hD hm _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_biUnion
          ⟨hlow _ List.mem_cons_self, hr _ List.mem_cons_self _ he⟩ ⟨_, _, hD, hm, rfl⟩)
    | projectNone =>
      simp only [List.mem_singleton] at hρ
      exact Or.inl hρ
  | member hj hD hm _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion ⟨hlow _ List.mem_cons_self, hj⟩ ⟨_, _, hD, hm, rfl⟩)
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-! ## Units -/

theorem finB_reads_unit (hR : RankedWorld w A) {Φ : Frame} {fs : List (Expr × Nat × Nat × Int)}
    (hg : GoodP w A ⟨Φ, .unit fs⟩) (hIH : finIH w A ⟨Φ, .unit fs⟩) :
    (finBReads w ⟨Φ, .unit fs⟩).Finite := by
  have hP := List.finite_toSet (fs.map fun f => (⟨Φ, f.1⟩ : Place))
  refine (hP.union (Set.Finite.biUnion hP fun q _ => Set.Finite.biUnion
    (finB_insts_finite (q := q) hIH) fun j _ => List.finite_toSet
      ((fs.map fun f => (f.2.1, f.2.2.1)).map fun nm =>
        (⟨j.sizeFrame, .sizeOf nm.1 nm.2⟩ : Place)))).subset ?_
  rintro ρ ⟨M, rs, o, h, hr, hρ⟩
  have hlow := fun x (hx : x ∈ rs) => finB_low hR hg h hr hx
  have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  cases hs with
  | unit hG _ _ =>
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact Or.inl hρ
    · obtain ⟨k, nm, j, hnm, hos, rfl⟩ := QuerySimGiven.sizePlaces_mem hρ
      obtain ⟨p, hp, hM⟩ := RKB.gets_get hG k _ hos
      have hpm := List.mem_of_getElem? hp
      refine Or.inr (Set.mem_biUnion hpm (Set.mem_biUnion
        ⟨hlow _ (List.mem_append_left _ hpm), hr _ (List.mem_append_left _ hpm) _ hM⟩ ?_))
      exact List.mem_map_of_mem (f := fun nm : Nat × Nat => (⟨j.sizeFrame, .sizeOf nm.1 nm.2⟩ : Place))
        (List.mem_of_getElem? hnm)

end Rank

end QueryDepthW

end Lemma.Ir
