module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Occ

/-! A typed expression names members that exist: every occurrence of a typed expression satisfies
`Program.MembersOf` (the premise of `Decide.long`). -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

theorem zip_mem_of_len {α β : Type} (es : List α) (ts : List β) (h : es.length = ts.length)
    {e : α} (he : e ∈ es) : ∃ t, (e, t) ∈ es.zip ts := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ⟨ts[i]'(by omega), by
    have : (es.zip ts)[i]'(by simp; omega) = (es[i], ts[i]'(by omega)) := by simp
    rw [← this]; exact List.getElem_mem _⟩

/-- A typed expression names members that exist, and its parts are typed in scopes of the same
definition. -/
theorem typed_local {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    P.MembersOf Γ.definition e ∧
      ∀ p ∈ e.parts, ∃ (Γ' : Scope) (T' : Ty), Γ'.definition = Γ.definition ∧ Typed P Γ' p T' := by
  induction h with
  | sub _ _ _ ih => exact ih
  | boolean => exact ⟨trivial, by simp [Expr.parts]⟩
  | number => exact ⟨trivial, by simp [Expr.parts]⟩
  | text => exact ⟨trivial, by simp [Expr.parts]⟩
  | given hT hw hf ih =>
    refine ⟨by simp [Program.MembersOf, hT], ?_⟩
    intro p hp
    simp only [Expr.parts, Option.mem_toList] at hp
    exact ⟨_, _, rfl, hf p hp⟩
  | «name» h hw => exact ⟨by simp [Program.MembersOf, h], by simp [Expr.parts]⟩
  | binder => exact ⟨trivial, by simp [Expr.parts]⟩
  | self => exact ⟨trivial, by simp [Expr.parts]⟩
  | project he hm hw ih =>
    refine ⟨?_, ?_⟩
    · intro d' hd'
      obtain ⟨T', hT', -⟩ := hm d' hd'
      simp [hT']
    · intro p hp
      simp only [Expr.parts, List.mem_singleton] at hp
      subst hp
      exact ⟨_, _, rfl, he⟩
  | @apply Γ f n args ha hb hw _ =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact hw.2 _ (Finset.mem_singleton_self _)
    · intro a hmem
      have h2 := (ha a hmem).2
      rcases hd : (P.definitions[f]?).bind (·.member a.1) with _ | m
      · simp [hd] at h2
      · simp
    · intro p hp
      simp only [Expr.parts, List.mem_map] at hp
      obtain ⟨a, hmem, rfl⟩ := hp
      obtain ⟨T, hT⟩ := (ha a hmem).1
      exact ⟨_, _, rfl, hb a hmem T hT⟩
  | unit hne hf hss hi ht hone hd hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_map] at hp
    obtain ⟨f, hf', rfl⟩ := hp
    obtain ⟨s, hs⟩ := zip_mem_of_len _ _ hss.symm hf'
    exact ⟨_, _, rfl, hi _ hs⟩
  | prim hl hts ho hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts] at hp
    obtain ⟨t, ht⟩ := zip_mem_of_len _ _ hl hp
    exact ⟨_, _, rfl, hts _ ht⟩
  | range hlo hhi => 
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hlo⟩
    · exact ⟨_, _, rfl, hhi⟩
  | lower h =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_singleton] at hp
    subst hp; exact ⟨_, _, rfl, h⟩
  | upper h =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_singleton] at hp
    subst hp; exact ⟨_, _, rfl, h⟩
  | member hx he =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hx⟩
    · exact ⟨_, _, rfl, he⟩
  | and h =>
    refine ⟨trivial, ?_⟩
    intro p hp
    exact ⟨_, _, rfl, h p hp⟩
  | or h =>
    refine ⟨trivial, ?_⟩
    intro p hp
    exact ⟨_, _, rfl, h p hp⟩
  | choose hd hc hb hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨b, hbm, rfl | rfl⟩
    · exact ⟨_, _, rfl, hd⟩
    · exact ⟨_, _, rfl, hc b hbm⟩
    · exact ⟨_, _, rfl, hb b hbm⟩
  | violate hl h ha hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts] at hp
    obtain ⟨t, ht⟩ := zip_mem_of_len _ _ hl.symm hp
    exact ⟨_, _, rfl, h _ ht⟩
  | list h hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    exact ⟨_, _, rfl, h p hp⟩
  | append ha hb hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, ha⟩
    · exact ⟨_, _, by rfl, hb⟩
  | map hl hb =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hb⟩
  | filter hl hc =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hc⟩
  | sort hl hk ho =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hk⟩
  | find hl hc =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hc⟩
  | any hl hc =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hc⟩
  | all hl hc =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hc⟩
  | sum hl hb hT hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hb⟩
  | product hl hb hT =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hb⟩
  | top hl hc =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, _, rfl, hl⟩
    · exact ⟨_, _, by rfl, hc⟩
  | first hl =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_singleton] at hp
    subst hp; exact ⟨_, _, rfl, hl⟩
  | last hl =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_singleton] at hp
    subst hp; exact ⟨_, _, rfl, hl⟩
  | unique hl hs hk =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_singleton] at hp
    subst hp; exact ⟨_, _, rfl, hl⟩
  | index hl hs hk hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_singleton] at hp
    subst hp; exact ⟨_, _, rfl, hl⟩
  | lookup ht hl hk hw =>
    refine ⟨trivial, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨_, _, rfl, ht⟩
    · obtain ⟨t, htm⟩ := zip_mem_of_len _ _ hl hp
      exact ⟨_, _, rfl, hk _ htm⟩

/-- Every subexpression of a typed expression is typed in a scope of the same definition. -/
theorem typed_sub {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) {u : Expr}
    (hu : u.Sub e) : ∃ (Γ' : Scope) (T' : Ty), Γ'.definition = Γ.definition ∧ Typed P Γ' u T' := by
  unfold Expr.Sub at hu
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Γ, T, rfl, h⟩
  | head hab _ ih =>
    obtain ⟨Γ', T', hd, hT⟩ := ih
    obtain ⟨Γ'', T'', hd2, hT2⟩ := (typed_local hT).2 _ hab
    exact ⟨Γ'', T'', hd2.trans hd, hT2⟩

/-- Every occurrence of a typed expression names members that exist. -/
theorem typed_occMembers {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T)
    (x : Ann) : P.OccMembers Γ.definition x e := by
  intro o ho
  obtain ⟨Γ', T', hd, hT⟩ := typed_sub h (occ_sub 0 x e o ho)
  have := (typed_local hT).1
  rwa [hd] at this

/-- Every subexpression of a typed expression names members that exist. -/
theorem typed_subMembers {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    P.SubMembers Γ.definition e := by
  intro u hu
  obtain ⟨Γ', T', hd, hT⟩ := typed_sub h hu
  have := (typed_local hT).1
  rwa [hd] at this

end Lemma.Link
