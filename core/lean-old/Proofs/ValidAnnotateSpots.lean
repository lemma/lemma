import Proofs.ValidLiterals

/-! Part 2c of `TreesValid`: the spots of a tree, and what is asked of them. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidAnnotate

open Specification Arranging ir.program Valid

variable {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {K W : Nat}
  {t : ir.tree.Program}

/-! ## Lists -/

theorem pair_left {α β : Type} {r : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ r l m) : ∀ {i : Nat} {a : α}, l[i]? = some a →
    ∃ b, m[i]? = some b ∧ r a b := by
  induction h with
  | nil => intro i a ha; simp at ha
  | cons h _ ih =>
    intro i a ha
    cases i with
    | zero =>
      simp at ha
      subst ha
      exact ⟨_, rfl, h⟩
    | succ i => exact ih ha

theorem pair_right {α β : Type} {r : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ r l m) : ∀ {i : Nat} {b : β}, m[i]? = some b →
    ∃ a, l[i]? = some a ∧ r a b := by
  induction h with
  | nil => intro i a ha; simp at ha
  | cons h _ ih =>
    intro i a ha
    cases i with
    | zero =>
      simp at ha
      subst ha
      exact ⟨_, rfl, h⟩
    | succ i => exact ih ha

theorem filter_fewer {α β : Type} {h : α → Option β} {l : List α} {x : α} (hx : x ∈ l)
    (hn : h x = none) : (l.filterMap h).length < l.length := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  rw [List.filterMap_append, List.filterMap_cons_none hn]
  have h1 := List.length_filterMap_le h l₁
  have h2 := List.length_filterMap_le h l₂
  simp only [List.length_append, List.length_cons]
  omega

theorem flat_part {α β : Type} {l : List α} {g : α → List β} {a : α} (ha : a ∈ l) :
    (g a).length ≤ (l.flatMap g).length ∧ ∀ x ∈ g a, x ∈ l.flatMap g := by
  refine ⟨?_, fun x hx => List.mem_flatMap.mpr ⟨a, ha, hx⟩⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

theorem flat_each {α β : Type} {l : List α} {g : α → List β} (h : ∀ a ∈ l, g a ≠ []) :
    l.length ≤ (l.flatMap g).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := List.length_pos_iff.mpr (h a (by simp))
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-! ## Definitions and spots -/

theorem tree_def (hP : TreeProgram t P) {f : Nat} {D : Meaning.Definition}
    (hD : P.definitions[f]? = some D) : ∃ d, t.definitions.val[f]? = some d ∧
      TreeDefinition t.definitions.val f d D := by
  obtain ⟨hl, h⟩ := hP.definitions
  have hf := (List.getElem?_eq_some_iff.mp hD).1
  rw [← hl] at hf
  exact ⟨_, List.getElem?_eq_getElem hf, h f _ D (List.getElem?_eq_getElem hf) hD⟩

theorem def_tree (hP : TreeProgram t P) {f : Nat} {d : ir.tree.Definition}
    (hd : t.definitions.val[f]? = some d) : ∃ D, P.definitions[f]? = some D ∧
      TreeDefinition t.definitions.val f d D := by
  obtain ⟨hl, h⟩ := hP.definitions
  have hf := (List.getElem?_eq_some_iff.mp hd).1
  rw [hl] at hf
  exact ⟨_, List.getElem?_eq_getElem hf, h f d _ hd (List.getElem?_eq_getElem hf)⟩

theorem parameter_at {f x : Nat} {q : ir.tree.Parameter}
    (h : Spot.parameterAt t f x = some q) : ∃ d, t.definitions.val[f]? = some d ∧
      d.parameters.val[x]? = some q := by
  simpa [Spot.parameterAt, Option.bind_eq_some_iff] using h

/-- A spot with terms is in a definition of the tree, or is a root binding term. -/
theorem spot_def {s : Spot} {ts : List ir.tree.Term} (h : s.terms t = some ts) {f : Nat}
    (hf : s.definition = some f) : ∃ d, t.definitions.val[f]? = some d := by
  cases s <;> cases hf <;>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  case default.refl => obtain ⟨q, hq, -⟩ := h; obtain ⟨d, hd, -⟩ := parameter_at hq; exact ⟨d, hd⟩
  case owner.refl => obtain ⟨q, hq, -⟩ := h; obtain ⟨d, hd, -⟩ := parameter_at hq; exact ⟨d, hd⟩
  case predicate.refl => obtain ⟨q, hq, -⟩ := h; obtain ⟨d, hd, -⟩ := parameter_at hq; exact ⟨d, hd⟩
  all_goals obtain ⟨d, hd, -⟩ := h; exact ⟨d, hd⟩

theorem site_of {s : Spot} {f : Nat} {d : ir.tree.Definition} (hf : s.definition = some f)
    (hd : t.definitions.val[f]? = some d) : s.site t = siteOf t.definitions.val f d := by
  simp [Spot.site, hf, hd]

theorem site_root {s : Spot} (hf : s.definition = none) :
    s.site t = ⟨t.definitions.val, t.definitions.val.length, [], 0⟩ := by
  simp [Spot.site, hf]

theorem spot_length {s : Spot} {ts : List ir.tree.Term} (h : s.terms t = some ts) :
    ts.length ≤ (programTerms t).length ∧ ∀ x ∈ ts, x ∈ programTerms t := by
  cases hf : s.definition with
  | none =>
    cases s with
    | root g =>
      simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨i, hi, h⟩ := h
      obtain rfl := Option.some.inj h
      have := flat_part (g := fun i : ir.tree.Implicit => i.root.val) (List.mem_of_getElem? hi)
      refine ⟨this.1.trans ?_, fun x hx => ?_⟩
      · simp only [programTerms, rootTerms, List.length_append]
        omega
      · exact List.mem_append_right _ (this.2 x hx)
    | _ => cases hf
  | some f =>
    obtain ⟨d, hd⟩ := spot_def h hf
    obtain ⟨spots, -, hm, he⟩ := spot_terms hd
    have h1 := flat_part (g := fun s : Spot => (s.terms t).getD []) ((hm s).mpr ⟨hf, ts, h⟩)
    simp only [h, Option.getD_some, ← he] at h1
    have h2 := flat_part (g := definitionTerms) (List.mem_of_getElem? hd)
    refine ⟨(h1.1.trans h2.1).trans ?_, fun x hx => ?_⟩
    · simp only [programTerms, List.length_append]
      omega
    · exact List.mem_append_left _ (h2.2 x (h1.2 x hx))

/-- Every term of a tree is in a spot. -/
theorem term_spot {x : ir.tree.Term} (h : x ∈ programTerms t) :
    ∃ s : Spot, ∃ ts, ∃ i : Nat, s.terms t = some ts ∧ ts[i]? = some x := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨spots, -, hm, he⟩ := spot_terms hf
    rw [he] at hx
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨-, ts, hts⟩ := (hm s).mp hs
    rw [hts] at hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨s, ts, i, hts, hi⟩
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨.root g, _, j, by simp [Spot.terms, hg], hj⟩

/-- The terms of a spot are one tree, of what is whole. -/
theorem spot_trees (hP : TreeProgram t P) {s : Spot} {ts : List ir.tree.Term}
    (h : s.terms t = some ts) : ∃ before n, Trees t.definitions.val before n ts 1 ∧
      (∀ f, s.definition = some f → before = f ∧ ∀ b, s = .body f b → n = b) ∧
      (s.definition = none → n = 0) := by
  have hw := meaning_whole t P hP
  cases s with
  | root g =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, h⟩ := h
    obtain rfl := Option.some.inj h
    exact ⟨_, _, hw.implicits i (List.mem_of_getElem? hi), fun f hf => (nomatch hf), fun _ => rfl⟩
  | body f b =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, x, hx, h⟩ := h
    obtain rfl := Option.some.inj h
    refine ⟨_, _, (hw.definitions f d hd).operators b x hx, fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => by cases hc; rfl⟩
  | default f x =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, e, he, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨d, hd, hx⟩ := parameter_at hq
    refine ⟨_, _, (hw.definitions f d hd).defaults q (List.mem_of_getElem? hx) e he,
      fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => (nomatch hc)⟩
  | owner f x =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, e, he, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨d, hd, hx⟩ := parameter_at hq
    refine ⟨_, _, (hw.definitions f d hd).owners q (List.mem_of_getElem? hx) e he,
      fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => (nomatch hc)⟩
  | predicate f x c =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, e, he, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨d, hd, hx⟩ := parameter_at hq
    refine ⟨_, _, (hw.definitions f d hd).predicates q (List.mem_of_getElem? hx) e
      (List.mem_of_getElem? he), fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => (nomatch hc)⟩
  | result f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, x, hx, h⟩ := h
    obtain rfl := Option.some.inj h
    refine ⟨_, _, (hw.definitions f d hd).bodies x (List.mem_of_getElem? hx),
      fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => (nomatch hc)⟩
  | provider f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, x, hx, h⟩ := h
    obtain rfl := Option.some.inj h
    refine ⟨_, _, (hw.definitions f d hd).providers x (List.mem_of_getElem? hx),
      fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => (nomatch hc)⟩
  | scale f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, x, hx, h⟩ := h
    obtain rfl := Option.some.inj h
    refine ⟨_, _, (hw.definitions f d hd).scales x (List.mem_of_getElem? hx),
      fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => (nomatch hc)⟩
  | literal f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, x, hx, h⟩ := h
    obtain rfl := Option.some.inj h
    refine ⟨_, _, (hw.definitions f d hd).literals x (List.mem_of_getElem? hx),
      fun g hg => ?_, fun h => (nomatch h)⟩
    cases hg
    exact ⟨rfl, fun c hc => (nomatch hc)⟩

/-- A tree begins with a term without parts. -/
theorem trees_head {ds : List ir.tree.Definition} {before n k : Nat} {ts : List ir.tree.Term}
    (h : Trees ds before n ts k) : (ts = [] ∧ k = 0) ∨
      ∃ x, ts.head? = some x ∧ partCount x.form = 0 := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @term ts x k hr _ ih =>
    right
    rcases ih with ⟨rfl, hk⟩ | ⟨y, hy, hp⟩
    · exact ⟨x, rfl, by omega⟩
    · refine ⟨y, ?_, hp⟩
      rw [List.head?_append, hy]
      rfl

theorem trees_some {ds : List ir.tree.Definition} {before n : Nat} {ts : List ir.tree.Term}
    (h : Trees ds before n ts 1) : ts ≠ [] := by
  rcases trees_head h with ⟨-, h⟩ | ⟨x, hx, -⟩
  · omega
  · rintro rfl
    cases hx

/-- A spot has a term. -/
theorem spot_some (hP : TreeProgram t P) {s : Spot} {ts : List ir.tree.Term}
    (h : s.terms t = some ts) : ts ≠ [] := by
  obtain ⟨_, _, h, -⟩ := spot_trees hP h
  exact trees_some h

/-- A list operator has the body after that of its own spot, if it is in one. -/
theorem body_later (hP : TreeProgram t P) {f b c : Nat} {ts : List ir.tree.Term}
    (h : (Spot.body f b).terms t = some ts) {x : ir.tree.Term} (hx : x ∈ ts)
    (hb : bodyOf x.form = some c) : c < b := by
  obtain ⟨before, n, h, hf, -⟩ := spot_trees hP h
  obtain ⟨-, h1⟩ := hf f rfl
  have := TreesAccepted.refers_body (TreesAccepted.trees_refer h x hx) hb
  have := h1 b rfl
  omega

/-- There are fewer bodies than terms. -/
theorem bodies_few (hP : TreeProgram t P) {f : Nat} {d : ir.tree.Definition}
    (hd : t.definitions.val[f]? = some d) {b : Nat} (hb : b < d.bodies.val.length) :
    d.bodies.val.length + 1 ≤ (programTerms t).length := by
  have hm := List.mem_of_getElem? hd
  have ho := hP.used.operators d hm
  have h2 := flat_part (g := definitionTerms) hm
  have h3 : d.bodies.val.length + 1 ≤ (definitionTerms d).length := by
    have he := congrArg List.length ho
    rw [List.length_range] at he
    have hs : (Spot.body f b).terms t = some d.bodies.val[b].terms.val := by
      simp [Spot.terms, hd, hb]
    obtain ⟨before, n, ht, -⟩ := spot_trees hP hs
    rcases trees_head ht with ⟨-, h⟩ | ⟨x, hx, hp⟩
    · omega
    · have hx : x ∈ d.bodies.val[b].terms.val := List.mem_of_mem_head? hx
      have hx' : x ∈ definitionTerms d := by
        simp only [definitionTerms, List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inl (.inl (.inl ⟨_, List.getElem_mem hb, hx⟩))))
      have hn : bodyOf x.form = none := by
        generalize x.form = g at hp
        cases g with
        | Sum s =>
          simp only [partCount] at hp
          split at hp <;> omega
        | Each op b => simp [partCount] at hp
        | _ => rfl
      have := filter_fewer (h := fun x => bodyOf (ir.tree.Term.form x)) hx' hn
      omega
  refine h3.trans (h2.1.trans ?_)
  simp only [programTerms, List.length_append]
  omega

/-- A body has one operator. -/
theorem operator_spot (hP : TreeProgram t P) {f b : Nat} {us : List ir.tree.Term}
    (h : (Spot.body f b).terms t = some us) : ∃ s : Spot, ∃ ts, ∃ i : Nat, ∃ x, s.definition = some f ∧
      s.terms t = some ts ∧ ts[i]? = some x ∧ bodyOf x.form = some b := by
  simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, y, hy, -⟩ := h
  have ho := hP.used.operators d (List.mem_of_getElem? hd)
  have hb : b ∈ List.range d.bodies.val.length :=
    List.mem_range.mpr (List.getElem?_eq_some_iff.mp hy).1
  rw [← ho] at hb
  obtain ⟨x, hx, hb⟩ := List.mem_filterMap.mp hb
  obtain ⟨spots, -, hm, he⟩ := spot_terms hd
  rw [he] at hx
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨hs, ts, hts⟩ := (hm s).mp hs
  rw [hts] at hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  exact ⟨s, ts, i, x, hs, hts, hi, hb⟩

/-- Terms that map to distinct values: a value is of one term. -/
theorem filter_once {α : Type} {h : α → Option Nat} : ∀ {l : List α}, (l.filterMap h).Nodup →
    ∀ {i j : Nat} {x y : α} {b : Nat}, l[i]? = some x → l[j]? = some y → h x = some b →
    h y = some b → i = j
  | [], _, i, j, x, y, b, hx, _, _, _ => by simp at hx
  | a :: l, hn, i, j, x, y, b, hx, hy, hb, hc => by
    cases ha : h a with
    | none =>
      rw [List.filterMap_cons_none ha] at hn
      cases i with
      | zero => simp at hx; subst hx; rw [ha] at hb; cases hb
      | succ i => cases j with
        | zero => simp at hy; subst hy; rw [ha] at hc; cases hc
        | succ j => rw [filter_once hn (i := i) (j := j) hx hy hb hc]
    | some c =>
      rw [List.filterMap_cons_some ha, List.nodup_cons] at hn
      have no : ∀ {k : Nat} {z : α}, l[k]? = some z → h z ≠ some c := fun hz he =>
        hn.1 (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hz, he⟩)
      cases i with
      | zero => cases j with
        | zero => rfl
        | succ j =>
          simp at hx hy
          subst hx
          rw [ha] at hb
          cases hb
          exact absurd hc (no hy)
      | succ i => cases j with
        | zero =>
          simp at hx hy
          subst hy
          rw [ha] at hc
          cases hc
          exact absurd hb (no hx)
        | succ j => rw [filter_once hn.2 (i := i) (j := j) hx hy hb hc]

/-- The operator of a body is at one place. -/
theorem operator_once (hP : TreeProgram t P) {f b : Nat} {s s' : Spot} {ts ts' : List ir.tree.Term}
    {i i' : Nat} {x x' : ir.tree.Term} (hs : s.definition = some f) (hs' : s'.definition = some f)
    (ht : s.terms t = some ts) (ht' : s'.terms t = some ts') (hx : ts[i]? = some x)
    (hx' : ts'[i']? = some x') (hb : bodyOf x.form = some b) (hb' : bodyOf x'.form = some b) :
    s = s' ∧ i = i' := by
  obtain ⟨d, hd⟩ := spot_def ht hs
  obtain ⟨spots, -, hm, he⟩ := spot_terms hd
  have ho := hP.used.operators d (List.mem_of_getElem? hd)
  have hn : ((definitionTerms d).filterMap fun x => bodyOf x.form).Nodup := by
    rw [ho]
    exact List.nodup_range
  rw [he, List.filterMap_flatMap, List.nodup_flatMap] at hn
  have hi := (hm s).mpr ⟨hs, ts, ht⟩
  have hi' := (hm s').mpr ⟨hs', ts', ht'⟩
  have e : s = s' := by
    by_contra hne
    have h1 : b ∈ ((s.terms t).getD []).filterMap fun x => bodyOf x.form := by
      rw [ht]
      exact List.mem_filterMap.mpr ⟨x, List.mem_of_getElem? hx, hb⟩
    have h2 : b ∈ ((s'.terms t).getD []).filterMap fun x => bodyOf x.form := by
      rw [ht']
      exact List.mem_filterMap.mpr ⟨x', List.mem_of_getElem? hx', hb'⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi'
    rcases Nat.lt_trichotomy j k with h | rfl | h
    · exact List.pairwise_iff_getElem.mp hn.2 j k hj hk h h1 h2
    · exact hne rfl
    · exact List.pairwise_iff_getElem.mp hn.2 k j hk hj h h2 h1
  subst e
  rw [ht] at ht'
  obtain rfl := Option.some.inj ht'
  have := hn.1 s hi
  simp only [ht, Option.getD_some] at this
  exact ⟨rfl, filter_once this hx hx' hb hb'⟩

/-- The number of parameters of a spot is that of its definition. -/
theorem spot_count (hP : TreeProgram t P) (s : Spot) : ∀ d D, s.definition = some d →
    P.definitions[d]? = some D → D.parameters.length = (s.site t).count := by
  intro d D hd hD
  obtain ⟨y, hy, hT⟩ := tree_def hP hD
  rw [site_of hd hy]
  exact hT.parameters.length_eq.symm

/-! ## Declared types -/

theorem measured_written (c : Nat) (T : Ty) :
    (writtenType c T).base.measured = (measureOf T).map (writtenMeasure c) := by
  have e : (writtenType c T).base = writtenBase c T.base := by
    unfold writtenType
    split <;> rfl
  rw [e]
  unfold measureOf
  cases T.base with
  | Range x => cases x <;> rfl
  | _ => rfl

theorem usize_le (x : Usize) : x.val ≤ Usize.max := by scalar_tac

theorem vec_le {α : Type} (v : alloc.vec.Vec α) : v.val.length ≤ Usize.max := v.property

theorem origin_one {c : Nat} {o : Owned} {π : Meaning.Path} {ds : Finset Nat}
    (h : writtenOrigin c o = .one π ds) : ∃ path, o = .By path ∧
      π.labels = path.labels.val.map (·.val) := by
  cases o with
  | By path =>
    simp only [writtenOrigin, Meaning.Origin.one.injEq] at h
    exact ⟨path, rfl, by rw [← h.1]; rfl⟩
  | _ => simp [writtenOrigin] at h

/-- The path of a written type is written. -/
theorem written_path {c : Nat} {T : Ty} {m : Meaning.MeasureType} {π : Meaning.Path}
    {ds : Finset Nat} (hm : (writtenType c T).base.measured = some m) (ho : m.origin = .one π ds) :
    ∃ m' path, measureOf T = some m' ∧ m'.owned = .By path ∧
      π.labels = path.labels.val.map (·.val) := by
  rw [measured_written] at hm
  obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨path, hp, he⟩ := origin_one ho
  exact ⟨m', path, hm', hp, he⟩

theorem written_fine (c : Nat) (T : Ty) : TyFine (writtenType c T) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m π ds hm ho
    obtain ⟨-, path, -, -, he⟩ := written_path hm ho
    refine ⟨by rw [he, List.length_map]; exact vec_le _, fun l hl => ?_⟩
    rw [he] at hl
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
    exact usize_le x
  · intro ds parts n h
    have e : (writtenType c T).base = writtenBase c T.base := by
      unfold writtenType
      split <;> rfl
    rw [e] at h
    cases hb : T.base with
    | Index x =>
      rw [hb] at h
      simp only [writtenBase, Meaning.Base.index.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨by rw [List.length_map]; exact vec_le _, usize_le _⟩
    | _ => rw [hb] at h; cases h
  · intro E n h
    unfold writtenType at h
    split at h
    · cases h
    · cases h
      exact usize_le _

/-- What `Valid.TypesRoomy` says of a type. -/
theorem declared_fine {c : Nat} {T : Ty} (hl : ∀ n, T.list = some n → n.val ≤ K)
    (hp : ∀ m path, measureOf T = some m → m.owned = .By path →
      path.labels.val.length + W ≤ Usize.max) : DeclaredFine K W (writtenType c T) := by
  refine ⟨written_fine c T, ?_, ?_⟩
  · intro E n h
    unfold writtenType at h
    split at h
    · cases h
    · next m hm =>
      cases h
      exact hl m hm
  · intro m π ds hm ho
    obtain ⟨m', path, hm', hp', he⟩ := written_path hm ho
    rw [he, List.length_map]
    exact hp m' path hm' hp'

theorem greatest (w M : Nat) (hw : w ≤ M) : ∀ l : List Nat, (∀ n ∈ l, (n + 1) * w ≤ M) →
    ∃ K, 1 ≤ K ∧ K * w ≤ M ∧ ∀ n ∈ l, n ≤ K
  | [], _ => ⟨1, le_rfl, by omega, by simp⟩
  | n :: l, h => by
    obtain ⟨K, h1, h2, h3⟩ := greatest w M hw l fun m hm => h m (by simp [hm])
    rcases Nat.le_total K (n + 1) with hk | hk
    · refine ⟨n + 1, by omega, h n (by simp), fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have := h3 m hm
        omega
    · refine ⟨K, h1, h2, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · exact h3 m hm

theorem fine_of (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hlists : ∀ T ∈ declaredTypes t, ∀ n, T.list = some n →
      (n.val + 1) * (programTerms t).length ≤ Usize.max)
    (hpaths : ∀ T ∈ declaredTypes t, ∀ m path, measureOf T = some m → m.owned = .By path →
      path.labels.val.length + (programTerms t).length ≤ Usize.max)
    (hc : termCount t ≤ planning.sizes.SIZE.val) :
    ∃ K, Fine P S K (programTerms t).length := by
  have hsize : planning.sizes.SIZE.val = 1048576 := by simp [planning.sizes.SIZE]
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  unfold termCount at hc
  have hw : (programTerms t).length ≤ Usize.max := by omega
  obtain ⟨K, h1, h2, h3⟩ := greatest _ _ hw
    ((declaredTypes t).filterMap fun T => T.list.map (·.val)) (fun n hn => by
      obtain ⟨T, hT, hn⟩ := List.mem_filterMap.mp hn
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hn
      exact hlists T hT m hm)
  have fine : ∀ T ∈ declaredTypes t, ∀ c, DeclaredFine K (programTerms t).length (writtenType c T) :=
    fun T hT c => declared_fine (fun n hn => h3 _ (List.mem_filterMap.mpr ⟨T, hT, by rw [hn]; rfl⟩))
      (hpaths T hT)
  have inDef : ∀ {f : Nat} {d : ir.tree.Definition}, t.definitions.val[f]? = some d → ∀ T,
      T ∈ d.parameters.val.map (·.declared) ++ d.outlets.val.map (·.declared) →
      T ∈ declaredTypes t := fun hd T hT =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hd, hT⟩)
  refine ⟨K, h1, h2, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f D x hD hx
    obtain ⟨d, hd, hT⟩ := tree_def hP hD
    obtain ⟨q, hq, -⟩ := pair_right hT.parameters (List.getElem?_eq_getElem hx)
    rw [hS.parameter f x d q hd hq]
    exact fine _ (inDef hd _ (List.mem_append_left _
      (List.mem_map.mpr ⟨q, List.mem_of_getElem? hq, rfl⟩))) _
  · intro f D x hD hx
    obtain ⟨d, hd, hT⟩ := tree_def hP hD
    obtain ⟨q, hq, -⟩ := pair_right hT.results (List.getElem?_eq_getElem hx)
    rw [hS.result f x d q hd hq]
    exact fine _ (inDef hd _ (List.mem_append_right _
      (List.mem_map.mpr ⟨q, List.mem_of_getElem? hq, rfl⟩))) _
  · intro g hg
    obtain ⟨i, hi, -⟩ := pair_right hP.implicits (List.getElem?_eq_getElem hg)
    rw [hS.implicit g i hi]
    exact fine _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_of_getElem? hi, rfl⟩)) _
  · intro D hD q hq
    obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hD
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨d, hd, hT⟩ := tree_def hP hf
    obtain ⟨y, hy, h⟩ := pair_right hT.parameters hx
    rw [← h.label]
    exact usize_le _
  · intro D hD q hq
    obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hD
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨d, hd, hT⟩ := tree_def hP hf
    obtain ⟨y, hy, h⟩ := pair_right hT.results hx
    rw [← h.1]
    exact usize_le _
  · intro D hD
    obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hD
    obtain ⟨d, hd, hT⟩ := tree_def hP hf
    rw [← hT.parameters.length_eq, ← hT.results.length_eq]
    have hm := List.mem_of_getElem? hd
    have hp : d.parameters.val.length ≤
        (t.definitions.val.map (·.parameters.val.length)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨d, hm, rfl⟩)
    have ho : d.outlets.val.length ≤ (d.outlets.val.flatMap (·.body.val)).length :=
      flat_each fun o ho =>
        trees_some (((meaning_whole t P hP).definitions f d hd).bodies o ho)
    have hd' : (d.outlets.val.flatMap (·.body.val)).length ≤ (definitionTerms d).length := by
      simp only [definitionTerms, List.length_append]
      omega
    have hd'' := (flat_part (g := definitionTerms) hm).1
    have : (t.definitions.val.flatMap definitionTerms).length ≤ (programTerms t).length := by
      simp only [programTerms, List.length_append]
      omega
    omega
  · rw [← hP.definitions.1]
    exact vec_le _
  · rw [← hP.families.1]
    exact vec_le _
  · intro units hu
    obtain ⟨F, hF⟩ := List.mem_iff_getElem?.mp hu
    obtain ⟨hl, h⟩ := hP.families
    have hlt := (List.getElem?_eq_some_iff.mp hF).1
    rw [← hl] at hlt
    rw [← (h F _ _ (List.getElem?_eq_getElem hlt) hF).1]
    exact vec_le _
  · intro F u xs hx d hd
    simp only [Meaning.Program.unit, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
    obtain ⟨scales, hF, hu⟩ := hx
    obtain ⟨hl, h⟩ := hP.families
    have hlt := (List.getElem?_eq_some_iff.mp hF).1
    rw [← hl] at hlt
    obtain ⟨hl', h'⟩ := h F _ _ (List.getElem?_eq_getElem hlt) hF
    have hlt' := (List.getElem?_eq_some_iff.mp hu).1
    rw [← hl'] at hlt'
    have hs := h' u _ _ (List.getElem?_eq_getElem hlt') hu
    generalize t.families.val[F].units.val[u] = s0 at hs
    cases hs with
    | dynamic hx =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
      obtain ⟨a, ha, he, -⟩ := pair_right hx hi
      have hm := scalesOf_mem (List.mem_filter.mp (List.mem_of_getElem? ha)).1
      rw [← he, ← hP.definitions.1]
      exact (List.getElem?_eq_some_iff.mp hm).1

/-! ## What is asked -/

theorem demanded (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hb : s.isBody = false) (hl : s.isLiteral = false) :
    ∃ h, Demand t P S R s h ∧ TreeTerms (s.site t) ts [h.term] ∧ Deriv P S h := by
  cases s with
  | body => cases hb
  | literal => cases hl
  | default f x =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨q, hq, e, he, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    obtain ⟨d, hd, hx⟩ := parameter_at hq
    obtain ⟨D, hD, hTD⟩ := def_tree hP hd
    obtain ⟨q', hq', h⟩ := pair_left hTD.parameters hx
    have hdef := h.default
    rw [he] at hdef
    cases he' : q'.default with
    | none => rw [he'] at hdef; exact hdef.elim
    | some e' =>
      rw [he'] at hdef
      obtain ⟨L, hL, ht⟩ := ((hT.definitions f D hD).parameters x q' hq').default e' he'
      refine ⟨_, .default (L := L) hD hq' he' (hL R rfl), ?_, derives ht⟩
      rw [site_of rfl hd]
      exact hdef
  | owner f x =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨q, hq, e, he, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    obtain ⟨d, hd, hx⟩ := parameter_at hq
    obtain ⟨D, hD, hTD⟩ := def_tree hP hd
    obtain ⟨q', hq', h⟩ := pair_left hTD.parameters hx
    have hmeas := h.measure
    have hfit := ((hT.definitions f D hD).parameters x q' hq').fits
    cases hm : measureOf q.declared with
    | none =>
      have := hP.used.owners d (List.mem_of_getElem? hd) q (List.mem_of_getElem? hx) hm
      rw [this] at he
      cases he
    | some m =>
      have hbase : (S.parameter f x).base.measured =
          some (writtenMeasure d.parameters.val.length m) := by
        rw [hS.parameter f x d q hd hx, measured_written, hm]
        rfl
      rw [hm, he] at hmeas
      cases hq'm : q'.measure with
      | none => rw [hq'm] at hmeas; exact hmeas.elim
      | some y =>
        obtain ⟨F, ω⟩ := y
        rw [hq'm] at hmeas
        obtain ⟨-, hmeas⟩ := hmeas
        cases ω with
        | none => exact hmeas.elim
        | some ω =>
          cases ho : (writtenMeasure d.parameters.val.length m).origin with
          | one π ds =>
            obtain ⟨ω', h1, h2, L, h3, h4⟩ := hfit.owned _ π ds hbase ho
            rw [hq'm] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            refine ⟨_, .owner (L := L) hD hq' hq'm hbase ho h2 (h3 R rfl).1 (h3 R rfl).2, ?_,
              derives h4⟩
            rw [site_of rfl hd]
            exact hmeas
          | none =>
            have := hfit.unowned _ hbase (by rw [ho]; simp)
            rw [hq'm] at this
            simp at this
          | several =>
            have := hfit.unowned _ hbase (by rw [ho]; simp)
            rw [hq'm] at this
            simp at this
  | predicate f x c =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨q, hq, e, he, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    obtain ⟨d, hd, hx⟩ := parameter_at hq
    obtain ⟨D, hD, hTD⟩ := def_tree hP hd
    obtain ⟨q', hq', h⟩ := pair_left hTD.parameters hx
    obtain ⟨r, hr, -, htree⟩ := pair_left h.predicates he
    refine ⟨_, .predicate hD hq' hr, ?_, derives
      (((hT.definitions f D hD).parameters x q' hq').predicates r (List.mem_of_getElem? hr))⟩
    rw [site_of rfl hd]
    exact htree
  | result f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨d, hd, o, ho, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    obtain ⟨D, hD, hTD⟩ := def_tree hP hd
    obtain ⟨q, hq, -, htree⟩ := pair_left hTD.results ho
    refine ⟨_, .result hD hq, ?_, derives ((hT.definitions f D hD).results r q hq).2⟩
    rw [site_of rfl hd]
    exact htree
  | provider f i =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨d, hd, o, ho, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    obtain ⟨D, hD, hTD⟩ := def_tree hP hd
    obtain ⟨⟨g, e⟩, hq, -, htree⟩ := pair_left hTD.providers ho
    obtain ⟨-, -, L, hL, ht⟩ := (hT.definitions f D hD).providers _ (List.mem_of_getElem? hq)
    refine ⟨_, .provider (L := L) hD hq (hL R rfl), ?_, derives ht⟩
    rw [site_of rfl hd]
    exact htree
  | scale f i =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨d, hd, o, ho, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    have hm := List.mem_of_getElem? hd
    obtain ⟨y, hF, hu⟩ := hP.used.scales d hm o (List.mem_of_getElem? ho)
    obtain ⟨hl, h⟩ := hP.families
    have hlt := (List.getElem?_eq_some_iff.mp hF).1
    rw [hl] at hlt
    obtain ⟨hl', h'⟩ := h _ _ _ hF (List.getElem?_eq_getElem hlt)
    have hlt' := (List.getElem?_eq_some_iff.mp hu).1
    rw [hl'] at hlt'
    have hts := h' _ _ _ hu (List.getElem?_eq_getElem hlt')
    have hunit : P.unit o.family.val o.unit.val = some (P.families[o.family.val][o.unit.val]) := by
      simp [Meaning.Program.unit, hlt, hlt']
    generalize P.families[o.family.val][o.unit.val] = s0 at hts hunit
    cases hts with
    | @dynamic xs hx =>
      have hmem : (f, d, o) ∈ (scalesOf t.definitions.val).filter fun a =>
          a.2.2.family.val = o.family.val ∧ a.2.2.unit.val = o.unit.val := by
        refine List.mem_filter.mpr ⟨?_, by simp⟩
        have : (f, d, o) ∈ d.scales.val.map fun s => (f, d, s) :=
          List.mem_map.mpr ⟨o, List.mem_of_getElem? ho, rfl⟩
        rw [← TreesAccepted.scales_of hd] at this
        exact (List.mem_filter.mp this).1
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
      obtain ⟨⟨g, e⟩, hg, he, htree⟩ := pair_left hx hj
      simp only at he htree
      subst he
      have hmx := List.mem_of_getElem? hg
      obtain ⟨-, -, hall⟩ := hT.units _ _ _ hunit
      obtain ⟨-, L, hL, ht⟩ := hall _ hmx
      refine ⟨_, .scale (L := L) hd ho hunit hmx (hL R rfl), ?_, derives ht⟩
      rw [site_of rfl hd]
      exact htree
  | root g =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨i, hi, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    obtain ⟨e, he, htree⟩ := pair_left hP.implicits hi
    obtain ⟨-, -, L, hL, ht⟩ := hT.implicits g e he
    refine ⟨_, .root (L := L) he (hL R rfl), ?_, derives ht⟩
    rw [site_root rfl]
    exact htree

theorem declared_same {T : Meaning.Ty} (h : DeclaredFine K W T) {w : Nat} (hw : 1 ≤ w) :
    capTy K w T = T :=
  cap_same h.fine fun E n he => (h.length E n he).trans (Nat.le_mul_of_pos_right K hw)

theorem declared_variable {T : Meaning.Ty} (h : DeclaredFine K W T) : capVariable T = T := by
  have := declared_same h (w := 1) le_rfl
  cases T with
  | item E => simpa [capTy, capVariable] using this
  | list E n =>
    simp only [capTy, Meaning.Ty.list.injEq] at this
    simp [capVariable, this.1]

theorem demand_scope (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) (hf : Fine P S K W) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {h : Hyp}
    (hd : Demand t P S R s h) : SpotScope t R s h.scope ∧ ScopeFine P K W h.scope ∧
      capScope h.scope = h.scope ∧ HeightsOk h.scope (s.heights R) 0 ∧
      ∀ w, 1 ≤ w → w ≤ W → capTy K w h.ty = h.ty := by
  have lt : ∀ {f : Nat} {D : Meaning.Definition}, P.definitions[f]? = some D →
      f < P.definitions.length := fun h => (List.getElem?_eq_some_iff.mp h).1
  have plain : ∀ {s : Spot} {Γ : Meaning.Scope} {pr : Bool} {L : Meaning.Level},
      s.isBody = false → s.binderTypes t = [] → Γ.definition = s.definition → pr = s.isProvider →
      Γ.body = false → Γ.binders = [] → s.heights R = [] →
      (∀ d, Γ.definition = some d → d < P.definitions.length) →
      SpotScope t R s (Γ.ranked (some R) pr fun _ => L) ∧
        ScopeFine P K W (Γ.ranked (some R) pr fun _ => L) ∧
        capScope (Γ.ranked (some R) pr fun _ => L) = (Γ.ranked (some R) pr fun _ => L) ∧
        HeightsOk (Γ.ranked (some R) pr fun _ => L) (s.heights R) 0 := by
    intro s Γ pr L h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨⟨h3, by simpa [Meaning.Scope.ranked, h1] using h5, ?_, ⟨_, rfl, rfl, fun _ => h4⟩⟩,
      ⟨h8, ?_, ?_⟩, ?_, ?_⟩
    · simp [Meaning.Scope.ranked, h6, h2]
    · simp [Meaning.Scope.ranked, h6]
    · simp [Meaning.Scope.ranked, h6]
    · simp [capScope, Meaning.Scope.ranked, h6]
    · exact ⟨_, rfl, by simp [h6, h7], by simp [h7]⟩
  have and4 : ∀ {a b c d e : Prop}, a ∧ b ∧ c ∧ d → e → a ∧ b ∧ c ∧ d ∧ e :=
    fun h e => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, e⟩
  cases hd with
  | @default f x D q e L hD hq he hL =>
    exact and4 (plain (s := .default f x) rfl rfl rfl rfl rfl rfl rfl fun d hd => by
      cases hd; exact lt hD) fun w hw _ => declared_same
      (hf.parameter f D x hD (List.getElem?_eq_some_iff.mp hq).1) hw
  | @owner f x D q F ω m π ds L hD hq =>
    exact and4 (plain (s := .owner f x) rfl rfl rfl rfl rfl rfl rfl fun d hd => by
      cases hd; exact lt hD) fun w hw _ => rfl
  | @predicate f x c D q r hD hq hr =>
    have hfine := hf.parameter f D x hD (List.getElem?_eq_some_iff.mp hq).1
    obtain ⟨d, hdt, hTD⟩ := tree_def hP hD
    obtain ⟨y, hy, -⟩ := pair_right hTD.parameters hq
    refine ⟨⟨rfl, rfl, ?_, ⟨_, rfl, rfl, fun _ => rfl⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨_, rfl, rfl, ?_⟩,
      fun w _ _ => rfl⟩
    · rw [site_of rfl hdt]
      simp only [Meaning.Scope.ranked, Meaning.Scope.predicate, Spot.binderTypes, Spot.parameterAt,
        hdt, hy, Option.bind_eq_bind, Option.bind_some, Option.toList_some, List.map_cons,
        List.map_nil]
      rw [hS.parameter f x d y hdt hy]
      rfl
    · intro d hd
      cases hd
      exact lt hD
    · have hmax : 4294967295 ≤ Usize.max := by scalar_tac
      simp only [Meaning.Scope.ranked, Meaning.Scope.predicate, List.length_singleton]
      omega
    · intro T hT
      simp only [Meaning.Scope.ranked, Meaning.Scope.predicate, List.mem_singleton] at hT
      subst hT
      exact .inr hfine
    · simp [capScope, Meaning.Scope.ranked, Meaning.Scope.predicate, declared_variable hfine]
    · intro h hh
      simp only [Spot.heights, List.mem_singleton] at hh
      subst hh
      exact .inl ⟨rfl, rfl⟩
  | @result f r D q hD hq =>
    exact and4 (plain (s := .result f r) (L := R.result f r) rfl rfl rfl rfl rfl rfl rfl
      fun d hd => by cases hd; exact lt hD) fun w hw _ => declared_same
      (hf.result f D r hD (List.getElem?_eq_some_iff.mp hq).1) hw
  | @provider f i D g e L hD hq =>
    exact and4 (plain (s := .provider f i) rfl rfl rfl rfl rfl rfl rfl fun d hd => by
      cases hd; exact lt hD) fun w hw _ => declared_same (hf.implicit g
        ((hT.definitions f D hD).providers _ (List.mem_of_getElem? hq)).1) hw
  | @scale f i d s xs e L hd hs' hu hx =>
    exact and4 (plain (s := .scale f i) rfl rfl rfl rfl rfl rfl rfl fun d hd => by
      cases hd; exact hf.declarers _ _ _ hu _ hx) fun w hw _ => rfl
  | @root g e L he =>
    exact and4 (plain (s := .root g) rfl rfl rfl rfl rfl rfl rfl fun d hd => (nomatch hd))
      fun w hw _ => declared_same (hf.implicit g (List.getElem?_eq_some_iff.mp he).1) hw

end Lemma.Proofs.ValidAnnotate
