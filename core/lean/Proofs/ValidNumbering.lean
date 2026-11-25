import Proofs.ValidNumberingLoops

/-! Part 1c of `TreesValid`: a tree is written down as `NumberedAs` says. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidNumbering

open Specification Arranging ir.program Valid TreesAccepted

/-! ## Names -/

theorem put_name {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {T : Term} {n : Nat}
    (h : Put bodies literal found f ps T) :
    termName T = some n ↔ ∃ a, f = .Apply a ∧ a.name.val = n := by
  cases h with
  | apply _ h2 =>
    simp only [termName, Option.some.injEq, h2]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨a, ha, h⟩
      cases ha
      exact h
  | _ =>
    constructor
    · intro h
      cases h
    · rintro ⟨a, ha, -⟩
      cases ha

theorem root_names {t : ir.tree.Program} (ha : Arranged t) {n m : Nat}
    (h : (t.implicits.val.flatMap fun i => own i.root.val)[n]? = some m) : m = n := by
  have hown : (t.implicits.val.flatMap fun i => own i.root.val) =
      (rootTerms t).filterMap fun x => nameOf x.form := by
    unfold rootTerms
    generalize t.implicits.val = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, ih, List.flatMap_cons, List.filterMap_append]
      congr 1
  have hc := ha.rootNames
  unfold CountUp at hc
  rw [hown, hc] at h
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_range] at h2
  exact h2.symm

/-! ## Scales -/

theorem scale_written {t : ir.tree.Program} {N : Places} {scales : List ir.numbering.GivenScale}
    (h : scales.map scaleKey = (spotsOf t.definitions.val).map (spotKey t N)) (F u : Usize) :
    ((scales.filter fun g => decide (g.family = F ∧ g.unit = u)).map
      fun g => (⟨g.definition, g.place⟩ : Declarer)).map (fun x => (x.definition.val, x.term)) =
    ((scaleSpots t).filter fun a => a.2.2.family.val = F.val ∧ a.2.2.unit.val = u.val).map
      fun a => (a.1, N.root t (.scale a.1 a.2.1)) := by
  have key := congrArg (fun l => (l.filter fun q : Nat × Usize × Usize × Usize =>
    decide (q.2.1 = F ∧ q.2.2.1 = u)).map fun q => (q.1, q.2.2.2)) h
  simp only [List.filter_map, List.map_map] at key
  rw [List.map_map]
  refine key.trans ?_
  refine congrArg (List.map _) (List.filter_congr fun a _ => ?_)
  exact decide_eq_decide.mpr (and_congr (UScalar.eq_equiv _ _) (UScalar.eq_equiv _ _))

end Lemma.Proofs.ValidNumbering

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidNumbering TreesAccepted

/-- What was written of a definition is so of a longer stock: it only says what is at places, and the
spots of other definitions are not looked at, but for their literal arguments. -/
theorem DefinitionAt.later {t : ir.tree.Program} {X X' : Stock} {N N' : Places} {f : Usize}
    {z : ir.tree.Definition} {y : Definition} {first last before after : Nat}
    (h : DefinitionAt t X N f z y first last before after) (h1 : X.terms <+: X'.terms)
    (h2 : X.scopes <+: X'.scopes) (h3 : X.binders <+: X'.binders) (h4 : X.literals <+: X'.literals)
    (hs : after ≤ X.scopes.length) (hN : ∀ s : Spot, s.definition = some f.val → Places.Agree N' N s)
    (hl : ∀ g k e, N.literal t g k = some e → N'.literal t g k = some e) :
    DefinitionAt t X' N' f z y first last before after := by
  refine definition_later h h1 h2 h3 h4 hs hN fun s ts hf _ ht => ht.known (fun _ _ hb => hb) hl

/-- A tree is written down as `NumberedAs` says, when nothing is left out. By induction over the
definitions (`write_definition_at`, `DefinitionAt.later`): the places of a definition are added to those
of the ones before, and the literal arguments that are known are those at their places. The nodes of a
definition are from the last of the one before. Then the root binding terms, by `write_tree`, and the
families: the declarers of a unit are the scales of the definitions that are of it, in order. Every scope
is the root's, or between those before and after a definition. -/
theorem numbered {t : ir.tree.Program} {p : Program} (hu : Used t) (ha : Arranged t)
    (h : ir.numbering.number t = ok (some p)) (hp : Counted p) : ∃ N, NumberedAs t p N := by
  obtain ⟨start, w, rest, hparts⟩ := parts h
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hparts.program
  have hsmall : Small rest.terms := by
    have := hp.terms
    rw [p5] at this
    exact this
  have hadds := (write_implicits_adds hparts.implicits).1
  have hsw : Small w.terms := small_before hadds hsmall
  obtain ⟨hd, -⟩ := definitions_counts hu hparts
  obtain ⟨N₁, b, c, hup⟩ := upto_all hu ha hparts hsw (by rw [← p3]; exact hp.scopes)
  -- The root binding terms are in the root scope.
  obtain ⟨N₀, hN₀, hzero⟩ : ∃ N₀ : Places, (∀ s : Spot, s.definition ≠ none → Places.Agree N₀ N₁ s) ∧
      ∀ g, N₀.scope (.root g) = 0#usize := by
    refine ⟨{ N₁ with scope := fun s => if s.definition = none then 0#usize else N₁.scope s },
      fun s hs => ⟨ite_eq_right hs, rfl, rfl, rfl, rfl, rfl⟩, fun g => by simp [Spot.definition]⟩
  have hliterals : ∀ g k, N₀.literal t g k = N₁.literal t g k := fun g k =>
    agree_root_of (hN₀ (.literal g k) (by simp [Spot.definition]))
  obtain ⟨N, r, hr⟩ := roots_all (N₀ := N₀) (fun g k e he => by
    rw [hliterals]
    exact (hup.literals g k e he).2) hzero hparts hsmall
  have hagree : ∀ s : Spot, s.definition ≠ none → Places.Agree N N₁ s := fun s hs =>
    Agree.trans (hr.agree s hs) (hN₀ s hs)
  have hliteral : N.literal t = N₀.literal t := by
    funext g k
    exact agree_root_of (hr.agree (.literal g k) (by simp [Spot.definition]))
  have hnone : N.body t none = fun _ => none := rfl
  have hdl := hd.length
  have hil := hr.length
  -- The definitions.
  have hdef : ∀ (f : Usize) z y, t.definitions.val[f.val]? = some z →
      w.definitions.val[f.val]? = some y → DefinitionAt t
        ⟨p.terms.val, p.scopes.val, p.«variables».val, w.literals.val⟩ N f z y (b f.val)
        (b (f.val + 1)) (c f.val) (c (f.val + 1)) := by
    intro f z y hz hy
    have hlt := (List.getElem?_eq_some_iff.mp hz).1
    refine definition_later (hup.definitions f z y hlt hz hy) ?_ ?_ ?_ (List.prefix_refl _) ?_
      (fun s hs => hagree s (by simp [hs])) ?_
    · rw [p5]
      exact hadds
    · rw [p3]
      exact List.prefix_refl _
    · rw [p4]
      exact List.prefix_refl _
    · have := chain_le hup.chainScopes (i := f.val + 1) (by omega) (Nat.le_refl _)
      rw [hup.lastScope] at this
      exact this
    · intro s ts _ _ ht
      refine ht.known (fun _ _ hb => hb) fun g k e he => ?_
      rw [hliteral, hliterals]
      exact he
  have hfind : ∀ (f : Nat) z, t.definitions.val[f]? = some z → ∃ (u : Usize) (y : Definition),
      u.val = f ∧ w.definitions.val[f]? = some y := by
    intro f z hz
    have hlt := (List.getElem?_eq_some_iff.mp hz).1
    obtain ⟨u, hu⟩ := exists_index t.definitions hlt
    exact ⟨u, _, hu, List.getElem?_eq_getElem (by omega)⟩
  -- The spots.
  have hspot : ∀ (s : Spot) ts f, s.terms t = some ts → s.definition = some f →
      f < t.definitions.val.length ∧ b f ≤ N.first s ∧ N.last s ≤ b (f + 1) ∧
      TreeAt p.terms.val (N.scope s) (N.body t s.definition) (N.literal t) ts (N.first s) (N.last s)
        (N.term s) (N.found s) := by
    intro s ts f hs hf
    obtain ⟨z, hz⟩ := spot_definition hs hf
    obtain ⟨u, y, rfl, hy⟩ := hfind f z hz
    obtain ⟨ht, h1, h2⟩ := (hdef u z y hz hy).trees s ts hf hs
    exact ⟨(List.getElem?_eq_some_iff.mp hz).1, h1, h2, ht⟩
  have hrootSpot : ∀ (g : Nat) i, t.implicits.val[g]? = some i → g < t.implicits.val.length ∧
      N.first (.root g) = r g ∧ N.last (.root g) = r (g + 1) ∧
      TreeAt p.terms.val (N.scope (.root g)) (N.body t none) (N.literal t) i.root.val
        (N.first (.root g)) (N.last (.root g)) (N.term (.root g)) (N.found (.root g)) := by
    intro g i hi
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨h1, h2⟩ := hr.places g hlt
    refine ⟨hlt, h1, h2, ?_⟩
    rw [h1, h2, hr.scopes, hnone, hliteral, p5]
    exact hr.trees g i hlt hi
  have hterms : ∀ (s : Spot) ts, s.terms t = some ts →
      TreeAt p.terms.val (N.scope s) (N.body t s.definition) (N.literal t) ts (N.first s) (N.last s)
        (N.term s) (N.found s) := by
    intro s ts hs
    cases hf : s.definition with
    | some f =>
      have := (hspot s ts f hs hf).2.2.2
      rwa [hf] at this
    | none =>
      obtain ⟨g, i, rfl, hi, rfl⟩ := spot_root hs hf
      exact (hrootSpot g i hi).2.2.2
  have hapart : ∀ (s s' : Spot) ts ts', s.terms t = some ts → s'.terms t = some ts' → s ≠ s' →
      N.last s ≤ N.first s' ∨ N.last s' ≤ N.first s := by
    have hroots : r 0 = b t.definitions.val.length := hr.first.trans hup.last.symm
    have mixed : ∀ (s s' : Spot) ts ts' f, s.terms t = some ts → s'.terms t = some ts' →
        s.definition = some f → s'.definition = none → N.last s ≤ N.first s' := by
      intro s s' ts ts' f hs hs' hf hf'
      obtain ⟨hlt, -, h1, -⟩ := hspot s ts f hs hf
      obtain ⟨g, i, rfl, hi, rfl⟩ := spot_root hs' hf'
      obtain ⟨hg, h2, -, -⟩ := hrootSpot g i hi
      have := chain_le hup.chain (i := f + 1) (by omega) (Nat.le_refl _)
      have := chain_le hr.chain (Nat.zero_le g) (Nat.le_of_lt hg)
      omega
    intro s s' ts ts' hs hs' hne
    cases hf : s.definition with
    | some f =>
      cases hf' : s'.definition with
      | none => exact .inl (mixed s s' ts ts' f hs hs' hf hf')
      | some f' =>
        obtain ⟨hlt, h1, h2, -⟩ := hspot s ts f hs hf
        obtain ⟨hlt', h1', h2', -⟩ := hspot s' ts' f' hs' hf'
        rcases Nat.lt_trichotomy f f' with hff | rfl | hff
        · have := chain_le hup.chain (i := f + 1) (j := f') hff (by omega)
          exact .inl (by omega)
        · obtain ⟨z, hz⟩ := spot_definition hs hf
          obtain ⟨u, y, rfl, hy⟩ := hfind f z hz
          exact (hdef u z y hz hy).apart s s' ts ts' hf hf' hs hs' hne
        · have := chain_le hup.chain (i := f' + 1) (j := f) hff (by omega)
          exact .inr (by omega)
    | none =>
      cases hf' : s'.definition with
      | some f' => exact .inr (mixed s' s ts' ts f' hs' hs hf' hf)
      | none =>
        obtain ⟨g, i, rfl, hi, rfl⟩ := spot_root hs hf
        obtain ⟨g', i', rfl, hi', rfl⟩ := spot_root hs' hf'
        obtain ⟨hg, h1, h2, -⟩ := hrootSpot g i hi
        obtain ⟨hg', h1', h2', -⟩ := hrootSpot g' i' hi'
        rcases Nat.lt_trichotomy g g' with hgg | rfl | hgg
        · have := chain_le hr.chain (i := g + 1) (j := g') hgg (by omega)
          exact .inl (by omega)
        · exact absurd rfl hne
        · have := chain_le hr.chain (i := g' + 1) (j := g) hgg (by omega)
          exact .inr (by omega)
  -- The applications of the root binding terms.
  have hlisted := (number_names h hp.terms).2
  have hmem : ∀ e : Usize, e ∈ p.applications.val ↔
      w.terms.val.length ≤ e.val ∧ (nameAt p.terms.val e).isSome = true := by
    intro e
    have := applications_mem (by simpa using hadds.length_le) hparts.applications e
    rw [deref_val, ← p5] at this
    simpa using this
  have hnamed : ∀ (n : Nat) e, p.applications.val[n]? = some e → nameAt p.terms.val e = some n := by
    intro n e he
    have := congrArg (fun l => l[n]?) hlisted
    simp only [List.getElem?_map, he, Option.map_some] at this
    obtain ⟨m, hm, hn⟩ := Option.map_eq_some_iff.mp this.symm
    rw [root_names ha hm] at hn
    exact hn.symm
  have hnode : ∀ (s : Spot) ts (i : Nat) x n, s.terms t = some ts → ts[i]? = some x →
      (nameAt p.terms.val (N.term s i) = some n ↔ ∃ a, x.form = .Apply a ∧ a.name.val = n) := by
    intro s ts i x n hs hx
    obtain ⟨term, hn, hput⟩ := (hterms s ts hs).node i x hx
    rw [← put_name hput]
    simp [nameAt, hn]
  have hkinds := families_kind hparts.families
  obtain ⟨fams, hf1, hf2, hf3⟩ := spec_imp_exists
    (families_of_spec (alloc.vec.Vec.deref w.scales) (alloc.vec.Vec.deref t.families))
  rw [hparts.families] at hf1
  obtain rfl := ok_inj hf1
  rw [deref_val] at hf2 hf3 hkinds
  have hscales := hup.scales
  rw [List.take_length] at hscales
  refine ⟨N, ?_⟩
  refine
    { root := p6
      top := by rw [p3, p4]; exact ⟨hup.top, hup.topBinders⟩
      binders := by rw [p3, p4]; exact hup.ready.binders
      definitions := ⟨by rw [p1]; exact hdl, fun f z y hz hy =>
        ⟨_, _, _, _, _, hdef f z y hz (by rw [← p1]; exact hy)⟩⟩
      implicits := ⟨by rw [p2]; exact hil, fun g z y hz hy =>
        hr.implicits g z y hz (by rw [← p2]; exact hy)⟩
      families := ⟨hf2, fun F z y hz hy => ⟨hkinds F z y hz hy, ?_⟩⟩
      trees := hterms
      rootScopes := hr.scopes
      apart := hapart
      all := fun e he => ?_
      bodies := fun σ e d hσ => ?_
      applications := fun s ts i x a hs hts hx hform => ?_
      listed := fun n e he => ?_ }
  · obtain ⟨F, rfl⟩ := exists_index t.families (List.getElem?_eq_some_iff.mp hz).1
    obtain ⟨h1, h2⟩ := hf3 F y z hy hz
    refine ⟨h1, fun u a' b' ha' hb' => ?_⟩
    obtain ⟨u, rfl⟩ := exists_index z.units (List.getElem?_eq_some_iff.mp ha').1
    have h2 := h2 u b' a' hb' ha'
    cases a' with
    | Literal q =>
      simp only at h2
      rw [h2]
      exact .literal
    | Dynamic =>
      simp only at h2
      obtain ⟨xs, h3, h4⟩ := h2
      rw [h3]
      refine .dynamic ?_
      rw [h4, deref_val, ValidNumbering.scale_written hscales F u]
      refine List.map_congr_left fun q _ => ?_
      rw [agree_root (hagree (.scale q.1 q.2.1) (by simp [Spot.definition]))]
  · rcases Nat.lt_or_ge e (b t.definitions.val.length) with hlt | hge
    · obtain ⟨f, hf, h1, h2⟩ := chain_find (by rw [hup.first]; omega) hlt
      obtain ⟨u, y, hu', hy⟩ := hfind f _ (List.getElem?_eq_getElem hf)
      subst hu'
      rcases (hdef u _ y (List.getElem?_eq_getElem hf) hy).all e h1 h2 with
        ⟨s, ts, -, hs, h3, h4⟩ | ⟨x, q, hq, h3⟩
      · exact .inl ⟨s, ts, hs, h3, h4⟩
      · exact .inr ⟨u.val, x, y, q, by rw [p1]; exact hy, hq, h3⟩
    · obtain ⟨g, hg, h1, h2⟩ := chain_find (b := r) (n := t.implicits.val.length) (e := e)
        (by rw [hr.first, ← hup.last]; exact hge) (by rw [hr.last, ← p5]; exact he)
      obtain ⟨-, h3, h4, -⟩ := hrootSpot g _ (List.getElem?_eq_getElem hg)
      exact .inl ⟨.root g, (t.implicits.val[g]).root.val, by simp [Spot.terms, hg], by omega, by omega⟩
  · have hlt := (List.getElem?_eq_some_iff.mp hσ).1
    rw [p3] at hσ hlt
    have hσ0 : 1 ≤ σ := by
      rcases Nat.eq_zero_or_pos σ with rfl | hpos
      · rw [hup.top] at hσ
        cases hσ
      · exact hpos
    obtain ⟨f, hf, h1, h2⟩ := chain_find (b := c) (n := t.definitions.val.length) (e := σ)
      (by rw [hup.firstScope]; exact hσ0) (by rw [hup.lastScope]; exact hlt)
    have hz := List.getElem?_eq_getElem hf
    obtain ⟨u, y, hu', hy⟩ := hfind f _ hz
    subst hu'
    have hat := hdef u _ y hz hy
    obtain ⟨k, body, hbody, rfl⟩ := hat.bodyScopes σ e d h1 h2 (by simp only; rw [p3]; exact hσ)
    have hk := (List.getElem?_eq_some_iff.mp hbody).1
    have hops := hu.operators _ (List.mem_of_getElem? hz)
    have hkmem : k ∈ (definitionTerms (t.definitions.val[u.val])).filterMap
        fun x => Specification.bodyOf x.form := by
      rw [hops]
      exact List.mem_range.mpr hk
    obtain ⟨x, hx, hbx⟩ := List.mem_filterMap.mp hkmem
    obtain ⟨spots, -, hspots, hdt⟩ := spot_terms hz
    rw [hdt] at hx
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨hsf, ts, hts⟩ := (hspots s).mp hs
    rw [hts] at hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨hscope, -⟩ := hat.bodies s ts i x k hsf hts hi hbx
    simp only at hscope
    rw [p3, hσ] at hscope
    cases hscope
    exact ⟨s, ts, i, x, k, hsf, hts, hi, hbx, rfl, rfl⟩
  · have hn := (hnode s ts i x a.name.val hts hx).mpr ⟨a, hform, rfl⟩
    have hle : w.terms.val.length ≤ (N.term s i).val := by
      obtain ⟨g, z, rfl, hz, rfl⟩ := spot_root hts hs
      obtain ⟨hg, h1, -, -⟩ := hrootSpot g z hz
      have h2 := ((hterms _ _ hts).within i (List.getElem?_eq_some_iff.mp hx).1).1
      have := chain_le hr.chain (Nat.zero_le g) (Nat.le_of_lt hg)
      have := hr.first
      omega
    have := (hmem (N.term s i)).mpr ⟨hle, by rw [hn]; rfl⟩
    obtain ⟨n, he⟩ := List.mem_iff_getElem?.mp this
    have h3 := hnamed n _ he
    rw [hn] at h3
    rw [Option.some.inj h3]
    exact he
  · obtain ⟨hle, -⟩ := (hmem e).mp (List.mem_of_getElem? he)
    have hn := hnamed n e he
    have hlt : e.val < p.terms.val.length := by
      by_contra hge
      rw [nameAt, List.getElem?_eq_none (by omega)] at hn
      simp at hn
    obtain ⟨g, hg, h1, h2⟩ := chain_find (b := r) (n := t.implicits.val.length) (e := e.val)
      (by rw [hr.first]; exact hle) (by rw [hr.last, ← p5]; exact hlt)
    have hz := List.getElem?_eq_getElem hg
    obtain ⟨-, h3, h4, ht⟩ := hrootSpot g _ hz
    have hts : (Spot.root g).terms t = some (t.implicits.val[g]).root.val := by
      simp [Spot.terms, hg]
    rcases ht.all e.val (by omega) (by omega) with ⟨i, hi, hei⟩ | ⟨i, x, k, hx, hk, hei⟩
    · obtain rfl : e = N.term (.root g) i := UScalar.eq_of_val_eq hei
      have hx := List.getElem?_eq_getElem hi
      obtain ⟨a, hform, hname⟩ := (hnode _ _ i _ n hts hx).mp hn
      exact ⟨.root g, _, i, _, a, rfl, hts, hx, hform, hname, rfl⟩
    · obtain ⟨pl, -, hb, -⟩ := ht.elements i x k hx hk
      rw [← hei] at hb
      simp [nameAt, hb, termName] at hn

/-- The numbers of what is written. By the loops over the definitions and the root binding terms
(`write_definition_counts`). -/
theorem numbered_counts {t : ir.tree.Program} {p : Program} (hu : Used t)
    (h : ir.numbering.number t = ok (some p)) :
    p.terms.val.length = min ir.numbering.ROOM.val (termCount t) ∧
    (p.terms.val.length ≤ planning.sizes.SIZE.val →
      p.scopes.val.length = min ir.numbering.ROOM.val (scopeCount t)) ∧
    p.definitions.val.length = t.definitions.val.length ∧
    p.implicits.val.length = t.implicits.val.length ∧
    p.families.val.length = t.families.val.length := by
  exact counts hu h

end Lemma.Proofs.Valid
