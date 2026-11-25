import Proofs.ValidNumberingLater

/-! The definitions and the root binding terms, one after another, for part 1c of `TreesValid`. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs.ValidNumbering

open Specification Arranging ir.program Valid TreesAccepted

/-! ## Bounds -/

theorem chain_le {b : Nat → Nat} {n : Nat} (h : ∀ f, f < n → b f ≤ b (f + 1)) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ n) : b i ≤ b j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (ih (by omega) (by omega)).trans (h j (by omega))
    · rw [show i = j + 1 by omega]

theorem chain_find {b : Nat → Nat} {n e : Nat} (h0 : b 0 ≤ e) (hn : e < b n) :
    ∃ f, f < n ∧ b f ≤ e ∧ e < b (f + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge e (b n) with hlt | hge
    · obtain ⟨f, hf, h1, h2⟩ := ih hlt
      exact ⟨f, by omega, h1, h2⟩
    · exact ⟨n, by omega, hge, hn⟩

/-- The bounds, with one more. -/
def more (b : Nat → Nat) (i x : Nat) : Nat → Nat := fun j => if j = i + 1 then x else b j

theorem more_old {b : Nat → Nat} {i x j : Nat} (h : j ≤ i) : more b i x j = b j := by
  unfold more
  rw [ite_eq_right (by omega)]

theorem more_new {b : Nat → Nat} {i x : Nat} : more b i x (i + 1) = x := by
  simp [more]

theorem more_chain {b : Nat → Nat} {i x : Nat} (h : ∀ f, f < i → b f ≤ b (f + 1)) (hx : b i ≤ x)
    {f : Nat} (hf : f < i + 1) : more b i x f ≤ more b i x (f + 1) := by
  rw [more_old (by omega)]
  rcases Nat.lt_or_ge f i with hlt | hge
  · rw [more_old (by omega)]
    exact h f hlt
  · obtain rfl : f = i := by omega
    rw [more_new]
    exact hx

/-! ## Scales -/

/-- The scales that definitions give, with the spots of their terms, in order. -/
def spotsOf (ds : List ir.tree.Definition) : List (Nat × Nat × ir.tree.DefinedScale) :=
  ds.zipIdx.flatMap fun x => x.1.scales.val.zipIdx.map fun y => (x.2, y.2, y.1)

theorem spots_snoc (ds : List ir.tree.Definition) (z : ir.tree.Definition) : spotsOf (ds ++ [z]) =
    spotsOf ds ++ z.scales.val.zipIdx.map fun y => (ds.length, y.2, y.1) := by
  simp [spotsOf, List.zipIdx_append]

theorem spots_mem {ds : List ir.tree.Definition} {a : Nat × Nat × ir.tree.DefinedScale}
    (h : a ∈ spotsOf ds) : a.1 < ds.length := by
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
  exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hx)).1

/-- What is known of a scale that a definition gives. -/
def scaleKey (g : ir.numbering.GivenScale) : Nat × Usize × Usize × Usize :=
  (g.definition.val, g.family, g.unit, g.place)

def spotKey (t : ir.tree.Program) (N : Places) (a : Nat × Nat × ir.tree.DefinedScale) :
    Nat × Usize × Usize × Usize :=
  (a.1, a.2.2.family, a.2.2.unit, N.root t (.scale a.1 a.2.1))

/-! ## Definitions -/

/-- The first definitions are written: each has its nodes and its scopes between bounds. -/
structure Upto (t : ir.tree.Program) (i : Nat) (w : ir.numbering.Numbering) (N : Places)
    (b c : Nat → Nat) : Prop where
  ready : Ready w
  top : w.scopes.val[0]? = some .Root
  topBinders : ∃ vs, w.«variables».val[0]? = some vs ∧ vs.val = []
  first : b 0 = 0
  firstScope : c 0 = 1
  last : b i = w.terms.val.length
  lastScope : c i = w.scopes.val.length
  chain : ∀ f, f < i → b f ≤ b (f + 1)
  chainScopes : ∀ f, f < i → c f ≤ c (f + 1)
  definitions : ∀ (f : Usize) z y, f.val < i → t.definitions.val[f.val]? = some z →
    w.definitions.val[f.val]? = some y →
    DefinitionAt t (stockOf w) N f z y (b f.val) (b (f.val + 1)) (c f.val) (c (f.val + 1))
  scales : w.scales.val.map scaleKey = (spotsOf (t.definitions.val.take i)).map (spotKey t N)
  literals : ∀ g k e, (w.literals.val[g]?.bind fun ls => ls.val[k]?) = some e →
    g < i ∧ N.literal t g k = some e

/-- A definition more. -/
theorem upto_next {t : ir.tree.Program} {i : Nat} {w w' : ir.numbering.Numbering}
    {z : ir.tree.Definition} {N : Places} {b c : Nat → Nat} (hu : Used t) (ha : Arranged t)
    (hz : t.definitions.val[i]? = some z) (hd : Definitions t.definitions.val i w)
    (h : ir.numbering.write_definition w z = ok (some w')) (hw : Upto t i w N b c)
    (hs : Small w'.terms) (hsc : w'.scopes.val.length ≤ planning.sizes.SIZE.val) :
    ∃ N' b' c', Upto t (i + 1) w' N' b' c' := by
  have hi := hd.length
  have hlist := hd.literals.length
  subst hi
  obtain ⟨N', f, hf, hagree, hadds⟩ := write_definition_at hz h hw.ready hs hsc hu
    (ha.names z (List.mem_of_getElem? hz)) hw.literals
  generalize hi : w.definitions.val.length = i at *
  obtain ⟨y, hy, hat⟩ := hadds.definition
  obtain ⟨ls, hls⟩ := hadds.literals
  have hlen := hadds.terms.length_le
  have hlenScopes := hadds.scopes.length_le
  have old : ∀ s : Spot, ∀ g, s.definition = some g → g < i → Places.Agree N' N s := by
    intro s g hg hlt
    refine hagree s ?_
    rw [hg, hf]
    intro he
    have := Option.some.inj he
    omega
  refine ⟨N', more b i w'.terms.val.length, more c i w'.scopes.val.length, ?_⟩
  refine
    { ready := ⟨hs, hsc, hadds.lengths, hadds.few, by rw [hls, hy]; simp [hlist, hi]⟩
      top := at_prefix hadds.scopes hw.top
      topBinders := ?_
      first := by rw [more_old (by omega)]; exact hw.first
      firstScope := by rw [more_old (by omega)]; exact hw.firstScope
      last := more_new
      lastScope := more_new
      chain := fun _ => more_chain hw.chain (hw.last ▸ hlen)
      chainScopes := fun _ => more_chain hw.chainScopes (hw.lastScope ▸ hlenScopes)
      definitions := ?_
      scales := ?_
      literals := ?_ }
  · obtain ⟨vs, h1, h2⟩ := hw.topBinders
    exact ⟨vs, at_prefix hadds.binders h1, h2⟩
  · intro f' z' y' hlt hz' hy'
    rw [hy] at hy'
    rcases snoc_cases hi hy' with ⟨hlt, hy'⟩ | ⟨he, rfl⟩
    · rw [more_old (by omega), more_old (by omega), more_old (by omega), more_old (by omega)]
      refine definition_later (hw.definitions f' z' y' hlt hz' hy') hadds.terms hadds.scopes
        hadds.binders ?_ ?_ (fun s hfs => old s _ hfs hlt) ?_
      · simp only [stockOf]
        rw [hls]
        exact List.prefix_append _ _
      · have := chain_le hw.chainScopes (i := f'.val + 1) (by omega) (Nat.le_refl i)
        rw [hw.lastScope] at this
        exact this
      · intro s ts hfs hts ht
        obtain ⟨n, htrees⟩ := spot_trees hz' (hd.whole f'.val z' hlt hz') hts hfs
        refine tree_literal ht fun x hx a hform q hq k hk e he => ?_
        have := trees_refer htrees x hx
        rw [hform] at this
        have hl := (this q hq k hk).1
        rw [← he]
        exact agree_root_of (old _ _ rfl (by omega))
    · obtain rfl : f' = f := UScalar.eq_of_val_eq (by omega)
      rw [he, hz] at hz'
      obtain rfl := Option.some.inj hz'
      rw [he, more_old (Nat.le_refl _), more_old (Nat.le_refl _), more_new, more_new, hw.last,
        hw.lastScope]
      exact hat
  · rw [hadds.scales, List.map_append, hw.scales, take_next hz, spots_snoc, List.map_append]
    congr 1
    · refine List.map_congr_left fun a hmem => ?_
      have := spots_mem hmem
      rw [List.length_take] at this
      unfold spotKey
      rw [agree_root (old (.scale a.1 a.2.1) _ rfl (by omega))]
    · have hl : (t.definitions.val.take i).length = i := by
        have := (List.getElem?_eq_some_iff.mp hz).1
        rw [List.length_take]
        omega
      simp [scalesAt, scaleKey, spotKey, hl, hf]
  · intro g k e he
    rw [hls] at he
    obtain ⟨ps, hps, hk⟩ := Option.bind_eq_some_iff.mp he
    rcases snoc_cases hlist hps with ⟨hlt, hps⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := hw.literals g k e (by rw [hps]; exact hk)
      exact ⟨by omega, (agree_root_of (old _ _ rfl h1)).trans h2⟩
    · refine ⟨by omega, ?_⟩
      obtain ⟨ls', h1, h2⟩ := hat.literals
      simp only [stockOf] at h1
      rw [hls, hf] at h1
      have h1' : ls' = ps := by
        rw [← hlist] at h1
        simpa using h1.symm
      rw [h1'] at h2
      rw [h2, List.getElem?_map] at hk
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨hlt, rfl⟩ : k < z.literals.val.length ∧ k = j := by
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp hj
        simp only [List.length_range] at h3
        simp only [List.getElem_range] at h4
        exact ⟨h3, h4⟩
      have hspot : (Spot.literal g k).terms t = some (z.literals.val[k]).terms.val := by
        simp [Spot.terms, hz, hlt]
      unfold Places.literal Places.rootOf
      rw [hspot, hf]
      rfl

/-- All definitions are written. -/
theorem upto_all {t : ir.tree.Program} {p : Program} {start w : ir.numbering.Numbering}
    {rest : ir.numbering.WrittenImplicits} (hu : Used t) (ha : Arranged t)
    (h : Parts t p start w rest) (hs : Small w.terms)
    (hsc : w.scopes.val.length ≤ planning.sizes.SIZE.val) :
    ∃ N b c, Upto t t.definitions.val.length w N b c := by
  have := definitions_loop (list := alloc.vec.Vec.deref t.definitions)
    (fun i v => Small v.terms → v.scopes.val.length ≤ planning.sizes.SIZE.val →
      ∃ N b c, Upto t i v N b c) ?_ (by rw [deref_val]; exact h.start) ?_ h.definitions
  · rw [deref_val] at this
    exact this.2 hs hsc
  · intro i a v v' hz hv _ hi hw hs' hsc'
    rw [deref_val] at hz hv
    have hmono : v.terms.val.length ≤ v'.terms.val.length := by
      have hmax := (alloc.vec.Vec.property t.definitions)
      have := (List.getElem?_eq_some_iff.mp hz).1
      have := hv.length
      exact (write_definition_adds (by omega) hw).1.1.length_le
    have hsm : Small v.terms := Nat.le_trans hmono hs'
    obtain ⟨-, h2, -⟩ := write_definition_counts hw hv.terms hv.scopes
    have h2 := h2 hs' (hu.operators a (List.mem_of_getElem? hz))
    have hscopes := hv.scopes
    obtain ⟨N, b, c, hup⟩ := hi hsm (by omega)
    exact upto_next hu ha hz hv hw hup hs' hsc'
  · intro _ _
    obtain ⟨vs, hvs, hnil⟩ := h.binders
    have room : 1 ≤ planning.sizes.SIZE.val := by simp [planning.sizes.SIZE]
    refine ⟨⟨fun _ => 0#usize, fun _ _ => 0#usize, fun _ _ => 0#usize, fun _ => 0, fun _ => 0,
      fun _ => 0#usize⟩, fun _ => 0, fun _ => 1, ?_⟩
    exact
      { ready := ⟨by simp [h.terms], by simpa [h.scopes] using room, by simp [hvs, h.scopes],
          by simp [h.noScales], by simp [h.noLiterals, h.none]⟩
        top := by simp [h.scopes]
        topBinders := ⟨vs, by simp [hvs], hnil⟩
        first := rfl
        firstScope := rfl
        last := by simp [h.terms]
        lastScope := by simp [h.scopes]
        chain := fun _ _ => Nat.le_refl _
        chainScopes := fun _ _ => Nat.le_refl _
        definitions := fun _ _ _ hf => absurd hf (by omega)
        scales := by simp [h.noScales, spotsOf]
        literals := by simp [h.noLiterals] }

/-! ## Root binding terms -/

/-- The first root binding terms are written: each has its nodes between bounds. -/
structure Roots (t : ir.tree.Program) (w : ir.numbering.Numbering) (N₀ : Places) (i : Nat)
    (v : ir.numbering.WrittenImplicits) (N : Places) (r : Nat → Nat) : Prop where
  agree : ∀ s : Spot, s.definition ≠ none → Places.Agree N N₀ s
  terms : w.terms.val <+: v.terms.val
  scopes : ∀ g, N.scope (.root g) = 0#usize
  length : v.implicits.val.length = i
  first : r 0 = w.terms.val.length
  last : r i = v.terms.val.length
  chain : ∀ g, g < i → r g ≤ r (g + 1)
  places : ∀ g, g < i → N.first (.root g) = r g ∧ N.last (.root g) = r (g + 1)
  trees : ∀ (g : Nat) z, g < i → t.implicits.val[g]? = some z →
    TreeAt v.terms.val 0#usize (fun _ => none) (N₀.literal t) z.root.val (r g) (r (g + 1))
      (N.term (.root g)) (N.found (.root g))
  implicits : ∀ (g : Nat) z y, t.implicits.val[g]? = some z → v.implicits.val[g]? = some y →
    y.declared = z.declared ∧ y.fixed = z.fixed ∧ y.root = N.root t (.root g)

/-- The places, with those of a root binding term. -/
def withRoot (N : Places) (g first last : Nat) (place found : Nat → Usize) : Places where
  scope := N.scope
  element := N.element
  term s := if s = .root g then place else N.term s
  found s := if s = .root g then found else N.found s
  first s := if s = .root g then first else N.first s
  last s := if s = .root g then last else N.last s

theorem with_other {N : Places} {g first last : Nat} {place found : Nat → Usize} {s : Spot}
    (h : s ≠ .root g) : Places.Agree (withRoot N g first last place found) N s :=
  ⟨rfl, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, rfl⟩

/-- A root binding term more. -/
theorem roots_next {t : ir.tree.Program} {w : ir.numbering.Numbering} {N₀ N : Places} {i : Nat}
    {v v' : ir.numbering.WrittenImplicits} {r : Nat → Nat} {z : ir.tree.Implicit}
    {s : Slice ir.numbering.Placed} (hs : s.val = [])
    (hl : ∀ g k e, (w.literals.val[g]?.bind fun ls => ls.val[k]?) = some e →
      N₀.literal t g k = some e)
    (hz : t.implicits.val[i]? = some z)
    (h : ir.numbering.write_implicit v ⟨s, alloc.vec.Vec.deref w.literals⟩ z = ok (some v'))
    (hv : Roots t w N₀ i v N r) (hsm : Small v'.terms) : ∃ N' r', Roots t w N₀ (i + 1) v' N' r' := by
  simp only [ir.numbering.write_implicit, bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some x =>
    simp only [ty_clone, bind_iff, bind_ok, Result.ok.injEq, Option.some.injEq] at h
    obtain ⟨is, his, rfl⟩ := h
    have hi := (List.getElem?_eq_some_iff.mp hz).1
    have hlen := hv.length
    have hmax := alloc.vec.Vec.property t.implicits
    have his := pushed_partial his (by omega)
    obtain ⟨hp, place, found, hat, hplace, -⟩ := write_tree ho hsm
    have hroot : ir.numbering.ROOT = 0#usize := by simp [ir.numbering.ROOT]
    rw [deref_val] at hat hplace
    rw [hroot] at hat
    have hle := hp.length_le
    have hat' : TreeAt x.terms.val 0#usize (fun _ => none) (N₀.literal t) z.root.val
        v.terms.val.length x.terms.val.length place found := by
      refine hat.known (fun b pl hb => ?_) fun f k e he => hl f k e ?_
      · simp [knownBody, hs] at hb
      · simpa [knownLiteral] using he
    have hspot : (Spot.root i).terms t = some z.root.val := by simp [Spot.terms, hz]
    refine ⟨withRoot N i v.terms.val.length x.terms.val.length place found,
      more r i x.terms.val.length, ?_⟩
    refine
      { agree := fun s hd => ?_
        terms := hv.terms.trans hp
        scopes := hv.scopes
        length := by simp [his, hlen]
        first := by rw [more_old (by omega)]; exact hv.first
        last := more_new
        chain := fun _ => more_chain hv.chain (hv.last ▸ hle)
        places := fun g hg => ?_
        trees := fun g z' hg hz' => ?_
        implicits := fun g z' y hz' hy => ?_ }
    · refine Agree.trans (with_other fun he => hd ?_) (hv.agree s hd)
      rw [he]
      rfl
    · rcases Nat.lt_or_ge g i with hlt | hge
      · have hne : Spot.root g ≠ .root i := by simp; omega
        rw [(with_other hne).first, (with_other hne).last, more_old (by omega), more_old (by omega)]
        exact hv.places g hlt
      · obtain rfl : g = i := by omega
        rw [more_old (Nat.le_refl _), more_new, hv.last]
        exact ⟨ite_eq_left rfl, ite_eq_left rfl⟩
    · rcases Nat.lt_or_ge g i with hlt | hge
      · have hne : Spot.root g ≠ .root i := by simp; omega
        rw [(with_other hne).term, (with_other hne).found, more_old (by omega),
          more_old (by omega)]
        exact (hv.trees g z' hlt hz').later hp
      · obtain rfl : g = i := by omega
        rw [hz] at hz'
        obtain rfl := Option.some.inj hz'
        rw [more_old (Nat.le_refl _), more_new, hv.last]
        simp only [withRoot, ite_true]
        exact hat'
    · simp only [his] at hy
      rcases snoc_cases hlen hy with ⟨hlt, hy⟩ | ⟨rfl, rfl⟩
      · have hne : Spot.root g ≠ .root i := by simp; omega
        rw [agree_root (with_other hne)]
        exact hv.implicits g z' y hz' hy
      · rw [hz] at hz'
        obtain rfl := Option.some.inj hz'
        refine ⟨rfl, rfl, ?_⟩
        simp only [Places.root, hspot, withRoot, ite_true, Option.getD_some]
        exact hplace

/-- All root binding terms are written. -/
theorem roots_all {t : ir.tree.Program} {p : Program} {start w : ir.numbering.Numbering}
    {rest : ir.numbering.WrittenImplicits} {N₀ : Places}
    (hl : ∀ g k e, (w.literals.val[g]?.bind fun ls => ls.val[k]?) = some e →
      N₀.literal t g k = some e) (hscopes : ∀ g, N₀.scope (.root g) = 0#usize)
    (h : Parts t p start w rest) (hs : Small rest.terms) :
    ∃ N r, Roots t w N₀ t.implicits.val.length rest N r := by
  have hi := h.implicits
  unfold ir.numbering.write_implicits at hi
  simp only [lift, bind_ok] at hi
  have hempty : (Array.to_slice (Std.Array.empty ir.numbering.Placed)).val = [] := by
    have : (Std.Array.empty ir.numbering.Placed).val = [] :=
      List.length_eq_zero_iff.mp (Std.Array.empty ir.numbering.Placed).property
    simp [this]
  generalize Array.to_slice (Std.Array.empty ir.numbering.Placed) = s at hi hempty
  have := each_partial (alloc.vec.Vec.deref t.implicits)
    (fun v c => ir.numbering.then_implicit v ⟨s, alloc.vec.Vec.deref w.literals⟩ c)
    (fun i v => Small v.terms → ∃ N r, Roots t w N₀ i v N r) (fun _ => rfl) ?_ ?_ hi
  · rw [deref_val] at this
    exact this hs
  · intro i a v v' hz hv hw hsm
    rw [deref_val] at hz
    have hw : ir.numbering.write_implicit v ⟨s, alloc.vec.Vec.deref w.literals⟩ a = ok (some v') := hw
    have hadds : v.terms.val <+: v'.terms.val := by
      have hw := hw
      simp only [ir.numbering.write_implicit, bind_iff] at hw
      obtain ⟨o, ho, hw⟩ := hw
      cases o with
      | none => simp at hw
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hw
        obtain ⟨_, -, _, -, rfl⟩ := hw
        exact (write_adds ho).1
    obtain ⟨N, r, hr⟩ := hv (small_before hadds hsm)
    exact roots_next hempty hl hz hw hr hsm
  · intro v hv _
    obtain rfl := Option.some.inj hv
    refine ⟨N₀, fun _ => w.terms.val.length, ?_⟩
    exact
      { agree := fun s _ => Agree.refl s
        terms := List.prefix_refl _
        scopes := hscopes
        length := by simp
        first := rfl
        last := rfl
        chain := fun _ _ => Nat.le_refl _
        places := fun _ hg => absurd hg (by omega)
        trees := fun _ _ hg => absurd hg (by omega)
        implicits := fun _ _ _ _ hy => by simp at hy }

/-! ## Applications -/

theorem applications_mem {terms : Slice Node} {first : Usize} {v : alloc.vec.Vec Usize}
    (hf : first.val ≤ terms.val.length)
    (h : ir.numbering.applications_from terms first = ok v) (e : Usize) :
    e ∈ v.val ↔ first.val ≤ e.val ∧ (nameAt terms.val e).isSome = true := by
  unfold ir.numbering.applications_from ir.numbering.applications_from_loop at h
  refine loop_partial (body := fun (applications, e) =>
      ir.numbering.applications_from_loop.body terms applications e)
    (fun q => first.val ≤ q.2.val ∧ q.2.val ≤ terms.val.length ∧
      q.1.val.length ≤ q.2.val ∧ (e ∈ q.1.val ↔ first.val ≤ e.val ∧ e.val < q.2.val ∧
        (nameAt terms.val e).isSome = true))
    (fun z => e ∈ z.val ↔ first.val ≤ e.val ∧ (nameAt terms.val e).isSome = true)
    (fun q => terms.val.length - q.2.val) ?_ ?_ _
    (alloc.vec.Vec.new Usize, first) v (Nat.le_refl _)
    ⟨Nat.le_refl _, hf, by simp, by simp; omega⟩ h
  · rintro ⟨x, j⟩ ⟨y, j'⟩ ⟨h1, h2, h3, h4⟩ hb
    simp only at h1 h2 h3 h4
    simp only [ir.numbering.applications_from_loop.body] at hb
    split at hb
    · simp only [is_apply_eq, bind_iff, Result.ok.injEq, ControlFlow.cont.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨node, hn, b, rfl, y', hy, i, hi, rfl, rfl⟩ := hb
      have hn := index_partial hn
      have hi := next_partial hi
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have hmax := terms.property
      have hname : nameAt terms.val j = termName node.term := by simp [nameAt, hn]
      have hcase : e.val < j.val + 1 ↔ e.val < j.val ∨ e = j := by
        constructor
        · intro h
          rcases Nat.lt_or_ge e.val j.val with hl | hg
          · exact .inl hl
          · exact .inr (UScalar.eq_of_val_eq (by omega))
        · rintro (h | rfl) <;> omega
      refine ⟨⟨by simp only; omega, by simp only; omega, ?_, ?_⟩, by simp only; omega⟩
      · cases ht : termName node.term with
        | none =>
          simp only [ht, Option.isSome_none, Bool.false_eq_true, ite_false, Result.ok.injEq] at hy
          subst hy
          simp only
          omega
        | some n =>
          simp only [ht, Option.isSome_some, ite_true] at hy
          have := pushed_partial hy (by omega)
          simp only [this, List.length_append, List.length_singleton]
          omega
      · simp only
        rw [hi, hcase]
        cases ht : termName node.term with
        | none =>
          simp only [ht, Option.isSome_none, Bool.false_eq_true, ite_false, Result.ok.injEq] at hy
          subst hy
          rw [h4]
          constructor
          · rintro ⟨h5, h6, h7⟩
            exact ⟨h5, .inl h6, h7⟩
          · rintro ⟨h5, h6 | rfl, h7⟩
            · exact ⟨h5, h6, h7⟩
            · rw [hname, ht] at h7
              simp at h7
        | some n =>
          simp only [ht, Option.isSome_some, ite_true] at hy
          rw [pushed_partial hy (by omega), List.mem_append, List.mem_singleton, h4]
          constructor
          · rintro (⟨h5, h6, h7⟩ | rfl)
            · exact ⟨h5, .inl h6, h7⟩
            · exact ⟨h1, .inr rfl, by rw [hname, ht]; rfl⟩
          · rintro ⟨h5, h6 | rfl, h7⟩
            · exact .inl ⟨h5, h6, h7⟩
            · exact .inr rfl
    · simp at hb
  · rintro ⟨x, j⟩ z ⟨h1, h2, h3, h4⟩ hb
    simp only at h1 h2 h3 h4
    simp only [ir.numbering.applications_from_loop.body] at hb
    split at hb
    · simp [bind_iff] at hb
    · next hlt =>
      have e' : j.val = terms.val.length := by
        have : ¬ j.val < terms.val.length := by simpa using hlt
        omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← hb, h4]
      constructor
      · rintro ⟨h5, -, h7⟩
        exact ⟨h5, h7⟩
      · rintro ⟨h5, h7⟩
        refine ⟨h5, ?_, h7⟩
        by_contra hge
        rw [nameAt, List.getElem?_eq_none (by omega)] at h7
        simp at h7

/-! ## Families -/

theorem family_kind {scales : Slice ir.numbering.GivenScale} {F : Usize} {f : ir.tree.Family}
    {y : Family} (h : ir.numbering.family_of scales F f = ok y) : y.kind = f.kind := by
  unfold ir.numbering.family_of at h
  rw [bind_iff] at h
  obtain ⟨⟨k, us⟩, hk, h⟩ := h
  obtain rfl := ok_inj h
  unfold ir.numbering.family_of_loop at hk
  refine loop_partial (body := fun (units, u) =>
      ir.numbering.family_of_loop.body scales F f units u)
    (fun _ => True) (fun z => z.1 = f.kind) (fun q => f.units.val.length - q.2.val) ?_ ?_ _
    (alloc.vec.Vec.new ir.program.Unit, 0#usize) (k, us) (Nat.le_refl _) trivial hk
  · rintro ⟨x, u⟩ ⟨x', u'⟩ - hb
    simp only [ir.numbering.family_of_loop.body] at hb
    split at hb
    · next hlt =>
      simp only [bind_iff, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨_, -, _, -, _, -, u1, hu, -, rfl⟩ := hb
      have hu := next_partial hu
      have : u.val < f.units.val.length := by simpa using hlt
      exact ⟨trivial, by simp only; omega⟩
    · simp at hb
  · rintro ⟨x, u⟩ z - hb
    simp only [ir.numbering.family_of_loop.body] at hb
    split at hb
    · simp [bind_iff] at hb
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← hb]

theorem families_kind {scales : Slice ir.numbering.GivenScale} {fs : Slice ir.tree.Family}
    {v : alloc.vec.Vec Family} (h : ir.numbering.families_of scales fs = ok v) :
    ∀ (F : Nat) z y, fs.val[F]? = some z → v.val[F]? = some y → y.kind = z.kind := by
  unfold ir.numbering.families_of ir.numbering.families_of_loop at h
  have hmax := fs.property
  refine loop_partial (body := fun (written, f) =>
      ir.numbering.families_of_loop.body scales fs written f)
    (fun q => q.2.val ≤ fs.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ (F : Nat) z y, fs.val[F]? = some z → q.1.val[F]? = some y → y.kind = z.kind)
    (fun r => ∀ (F : Nat) z y, fs.val[F]? = some z → r.val[F]? = some y → y.kind = z.kind)
    (fun q => fs.val.length - q.2.val) ?_ ?_ _
    (alloc.vec.Vec.new Family, 0#usize) v (Nat.le_refl _) ⟨by simp, by simp, by simp⟩ h
  · rintro ⟨x, f⟩ ⟨x', f'⟩ ⟨h1, h2, h3⟩ hb
    simp only at h1 h2 h3
    simp only [ir.numbering.families_of_loop.body] at hb
    split at hb
    · simp only [bind_iff, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨a, ha, b, hy, x1, hx, i, hi, rfl, rfl⟩ := hb
      have ha := index_partial ha
      have hi := next_partial hi
      have hlt := (List.getElem?_eq_some_iff.mp ha).1
      have hx := pushed_partial hx (by omega)
      refine ⟨⟨by simp only; omega, by simp [hx, h2, hi], fun F z y hz hy' => ?_⟩, by simp only; omega⟩
      simp only [hx] at hy'
      rcases snoc_cases h2 hy' with ⟨-, hy'⟩ | ⟨rfl, rfl⟩
      · exact h3 F z y hz hy'
      · rw [ha] at hz
        obtain rfl := Option.some.inj hz
        exact family_kind hy
    · simp at hb
  · rintro ⟨x, f⟩ z ⟨-, -, h3⟩ hb
    simp only [ir.numbering.families_of_loop.body] at hb
    split at hb
    · simp [bind_iff] at hb
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← hb]
      exact h3

end Lemma.Proofs.ValidNumbering
