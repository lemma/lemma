module
public import Proofs.Query.RoomCountRenKb

/-! Layer 9 of the room (route B), REN and WALK (lc-run-17): **the counts per definition of the roots
met.**

`roots_card_le` counts the roots of a table on the way against `Sw = Σ_dd rootsMet dd`; its proof
counts the roots of each definition `dd` against `rootsMet dd` (`rootsDd_card_le`). So a family of
finite sets, one per root, each at most `g dd` for the definition `dd` of its root, has at most
`Σ_dd rootsMet dd * g dd` members in all (`card_biUnion_roots`).

Two of the terms of the planner are of that form:
- `Hpath = Σ_dd rootsMet dd * (3 Kd (rho dd) + 4)`: the objects that `class_root` makes for a root
  met `R` (`RootCover`): the prefixes of `R` and of `R` with its positions `0` made `1`, and the
  instance at `R` (`rootObjs`, at most `2 |R| + 3 ≤ 3 Kd (rho dd) + 4`, by `sited_root_len`):
  `rootObjs_card_le_Hpath`.
- `Hren = Σ_dd 3 rootsMet dd regC dd`: the keys of the renamer's memo, the pair of a root met and
  its representative with an object renamed below it (`memoU`): `memoU_card_le_Hren`, given at most
  `3 regC dd` objects renamed below a root of `dd` (`hOb`, the premise left: REN's count of the
  objects below a root). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key} {r : Key → Option ReqVal}

/-! ## The roots of one definition -/

/-- **The roots of a table on the way of one definition `dd` are at most `rootsMet dd`.** -/
theorem rootsDd_card_le (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X) (dd : Nat) :
    (X.filter fun R => w.ctx.evidence.site (zeroToOne R) = some dd).card ≤
      rootsMet w.ctx.prog A L.rows dd := by
  let Y : Finset Key := (w.ctx.prog.definitions.zipIdx.toFinset).biUnion fun x =>
    (rowL x.1 dd).biUnion fun l => (CK w X x.2).image (· ++ [.label l, .position 0])
  have hsub : (X.filter fun R => w.ctx.evidence.site (zeroToOne R) = some dd) ⊆ Y := by
    intro R hR
    obtain ⟨hR, hdd⟩ := Finset.mem_filter.mp hR
    obtain ⟨κ, l, rfl, -⟩ := hX R hR
    obtain ⟨d0, D, m, hs0, hD, hm, hg, ht⟩ := site_root hdd
    have hmem := List.mem_of_find?_eq_some hm
    have hlab : m.label = l := by simpa using List.find?_some hm
    refine Finset.mem_biUnion.mpr ⟨(D, d0), List.mem_toFinset.mpr
      (List.mem_zipIdx_iff_getElem?.mpr hD), Finset.mem_biUnion.mpr ⟨l, ?_, ?_⟩⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hmem, by simp [hg, ht]⟩,
        hlab⟩)
    · exact Finset.mem_image.mpr ⟨κ, mem_CK.mpr ⟨⟨_, hR, List.prefix_append _ _, by simp⟩, hs0⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun x hx => Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun l _ => Finset.card_image_le)).trans ?_
  have hx : ∀ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
      (∑ l ∈ rowL x.1 dd, (CK w X x.2).card) ≤
        Cm * (w.ctx.prog.framesOf A L.rows x.2 * rowMembers w.ctx.prog x.2 dd) := by
    intro x hxm
    have hD := List.mem_zipIdx_iff_getElem?.mp (List.mem_toFinset.mp hxm)
    rw [Finset.sum_const, smul_eq_mul]
    have h1 := rowL_card w.ctx.prog hD dd
    have h2 := ck_card_le E hch hreq hX x.2
    calc (rowL x.1 dd).card * (CK w X x.2).card
        ≤ rowMembers w.ctx.prog x.2 dd * (Cm * w.ctx.prog.framesOf A L.rows x.2) :=
          Nat.mul_le_mul h1 h2
      _ = _ := by ring
  refine (Finset.sum_le_sum hx).trans ((sum_toFinset_le _ _).trans (le_of_eq ?_))
  unfold rootsMet
  exact List.sum_map_mul_left _ _ _

/-- A sum over `List.range` is the sum over `Finset.range`. -/
theorem list_sum_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **A family of finite sets over the roots of a table on the way**, each at most `g dd` for the
definition `dd` of its root (a definition of the program), has at most `Σ_dd rootsMet dd * g dd`
members. -/
theorem card_biUnion_roots {α : Type} (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X) (f : Key → Finset α) (g : Nat → Nat)
    (hf : ∀ R ∈ X, ∃ dd, w.ctx.evidence.site (zeroToOne R) = some dd ∧
      dd < w.ctx.prog.definitions.length ∧ (f R).card ≤ g dd) :
    (X.biUnion f).card ≤
      ((List.range w.ctx.prog.definitions.length).map fun dd =>
        rootsMet w.ctx.prog A L.rows dd * g dd).sum := by
  let φ : Key → Nat := fun R => (w.ctx.evidence.site (zeroToOne R)).getD 0
  have hφ : ∀ R ∈ X, φ R ∈ Finset.range w.ctx.prog.definitions.length := by
    intro R hR
    obtain ⟨dd, hdd, hlt, -⟩ := hf R hR
    simp only [φ, hdd, Option.getD_some]
    exact Finset.mem_range.mpr hlt
  have hfib : ∀ dd, (X.filter fun R => φ R = dd) ⊆
      X.filter fun R => w.ctx.evidence.site (zeroToOne R) = some dd := by
    intro dd R hRf
    obtain ⟨hRX, he⟩ := Finset.mem_filter.mp hRf
    obtain ⟨dd', hdd, -, -⟩ := hf R hRX
    simp only [φ, hdd, Option.getD_some] at he
    subst he
    exact Finset.mem_filter.mpr ⟨hRX, hdd⟩
  rw [list_sum_range]
  refine Finset.card_biUnion_le.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hφ]
  refine Finset.sum_le_sum fun dd _ => ?_
  calc (∑ R ∈ X.filter fun R => φ R = dd, (f R).card)
      ≤ ∑ _R ∈ X.filter (fun R => φ R = dd), g dd := by
        refine Finset.sum_le_sum fun R hRf => ?_
        obtain ⟨hRX, he⟩ := Finset.mem_filter.mp hRf
        obtain ⟨dd', hdd, -, hc⟩ := hf R hRX
        simp only [φ, hdd, Option.getD_some] at he
        subst he
        exact hc
    _ = (X.filter fun R => φ R = dd).card * g dd := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ rootsMet w.ctx.prog A L.rows dd * g dd :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card (hfib dd)).trans
          (rootsDd_card_le E hch hreq hX dd))

/-! ## WALK: the canonical paths of the roots met (`Hpath`) -/

/-- **The objects `class_root` makes for a root `R`** (`RootCover`): the prefixes of `R` and of `R`
with its positions `0` made `1`, and the instance at `R` of the definition of its site. -/
noncomputable def rootObjs (w : World) (R : Key) : Finset SObj :=
  (R.inits.map SObj.key).toFinset ∪ ((zeroToOne R).inits.map SObj.key).toFinset ∪
    match w.ctx.evidence.site (zeroToOne R) with
    | some dd => {SObj.inst (.mk dd R [])}
    | none => ∅

/-- **The objects of `rootObjs` are those `RootCover` asks of the universe.** -/
theorem rootObjs_cover (R : Key) :
    (∀ k, k <+: R → SObj.key k ∈ rootObjs w R) ∧
    (∀ k, k <+: zeroToOne R → SObj.key k ∈ rootObjs w R) ∧
    (∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd → SObj.inst (.mk dd R []) ∈ rootObjs w R) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun dd hdd => ?_⟩
  · unfold rootObjs
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, (List.mem_inits _ _).mpr hk, rfl⟩)))
  · unfold rootObjs
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, (List.mem_inits _ _).mpr hk, rfl⟩)))
  · unfold rootObjs
    rw [hdd]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- **The objects of a root are at most `2 |R| + 3`.** -/
theorem rootObjs_card (R : Key) : (rootObjs w R).card ≤ 2 * R.length + 3 := by
  unfold rootObjs
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := (Finset.card_union_le (R.inits.map SObj.key).toFinset
    ((zeroToOne R).inits.map SObj.key).toFinset)
  have h2 := List.toFinset_card_le (R.inits.map SObj.key)
  have h3 := List.toFinset_card_le ((zeroToOne R).inits.map SObj.key)
  simp only [List.length_map, List.length_inits, zeroToOne_length] at h2 h3
  have h4 : (match w.ctx.evidence.site (zeroToOne R) with
      | some dd => ({SObj.inst (.mk dd R [])} : Finset SObj)
      | none => ∅).card ≤ 1 := by
    split <;> simp
  omega

/-- **The canonical paths of the roots of a table on the way are at most `Hpath`**: per root met of
`dd`, at most `2 Kd (rho dd) + 3 ≤ 3 Kd (rho dd) + 4` objects, the roots of `dd` at most
`rootsMet dd`. -/
theorem rootObjs_card_le_Hpath (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X)
    (hs : ∀ R ∈ X, Sited w R) (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) :
    (X.biUnion (rootObjs w)).card ≤ Hpath w.ctx.prog A L.rows := by
  unfold Hpath
  refine card_biUnion_roots E hch hreq hX (rootObjs w)
    (fun dd => 3 * Kd w.ctx.prog (rho w.ctx.prog A L.rows dd) + 4) fun R hR => ?_
  obtain ⟨κ, l, rfl, -⟩ := hX R hR
  obtain ⟨dd, hdd, hlt, -, hlen, -⟩ := sited_root_len E (hs _ hR) ⟨κ, l, rfl⟩ (hrows _ hR)
  refine ⟨dd, hdd, hlt, (rootObjs_card _).trans ?_⟩
  omega

/-! ## REN: the pairs of the renamer's memo (`Hren`) -/

/-- **The universe of the renamer's memo**: for each root met `R`, the pair of `R` and its
representative `ch R` with each object `Ob R` that a swap of `R` renames below the two roots. -/
noncomputable def memoU (X : Finset Key) (ch : Key → Key) (Ob : Key → Finset SObj) :
    Finset (Sym2 Key × SObj) :=
  X.biUnion fun R => (Ob R).image fun o => (s(R, ch R), o)

theorem mem_memoU {X : Finset Key} {Ob : Key → Finset SObj} {R : Key} (hR : R ∈ X) {o : SObj}
    (ho : o ∈ Ob R) : (s(R, ch R), o) ∈ memoU X ch Ob :=
  Finset.mem_biUnion.mpr ⟨R, hR, Finset.mem_image.mpr ⟨o, ho, rfl⟩⟩

/-- **The memo of the renamer is at most `Hren`**, when the objects renamed below a root met of `dd`
are at most `3 regC dd` (`hOb`). -/
theorem memoU_card_le_Hren (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X)
    (hs : ∀ R ∈ X, Sited w R) (Ob : Key → Finset SObj)
    (hOb : ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      (Ob R).card ≤ 3 * regC w.ctx.prog A L.rows dd) :
    (memoU X ch Ob).card ≤ Hren w.ctx.prog A L.rows := by
  have h := card_biUnion_roots E hch hreq hX
    (fun R => (Ob R).image fun o => (s(R, ch R), o))
    (fun dd => 3 * regC w.ctx.prog A L.rows dd) fun R hR => by
      obtain ⟨κ, l, rfl, -⟩ := hX R hR
      obtain ⟨dd, hdd⟩ := sited_iff.mp (hs _ hR)
      obtain ⟨d0, D, m, -, hD, hm, -, ht⟩ := site_root hdd
      have hmem := List.mem_of_find?_eq_some hm
      have hlt : dd < w.ctx.prog.definitions.length := by
        have hwf := ((E.typed.2.2 d0 D hD).2.1 m hmem).1
        rcases ht with ht | ht
        · rw [ht] at hwf
          exact hwf.2 dd (Finset.mem_singleton_self dd)
        · rw [ht] at hwf
          exact hwf.2
      exact ⟨dd, hdd, hlt, Finset.card_image_le.trans (hOb _ hR dd hdd)⟩
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · unfold memoU
    congr
    exact Subsingleton.elim _ _
  unfold Hren
  congr 1
  refine List.map_congr_left fun dd _ => ?_
  ring

end Lemma.Link.RoomCount
