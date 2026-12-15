module
public import Proofs.QueryRoomCount
public import Proofs.ApplicationFirst
public import Specification.Ir.Room

/-! Layer 9 of the room (route B), gap 1 of lc-run-1: **the roots a run meets are at most `Sw`**,
the counting part.

A root is a key `κ ++ [.label l, .position 0]` at a site (`Sited`). Its key `κ` is the path of an
instance of the definition `q` of the site of `κ`, and the label `l` names a member of `q` with a
`given` whose type is a list of the rows of the root's definition `dd` (`Site.row`): one of the
`rowMembers q dd`. So the roots of `dd` are at most `Σ_q |CK q| * rowMembers q dd`, where `CK q` is
the set of the keys of instances of `q` on the way to the roots (the sited proper prefixes of the
roots).

When every key on the way satisfies `KeyOK` (its roots are roots of the world, their own
representatives, with at most `World.rowLimit` rows; its rows at positions other than `0` are rows
that the request gives; the member of each of its rows is open to the request), the keys of `q` on
the way are at most `Cm * framesOf q` (`ck_card_le`), by the frames of the plan
(`Program.frames`): a key is the root's `[]`; or a key of the application `n` of `q` in a
definition `p`, `κ' ++ [.application n]` with `κ'` a key of `p` on the way (at most
`Cm * framesOf p` each, by induction along `dnum`, and the occurrence of the application, outside
bodies, has the `framesOf p` frames of its scope); or a representative of a class of roots of `q`
(at most `2 * rowLimit`, `reps_card_le`); or a row that the request gives (at most `N` in all,
`Ctx.Intake`). The last two need `Program.RequestRows q`, from the open member of the row, and
give `3 * N ≤ Cm * 2 * N`.

Then `roots_card_le`: the roots are at most `Sw`. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.BoundProof
  Lemma.Ir.FramesSitedProof

/-! ## Keys with the positions `0` made `1` -/

theorem zeroToOne_append (a b : Key) : zeroToOne (a ++ b) = zeroToOne a ++ zeroToOne b := by
  simp [zeroToOne]

theorem zeroToOne_nil {k : Key} (h : zeroToOne k = []) : k = [] := by
  simpa [zeroToOne] using h

/-- The part made `1`. -/
def segOne (s : Segment) : Segment := if s = .position 0 then .position 1 else s

theorem zeroToOne_snoc {k p : Key} {x : Segment} (h : zeroToOne k = p ++ [x]) :
    ∃ k' s, k = k' ++ [s] ∧ zeroToOne k' = p ∧ segOne s = x := by
  unfold zeroToOne at h
  obtain ⟨k1, k2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨s, rfl, hs⟩ := List.map_eq_singleton_iff.mp h2
  exact ⟨k1, s, rfl, h1, hs⟩

theorem segOne_app {s : Segment} {n : Nat} (h : segOne s = .application n) : s = .application n := by
  unfold segOne at h
  split at h
  · cases h
  · exact h

theorem segOne_label {s : Segment} {l : Nat} (h : segOne s = .label l) : s = .label l := by
  unfold segOne at h
  split at h
  · cases h
  · exact h

theorem segOne_pos {s : Segment} {j : Nat} (h : segOne s = .position j) :
    s = .position 0 ∧ j = 1 ∨ (s = .position j ∧ j ≠ 0) := by
  unfold segOne at h
  split at h
  · rename_i hs
    exact Or.inl ⟨hs, (Segment.position.inj h).symm⟩
  · rename_i hs
    refine Or.inr ⟨h, fun hj => hs ?_⟩
    subst hj
    exact h

/-! ## Sums -/

/-- A sum over the distinct elements of a list is at most the sum over the list. -/
theorem sum_toFinset_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ l : List α, (∑ x ∈ l.toFinset, f x) ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have := sum_toFinset_le f l
      omega
    · rw [Finset.sum_insert ha]
      have := sum_toFinset_le f l
      omega

/-! ## Occurrences outside bodies -/

/-- An occurrence outside the bodies of list operators has the frames of the root. -/
theorem occFuel_false : ∀ (n : Nat) (F : Nat) (b : Bool) (a : Ann) (e : Expr)
    (o : Expr × Nat × Bool × Ann), o ∈ Expr.occFuel n F b a e → o.2.2.1 = false →
    o.2.1 = F ∧ b = false
  | 0, _, _, _, _, _, h, _ => by simp [Expr.occFuel] at h
  | k + 1, F, b, a, e, o, h, hb => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, hb⟩
    obtain ⟨c, hc, ho⟩ := List.mem_flatMap.mp h
    have ih := occFuel_false k _ _ _ _ o ho hb
    unfold Expr.children at hc
    split at hc
    · split at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ih
        · exact absurd ih.2 (by simp)
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
        exact ih
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
      exact ih

/-- The expressions and whether they are in a body do not depend on the frames. -/
theorem occFuel_proj : ∀ (n : Nat) (F F' : Nat) (b : Bool) (a : Ann) (e : Expr),
    (Expr.occFuel n F b a e).map (fun o => (o.1, o.2.2.1)) =
      (Expr.occFuel n F' b a e).map (fun o => (o.1, o.2.2.1))
  | 0, _, _, _, _, _ => by simp [Expr.occFuel]
  | k + 1, F, F', b, a, e => by
    rw [Expr.occFuel_succ, Expr.occFuel_succ]
    simp only [List.map_cons, List.map_flatMap]
    congr 1
    unfold Expr.children
    split
    · split
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [occFuel_proj k F F', occFuel_proj k (_ + F) (_ + F')]
      · simp only [List.flatMap_map]
        exact List.flatMap_congr fun x _ => occFuel_proj k F F' _ _ _
    · simp only [List.flatMap_map]
      exact List.flatMap_congr fun x _ => occFuel_proj k F F' _ _ _

/-- **An occurrence outside bodies in the occurrences with no frames is one in the occurrences
with `F` frames, with `F` frames.** -/
theorem occ_outside {F : Nat} {a : Ann} {e : Expr} {o : Expr × Nat × Bool × Ann}
    (h : o ∈ Expr.occ 0 a e) (hb : o.2.2.1 = false) :
    ∃ o' ∈ Expr.occ F a e, o'.1 = o.1 ∧ o'.2.1 = F ∧ o'.2.2.1 = false := by
  unfold Expr.occ at h ⊢
  have hm : (o.1, o.2.2.1) ∈ (Expr.occFuel (SizeOf.sizeOf e + 1) F false a e).map
      (fun o => (o.1, o.2.2.1)) := by
    rw [occFuel_proj _ F 0]
    exact List.mem_map.mpr ⟨o, h, rfl⟩
  obtain ⟨o', ho', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  rw [hb] at h2
  exact ⟨o', ho', h1, (occFuel_false _ _ _ _ _ o' ho' h2).1, h2⟩

/-! ## Keys on the way to a root -/

/-- **The facts of a key of an instance on the way to a root**, under the class choice `ch` and the
request `r` whose rows it may pass: every root on it is a root of the world, its own
representative, with at most `World.rowLimit` rows; every row on it at a position other than `0`
is a row that `r` gives; the member of every row on it is open to the request. -/
structure KeyOK (w : World) (A : Annotations) (r : Key → Option ReqVal) (ch : Key → Key)
    (k : Key) : Prop where
  roots : ∀ n, RootAt k n → (∃ dd, IsRoot w (k.take n) dd) ∧ ch (k.take n) = k.take n ∧
    Key.rows (k.take n) ≤ w.rowLimit
  req : ∀ q l j, q ++ [.label l, .position (j + 1)] <+: k →
    ∃ n, r (q ++ [.label l]) = some (.rows n) ∧ j < n
  opn : ∀ q l j d, q ++ [.label l, .position j] <+: k →
    w.ctx.evidence.site (zeroToOne q) = some d → w.ctx.prog.OpenTo A d l

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal} {ch : Key → Key}

theorem KeyOK.prefix {k k' : Key} (h : KeyOK w A r ch k) (hp : k' <+: k) : KeyOK w A r ch k' where
  roots n hn := by
    obtain ⟨x, rfl⟩ := hp
    have hle := hn.le_length
    have h1 := h.roots n ((rootAt_append hle).mpr hn)
    rwa [List.take_append_of_le_length hle] at h1
  req q l j hq := h.req q l j (hq.trans hp)
  opn q l j d hq hs := h.opn q l j d (hq.trans hp) hs

/-- No site ends in a label. -/
theorem site_label_none {k : Key} {l : Nat} : w.ctx.evidence.site (zeroToOne (k ++ [.label l])) = none := by
  cases hs : w.ctx.evidence.site (zeroToOne (k ++ [.label l])) with
  | none => rfl
  | some d =>
    exfalso
    have h1 := (Ctx.sitesRight w.ctx _ d).mp hs
    rw [zeroToOne_append] at h1
    generalize hz : zeroToOne k ++ zeroToOne [.label l] = z at h1
    have hlast : z.getLast? = some (.label l) := by
      rw [← hz]
      simp [zeroToOne]
    cases h1 with
    | root => simp at hlast
    | app _ _ => simp at hlast
    | row _ _ _ _ _ _ => simp at hlast

/-! ## The cases of a key on the way -/

/-- **A key on the way, at the site of `q`, is the root's; or a key of an application of `q` in a
definition `p` after a key at the site of `p`; or a representative of a class of roots of `q`; or a
row that the request gives.** The last two have `Program.RequestRows q`. In every case `q` is a
definition of the program. -/
theorem ck_cases (E : Env w A L) {k : Key} {q : Nat} (hk : KeyOK w A r ch k)
    (hs : w.ctx.evidence.site (zeroToOne k) = some q) :
    q < w.ctx.prog.definitions.length ∧
    ((k = [] ∧ q = w.ctx.prog.root) ∨
    (∃ k' n p o args, k = k' ++ [.application n] ∧ w.ctx.evidence.site (zeroToOne k') = some p ∧
      w.ctx.evidence.application p n = some (o, .apply q n args)) ∨
    (IsRoot w k q ∧ ch k = k ∧ Key.rows k ≤ w.rowLimit ∧ w.ctx.prog.RequestRows A q) ∨
    (∃ k' l j n, k = k' ++ [.label l, .position (j + 1)] ∧ r (k' ++ [.label l]) = some (.rows n) ∧
      j < n ∧ w.ctx.prog.RequestRows A q)) := by
  have hwt := E.typed
  have h1 := (Ctx.sitesRight w.ctx _ q).mp hs
  generalize hz : zeroToOne k = z at h1
  cases h1 with
  | root =>
    obtain rfl := zeroToOne_nil hz
    exact ⟨hwt.1, Or.inl ⟨rfl, rfl⟩⟩
  | @app p d n q args hp ha =>
    obtain ⟨k', s, rfl, hk', hs'⟩ := zeroToOne_snoc hz
    obtain rfl := segOne_app hs'
    obtain ⟨o, ho⟩ := ha
    have hsp : w.ctx.evidence.site (zeroToOne k') = some d := by
      rw [hk']
      exact (Ctx.sitesRight w.ctx _ d).mpr hp
    have hlt : q < w.ctx.prog.definitions.length := by
      have hat : w.ctx.prog.ApplicationAt A d n o (.apply q n args) := by
        have : w.ctx.prog.application w.ctx.ann d n = some (o, .apply q n args) := ho
        rw [E.ann] at this
        exact Program.application_at E.shaped this
      obtain ⟨D, hD, ro, hro, -, o', ho', -, he, -⟩ := hat
      have hr : ro.2 ∈ D.roots A d := List.mem_map.mpr ⟨ro, hro, rfl⟩
      exact E.scope.2.1 (d, q, args, o'.2.2.1, o'.2.2.2) (by
        have hmem : o' ∈ D.occs A d 0 := List.mem_flatMap.mpr ⟨ro.2, hr, ho'⟩
        unfold Program.applications
        refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
        refine List.mem_filterMap.mpr ⟨o', hmem, ?_⟩
        rw [he])
    exact ⟨hlt, Or.inr (Or.inl ⟨k', n, d, o, args, rfl, hsp, ho⟩)⟩
  | @row p d0 l q j D m hp hD hm hg ht hj =>
    have hz' : zeroToOne k = (p ++ [.label l]) ++ [.position j] := by rw [hz]; simp
    obtain ⟨k1, s2, rfl, hk1, hs2⟩ := zeroToOne_snoc hz'
    obtain ⟨k', s1, rfl, hk', hs1⟩ := zeroToOne_snoc hk1
    obtain rfl := segOne_label hs1
    have hsp : w.ctx.evidence.site (zeroToOne k') = some d0 := by
      rw [hk']
      exact (Ctx.sitesRight w.ctx _ d0).mpr hp
    have hmem := List.mem_of_find?_eq_some hm
    have hlab : m.label = l := by simpa using List.find?_some hm
    have hlt : q < w.ctx.prog.definitions.length := by
      have hwf := ((hwt.2.2 d0 D hD).2.1 m hmem).1
      rcases ht with ht | ht
      · rw [ht] at hwf
        exact hwf.2 q (Finset.mem_singleton_self q)
      · rw [ht] at hwf
        exact hwf.2
    have hkey : k' ++ [Segment.label l] ++ [s2] = k' ++ [.label l, s2] := by simp
    rw [hkey] at hk hs ⊢
    have hRR : ∀ j', k' ++ [.label l, .position j'] <+: k' ++ [.label l, s2] →
        w.ctx.prog.RequestRows A q := fun j' hpre =>
      ⟨d0, D, m, hD, hmem, hg, by rw [hlab]; exact hk.opn k' l j' d0 hpre hsp, ht⟩
    refine ⟨hlt, Or.inr (Or.inr ?_)⟩
    rcases segOne_pos hs2 with ⟨rfl, -⟩ | ⟨rfl, hj0⟩
    · left
      have hroot : RootAt (k' ++ [Segment.label l, Segment.position 0])
          (k' ++ [Segment.label l, Segment.position 0]).length :=
        ⟨by simp, l, by simp, by simp⟩
      obtain ⟨⟨dd, hR⟩, hc, hrows⟩ := hk.roots _ hroot
      rw [List.take_length] at hR hc hrows
      have hdd : dd = q := by
        have := isRoot_site E hR
        rw [hs] at this
        exact (Option.some.inj this).symm
      subst hdd
      exact ⟨hR, hc, hrows, hRR 0 (List.prefix_refl _)⟩
    · right
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨n, hn, hjn⟩ := hk.req k' l j' (List.prefix_refl _)
      exact ⟨k', l, j', n, rfl, hn, hjn, hRR (j' + 1) (List.prefix_refl _)⟩

/-! ## The keys on the way to the roots -/

/-- The keys on the way to the roots `X` at the site of `q`: their proper prefixes at the site of
`q`. -/
noncomputable def CK (w : World) (X : Finset Key) (q : Nat) : Finset Key :=
  (X.biUnion fun R => (Finset.range R.length).image R.take).filter
    fun k => w.ctx.evidence.site (zeroToOne k) = some q

theorem mem_CK {X : Finset Key} {q : Nat} {k : Key} :
    k ∈ CK w X q ↔ (∃ R ∈ X, k <+: R ∧ k.length < R.length) ∧
      w.ctx.evidence.site (zeroToOne k) = some q := by
  unfold CK
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨R, hR, hk⟩, hs⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hn' := Finset.mem_range.mp hn
    exact ⟨⟨R, hR, List.take_prefix _ _, by rw [List.length_take]; omega⟩, hs⟩
  · rintro ⟨⟨R, hR, hp, hl⟩, hs⟩
    refine ⟨⟨R, hR, Finset.mem_image.mpr ⟨k.length, Finset.mem_range.mpr hl, ?_⟩⟩, hs⟩
    obtain ⟨x, rfl⟩ := hp
    simp

/-- The roots `X`, each a key on the way followed by a row at the position `0`. -/
def RootsWay (w : World) (A : Annotations) (r : Key → Option ReqVal) (ch : Key → Key)
    (X : Finset Key) : Prop :=
  ∀ R ∈ X, ∃ κ l, R = κ ++ [.label l, .position 0] ∧ KeyOK w A r ch κ

theorem ck_ok {X : Finset Key} (hX : RootsWay w A r ch X) {q : Nat} {k : Key}
    (hk : k ∈ CK w X q) : KeyOK w A r ch k := by
  obtain ⟨⟨R, hR, hp, hl⟩, hs⟩ := mem_CK.mp hk
  obtain ⟨κ, l, rfl, hκ⟩ := hX R hR
  obtain ⟨x, hx⟩ := hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  by_cases hle : k.length ≤ κ.length
  · refine hκ.prefix (List.prefix_of_prefix_length_le ⟨x, hx⟩ (List.prefix_append _ _) hle)
  · exfalso
    have e : k = κ ++ [.label l] := by
      have e1 : k = (κ ++ [Segment.label l, Segment.position 0]).take k.length := by
        rw [← hx]; simp
      rw [e1, show k.length = κ.length + 1 by omega]
      simp [List.take_append]
    rw [e, site_label_none] at hs
    cases hs

theorem ck_prefix {X : Finset Key} {q p : Nat} {k k' : Key} (hk : k ∈ CK w X q) (hp : k' <+: k)
    (hs : w.ctx.evidence.site (zeroToOne k') = some p) : k' ∈ CK w X p := by
  obtain ⟨⟨R, hR, hkR, hl⟩, -⟩ := mem_CK.mp hk
  exact mem_CK.mpr ⟨⟨R, hR, hp.trans hkR, lt_of_le_of_lt hp.length_le hl⟩, hs⟩

/-! ## The applications of a definition in another -/

/-- The occurrences of the applications of `q` in the definition `D` at `p`, with the frames of
the plan. -/
noncomputable def appOcc (P : Program) (A : Annotations) (N : Nat) (D : Definition) (p q : Nat) :
    List (Expr × Nat × Bool × Ann) :=
  (D.roots A p).flatMap fun r => (Expr.occ (P.framesOf A N p) r.2 r.1).filter (isApplyOf q)

/-- The name of an application. -/
def nameOf : Expr → Nat
  | .apply _ n _ => n
  | _ => 0

/-- The names of the applications of `q` outside bodies in `D` at `p`. -/
noncomputable def appN (P : Program) (A : Annotations) (N : Nat) (D : Definition) (p q : Nat) :
    Finset Nat :=
  (((appOcc P A N D p q).filter fun o => o.2.2.1 = false).toFinset).image fun o => nameOf o.1

theorem appOcc_term (P : Program) (A : Annotations) (N : Nat) (D : Definition) (p q : Nat) :
    ((D.roots A p).map fun r => ((Expr.occ (P.framesOf A N p) r.2 r.1).filter (isApplyOf q)).map
      (·.2.1)).flatten.sum = ((appOcc P A N D p q).map (·.2.1)).sum := by
  unfold appOcc
  rw [List.flatMap, List.map_flatten, List.map_map]
  rfl

/-- **The names of the applications of `q` in `D`, each with the frames of `D`, are at most the
frames of the occurrences.** -/
theorem appN_card_le (P : Program) (A : Annotations) (N : Nat) (D : Definition) (p q : Nat) :
    (appN P A N D p q).card * P.framesOf A N p ≤ ((appOcc P A N D p q).map (·.2.1)).sum := by
  let S := ((appOcc P A N D p q).filter fun o => o.2.2.1 = false).toFinset
  have hF : ∀ o ∈ S, o.2.1 = P.framesOf A N p := by
    intro o ho
    obtain ⟨ho, hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp ho)
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp ho
    exact (occFuel_false _ _ _ _ _ o (List.mem_filter.mp hr).1 (by simpa using hb)).1
  calc (appN P A N D p q).card * P.framesOf A N p ≤ S.card * P.framesOf A N p :=
        Nat.mul_le_mul_right _ Finset.card_image_le
    _ = ∑ o ∈ S, o.2.1 := by rw [Finset.sum_congr rfl hF]; simp
    _ ≤ ∑ o ∈ (appOcc P A N D p q).toFinset, o.2.1 := by
        refine Finset.sum_le_sum_of_subset fun o ho => ?_
        exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ho)).1
    _ ≤ _ := sum_toFinset_le _ _

/-- An application of `q` in the definition at `p` that the evidence has is one of `appN`. -/
theorem mem_appN (E : Env w A L) {p n q : Nat} {o : Option Nat} {args : List (Nat × Expr)}
    (h : w.ctx.evidence.application p n = some (o, .apply q n args)) :
    ∃ D, w.ctx.prog.definitions[p]? = some D ∧ n ∈ appN w.ctx.prog A L.rows D p q ∧
      w.ctx.prog.dnum A q < w.ctx.prog.dnum A p := by
  have hat : w.ctx.prog.ApplicationAt A p n o (.apply q n args) := by
    have : w.ctx.prog.application w.ctx.ann p n = some (o, .apply q n args) := h
    rw [E.ann] at this
    exact Program.application_at E.shaped this
  obtain ⟨D, hD, ro, hro, -, o', ho', hb, he, -⟩ := hat
  have hr : ro.2 ∈ D.roots A p := List.mem_map.mpr ⟨ro, hro, rfl⟩
  obtain ⟨x, hx, h1, -, h3⟩ := occ_outside (F := w.ctx.prog.framesOf A L.rows p) ho' hb
  refine ⟨D, hD, Finset.mem_image.mpr ⟨x, ?_, by rw [h1, he]; rfl⟩,
    apply_lt E.scope hD hr _ hx (h1.trans he)⟩
  refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, by simpa using h3⟩)
  refine List.mem_flatMap.mpr ⟨ro.2, hr, List.mem_filter.mpr ⟨hx, ?_⟩⟩
  simp [isApplyOf, h1, he]

/-- A name of `appN` is of an application of `q` in a body-free occurrence of the definition. -/
theorem appN_dnum (E : Env w A L) {D : Definition} {p q n : Nat}
    (hD : w.ctx.prog.definitions[p]? = some D) (h : n ∈ appN w.ctx.prog A L.rows D p q) :
    w.ctx.prog.dnum A q < w.ctx.prog.dnum A p := by
  obtain ⟨o, ho, -⟩ := Finset.mem_image.mp h
  obtain ⟨ho, -⟩ := List.mem_filter.mp (List.mem_toFinset.mp ho)
  obtain ⟨r, hr, ho1⟩ := List.mem_flatMap.mp ho
  obtain ⟨ho2, hq⟩ := List.mem_filter.mp ho1
  unfold isApplyOf at hq
  split at hq
  · rename_i f n' args he
    have hfq : f = q := by simpa using hq
    subst hfq
    exact apply_lt E.scope hD hr _ ho2 he
  · cases hq

/-! ## The count of the keys on the way -/

/-- The rows that the request `r` gives: at most `N` over a finite set of keys (`Ctx.Intake`). -/
def ReqRowsIn (r : Key → Option ReqVal) (N : Nat) : Prop :=
  ∃ ks : Finset Key, (∀ k, r k ≠ none → k ∈ ks) ∧
    (ks.sum fun k => ((r k).map ReqVal.weight).getD 0) ≤ N

/-- **The keys on the way to the roots, of a definition `q`, are at most `Cm * framesOf q`.** -/
theorem ck_card_le (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (q : Nat) :
    (CK w X q).card ≤ Cm * w.ctx.prog.framesOf A L.rows q := by
  obtain ⟨ks, hks, hsum⟩ := hreq
  have hsc := E.scope
  have hlt : ∀ q k, k ∈ CK w X q → q < w.ctx.prog.definitions.length := fun q k hk =>
    (ck_cases E (ck_ok hX hk) (mem_CK.mp hk).2).1
  suffices key : ∀ m q, q < w.ctx.prog.definitions.length →
      w.ctx.prog.definitions.length ≤ w.ctx.prog.dnum A q + m →
      (CK w X q).card ≤ Cm * w.ctx.prog.framesOf A L.rows q by
    by_cases hq : q < w.ctx.prog.definitions.length
    · exact key w.ctx.prog.definitions.length q hq (by omega)
    · have : CK w X q = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => hq (hlt q k hk)
      simp [this]
  intro m
  induction m with
  | zero =>
    intro q hq hle
    have := w.ctx.prog.dnum_lt_length hsc hq
    omega
  | succ m ih =>
    intro q hq hle
    let T1 : Finset Key := if q = w.ctx.prog.root then {[]} else ∅
    let T2 : Finset Key := (w.ctx.prog.definitions.zipIdx.toFinset).biUnion fun x =>
      (appN w.ctx.prog A L.rows x.1 x.2 q).biUnion fun n =>
        (CK w X x.2).image (· ++ [.application n])
    let S3 : Finset Key := (CK w X q).filter fun k =>
      IsRoot w k q ∧ ch k = k ∧ Key.rows k ≤ w.rowLimit
    let nk : Key → Nat := fun k => ((r k).map ReqVal.weight).getD 0
    let T4 : Finset Key := ks.biUnion fun k =>
      (Finset.range (nk k)).image fun j => k ++ [.position (j + 1)]
    let T34 : Finset Key := if w.ctx.prog.RequestRows A q then S3 ∪ T4 else ∅
    have hsub : CK w X q ⊆ T1 ∪ T2 ∪ T34 := by
      intro k hk
      have hs := (mem_CK.mp hk).2
      rcases (ck_cases E (ck_ok hX hk) hs).2 with ⟨rfl, hr⟩ | ⟨k', n, p, o, args, rfl, hsp, ha⟩ |
          ⟨hR, hc, hrows, hRR⟩ | ⟨k', l, j, n, rfl, hn, hjn, hRR⟩
      · simp [T1, hr]
      · obtain ⟨D, hD, hn, -⟩ := mem_appN E ha
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨(D, p), List.mem_toFinset.mpr
          (List.mem_zipIdx_iff_getElem?.mpr hD), Finset.mem_biUnion.mpr ⟨n, hn, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨k', ck_prefix hk (List.prefix_append _ _) hsp, rfl⟩
      · refine Finset.mem_union_right _ ?_
        simp only [T34, hRR, ite_true]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hR, hc, hrows⟩)
      · refine Finset.mem_union_right _ ?_
        simp only [T34, hRR, ite_true]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k' ++ [.label l],
          hks _ (by rw [hn]; simp), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, by simp⟩⟩)
        simp only [nk, hn, Option.map_some, Option.getD_some, ReqVal.weight]
        exact hjn
    have h1 : T1.card ≤ if q = w.ctx.prog.root then 1 else 0 := by
      by_cases h : q = w.ctx.prog.root <;> simp [T1, h]
    have h2 : T2.card ≤ Cm * (w.ctx.prog.definitions.zipIdx.map fun x =>
        ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum).sum := by
      refine Finset.card_biUnion_le.trans ?_
      have hx : ∀ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
          ((appN w.ctx.prog A L.rows x.1 x.2 q).biUnion fun n =>
            (CK w X x.2).image (· ++ [.application n])).card ≤
          Cm * ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum := by
        intro x hxm
        have hD := List.mem_zipIdx_iff_getElem?.mp (List.mem_toFinset.mp hxm)
        refine Finset.card_biUnion_le.trans ?_
        have hle : ∀ n ∈ appN w.ctx.prog A L.rows x.1 x.2 q,
            ((CK w X x.2).image (· ++ [.application n])).card ≤
              Cm * w.ctx.prog.framesOf A L.rows x.2 := by
          intro n hn
          refine Finset.card_image_le.trans (ih x.2 (List.getElem?_eq_some_iff.mp hD).1 ?_)
          have := appN_dnum E hD hn
          omega
        refine (Finset.sum_le_sum hle).trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        have := appN_card_le w.ctx.prog A L.rows x.1 x.2 q
        calc (appN w.ctx.prog A L.rows x.1 x.2 q).card * (Cm * w.ctx.prog.framesOf A L.rows x.2)
            = Cm * ((appN w.ctx.prog A L.rows x.1 x.2 q).card *
                w.ctx.prog.framesOf A L.rows x.2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ this
      refine (Finset.sum_le_sum hx).trans ?_
      refine (sum_toFinset_le _ _).trans (le_of_eq ?_)
      rw [← List.sum_map_mul_left]
    have h34 : T34.card ≤ if w.ctx.prog.RequestRows A q then 3 * L.rows else 0 := by
      by_cases hRR : w.ctx.prog.RequestRows A q
      · simp only [T34, hRR, ite_true]
        refine (Finset.card_union_le _ _).trans ?_
        have h3 : S3.card ≤ 2 * w.rowLimit :=
          reps_card_le hch S3 fun R hR => (Finset.mem_filter.mp hR).2
        have h4 : T4.card ≤ L.rows := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun k _ => Finset.card_image_le.trans
            (le_of_eq (Finset.card_range _))).trans ?_
          exact hsum
        rw [E.hyp.rows] at h3
        omega
      · simp [T34, hRR]
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [framesOf_eq hsc]
    unfold stepFrames
    have hmid : (w.ctx.prog.definitions.zipIdx.map fun x =>
        ((appOcc w.ctx.prog A L.rows x.1 x.2 q).map (·.2.1)).sum).sum =
        ((w.ctx.prog.definitions.zipIdx).map fun p =>
          ((p.1.roots A p.2).map fun r =>
            ((Expr.occ (w.ctx.prog.framesOf A L.rows p.2) r.2 r.1).filter (isApplyOf q)).map
              (·.2.1)).flatten.sum).sum := by
      congr 1
      exact List.map_congr_left fun x _ => (appOcc_term _ _ _ _ _ _).symm
    rw [hmid] at h2
    unfold Cm at h2 ⊢
    split_ifs at h1 h34 ⊢ <;> omega

/-! ## The roots -/

/-- The labels of the members of `D` with a `given` that are lists of the rows of `dd`. -/
noncomputable def rowL (D : Definition) (dd : Nat) : Finset Nat :=
  ((D.members.filter fun m =>
    decide (m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).map
      (·.label)).toFinset

theorem rowL_card (P : Program) {D : Definition} {q : Nat} (hD : P.definitions[q]? = some D)
    (dd : Nat) : (rowL D dd).card ≤ rowMembers P q dd := by
  unfold rowL rowMembers
  rw [hD]
  exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))

/-- A root at a site: its key is at a site of a definition with a member with a `given`, of its
label, whose type is a list of the rows of the root's definition. -/
theorem site_root {κ : Key} {l dd : Nat}
    (hs : w.ctx.evidence.site (zeroToOne (κ ++ [.label l, .position 0])) = some dd) :
    ∃ d0 D m, w.ctx.evidence.site (zeroToOne κ) = some d0 ∧ w.ctx.prog.definitions[d0]? = some D ∧
      D.member l = some m ∧ m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) := by
  have h1 := (Ctx.sitesRight w.ctx _ dd).mp hs
  rw [zeroToOne_append] at h1
  generalize hz : zeroToOne κ ++ zeroToOne [.label l, .position 0] = z at h1
  cases h1 with
  | root =>
    have h2 := congrArg List.length hz
    simp [zeroToOne] at h2
  | app _ _ =>
    have h2 := congrArg List.getLast? hz
    simp [zeroToOne] at h2
  | @row p d0 l' f j D m hp hD hm hg ht hj =>
    have e : zeroToOne κ ++ [Segment.label l, Segment.position 1] =
        p ++ [Segment.label l', Segment.position j] := by
      rw [← hz]; simp [zeroToOne]
    obtain ⟨rfl, he⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨d0, D, m, (Ctx.sitesRight w.ctx _ d0).mpr hp, hD, hm, hg, ht⟩

/-- **The roots are at most `Sw`**: roots at sites, each after a key on the way. -/
theorem roots_card_le (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R) :
    X.card ≤ Sw w.ctx.prog A L.rows := by
  have hwt := E.typed
  let Y : Finset Key := ((List.range w.ctx.prog.definitions.length).toFinset).biUnion fun dd =>
    (w.ctx.prog.definitions.zipIdx.toFinset).biUnion fun x =>
      (rowL x.1 dd).biUnion fun l => (CK w X x.2).image (· ++ [.label l, .position 0])
  have hsub : X ⊆ Y := by
    intro R hR
    obtain ⟨κ, l, rfl, -⟩ := hX R hR
    obtain ⟨dd, hdd⟩ := sited_iff.mp (hs _ hR)
    obtain ⟨d0, D, m, hs0, hD, hm, hg, ht⟩ := site_root hdd
    have hmem := List.mem_of_find?_eq_some hm
    have hlab : m.label = l := by simpa using List.find?_some hm
    have hlt : dd < w.ctx.prog.definitions.length := by
      have hwf := ((hwt.2.2 d0 D hD).2.1 m hmem).1
      rcases ht with ht | ht
      · rw [ht] at hwf
        exact hwf.2 dd (Finset.mem_singleton_self dd)
      · rw [ht] at hwf
        exact hwf.2
    refine Finset.mem_biUnion.mpr ⟨dd, List.mem_toFinset.mpr (List.mem_range.mpr hlt), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(D, d0), List.mem_toFinset.mpr
      (List.mem_zipIdx_iff_getElem?.mpr hD), Finset.mem_biUnion.mpr ⟨l, ?_, ?_⟩⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hmem, by simp [hg, ht]⟩,
        hlab⟩)
    · refine Finset.mem_image.mpr ⟨κ, mem_CK.mpr ⟨⟨_, hR, List.prefix_append _ _, by simp⟩, hs0⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun dd _ => Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun x hx => Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun l _ => Finset.card_image_le))).trans ?_
  have hx : ∀ dd, ∀ x ∈ w.ctx.prog.definitions.zipIdx.toFinset,
      (∑ l ∈ rowL x.1 dd, (CK w X x.2).card) ≤
        Cm * (w.ctx.prog.framesOf A L.rows x.2 * rowMembers w.ctx.prog x.2 dd) := by
    intro dd x hxm
    have hD := List.mem_zipIdx_iff_getElem?.mp (List.mem_toFinset.mp hxm)
    rw [Finset.sum_const, smul_eq_mul]
    have h1 := rowL_card w.ctx.prog hD dd
    have h2 := ck_card_le E hch hreq hX x.2
    calc (rowL x.1 dd).card * (CK w X x.2).card
        ≤ rowMembers w.ctx.prog x.2 dd * (Cm * w.ctx.prog.framesOf A L.rows x.2) :=
          Nat.mul_le_mul h1 h2
      _ = _ := by ring
  refine (Finset.sum_le_sum fun dd _ => (Finset.sum_le_sum (hx dd)).trans
    ((sum_toFinset_le _ _).trans (le_of_eq (List.sum_map_mul_left _ _ _)))).trans ?_
  unfold Sw rootsMet
  exact sum_toFinset_le _ _

end Lemma.Link.RoomCount
