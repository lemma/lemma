module
public import Proofs.Query.RoomCountMust
public import Proofs.Query.RoomCountRep0

/-! Layer 9 of the room (route B), G14 for `must` (lc-run-14): **the instances of a finite set of
places of `must`, with their makers, and their rows**.

As `ancL`/`instS`/`rowsS` of `RoomCountInst` for `MadeLM`: `ancLM` follows the chosen maker (a frame
of `LPM`) to the root or a row, `instSM s d` collects them for the frames of `s`, and `rowsSM s d` are
those with no maker. A row of `rowsSM` is at the position `0` (a root of the accepting world) or a
row the request gives (`rowsSM_cases`). For the canonical places of `must` the rows at the position
`0` are representatives (`rowsSM_rep0`, by `row0_fixed`), so they are at most `2 * rows` per
definition (`reps_card_le`: reached or not), and the rows the request gives at most `rows`
(`Ctx.Intake`): `rowsSM_card0`, `rowsSM_card1`, `rowsSM_card` (`3 * rows`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w w' : World} {A : Annotations} {L : Limits}

/-- `i` is the instance an application at a good place makes in the frame `Φ` of `LPM`, whose
instance is made. -/
def AppMadeLM (w w' : World) (A : Annotations) (i : Instance) (Φ : Frame) : Prop :=
  ∃ f n args, i = appInstW Φ f n args ∧ GoodP w A ⟨Φ, .apply f n args⟩ ∧ HoldF (LPM w w' A) Φ ∧
    MadeLM w w' A Φ.instance

theorem appMadeLM_lt {i : Instance} {Φ : Frame} (h : AppMadeLM w w' A i Φ) :
    Φ.instance.path.length < i.path.length := by
  obtain ⟨f, n, args, rfl, -⟩ := h
  rw [appInstW_path]
  simp

/-- **The instances made on the way to `i`** (`must`). -/
noncomputable def ancLM (w w' : World) (A : Annotations) (i : Instance) : List Instance :=
  if h : ∃ Φ, AppMadeLM w w' A i Φ then i :: ancLM w w' A (Classical.choose h).instance else [i]
termination_by i.path.length
decreasing_by exact appMadeLM_lt (Classical.choose_spec h)

theorem ancLM_eq (i : Instance) :
    ancLM w w' A i = if h : ∃ Φ, AppMadeLM w w' A i Φ then
      i :: ancLM w w' A (Classical.choose h).instance else [i] := by
  rw [ancLM]

theorem self_mem_ancLM (i : Instance) : i ∈ ancLM w w' A i := by
  rw [ancLM_eq]
  split <;> simp

theorem ancLM_props : ∀ (m : Nat) (i : Instance), i.path.length = m →
    ∀ x ∈ ancLM w w' A i, ancLM w w' A x ⊆ ancLM w w' A i ∧
      (MadeLM w w' A i ∧ (RegionL w).inst i → MadeLM w w' A x ∧ (RegionL w).inst x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm x hx
  rw [ancLM_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.Subset.refl _, id⟩
    · have hsp := Classical.choose_spec h
      obtain ⟨hsub, hM⟩ := ih _ (by rw [← hm]; exact appMadeLM_lt hsp) _ rfl x hx
      refine ⟨fun y hy => ?_, fun _ => hM ?_⟩
      · rw [ancLM_eq (w := w) (w' := w') (A := A) i, dite_eq_left_of_eq_true (eq_true h)]
        exact List.mem_cons_of_mem _ (hsub hy)
      · obtain ⟨-, -, -, -, -, hF, hi⟩ := hsp
        exact ⟨hi, regionL_inst (regionF_lpm hF).instance'⟩
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨List.Subset.refl _, id⟩

/-- **What is on the way to `i` is a prefix of its path, followed by no label** (`must`). -/
theorem ancLM_prefix : ∀ (m : Nat) (i : Instance), i.path.length = m →
    ∀ x ∈ ancLM w w' A i, ∃ y, i.path = x.path ++ y ∧ NoLabel y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm x hx
  rw [ancLM_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[], by simp, fun _ h => by simp at h⟩
    · have hsp := Classical.choose_spec h
      obtain ⟨y, hy, hny⟩ := ih _ (by rw [← hm]; exact appMadeLM_lt hsp) _ rfl x hx
      obtain ⟨f, n, args, hi, -⟩ := hsp
      have hp := congrArg Instance.path hi
      rw [appInstW_path] at hp
      refine ⟨y ++ ([.application n] ++
        (Classical.choose h).positions.map Segment.position), ?_, ?_⟩
      · rw [hp, hy]
        simp
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hny l hl
        · simp at hl
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨[], by simp, fun _ h => by simp at h⟩

/-- **The instances of a finite set of places of `must`.** -/
noncomputable def instSM (w w' : World) (A : Annotations) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  ((s.toList.flatMap fun π => ancLM w w' A π.frame.instance).filter (·.definition = d)).toFinset

theorem mem_instSM {s : Finset Place} {d : Nat} {j : Instance} :
    j ∈ instSM w w' A s d ↔ (∃ π ∈ s, j ∈ ancLM w w' A π.frame.instance) ∧ j.definition = d := by
  unfold instSM
  simp only [List.mem_toFinset, List.mem_filter, List.mem_flatMap, Finset.mem_toList,
    decide_eq_true_eq]

theorem instSM_defn (s : Finset Place) : ∀ d, ∀ i ∈ instSM w w' A s d, i.definition = d :=
  fun _ _ hi => (mem_instSM.mp hi).2

theorem instSM_self {s : Finset Place} {π : Place} (hπ : π ∈ s) :
    π.frame.instance ∈ instSM w w' A s π.frame.instance.definition :=
  mem_instSM.mpr ⟨⟨π, hπ, self_mem_ancLM _⟩, rfl⟩

theorem instSM_cwm {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame) {d : Nat}
    {j : Instance} (hj : j ∈ instSM w w' A s d) : MadeLM w w' A j ∧ (RegionL w).inst j := by
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instSM.mp hj
  exact (ancLM_props _ _ rfl j hx).2 (hs π hπ).instance'.holds

theorem instSM_maker {s : Finset Place} {d : Nat} {j : Instance} (hj : j ∈ instSM w w' A s d)
    (h : ∃ Φ, AppMadeLM w w' A j Φ) :
    (Classical.choose h).instance ∈ instSM w w' A s (Classical.choose h).instance.definition := by
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instSM.mp hj
  have hsub := (ancLM_props _ _ rfl j hx).1
  have hm : (Classical.choose h).instance ∈ ancLM w w' A j := by
    rw [ancLM_eq, dite_eq_left_of_eq_true (eq_true h)]
    exact List.mem_cons_of_mem _ (self_mem_ancLM _)
  exact mem_instSM.mpr ⟨⟨π, hπ, hsub hm⟩, rfl⟩

theorem madeLM_cases {j : Instance} (h : MadeLM w w' A j) :
    j = .mk w.ctx.prog.root [] [] ∨
      (∃ d q l k, j = .mk d (q ++ [.label l, .position k]) [] ∧ w.ctx.prog.RequestRows A d ∧
        ((k = 0 ∧ IsRoot w (q ++ [.label l, .position 0]) d ∧
          Key.rows (q ++ [.label l, .position 0]) ≤ w.rowLimit) ∨
        ∃ n, w'.ctx.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n)) ∨
      ∃ Φ, AppMadeLM w w' A j Φ := by
  cases h with
  | root => exact Or.inl rfl
  | row hr hk => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, hr, hk⟩)
  | app hg hF hi => exact Or.inr (Or.inr ⟨_, _, _, _, rfl, hg, hF, hi⟩)

/-! ## The rows -/

/-- The instances of `instSM` with no maker other than the root: the rows. -/
noncomputable def rowsSM (w w' : World) (A : Annotations) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  (instSM w w' A s d).filter fun j => ¬ (∃ Φ, AppMadeLM w w' A j Φ) ∧ j ≠ .mk w.ctx.prog.root [] []

theorem rowsSM_cases {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame) {d : Nat}
    {j : Instance} (hj : j ∈ rowsSM w w' A s d) :
    ∃ q l k, j = .mk d (q ++ [.label l, .position k]) [] ∧ w.ctx.prog.RequestRows A d ∧
      ((k = 0 ∧ IsRoot w (q ++ [.label l, .position 0]) d ∧
          Key.rows (q ++ [.label l, .position 0]) ≤ w.rowLimit) ∨
        ∃ n, w'.ctx.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n) := by
  obtain ⟨hjS, hnm, hnr⟩ := Finset.mem_filter.mp hj
  have hd := instSM_defn s d j hjS
  rcases madeLM_cases (instSM_cwm hs hjS).1 with h | ⟨d', q, l, k, rfl, hr, hk⟩ | h
  · exact absurd h hnr
  · simp only [Instance.definition] at hd
    subst hd
    exact ⟨q, l, k, rfl, hr, hk⟩
  · exact absurd h hnm

/-- The rows of `rowsSM` at the position `0`. -/
noncomputable def rowsSM0 (w w' : World) (A : Annotations) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  (rowsSM w w' A s d).filter fun j => ∃ q l, j.path = q ++ [.label l, .position 0]

/-- The rows of `rowsSM` the request gives. -/
noncomputable def rowsSM1 (w w' : World) (A : Annotations) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  (rowsSM w w' A s d).filter fun j => ¬ ∃ q l, j.path = q ++ [.label l, .position 0]

theorem rowsSM_split (s : Finset Place) (d : Nat) :
    rowsSM w w' A s d = rowsSM0 w w' A s d ∪ rowsSM1 w w' A s d :=
  (Finset.filter_union_filter_not_eq _ _).symm

/-- **The rows of `instSM` of canonical places of `must` at the position `0` are representatives.** -/
theorem rowsSM_rep0 {k : RunKind} {ch : Key → Key} {π₀ : Place} {rec : Place → ARec → Prop}
    (hch : ClassChoice w ch) (s : Finset Place) (hs : ∀ π ∈ s, π ∈ KCanon k w ch π₀ rec) (d : Nat) :
    ∀ j ∈ rowsSM w w' A s d, ∀ q l, j.path = q ++ [.label l, .position 0] → ch j.path = j.path := by
  intro j hj q l hq
  have hjS := (Finset.mem_filter.mp hj).1
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instSM.mp hjS
  obtain ⟨y, hy, hny⟩ := ancLM_prefix _ _ rfl j hx
  have hp : Place.path π = q ++ [.label l, .position 0] ++ y := by
    show π.frame.instance.path = _
    rw [hy, hq]
  rw [hq]
  exact row0_fixed hch (hs π hπ).2 hp hny

/-- **The rows at the position `0` are at most `2 * rows`**, when they are representatives: one per
number of rows and per being reached or not (`reps_card_le`). -/
theorem rowsSM_card0 (hrl : w.rowLimit = L.rows) {ch : Key → Key} (hch : ClassChoice w ch)
    {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame) (d : Nat)
    (hrep0 : ∀ j ∈ rowsSM w w' A s d, ∀ q l, j.path = q ++ [.label l, .position 0] →
      ch j.path = j.path) :
    (rowsSM0 w w' A s d).card ≤ 2 * L.rows := by
  have hinj : Set.InjOn Instance.path ↑(rowsSM0 w w' A s d) := by
    intro i hi j hj hij
    obtain ⟨q, l, k, rfl, -⟩ := rowsSM_cases hs (Finset.mem_filter.mp hi).1
    obtain ⟨q', l', k', rfl, -⟩ := rowsSM_cases hs (Finset.mem_filter.mp hj).1
    simp only [Instance.path] at hij
    rw [hij]
  rw [← Finset.card_image_of_injOn hinj, ← hrl]
  refine reps_card_le hch (dd := d) _ fun R hR => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hjr, q, l, hq⟩ := Finset.mem_filter.mp hj
  obtain ⟨q', l', k', hje, -, hk⟩ := rowsSM_cases hs hjr
  have hc := hrep0 j hjr q l hq
  have hq' := hq
  rw [hje] at hq'
  simp only [Instance.path] at hq'
  rcases hk with ⟨rfl, hroot, hrows⟩ | ⟨n, -, h1, -⟩
  · rw [hje]
    rw [hje] at hc
    exact ⟨hroot, hc, hrows⟩
  · exfalso
    have := (List.append_inj' hq' rfl).2
    simp only [List.cons.injEq, Segment.position.injEq] at this
    omega

/-- **The rows the request of `w'` gives are at most `rows`** (`Ctx.Intake`). -/
theorem rowsSM_card1 (hS : Setup w'.ctx A L) {s : Finset Place}
    (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame) (d : Nat) :
    (rowsSM1 w w' A s d).card ≤ L.rows := by
  obtain ⟨ks, hks, hsum⟩ := hS.intake.2.2
  let nk : Key → Nat := fun k => ((w'.ctx.req k).map ReqVal.weight).getD 0
  let T1 : Finset Instance :=
    ks.biUnion fun k => (Finset.range (nk k)).image fun j0 =>
      Instance.mk d (k ++ [.position (j0 + 1)]) []
  have hsub : rowsSM1 w w' A s d ⊆ T1 := by
    intro j hj
    obtain ⟨hjr, hn0⟩ := Finset.mem_filter.mp hj
    obtain ⟨q, l, k, rfl, -, hk⟩ := rowsSM_cases hs hjr
    rcases hk with ⟨rfl, -, -⟩ | ⟨n, hn, h1, h2⟩
    · exact absurd ⟨q, l, rfl⟩ hn0
    · refine Finset.mem_biUnion.mpr ⟨q ++ [.label l], hks _ (by rw [hn]; simp),
        Finset.mem_image.mpr ⟨k - 1, ?_, ?_⟩⟩
      · have : nk (q ++ [.label l]) = n := by simp [nk, hn, ReqVal.weight]
        rw [Finset.mem_range, this]
        omega
      · have : k - 1 + 1 = k := by omega
        simp [this]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun k _ =>
    Finset.card_image_le.trans (le_of_eq (Finset.card_range _))).trans ?_
  exact hsum

/-- **The rows of `instSM` are at most `3 * rows`**, and none unless a member open to the request is
a list of them: `2 * rows` representatives at the position `0` and `rows` the request gives. -/
theorem rowsSM_card (hS : Setup w'.ctx A L) (hrl : w.rowLimit = L.rows) {ch : Key → Key}
    (hch : ClassChoice w ch) {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame) (d : Nat)
    (hrep0 : ∀ j ∈ rowsSM w w' A s d, ∀ q l, j.path = q ++ [.label l, .position 0] →
      ch j.path = j.path) :
    (rowsSM w w' A s d).card ≤ if w.ctx.prog.RequestRows A d then 3 * L.rows else 0 := by
  by_cases hr : w.ctx.prog.RequestRows A d
  · simp only [hr, ↓reduceIte]
    rw [rowsSM_split]
    have := rowsSM_card0 hrl hch hs d hrep0
    have := rowsSM_card1 hS hs d
    exact (Finset.card_union_le _ _).trans (by omega)
  · simp only [hr, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨-, -, -, -, hr', -⟩ := rowsSM_cases hs hj
    exact hr hr'

/-- **The rows of the instances of a finite set of canonical places of `must` in the accepting
world**: at most `3 * rows` per definition (`rowsSM_card` with `rowsSM_rep0`, the frames of
`CWM` by `ids_cwm_accepting`). -/
theorem rowsSM_accepting {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key}
    {rec : Place → ARec → Prop} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) (s : Finset Place)
    (hs : ∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch e.place rec) (d : Nat) :
    (rowsSM (c.accepting A L) (c.widening A L) A s d).card ≤
      if c.prog.RequestRows A d then 3 * L.rows else 0 :=
  rowsSM_card (w' := c.widening A L) hS rfl hch
    (fun π hπ => (ids_cwm_accepting hS hT he hch hrep (hs π hπ).1).2) d
    (rowsSM_rep0 hch s hs d)

end Lemma.Link.RoomCount
