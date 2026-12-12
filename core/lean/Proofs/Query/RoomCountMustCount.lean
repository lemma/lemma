module
public import Proofs.Query.RoomCountMustWithin

/-! Layer 9 of the room (route B), G14 for `must` (lc-run-15): **the count by depth, and `canon` for
`must` with only the exact records**.

- The instances of a finite set of places of `must` (`instSM`) fall in two families, by the instance
  their chain of makers ends at (`lastLM`): a row at the position `0` (`Fam0`) or not. A maker of an
  instance is in its family (`lastLM_maker`), and a row is the end of its own chain, so the rows of
  the first family are rows at the position `0` (at most `2 * rows`, `rowsSM_card0`) and those of the
  second rows the request gives (at most `rows`, `rowsSM_card1`): each family has at most
  `2 * rows` rows per definition, what `card_instances_le_gen` takes.
- For each family the fields of `TotG` hold (`totG_must`): what the request supplies
  (`instSM_supp`, one instance per sited path, `madeLM_paths`), the arguments (`instSMb_args`) and
  type soundness (`within_must`, the instances typed, `instSM_instTyW`). So each family has at most
  `framesOf` instances per definition and the nodes over `MfM` at most their frames
  (`instSMb_count`, by depth).
- The places of each family, lifted (`liftPM`, injective on frames of `LPM` good in `wa`), are places
  of the nodes over `MfM` (`cover_must`): at most `bound` each (`card_le_bound`), so at most
  `2 * bound ≤ Dc` in all (`canon_accepting_exact`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeChain
  Lemma.Ir.QueryDepthW.Family

variable {w w' : World} {A : Annotations} {L : Limits}

/-! ## The two families -/

/-- The instance the chain of makers of `i` ends at. -/
noncomputable def lastLM (w w' : World) (A : Annotations) (i : Instance) : Option Instance :=
  (ancLM w w' A i).getLast?

/-- The chain of makers of `i` ends at a row at the position `0`. -/
def Fam0 (w w' : World) (A : Annotations) (i : Instance) : Prop :=
  ∃ x q l, lastLM w w' A i = some x ∧ x.path = q ++ [.label l, .position 0]

theorem lastLM_maker {j : Instance} (h : ∃ Φ, AppMadeLM w w' A j Φ) :
    lastLM w w' A j = lastLM w w' A (Classical.choose h).instance := by
  unfold lastLM
  rw [ancLM_eq (w := w) (w' := w') (A := A) j, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨x, xs, hx⟩ : ∃ x xs, ancLM w w' A (Classical.choose h).instance = x :: xs :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_mem (self_mem_ancLM _))
  rw [hx, List.getLast?_cons_cons]

theorem lastLM_row {j : Instance} (h : ¬ ∃ Φ, AppMadeLM w w' A j Φ) : lastLM w w' A j = some j := by
  unfold lastLM
  rw [ancLM_eq]
  simp [h]

/-- The instances of `instSM` of one family. -/
noncomputable def instSMb (w w' : World) (A : Annotations) (b : Bool) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  (instSM w w' A s d).filter fun j => decide (Fam0 w w' A j) = b

/-- The rows of `instSM` of one family. -/
noncomputable def rowsSMb (w w' : World) (A : Annotations) (b : Bool) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  (rowsSM w w' A s d).filter fun j => decide (Fam0 w w' A j) = b

theorem instSMb_sub {b : Bool} {s : Finset Place} {d : Nat} {j : Instance}
    (h : j ∈ instSMb w w' A b s d) : j ∈ instSM w w' A s d :=
  (Finset.mem_filter.mp h).1

theorem instSMb_defn (b : Bool) (s : Finset Place) : ∀ d, ∀ i ∈ instSMb w w' A b s d,
    i.definition = d :=
  fun d _ hi => instSM_defn s d _ (instSMb_sub hi)

theorem instSMb_self {s : Finset Place} {π : Place} (hπ : π ∈ s) :
    π.frame.instance ∈ instSMb w w' A (decide (Fam0 w w' A π.frame.instance)) s
      π.frame.instance.definition :=
  Finset.mem_filter.mpr ⟨instSM_self hπ, rfl⟩

theorem instSMb_maker {b : Bool} {s : Finset Place} {d : Nat} {j : Instance}
    (hj : j ∈ instSMb w w' A b s d) (h : ∃ Φ, AppMadeLM w w' A j Φ) :
    (Classical.choose h).instance ∈
      instSMb w w' A b s (Classical.choose h).instance.definition := by
  obtain ⟨hjS, hb⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨instSM_maker hjS h, ?_⟩
  have : Fam0 w w' A (Classical.choose h).instance ↔ Fam0 w w' A j := by
    unfold Fam0
    rw [lastLM_maker h]
  rw [← hb]
  exact decide_eq_decide.mpr this

/-- **The rows of one family are at most `2 * rows`**: those of the first are rows at the position
`0`, those of the second rows the request gives. -/
theorem rowsSMb_card (hS : Setup w'.ctx A L) (hrl : w.rowLimit = L.rows) {ch : Key → Key}
    (hch : ClassChoice w ch) {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame)
    (b : Bool) (d : Nat)
    (hrep0 : ∀ j ∈ rowsSM w w' A s d, ∀ q l, j.path = q ++ [.label l, .position 0] →
      ch j.path = j.path) :
    (rowsSMb w w' A b s d).card ≤ if w.ctx.prog.RequestRows A d then 2 * L.rows else 0 := by
  by_cases hr : w.ctx.prog.RequestRows A d
  · simp only [hr, ↓reduceIte]
    have hrow : ∀ j ∈ rowsSMb w w' A b s d, j ∈ rowsSM w w' A s d ∧
        (Fam0 w w' A j ↔ ∃ q l, j.path = q ++ [.label l, .position 0]) ∧
        decide (Fam0 w w' A j) = b := by
      intro j hj
      obtain ⟨hjr, hb⟩ := Finset.mem_filter.mp hj
      have hl := lastLM_row (Finset.mem_filter.mp hjr).2.1
      refine ⟨hjr, ?_, hb⟩
      unfold Fam0
      rw [hl]
      constructor
      · rintro ⟨x, q, l, hx, hp⟩
        cases hx
        exact ⟨q, l, hp⟩
      · rintro ⟨q, l, hp⟩
        exact ⟨j, q, l, rfl, hp⟩
    cases b with
    | true =>
      refine (Finset.card_le_card fun j hj => ?_).trans (rowsSM_card0 hrl hch hs d hrep0)
      obtain ⟨hjr, hiff, hb⟩ := hrow j hj
      exact Finset.mem_filter.mpr ⟨hjr, hiff.mp (of_decide_eq_true hb)⟩
    | false =>
      refine (Finset.card_le_card fun j hj => ?_).trans ((rowsSM_card1 hS hs d).trans (by omega))
      obtain ⟨hjr, hiff, hb⟩ := hrow j hj
      exact Finset.mem_filter.mpr ⟨hjr, fun h => of_decide_eq_false hb (hiff.mpr h)⟩
  · simp only [hr, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨-, -, -, -, hr', -⟩ := rowsSM_cases hs (Finset.mem_filter.mp hj).1
    exact hr hr'

/-! ## One instance per sited path -/

/-- **Two instances of `MadeLM` in the regions with one path at a site are one.** -/
theorem madeLM_paths (hsc : Scoped w.ctx.prog A) {j₁ : Instance} (h₁ : MadeLM w w' A j₁) :
    (RegionL w).inst j₁ → ∀ {j₂ : Instance}, MadeLM w w' A j₂ → (RegionL w).inst j₂ →
      ∀ {d : Nat}, w.ctx.evidence.site j₁.path = some d → j₁.path = j₂.path → j₁ = j₂ := by
  have hsr := Ctx.sitesRight w.ctx
  have hdef : ∀ {i₁ i₂ : Instance} {d : Nat}, (RegionL w).inst i₁ → (RegionL w).inst i₂ →
      w.ctx.evidence.site i₁.path = some d → i₁.path = i₂.path →
      i₁.definition = i₂.definition := by
    intro i₁ i₂ d hR₁ hR₂ hs hp
    have hz : Segment.position 0 ∉ i₁.path := site_noZero ((hsr _ d).mp hs)
    have e₁ := hR₁.1 _ (Key.matches_self hz) d hs
    have e₂ := hR₂.1 _ (by rw [← hp]; exact Key.matches_self hz) d hs
    rw [← e₁, ← e₂]
  induction h₁ with
  | root =>
    intro _ j₂ h₂ _ d _ hp
    cases h₂ with
    | root => rfl
    | row => exact absurd (congrArg List.length hp) (by simp [Instance.path])
    | app => exact absurd (congrArg List.length hp) (by simp [appInstW, Instance.path])
  | @row d₁ q₁ l₁ k₁ hr₁ hk₁ =>
    intro hR₁ j₂ h₂ hR₂ d hs hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [Instance.path])
    | @row d₂ q₂ l₂ k₂ _ _ =>
      have hd := hdef hR₁ hR₂ hs hp
      simp only [Instance.path] at hp
      simp only [Instance.definition] at hd
      rw [hp, hd]
    | @app Φ f n args _ _ _ =>
      change _ = (appInstW Φ f n args).path at hp
      rw [appInstW_path] at hp
      exact absurd hp (row_ne_app _ _ _ _ _ _)
  | @app Φ₁ f₁ n₁ args₁ hg₁ hF₁ hi₁ ih =>
    intro hR₁ j₂ h₂ hR₂ d hs hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [appInstW, Instance.path])
    | row =>
      change (appInstW Φ₁ f₁ n₁ args₁).path = _ at hp
      rw [appInstW_path] at hp
      exact absurd hp.symm (row_ne_app _ _ _ _ _ _)
    | @app Φ₂ f₂ n₂ args₂ hg₂ hF₂ hi₂ =>
      have hd := hdef hR₁ hR₂ hs hp
      change (appInstW Φ₁ f₁ n₁ args₁).path = (appInstW Φ₂ f₂ n₂ args₂).path at hp
      have hs' := hs
      change w.ctx.evidence.site (appInstW Φ₁ f₁ n₁ args₁).path = some d at hs'
      rw [appInstW_path, appInstW_path] at hp
      rw [appInstW_path] at hs'
      obtain ⟨hpp, rfl, hpos⟩ := app_path_inj hp
      have hnil : Φ₁.positions = [] := by
        by_contra hne
        exact FramesSitedProof.site_pos_none hsr hne hs'
      rw [hnil] at hs'
      simp only [List.map_nil, List.append_nil] at hs'
      obtain ⟨d0, -, -, hs0, -⟩ := FramesSitedProof.site_app_inv hsr hs'
      have hii : Φ₁.instance = Φ₂.instance :=
        ih (regionL_inst (regionF_lpm hF₁).instance') hi₂
          (regionL_inst (regionF_lpm hF₂).instance') hs0 hpp
      obtain ⟨Γ₁, ns₁, ops₁, a₁, ho₁⟩ := tied_apply hg₁
      obtain ⟨Γ₂, ns₂, ops₂, a₂, ho₂⟩ := tied_apply hg₂
      rw [hii] at ho₁
      obtain ⟨how, -, rfl, rfl⟩ := apply_key_unique hsc ho₁ ho₂
      have hb₁ : Φ₁.bound = [] := by
        have : Φ₁.positions.length = 0 := by rw [hnil]; rfl
        simpa [Frame.positions] using this
      have hb₂ : Φ₂.bound = [] := by
        have : Φ₂.positions.length = 0 := by rw [← hpos, hnil]; rfl
        simpa [Frame.positions] using this
      have hΦ : Φ₁ = Φ₂ := by
        obtain ⟨i₁, bs₁, ow₁⟩ := Φ₁
        obtain ⟨i₂, bs₂, ow₂⟩ := Φ₂
        simp only [Frame.instance, Frame.bound, Frame.owner] at hii hb₁ hb₂ how
        rw [hii, hb₁, hb₂, how]
      rw [hΦ]

/-! ## The instances are typed -/

/-- What is on the way to a typed instance is typed (`must`). -/
theorem ancLM_instTyW : ∀ (m : Nat) (i : Instance), i.path.length = m →
    InstTyW w.ctx.prog A i → ∀ x ∈ ancLM w w' A i, InstTyW w.ctx.prog A x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm hi x hx
  rw [ancLM_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hi
    · have hsp := Classical.choose_spec h
      have hlt := appMadeLM_lt hsp
      obtain ⟨f, n, args, -, hg, -, -⟩ := hsp
      exact ih _ (by rw [← hm]; exact hlt) (Classical.choose h).instance rfl
        (goodP_instTyW (π := ⟨Classical.choose h, _⟩) hg) x hx
  · rw [List.mem_singleton] at hx
    subst hx
    exact hi

/-- **The instances of `instSM` of good places are typed.** -/
theorem instSM_instTyW {s : Finset Place} (hs : ∀ π ∈ s, GoodP w A π) :
    ∀ d, ∀ i ∈ instSM w w' A s d, InstTyW w.ctx.prog A i := by
  intro d i hi
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instSM.mp hi
  exact ancLM_instTyW _ _ rfl (goodP_instTyW (hs π hπ)) i hx

/-! ## The fields of `TotG` for a family -/

variable {c : Ctx}

/-- **What the request supplies of a member over instances of `instSM`** (`supp` of `TotG`): at most
`rows`, and nothing unless the member may be supplied. -/
theorem instSM_supp (hS : Setup c A L) {s : Finset Place}
    (hs : ∀ π ∈ s, HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame) {d : Nat}
    {D : Definition} (hD : c.prog.definitions[d]? = some D) {l : Nat} {Ty : Ty}
    (hT : c.prog.memberTy d l = some Ty) (I : Finset Instance)
    (hI : I ⊆ instSM (c.accepting A L) (c.widening A L) A s d) :
    ∑ i ∈ I, suppLen c i l ≤ if Ty.Suppliable then L.rows else 0 := by
  have hsr := Ctx.sitesRight c
  have hsited : ∀ i ∈ I, c.req (i.path ++ [.label l]) ≠ none →
      c.evidence.site i.path = some d := by
    intro i hi hne
    obtain ⟨p, l', d', D', m', hk, hsite, -⟩ := hS.intake.1 _ hne
    obtain ⟨hp, -⟩ := List.append_inj' hk (by simp)
    subst hp
    have hz : Segment.position 0 ∉ i.path := site_noZero ((hsr _ d').mp hsite)
    have e := (instSM_cwm hs (hI hi)).2.1 _ (Key.matches_self hz) d' hsite
    rw [e, instSM_defn s d i (hI hi)] at hsite
    exact hsite
  have hkey : ∀ i ∈ I, c.req (i.path ++ [.label l]) ≠ none → Ty.Suppliable := by
    intro i hi hne
    obtain ⟨p, l', d', D', m', hk, hsite, hD', hm', hg, hsup, -⟩ := hS.intake.1 _ hne
    obtain ⟨hp, hl'⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    subst hp
    have h1 := hsited i hi hne
    rw [hsite] at h1
    have h2 : d' = d := Option.some.inj h1
    subst h2
    rw [hD'] at hD
    cases hD
    unfold Program.memberTy at hT
    simp only [hD', Option.bind_some, hm', Option.map_some, Option.some.injEq] at hT
    rw [← hT]
    exact hsup
  by_cases hsu : Ty.Suppliable
  · simp only [hsu, ↓reduceIte]
    obtain ⟨ks, hks, hsum⟩ := hS.intake.2.2
    set wt : Key → Nat := fun k => ((c.req k).map ReqVal.weight).getD 0 with hw
    have h1 : ∑ i ∈ I, suppLen c i l =
        ∑ i ∈ I.filter (fun i => c.req (i.path ++ [.label l]) ≠ none),
          wt (i.path ++ [.label l]) := by
      rw [Finset.sum_filter_of_ne]
      · rfl
      · intro i _ hne hnone
        apply hne
        simp [hw, hnone]
    rw [h1]
    have hinj : Set.InjOn (fun i : Instance => i.path ++ [Segment.label l])
        ↑(I.filter (fun i => c.req (i.path ++ [.label l]) ≠ none)) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter] at hi hj
      have hci := instSM_cwm hs (hI hi.1)
      have hcj := instSM_cwm hs (hI hj.1)
      exact madeLM_paths hS.planned.haccepted.hscope hci.1 hci.2 hcj.1 hcj.2
        (hsited i hi.1 hi.2) (List.append_cancel_right hij)
    rw [← Finset.sum_image (f := wt) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset ?_) hsum
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter] at hi
    exact hks _ hi.2
  · simp only [hsu, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    unfold suppLen
    by_cases hne : c.req (i.path ++ [.label l]) = none
    · simp [hne]
    · exact absurd (hkey i hi hne) hsu

/-- **The cases of `card_instances_le_gen` for a family.** -/
theorem instSMb_case (hS : Setup c A L) (N : Nat) (b : Bool) {s : Finset Place} (d : Nat) :
    ∀ j ∈ instSMb (c.accepting A L) (c.widening A L) A b s d,
      (j = .mk c.prog.root [] [] ∧ d = c.prog.root) ∨
      (∃ (Φ' : Frame) (n : Nat) (args : List (Nat × Expr)),
        (⟨Φ', .apply d n args⟩ : Place) ∈ BoundProof.rootPlaces c.prog A N (MfM c A L)
          (instSMb (c.accepting A L) (c.widening A L) A b s) ∧ j = gMkM c A L d n args Φ') ∨
      j ∈ rowsSMb (c.accepting A L) (c.widening A L) A b s d := by
  intro j hj
  by_cases hm : ∃ Φ, AppMadeLM (c.accepting A L) (c.widening A L) A j Φ
  · have hsp := Classical.choose_spec hm
    obtain ⟨f, n, args, hj', hL, hπ⟩ := maker_rootPlacesM hS N _ hsp (instSMb_maker hj hm)
    have hf : f = d := by
      have := instSMb_defn b s d j hj
      rw [hj'] at this
      exact this
    subst hf
    refine Or.inr (Or.inl ⟨_, n, args, hπ, ?_⟩)
    rw [gMkM_lift hS hL]
    exact hj'
  · by_cases hr : j = .mk c.prog.root [] []
    · refine Or.inl ⟨hr, ?_⟩
      have := instSMb_defn b s d j hj
      rw [hr] at this
      exact this.symm
    · obtain ⟨hjS, hb⟩ := Finset.mem_filter.mp hj
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjS, hm, hr⟩, hb⟩))

/-- **The arguments of a family** (`args` of `TotG`). -/
theorem instSMb_args (hS : Setup c A L) (N : Nat) {s : Finset Place}
    (hs : ∀ π ∈ s, HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame) (b : Bool)
    (d l : Nat) :
    ∑ i ∈ instSMb (c.accepting A L) (c.widening A L) A b s d, aLenM c A L i l ≤
      appSumG c.prog A N (MfM c A L) (MtM c A L)
        (instSMb (c.accepting A L) (c.widening A L) A b s) d l := by
  refine args_leG hS.planned.haccepted.hshaped (MfM c A L) (MtM c A L) _ (aLenM c A L) d l
    (gMkM c A L d) ?_
  intro i hi hne
  by_cases hm : ∃ Φ, AppMadeLM (c.accepting A L) (c.widening A L) A i Φ
  · obtain ⟨Φ0, hsp, hΦ0⟩ : ∃ Φ0, AppMadeLM (c.accepting A L) (c.widening A L) A i Φ0 ∧
        Φ0.instance ∈ instSMb (c.accepting A L) (c.widening A L) A b s Φ0.instance.definition :=
      ⟨_, Classical.choose_spec hm, instSMb_maker hi hm⟩
    obtain ⟨f, n, args, hj', hL, hπ⟩ := maker_rootPlacesM hS N _ hsp hΦ0
    have hf : f = d := by
      have := instSMb_defn b s d i hi
      rw [hj'] at this
      exact this
    subst hf
    obtain ⟨p, D, ro, ν, hD, hro, hν, Φ'', hΦ'', heq⟩ := mem_rootPlaces.mp hπ
    obtain ⟨hΦe, hν1⟩ := Place.mk.inj heq
    obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.mp hro
    obtain ⟨k3, hk3⟩ := List.mem_iff_getElem?.mp hν
    refine ⟨p, k2, k3, _, D, ro, ν, n, args, hD, hk2, hk3, hν1.symm, hΦe ▸ hΦ'', ?_, ?_⟩
    · rw [hj']
      simp only [aLenM, aLenG, Instance.argument, appInstW, Instance.arguments, List.find?_map,
        argT]
      cases hfd : args.find? (fun x => decide (x.1 = l)) with
      | none => simp [hfd]
      | some a0 => simp [hfd, lenThunkG]
    · rw [gMkM_lift hS hL]
      exact hj'
  · exfalso
    apply hne
    rcases madeLM_cases (instSM_cwm hs (instSMb_sub hi)).1 with h | ⟨d', q, l', k, h, -⟩ | h
    · rw [h]; rfl
    · rw [h]; rfl
    · exact absurd h hm

/-! ## The count of a family, jointly with the nodes, by depth -/

/-- **A family has at most `framesOf` instances per definition, and the nodes of `MfM` over it at
most their frames**, given its rows: by depth from the leaves, as `instS_count`. -/
theorem instSMb_count (hS : Setup c A L) {s : Finset Place}
    (hs : ∀ π ∈ s, GoodP (c.accepting A L) A π ∧
      HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame) (b : Bool)
    (hrows : ∀ d, (rowsSMb (c.accepting A L) (c.widening A L) A b s d).card ≤
      if c.prog.RequestRows A d then 2 * L.rows else 0) :
    (∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (instSMb (c.accepting A L) (c.widening A L) A b s d).card ≤ c.prog.framesOf A L.rows d) ∧
    (∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (MfM c A L)
        (instSMb (c.accepting A L) (c.widening A L) A b s d) (c.prog.framesOf A L.rows d) ro,
        n.2.2.2.2.card ≤ n.2.1) := by
  have hacc := hS.planned.haccepted
  set I := instSMb (c.accepting A L) (c.widening A L) A b s with hIdef
  have hcw : ∀ π ∈ s, HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame :=
    fun π hπ => (hs π hπ).2
  have T := totG_must hS I (instSMb_defn b s)
    (fun _ _ hD _ _ hT => instSM_supp hS hcw hD hT _ fun _ hi => instSMb_sub hi)
    (fun d l => instSMb_args hS L.rows hcw b d l)
    (within_must hS I (instSMb_defn b s) fun d i hi =>
      instSM_instTyW (w' := c.widening A L) (fun π hπ => (hs π hπ).1) d i (instSMb_sub hi))
  have hn := totals_hnG T
  have key : ∀ m d D, c.prog.definitions[d]? = some D →
      c.prog.definitions.length ≤ c.prog.dnum A d + m →
      (I d).card ≤ c.prog.framesOf A L.rows d := by
    intro m
    induction m with
    | zero =>
      intro d D hD hlen
      have := (List.getElem?_eq_some_iff.mp hD).1
      have := c.prog.dnum_lt_length hacc.hscope this
      omega
    | succ m ih =>
      intro d D hD hlen
      have hc : ∀ (q : Nat) (D' : Definition), c.prog.definitions[q]? = some D' →
          c.prog.dnum A d + 1 ≤ c.prog.dnum A q →
          (I q).card ≤ c.prog.framesOf A L.rows q :=
        fun q D' hD' hq => ih q D' hD' (by omega)
      refine card_instances_le_gen hacc.hscope (.mk c.prog.root [] []) d
        (rowsSMb (c.accepting A L) (c.widening A L) A b s d)
        (gMkM c A L d) (hrows d) (instSMb_case hS L.rows b d) ?_
      intro p D' hD' ro hro ν hν hap
      have hpd : c.prog.dnum A d + 1 ≤ c.prog.dnum A p := by
        obtain ⟨o, ho, h1⟩ := rootNodes_occ (MfM c A L) (I p)
          (c.prog.framesOf A L.rows p) ro ν hν
        have hr : ro.2 ∈ D'.roots A p := List.mem_map_of_mem hro
        cases hf : ν.1 with
        | apply f n args =>
          have hfd : f = d := by simpa [isApplyOf, projN, hf] using hap
          have := apply_lt hacc.hscope hD' hr 0 ho (f := f) (n := n) (args := args) (h1.trans hf)
          subst hfd
          omega
        | _ => simp [isApplyOf, projN, hf] at hap
      exact hn (c.prog.dnum A d + 1) hc p D' hD' hpd ro hro ν hν
  have hI : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I d).card ≤ c.prog.framesOf A L.rows d := fun d D hD =>
    key c.prog.definitions.length d D hD
      (by have := (List.getElem?_eq_some_iff.mp hD).1; omega)
  exact ⟨hI, fun d D hD => hn 0 (fun q D' hq _ => hI q D' hq) d D hD (Nat.zero_le _)⟩

/-! ## The canonical places of `must` -/

variable {es : List Entry} {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}

/-- **A finite set of canonical places of the table of `must` has at most `Dc` places**: the places
of each family, lifted, are places of the nodes over `MfM`, at most `bound` each. -/
theorem canon_sub_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) (s : Finset Place)
    (hsub : ∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch e.place rec) :
    s.card ≤ Dc c.prog A L.rows := by
  have hcw : ∀ π ∈ s, GoodP (c.accepting A L) A π ∧
      HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame :=
    fun π hπ => ids_cwm_accepting hS hT he hch hrep (hsub π hπ).1
  have hinj : Set.InjOn (liftPM (c.accepting A L)) (↑s : Set Place) := by
    intro π₁ h₁ π₂ h₂ h
    obtain ⟨g₁, F₁⟩ := hcw π₁ h₁
    obtain ⟨g₂, F₂⟩ := hcw π₂ h₂
    obtain ⟨hf, hx⟩ := Place.mk.inj h
    have := liftFM_inj (SrcM.zeroCh hS ⟨lpm_of_cwm F₁, goodP_frame g₁⟩)
      (SrcM.zeroCh hS ⟨lpm_of_cwm F₂, goodP_frame g₂⟩) hf
    obtain ⟨Φ₁, x₁⟩ := π₁
    obtain ⟨Φ₂, x₂⟩ := π₂
    simp only at this hx
    rw [this, hx]
  have hfam : ∀ b : Bool,
      (s.filter fun π => decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = b).card
        ≤ c.prog.bound A L.rows := by
    intro b
    set sb := s.filter fun π =>
      decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = b
    have hsb : ∀ π ∈ sb, π ∈ s := fun π hπ => (Finset.mem_filter.mp hπ).1
    obtain ⟨hI, hn⟩ := instSMb_count hS hcw b fun d =>
      rowsSMb_card hS rfl hch (fun π hπ => (hcw π hπ).2) b d (rowsSM_rep0 hch s hsub d)
    rw [← Finset.card_image_of_injOn (hinj.mono fun π hπ => hsb π hπ)]
    refine card_le_bound c.prog A L.rows (MfM c A L)
      (instSMb (c.accepting A L) (c.widening A L) A b s) _ hI hn ?_
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hπs, hb⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hg, hF⟩ := hcw π hπs
    have hmem := instSMb_self (w := c.accepting A L) (w' := c.widening A L) (A := A) hπs
    rw [hb] at hmem
    exact cover_must hS L.rows _ hg (lpm_of_cwm hF) hmem
  have hsplit : s ⊆
      (s.filter fun π => decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = true) ∪
      (s.filter fun π => decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = false) := by
    intro π hπ
    cases hb : decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hπ, hb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ, hb⟩)
  have h1 := hfam true
  have h2 := hfam false
  have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  simp only [Dc, Cm]
  omega

/-- **`canon` of `PlaceCounts` for `must`**: the canonical places of the table of `must` in the
accepting world are held by a finset of at most `Dc` places, when the records of the run are
exact. -/
theorem canon_accepting_exact (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) :
    FinLe (KCanon .must (c.accepting A L) ch e.place rec) (Dc c.prog A L.rows) :=
  finLe_of_subsets fun s hs => canon_sub_accepting hS hT he hch hrep s hs

end Lemma.Link.RoomCount
