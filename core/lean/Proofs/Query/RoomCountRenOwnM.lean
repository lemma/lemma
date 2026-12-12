module
public import Proofs.Query.RoomCountRenOwn
public import Proofs.Query.RoomCountMustRows

/-! Layer 9 of the room (route B), lc-run-23: **the region G14 of the own region of a root in the
world of `must`**, and from it `GivenRelCount` for the places of `must` (rp-run-11's premise of the
third sum of `Hglob`, in the form `UnivRun.robj_card` takes).

The places of the table of `must` are in frames of `CWM` (`ids_cwm_accepting`), not of `CW`: their
instances are `MadeLM` (a row the request of the world `w'` gives, or a root of the accepting world)
and their binders are legit in the accepting world or binders of the answer (`EntryBind`, at a frame
whose instance path has no position `0`). In the own region of a root `R` every key a frame holds
is below `R` (`regionL_frame`), so it has the position `0` of `R`, and no binder there is a binder of
the answer: a frame of `LPM` in the own region is a frame of `Legit` (`legit_of_lpm_own`). With
that, the count of lc-run-22 (`RoomCountRenOwn`, section 3 and 4) holds for `must` with `ancLM`,
`instSM`, `MadeLM`, `AppMadeLM` in place of `ancL`, `instS`, `MadeL`, `AppMadeL`, the request of
`w'` (a row the request gives is below no root):

- `ownPathsM_card`: the paths of the own region of `R` at most `ownFrames dd g`;
- `givenRelObjs_card_ownM`, `givenRelCount_wayM`: `GivenRelCount` of places in frames of `CWM`;
- `givenRelCount_accepting`: `GivenRelCount` of the places of the table of `must` (`placesE`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain Lemma.Link.QueryWorld

/-! ## 1. A frame of `must` in the own region of a root is legit -/

section Legit

variable {w w' : World} {K : Key → Prop}

mutual

theorem legitV (hK : ∀ p, K p → Segment.position 0 ∈ p) {v : Value}
    (h : HoldV (LegitM w w') v) (ho : oV K v) : HoldV (Legit w) v :=
  match h with
  | .bool b => HoldV.bool b
  | .num q => HoldV.num q
  | .amt q m => HoldV.amt q m
  | .text s => HoldV.text s
  | .range ha hb => HoldV.range (legitV hK ha ((oV_range K _ _).mp ho).1)
      (legitV hK hb ((oV_range K _ _).mp ho).2)
  | .list ht => HoldV.list fun t h' => legitT hK (ht t h') (((oV_list K _).mp ho) t h')
  | .inst hI => HoldV.inst (legitI hK hI ((oV_inst K _).mp ho))
  | .keyed hr hv =>
    HoldV.keyed (fun r h' => legitI hK (hr r h') (((oV_keyed K _).mp ho).1 r h').1)
      (fun r h' p hp => legitV hK (hv r h' p hp) ((((oV_keyed K _).mp ho).1 r h').2 p hp))
termination_by structural h

theorem legitT (hK : ∀ p, K p → Segment.position 0 ∈ p) {t : Thunk}
    (h : HoldT (LegitM w w') t) (ho : oT K t) : HoldT (Legit w) t :=
  match h with
  | .ready hv => HoldT.ready (legitV hK hv ((oT_ready K _).mp ho))
  | .pending hF => HoldT.pending (legitF hK hF ((oT_pending K _ _).mp ho))
termination_by structural h

theorem legitI (hK : ∀ p, K p → Segment.position 0 ∈ p) {i : Instance}
    (h : HoldI (LegitM w w') i) (ho : oI K i) : HoldI (Legit w) i :=
  match h with
  | .mk _ ha => HoldI.mk trivial fun a h' => legitT hK (ha a h') (((oI_mk K _ _ _).mp ho).2 a h')
termination_by structural h

theorem legitF (hK : ∀ p, K p → Segment.position 0 ∈ p) {Φ : Frame}
    (h : HoldF (LegitM w w') Φ) (ho : oF K Φ) : HoldF (Legit w) Φ :=
  match h with
  | .mk hI hbs hcs =>
    HoldF.mk (legitI hK hI ((oF_iff K _).mp ho).1)
      (fun b h' => legitT hK (hbs b h') (((oF_iff K _).mp ho).2 b h'))
      fun k b hk => (hcs k b hk).elim id fun he =>
        absurd (hK _ (oI_path K ((oF_iff K _).mp ho).1)) he.2.1
termination_by structural h

end

/-- **A frame of `LPM` whose instance is in the own region of a root is a frame of `Legit`**: every
key it holds is below the root (`regionL_frame`), so it has the position `0`, and a binder of the
answer has none (`EntryBind`). -/
theorem legit_of_lpm_own {A : Annotations} {Φ : Frame} (hF : HoldF (LPM w w' A) Φ) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) (ho : InOwn R Φ.instance) :
    HoldF (Legit w) Φ := by
  have hroot : RootAt Φ.instance.path R.length := rootAt_of_prefix hR ho.1
  have hreg := regionL_frame (regionF_lpm hF) hroot
  have ht : Φ.instance.path.take R.length = R := (List.prefix_iff_eq_take.mp ho.1).symm
  rw [ht] at hreg
  have hK : ∀ p, Below R R p → Segment.position 0 ∈ p := by
    obtain ⟨q, l, rfl⟩ := hR
    rintro p (hp | hp) <;>
    · obtain ⟨u, rfl⟩ := hp
      simp
  exact legitF hK (legitM_of_lpm hF) hreg

end Legit

/-! ## 2. The own region in the world of `must` -/

section Own

variable {w w' : World} {A : Annotations} {L : Limits}


/-- The steps of the chain of makers of `j` (`ancL`) longer than `b`. -/
noncomputable def chainLenM (w w' : World) (A : Annotations) (b : Nat) (j : Instance) : Nat :=
  ((ancLM w w' A j).filter fun x => decide (b < x.path.length)).length

/-- The paths of the instances of `g` on the way to the places `s` in the own region of `R`. -/
noncomputable def ownPathsM (w w' : World) (A : Annotations) (s : Finset Place) (R : Key) (g : Nat) :
    Finset Key :=
  ((instSM w w' A s g).filter fun j => InOwn R j).image Instance.path

/-- `ownPaths` with fewer than `k` steps of the chain inside the region. -/
noncomputable def ownPathsKM (w w' : World) (A : Annotations) (s : Finset Place) (R : Key) (g k : Nat) :
    Finset Key :=
  ((instSM w w' A s g).filter fun j => InOwn R j ∧ chainLenM w w' A R.length j < k).image Instance.path

/-- The paths on the way to `i` are prefixes of its path. -/
theorem ancLM_prefixO : ∀ (m : Nat) (i : Instance), i.path.length = m →
    ∀ x ∈ ancLM w w' A i, x.path <+: i.path := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm x hx
  rw [ancLM_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.prefix_refl _
    · have hsp := Classical.choose_spec h
      have hlt := appMadeLM_lt hsp
      refine (ih _ (by rw [← hm]; exact hlt) _ rfl x hx).trans ?_
      obtain ⟨f, n, args, he, -⟩ := hsp
      have hp := congrArg Instance.path he
      rw [appInstW_path] at hp
      rw [hp, List.append_assoc]
      exact List.prefix_append _ _
  · rw [List.mem_singleton] at hx
    subst hx
    exact List.prefix_refl _

theorem ancLM_cons {i : Instance} (h : ∃ Φ, AppMadeLM w w' A i Φ) :
    ancLM w w' A i = i :: ancLM w w' A (Classical.choose h).instance := by
  rw [ancLM_eq, dite_eq_left_of_eq_true (eq_true h)]

/-- **The cases of an instance of the own region of a root** (`must`): the root itself, a row at the
position `0` of the definition of a root of the world at `R`; or a longer path, whose maker (the
one `ancLM` takes) is again in the own region. A row the request of `w'` gives is below no root (its
key has no position `0`), so it is not in a region. -/
theorem own_casesM (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {j : Instance} (hj : MadeLM w w' A j)
    (ho : InOwn R j) :
    (j.path = R ∧ IsRoot w R j.definition) ∨
      (R.length < j.path.length ∧ ∃ h : ∃ Φ, AppMadeLM w w' A j Φ,
        InOwn R (Classical.choose h).instance) := by
  have hroot : RootAt j.path R.length := rootAt_of_prefix hR ho.1
  have hRl : 2 ≤ R.length := by obtain ⟨q, l, rfl⟩ := hR; simp
  rcases madeLM_cases hj with rfl | ⟨d, q, l, k, rfl, -, hk⟩ | h
  · have : R.length ≤ 0 := hroot.le_length
    omega
  · simp only [Instance.path, Instance.definition] at hroot ho ⊢
    rcases hk with ⟨rfl, hIs, -⟩ | ⟨n, hn, h1, -⟩
    · left
      have hr2 : RootAt (q ++ [Segment.label l, Segment.position 0])
          (q ++ [Segment.label l, Segment.position 0]).length :=
        rootAt_of_prefix ⟨q, l, rfl⟩ (List.prefix_refl _)
      have hle : (q ++ [Segment.label l, Segment.position 0]).length ≤ R.length := by
        rcases ho.2 with ⟨h0, -⟩ | ⟨-, hm⟩
        · omega
        · exact hm _ hr2
      have heq : R = q ++ [Segment.label l, Segment.position 0] :=
        List.IsPrefix.eq_of_length ho.1 (le_antisymm ho.1.length_le hle)
      subst heq
      exact ⟨rfl, hIs⟩
    · exfalso
      obtain ⟨-, l', hl', hp⟩ := hroot
      have hz' := hz _ (by rw [hn]; simp)
      by_cases hlt : R.length - 1 < (q ++ [Segment.label l]).length
      · have e : (q ++ [Segment.label l, Segment.position k]) = (q ++ [Segment.label l]) ++
            [Segment.position k] := by simp
        rw [e, List.getElem?_append_left hlt] at hp
        exact hz' (List.mem_of_getElem? hp)
      · have hlen := ho.1.length_le
        simp only [Instance.path, List.length_append, List.length_cons, List.length_nil] at hlt hlen
        have e : R.length - 1 = q.length + 1 := by omega
        rw [e] at hp
        simp at hp
        omega
  · right
    have hsp := Classical.choose_spec h
    obtain ⟨f, n, args, he, -⟩ := hsp
    have hjp : j.path = (Classical.choose h).instance.path ++ [.application n] ++
        (Classical.choose h).positions.map Segment.position := by
      have hp := congrArg Instance.path he
      rw [appInstW_path] at hp
      exact hp
    rw [hjp] at hroot
    obtain ⟨hle, hrX⟩ := rootAt_app hroot
    refine ⟨?_, h, ?_, ?_⟩
    · rw [hjp]; simp; omega
    · have h1 : R = j.path.take R.length := (List.prefix_iff_eq_take.mp ho.1)
      rw [h1, hjp, List.append_assoc, List.take_append_of_le_length hle]
      exact List.take_prefix _ _
    · refine Or.inr ⟨hrX, fun n' hn' => ?_⟩
      have hj' : RootAt j.path n' := by
        rw [hjp, List.append_assoc]
        exact (rootAt_append hn'.le_length).mpr hn'
      rcases ho.2 with ⟨h0, -⟩ | ⟨-, hm⟩
      · omega
      · exact hm _ hj'

/-- The maker of an instance of the own region is counted and in the regions. -/
theorem maker_cwm {j : Instance} (h : ∃ Φ, AppMadeLM w w' A j Φ) :
    MadeLM w w' A (Classical.choose h).instance ∧ (RegionL w).inst (Classical.choose h).instance := by
  obtain ⟨-, -, -, -, -, hF, hi⟩ := Classical.choose_spec h
  exact ⟨hi, regionL_inst (regionF_lpm hF).instance'⟩

/-- The chain inside the region of a longer instance is one step more than its maker's. -/
theorem chainLenM_cons {b : Nat} {j : Instance} (h : ∃ Φ, AppMadeLM w w' A j Φ)
    (hb : b < j.path.length) :
    chainLenM w w' A b j = chainLenM w w' A b (Classical.choose h).instance + 1 := by
  unfold chainLenM
  rw [ancLM_cons h, List.filter_cons_of_pos (by simpa using hb), List.length_cons]

/-- The root of a region has no step of the chain inside it. -/
theorem chainLenM_root {j : Instance} : chainLenM w w' A j.path.length j = 0 := by
  unfold chainLenM
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  have := (ancLM_prefixO _ j rfl x hx).length_le
  simp only [decide_eq_true_eq]
  omega

/-- **The chain inside the region is at most the definitions**: each step is an application, to a
definition of a smaller number. -/
theorem chain_dnumM (E : Env w A L) (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {R : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0]) :
    ∀ (m : Nat) (j : Instance), j.path.length = m → MadeLM w w' A j → (RegionL w).inst j →
      InOwn R j → chainLenM w w' A R.length j + w.ctx.prog.dnum A j.definition ≤
        w.ctx.prog.definitions.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j hm hj hjr ho
  rcases own_casesM hz hR hj ho with ⟨hp, -⟩ | ⟨hlt, h, ho'⟩
  · have := finC_dnum_le w.ctx.prog A j.definition
    rw [← hp, chainLenM_root]
    omega
  · rw [chainLenM_cons h hlt]
    have hsp := Classical.choose_spec h
    have hlt' := appMadeLM_lt hsp
    obtain ⟨hm1, hm2⟩ := maker_cwm h
    have ih' := ih _ (by rw [← hm]; exact hlt') _ rfl hm1 hm2 ho'
    obtain ⟨f, n, args, he, hg, -⟩ := hsp
    have happ := (good_applies L.rows hg).1
    have hdl := Program.dnum_lt E.scope happ
    have hdef : j.definition = f := by rw [he]; rfl
    rw [hdef]
    omega

/-- **The definition of an instance of the own region is one of the program.** -/
theorem own_def_ltM (E : Env w A L) (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {R : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd)
    (hddl : dd < w.ctx.prog.definitions.length) {j : Instance} (hj : MadeLM w w' A j)
    (ho : InOwn R j) : j.definition < w.ctx.prog.definitions.length := by
  rcases own_casesM hz hR hj ho with ⟨-, hIs⟩ | ⟨-, h, -⟩
  · have := isRoot_site E hIs
    rw [hdd] at this
    cases this
    exact hddl
  · obtain ⟨f, n, args, he, hg, -⟩ := Classical.choose_spec h
    obtain ⟨a, ha, -, h2⟩ := (good_applies L.rows hg).1
    rw [he]
    exact h2 ▸ E.scope.2.1 a ha

end Own

/-! ## The count of the own region -/

section Count

variable {w w' : World} {A : Annotations} {L : Limits}

/-- **The paths of the own region of `R` with fewer than `k` steps of the chain** are at most
`ownF dd k g` per definition `g`: the root itself (`dd`), or an application at an occurrence of a
definition `p` in the frames of a path of `p` with fewer steps, with positions of `posSet`. -/
theorem ownPathsKM_card (E : Env w A L) (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) (N : Nat) :
    ∀ k g, (ownPathsKM w w' A s R g k).card ≤ ownF w.ctx.prog A N dd k g := by
  intro k
  induction k with
  | zero =>
    intro g
    simp [ownPathsKM]
  | succ k ih =>
    intro g
    have hstep : ownF w.ctx.prog A N dd (k + 1) g =
        ownStep w.ctx.prog A N dd (ownF w.ctx.prog A N dd k) g := rfl
    rw [hstep, ownStep_eq]
    let T0 : Finset Key := if g = dd then {R} else ∅
    let T : Finset Key := listUnion (List.range w.ctx.prog.definitions.length) fun p =>
      listUnion (occAlD w.ctx.prog A p (ownF w.ctx.prog A N dd k p))
        (appPaths g (ownPathsKM w w' A s R p k))
    have hsub : ownPathsKM w w' A s R g (k + 1) ⊆ T0 ∪ T := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hjs, ho, hc⟩ := Finset.mem_filter.mp hj
      have hjg : j.definition = g := (mem_instSM.mp hjs).2
      obtain ⟨hjm, -⟩ := instSM_cwm hs hjs
      rcases own_casesM hz hR hjm ho with ⟨hp, hIs⟩ | ⟨hlt, h, ho'⟩
      · have := isRoot_site E hIs
        rw [hdd] at this
        cases this
        refine Finset.mem_union_left _ ?_
        simp only [T0, ← hjg, ite_true, hp, Finset.mem_singleton]
      · refine Finset.mem_union_right _ ?_
        have hsp := Classical.choose_spec h
        obtain ⟨f, n, args, he, hg, hF, -⟩ := hsp
        obtain ⟨hpl, als, hx, hpos⟩ := good_occAlD E.hyp hg (legit_of_lpm_own hF hR ho')
          (ownF w.ctx.prog A N dd k (Classical.choose h).instance.definition)
        refine mem_listUnion (List.mem_range.mpr hpl) (mem_listUnion hx ?_)
        have hfg : f = g := by rw [← hjg, he]; rfl
        have hmk : (Classical.choose h).instance.path ∈
            ownPathsKM w w' A s R (Classical.choose h).instance.definition k := by
          refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨instSM_maker hjs h, ho', ?_⟩, rfl⟩
          have := chainLenM_cons h hlt
          omega
        simp only [appPaths, hfg, ite_true]
        refine Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hmk, hpos⟩, ?_⟩
        have hp := congrArg Instance.path he
        rw [appInstW_path] at hp
        exact hp.symm
    have h0 : T0.card ≤ if g = dd then 1 else 0 := by
      by_cases hg : g = dd <;> simp [T0, hg]
    have h1 : T.card ≤ ((List.range w.ctx.prog.definitions.length).map fun p =>
        ((occAlD w.ctx.prog A p (ownF w.ctx.prog A N dd k p)).map fun x =>
          appW g x.1 x.2.1).sum).sum := by
      refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun p _ => ?_)
      refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun x hx => ?_)
      exact card_appPaths g _ x _ (occAlD_F _ _ _ _ x hx) (ih p)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h0 h1))

/-- **Region G14 of the own region, on paths**: the paths of the instances of `g` on the way to
the places `s` whose innermost root is `R` (a root of the definition `dd`) are at most
`ownFrames dd g`. -/
theorem ownPathsM_card (E : Env w A L) (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CWM w w' A) π.frame) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) (N : Nat) (g : Nat) :
    (ownPathsM w w' A s R g).card ≤ ownFrames w.ctx.prog A N dd g := by
  have hsub : ownPathsM w w' A s R g ⊆ ownPathsKM w w' A s R g (w.ctx.prog.definitions.length + 1) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hjs, ho⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjm, hjr⟩ := instSM_cwm hs hjs
    have := chain_dnumM E hz hR _ j rfl hjm hjr ho
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjs, ho, by omega⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (ownPathsKM_card E hz hs hR hdd N _ g)

end Count

/-! ## 4. The keys below a root at the places, `GivenRelCount` -/

section GivenRel

variable {w w' : World} {A : Annotations} {L : Limits}

/-- **A nonempty key below `R` on the path of an instance of the own region is on the path of an
instance on its way, of the own region, at most `bmax` parts shorter**: the positions after the
application that made that instance. -/
theorem own_prefixM (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) :
    ∀ (m : Nat) (j : Instance), j.path.length = m → MadeLM w w' A j → (RegionL w).inst j →
      InOwn R j → ∀ k : Key, k ≠ [] → R ++ k <+: j.path →
      ∃ x ∈ ancLM w w' A j, InOwn R x ∧ R ++ k <+: x.path ∧
        x.path.length ≤ (R ++ k).length + bmax w.ctx.prog A L.rows := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j hm hj hjr ho k hk hpre
  rcases own_casesM hz hR hj ho with ⟨hp, -⟩ | ⟨hlt, h, ho'⟩
  · exfalso
    have := hpre.length_le
    rw [hp, List.length_append] at this
    have : k.length = 0 := by omega
    exact hk (List.length_eq_zero_iff.mp this)
  · have hsp := Classical.choose_spec h
    have hlt' := appMadeLM_lt hsp
    obtain ⟨hm1, hm2⟩ := maker_cwm h
    obtain ⟨f, n, args, he, hg, -⟩ := hsp
    have hb := (good_applies L.rows hg).2
    have hjp : j.path = (Classical.choose h).instance.path ++ [.application n] ++
        (Classical.choose h).positions.map Segment.position := by
      have hp := congrArg Instance.path he
      rw [appInstW_path] at hp
      exact hp
    have hpl : (Classical.choose h).positions.length = (Classical.choose h).bound.length := by
      simp [Frame.positions]
    by_cases hle : (R ++ k).length ≤ (Classical.choose h).instance.path.length
    · have hX : (Classical.choose h).instance.path <+: j.path := by
        rw [hjp, List.append_assoc]
        exact List.prefix_append _ _
      have hpre' := List.prefix_of_prefix_length_le hpre hX hle
      obtain ⟨x, hx, hxo, hxp, hxl⟩ :=
        ih _ (by rw [← hm]; exact hlt') _ rfl hm1 hm2 ho' k hk hpre'
      refine ⟨x, ?_, hxo, hxp, hxl⟩
      rw [ancLM_cons h]
      exact List.mem_cons_of_mem _ hx
    · refine ⟨j, self_mem_ancLM j, ho, hpre, ?_⟩
      have hjl : j.path.length = (Classical.choose h).instance.path.length + 1 +
          (Classical.choose h).positions.length := by
        rw [hjp]; simp; omega
      omega

/-- **The keys below the root `R` at the places `Ps`** are at most `1 + bmax` per path of the own
region of `R`, so at most `(1 + bmax) * ownSum dd`. -/
theorem givenRelObjs_card_ownM (E : Env w A L)
    (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k) {Ps : Finset Place}
    (hPs : ∀ π ∈ Ps, HoldF (CWM w w' A) π.frame) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd)
    (hddl : dd < w.ctx.prog.definitions.length) :
    (givenRelObjs Ps R).card ≤
      (1 + bmax w.ctx.prog A L.rows) * ownSum w.ctx.prog A L.rows dd := by
  let B := bmax w.ctx.prog A L.rows
  let C : Finset RoomLedger.SObj := listUnion (List.range w.ctx.prog.definitions.length) fun g =>
    ((ownPathsM w w' A Ps R g) ×ˢ Finset.range (1 + B)).image fun q =>
      RoomLedger.SObj.key ((q.1.drop R.length).take (q.1.length - R.length - q.2))
  have hsub : givenRelObjs Ps R ⊆ C := by
    intro o ho
    unfold givenRelObjs at ho
    obtain ⟨σ, hσ, ho⟩ := Finset.mem_biUnion.mp ho
    obtain ⟨hσP, hRσ, hin⟩ := Finset.mem_filter.mp hσ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    obtain ⟨hkp, hkne⟩ := of_mem_inits_tail hk
    have hF := hPs σ hσP
    have hm := madeLM_of_cwm hF
    have hr := regionL_inst (regionF_cwm hF).instance'
    have hoσ : InOwn R σ.frame.instance := ⟨hRσ, hin⟩
    have hpre : R ++ k <+: σ.frame.instance.path := by
      obtain ⟨t, ht⟩ := hRσ
      have e1 : (Place.path σ).drop R.length = t := by
        rw [← ht]; simp
      rw [e1] at hkp
      show R ++ k <+: Place.path σ
      rw [← ht]
      exact List.prefix_append_right_inj R |>.mpr hkp
    obtain ⟨x, hx, hxo, hxp, hxl⟩ := own_prefixM (L := L) hz hR _ _ rfl hm hr hoσ k hkne hpre
    have hxs : x ∈ instSM w w' A Ps x.definition := mem_instSM.mpr ⟨⟨σ, hσP, hx⟩, rfl⟩
    have hxm := (instSM_cwm hPs hxs).1
    have hxd := own_def_ltM E hz hR hdd hddl hxm hxo
    refine mem_listUnion (List.mem_range.mpr hxd) (Finset.mem_image.mpr
      ⟨(x.path, x.path.length - (R ++ k).length), Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hxo⟩, rfl⟩,
          Finset.mem_range.mpr (by simp only [B]; omega)⟩, ?_⟩)
    obtain ⟨t, ht⟩ := hxp
    have hl := congrArg List.length ht
    simp only [List.length_append] at hl ⊢
    have e2 : x.path.length - R.length - (x.path.length - (R.length + k.length)) = k.length := by
      omega
    rw [e2, ← ht]
    simp
  have hC : C.card ≤ ((List.range w.ctx.prog.definitions.length).map fun g =>
      ownFrames w.ctx.prog A L.rows dd g * (1 + B)).sum := by
    refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun g _ => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ (ownPathsM_card E hz hPs hR hdd L.rows g)
  refine (Finset.card_le_card hsub).trans (hC.trans (le_of_eq ?_))
  unfold ownSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [B]
  ring

/-- **`GivenRelCount` (rp-run-11's premise of the third sum of `Hglob`)**, in the form
`UnivRun.robj_card` takes: the roots `X` on the way (`RootsWay`), sited and within the rows, and
places `Ps` in frames of `CW` (the places of the table of `query`: `ids_cw_widening`), in a world
whose request has no position `0` (`req_noZero`). -/
theorem givenRelCount_wayM (E : Env w A L)
    (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k) {Ps : Finset Place}
    (hPs : ∀ π ∈ Ps, HoldF (CWM w w' A) π.frame) {r : Key → Option ReqVal} {ch : Key → Key}
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) : GivenRelCount w A L Ps X := by
  intro R hR dd hdd
  obtain ⟨κ, l, rfl, -⟩ := hX R hR
  obtain ⟨dd', hdd', hlt, -⟩ := sited_root_len E (hs _ hR) ⟨κ, l, rfl⟩ (hrows _ hR)
  rw [hdd] at hdd'
  cases hdd'
  exact givenRelObjs_card_ownM E hz hPs ⟨κ, l, rfl⟩ hdd hlt

/-- **`GivenRelCount` for the universe of `must`**: its places are those of the table of `must`
(`placesE`), each in a frame of `CWM` (`ids_cwm_accepting`), and the request of the widening world
(the rows the answer's request gives) has no position `0` (`req_noZero`). -/
theorem givenRelCount_accepting {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key}
    {rec : Place → ARec → Prop} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) {P : Program} {N : Nat}
    (h : PlaceCounts .must (c.accepting A L) ch e.place rec P A N) {r : Key → Option ReqVal}
    {ch' : Key → Key} {X : Finset Key} (hX : RootsWay (c.accepting A L) A r ch' X)
    (hs : ∀ R ∈ X, Sited (c.accepting A L) R) (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) :
    GivenRelCount (c.accepting A L) A L
      (placesE (places_fit .must (c.accepting A L) ch e.place rec h)) X :=
  givenRelCount_wayM (w' := c.widening A L) (env_accepting hS) (fun k hk => req_noZero hS k hk)
    (fun π hπ => (ids_cwm_accepting hS hT he hch hrep ((mem_placesE (π := π) _).mp hπ)).2) hX hs
    hrows

end GivenRel

end Lemma.Link.RoomCount
