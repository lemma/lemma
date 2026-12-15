module

public import Proofs.QueryOutcomeChainClosure

/-! Part OE of goal 5, run 19: **every place that the query reaches is in a frame of made
instances** (`reached_madeC`), step (a) of `ChainClosure`.

By induction on `Reaching`, as `reached_made` (run 8): the entry (`entry_madeC_*`); what a place
demands (`demands_hold` with `worldCheck_madeC`); a read after outcomes of the world (the prefix form
of `step_hold`, with the goodness of the reads from `readsGood`); the walk to a root (`walk_hold`);
what `must` needs; and a canonical place: the swap of a root keeps the check (`madeC_swap`). The swap
keeps the regions without their roots (`instL_swap`, as `Demand.inst_swap` but without the roots of
the representative, which the check does not ask), and the made instances (`madeI_swap`): a row stays
a row (`swap_row_shape`), and an application below the root is made in a frame below the root, which
its frame of the regions says holds only keys below the root, so its place is good after the swap
(`next_props`) and the swap commutes with `appInstW`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank Demand OutcomeReach StepPrefix QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key} {rq : Key → Option ReqVal}

/-! ## The swap of a root keeps the check -/

section Swap

variable {R R' : Key} {dd : Nat}

/-- The swap of a root for a root of its class keeps the instance part of the regions without
their roots. -/
theorem instL_swap (E : Env w A L) (hc : OneClass w R R' dd) {i : Instance}
    (h : (RegionL w).inst i) (ho : oI (Ren.Below R R) i) : (RegionL w).inst (rI (swapK R R') i) := by
  obtain ⟨hms, hbl⟩ := h
  have hp : R <+: i.path := (oI_path _ ho).elim id id
  obtain ⟨x, hx⟩ := hp
  have hpath : (rI (swapK R R') i).path = R' ++ x := by rw [rI_path, ← hx, swap_below]
  refine ⟨?_, ?_⟩
  · rw [rI_definition, hpath]
    exact ms_shift E hc.root1 hc.root2 (by rw [hx]; exact hms)
  · intro n hn
    rw [hpath] at hn ⊢
    rcases root_cases hc hn with ⟨hle, -, he⟩ | ⟨m, hm, -, he, he'⟩
    · rw [he]
      exact oI_rI (fun k hk => below_swap_pre (List.take_prefix _ _) hk) ho
    · have hb := hbl m (by rw [← hx]; exact hm)
      rw [← hx, he'] at hb
      rw [he]
      exact oI_rI (fun k hk => below_swap hk) hb

/-- **The swap of a root for a root of its class keeps the regions without their roots** of a
frame that holds only keys below the root. -/
theorem regionL_swap (E : Env w A L) (hc : OneClass w R R' dd) {Φ : Frame}
    (h : HoldF (RegionL w) Φ) (ho : oF (Ren.Below R R) Φ) : HoldF (RegionL w) (rF (swapK R R') Φ) :=
  hold_rF (fun _ hi hoi => instL_swap E hc hi hoi) (fun _ _ hb hoi hot => bind_swap hc hb hoi hot)
    h ho

/-- The swap of a root below which a row is keeps it a row. -/
theorem swap_row_shape {q : Key} {l : Nat} (hR : R.getLast? = some (.position 0))
    (hR' : ∃ q' l', R' = q' ++ [.label l', .position 0]) (hp : R <+: q ++ [.label l, .position 0]) :
    ∃ q' l', swapK R R' (q ++ [.label l, .position 0]) = q' ++ [.label l', .position 0] := by
  rw [swap_one hp]
  obtain ⟨x, hx⟩ := hp
  rw [← hx, List.drop_left]
  rcases List.append_eq_append_iff.mp hx with ⟨a', -, rfl⟩ | ⟨c', hRq, hc⟩
  · exact ⟨R' ++ a', l, by simp⟩
  · rcases c' with _ | ⟨a, _ | ⟨b, _ | ⟨y, c''⟩⟩⟩
    · simp only [List.nil_append] at hc
      subst hc
      exact ⟨R', l, rfl⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      rw [hRq] at hR
      simp at hR
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      obtain ⟨-, -, hx'⟩ := hc
      subst hx'
      obtain ⟨q', l', rfl⟩ := hR'
      exact ⟨q', l', by simp⟩
    · have := congrArg List.length hc
      simp at this

theorem rF_instance (fk : Key → Key) (Φ : Frame) : (rF fk Φ).instance = rI fk Φ.instance := by
  cases Φ; rfl

/-- **The swap of a root for its representative keeps the made instances** below the root. -/
theorem madeI_swap (E : Env w A L) (hch : ClassChoice w ch) (hR : IsRoot w R dd) (hne : ch R ≠ R)
    (hrq : ∀ k, rq k ≠ none → Segment.position 0 ∉ k) {i : Instance} (h : MadeI w A rq i) :
    oI (Ren.Below R R) i → MadeI w A rq (rI (swapK R (ch R)) i) := by
  induction h with
  | root =>
    intro ho
    have hp : R <+: [] := (oI_path _ ho).elim id id
    obtain ⟨q, l, hq⟩ := hR.shape
    rw [List.prefix_nil] at hp
    rw [hp] at hq
    simp at hq
  | @row d q l k hr hk =>
    intro ho
    have hp : R <+: q ++ [.label l, .position k] := (oI_path _ ho).elim id id
    rcases hk with rfl | ⟨n, hn, h1, -⟩
    · obtain ⟨q', l', he⟩ := swap_row_shape hR.last (hch.rep _ _ hR).root2.shape hp
      simp only [rI, rArgs]
      rw [he]
      exact MadeI.row hr (Or.inl rfl)
    · exfalso
      have h0 : Segment.position 0 ∈ R := by
        obtain ⟨q0, l0, hq0⟩ := hR.shape
        rw [hq0]; simp
      have h0' := hp.subset h0
      rw [show q ++ [Segment.label l, Segment.position k] = (q ++ [.label l]) ++ [.position k] by
        simp] at h0'
      rcases List.mem_append.mp h0' with h0' | h0'
      · exact hrq _ (by rw [hn]; simp) h0'
      · simp only [List.mem_singleton, Segment.position.injEq] at h0'
        omega
  | @app Φ f n args hg hRg _ ih =>
    intro ho
    obtain ⟨q, l, hq⟩ := hR.shape
    have hpre : R <+: Φ.instance.path := by
      have hp : R <+: (appInstW Φ f n args).path := (oI_path _ ho).elim id id
      rw [hq] at hp ⊢
      have hp' : q ++ [.label l, .position 0] <+: Φ.instance.path ++
          ([.application n] ++ Φ.positions.map Segment.position) := by
        rw [← List.append_assoc]; exact hp
      exact root_prefix_app hp'
    obtain ⟨hn, ht⟩ := rootAt_of_prefix hR hpre
    have hoΦ : oF (Ren.Below R R) Φ := by
      have := regionL_frame hRg hn
      rwa [ht] at this
    have hgood : GoodP w A (next ch R ⟨Φ, .apply f n args⟩) ↔ GoodP w A ⟨Φ, .apply f n args⟩ :=
      (next_props E hch (π := ⟨Φ, .apply f n args⟩) hpre (fun _ => ⟨dd, hR⟩) (fun _ => hoΦ)).1
    rw [next_swap hne] at hgood
    have hsw : rI (swapK R (ch R)) (appInstW Φ f n args) =
        appInstW (rF (swapK R (ch R)) Φ) f n args := by
      rw [hq] at hpre ⊢
      exact swap_appInstW hpre
    rw [hsw]
    refine MadeI.app (hgood.mpr hg) (regionL_swap E (hch.rep _ _ hR) hRg hoΦ) ?_
    rw [rF_instance]
    exact ih (oF_instance _ hoΦ)

/-- **The swap of a root for its representative keeps the check of the made instances** of a frame
below the root. -/
theorem madeC_swap (E : Env w A L) (hch : ClassChoice w ch) (hR : IsRoot w R dd) (hne : ch R ≠ R)
    (hrq : ∀ k, rq k ≠ none → Segment.position 0 ∉ k) {Φ : Frame} (hF : HoldF (madeC w A rq) Φ)
    (ho : oF (Ren.Below R R) Φ) :
    HoldF (madeC w A rq) (rF (swapK R (ch R)) Φ) :=
  hold_rF (C := madeC w A rq) (C' := madeC w A rq)
    (fun _ hi hoi =>
      ⟨instL_swap E (hch.rep _ _ hR) hi.1 hoi, madeI_swap E hch hR hne hrq hi.2 hoi⟩)
    (fun _ _ hb hoi hot => bind_swap (hch.rep _ _ hR) hb hoi hot) hF ho

end Swap

/-- Meeting a root keeps the check of the made instances. -/
theorem next_madeC (E : Env w A L) (hch : ClassChoice w ch)
    (hrq : ∀ k, rq k ≠ none → Segment.position 0 ∉ k) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Ren.Below R R) π)
    (hF : HoldF (madeC w A rq) π.frame) : HoldF (madeC w A rq) (next ch R π).frame := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact madeC_swap E hch hR he hrq hF (hb he)

/-- **Canonicalizing keeps the check of the made instances.** -/
theorem canon_madeC (E : Env w A L) (hch : ClassChoice w ch)
    (hrq : ∀ k, rq k ≠ none → Segment.position 0 ∉ k) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') (hF : HoldF (madeC w A rq) π.frame) : HoldF (madeC w A rq) π'.frame := by
  induction h with
  | stop => exact hF
  | swap _ _ hr hb _ ih => exact ih (next_madeC E hch hrq hr hb hF)

/-! ## Every reached place -/

/-- **What `must` needs at a good place in a frame of made instances is in such a frame.** -/
theorem mustNeeds_madeC (E : Env w A L) (H : WorldCheck w A (madeC w A rq)) {π σ : Place}
    (hg : GoodP w A π) (hF : HoldF (madeC w A rq) π.frame) (h : MustNeeds w π σ) :
    HoldF (madeC w A rq) σ.frame := by
  cases h with
  | bound hb => exact pending_frame (hF.instance'.argument hb)
  | «name» _ _ => exact hF.instance'.frame _
  | binder ht _ => exact pending_frame (hF.binder ht)
  | and _ => exact hF
  | or _ => exact hF
  | choose _ => exact hF
  | strict _ => exact hF
  | operand => exact hF
  | member hj _ _ =>
    exact (HoldV.inst_inv (hold_mayOut H E.ranked hj (E.ranked.project hg).1 hF)).frame _

/-- **A read after outcomes of the world at a reached place in a frame of made instances is in such
a frame.** -/
theorem readsAfter_madeC (E : Env w A L) (H : WorldCheck w A (madeC w A rq)) {π σ : Place}
    (hπ : OutcomeReach.Reached w A π) (hF : HoldF (madeC w A rq) π.frame) (hr : ReadsAfter w π σ) :
    HoldF (madeC w A rq) σ.frame := by
  obtain ⟨hel, hch, M, rs, o, k, hs, hk, hpre⟩ := hr
  have hgood : ∀ i < k, ∀ r, rs[i]? = some r → GoodP w A r := fun i hi r hri =>
    readsGood π r hπ (readsAfter_before hel hch hs hpre hi hri)
  refine step_hold_prefix H.root (fun l v ts hl hM hv t ht => ?_) (fun r hr hFr o' hM => ?_) hF hs hk
  · obtain ⟨i, hi, hri⟩ := take_index hl
    exact H.list (π := ⟨π.frame, l⟩) (hgood i hi _ hri) hF (hpre i hi _ _ hri hM) hv ht
  · obtain ⟨i, hi, hri⟩ := take_index hr
    exact hold_mayOut H E.ranked (hpre i hi r o' hri hM) (hgood i hi r hri) hFr

/-- **The places reached from a place in a frame of made instances are in such frames**, when they
are reached places. -/
theorem reaching_madeC (E : Env w A L) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hrq' : ∀ k v, w.ctx.req k = some v → rq k = some v)
    (hrq : ∀ k, rq k ≠ none → Segment.position 0 ∉ k) {π₀ π : Place} (hF0 : HoldF (madeC w A rq) π₀.frame)
    (hreach : ∀ ρ, Reaching w π₀ ρ → OutcomeReach.Reached w A ρ) (h : Reaching w π₀ π) :
    HoldF (madeC w A rq) π.frame := by
  have H := worldCheck_madeC E hO hrq'
  induction h with
  | entry => exact hF0
  | demand hr hd ih => exact demands_hold E H (reached_made_good (hreach _ hr)).1 ih hd
  | reads hr hra ih => exact readsAfter_madeC E H (hreach _ hr) ih hra
  | canon hch _ hc ih => exact canon_madeC E hch hrq hc ih
  | walk hch _ hm hw _ => exact walk_hold E H (toRoot_keys (meets_props E hch hm).1) hw
  | must hr hn ih => exact mustNeeds_madeC E H (reached_made_good (hreach _ hr)).1 ih hn

/-- **`reached_madeC`: the frame of every place that the query reaches is in a frame of made
instances** (`madeC`, with the rows of the request of its setup), in both worlds of a query, with no
premise. -/
theorem reached_madeC {π : Place} (h : OutcomeReach.Reached w A π) :
    ∃ (c : Ctx) (L' : Limits), Setup c A L' ∧ (w = c.widening A L' ∨ w = c.accepting A L') ∧
      HoldF (madeC w A c.req) π.frame := by
  obtain ⟨c, L', es, e, hS, hw, hT, he, hr⟩ := h
  refine ⟨c, L', hS, hw, ?_⟩
  have hrq : ∀ k, c.req k ≠ none → Segment.position 0 ∉ k := fun k hk => by
    obtain ⟨p, l, d, D, m, rfl, hs, -⟩ := hS.intake.1 k hk
    have := site_noZero (((Ctx.sitesRight c) p d).mp hs)
    simp [this]
  have hreach : ∀ ρ, Reaching w e.place ρ → OutcomeReach.Reached w A ρ :=
    fun ρ hρ => ⟨c, L', es, e, hS, hw, hT, he, hρ⟩
  rcases hw with rfl | rfl
  · exact reaching_madeC (env_widening hS) open_widening (fun _ _ h => h) hrq
      (entry_madeC_widening hS hT he) hreach hr
  · exact reaching_madeC (env_accepting hS) open_accepting (fun _ _ h => by simp [Ctx.accepting, Ctx.acceptingCh] at h) hrq
      (entry_madeC_accepting hS hT he) hreach hr

/-! ## The places of a chain in a held thing -/

theorem holdI_argR {C : Check} {d : Nat} {p : Key} {args : List (Nat × Thunk)} {a : Nat × Thunk}
    (h : HoldI C (.mk d p args)) (ha : a ∈ args) : HoldT C a.2 := by
  cases h with
  | mk _ hs => exact hs a ha

mutual

/-- Every place of a chain in a thunk that satisfies `C` is in a frame that satisfies `C` (the
check of instances and thunks). -/
theorem chainT_holdR {C : Check} {t : Thunk} {cs : List Place} (h : ChainT t cs) :
    HoldT C t → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .ready h => fun ht => by
    cases ht with
    | ready hv => exact chainV_holdR h hv
  | .pending h => fun ht ρ hρ => by
    have hF := pending_frame ht
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact hF
    · exact chainF_holdR h hF ρ hρ

theorem chainV_holdR {C : Check} {v : Value} {cs : List Place} (h : ChainV v cs) :
    HoldV C v → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .lo h => fun hv => chainV_holdR h hv.range_inv.1
  | .hi h => fun hv => chainV_holdR h hv.range_inv.2
  | .list ht h => fun hv => chainT_holdR h (hv.list_inv _ ht)
  | .inst h => fun hv => chainI_holdR h hv.inst_inv
  | .row hr h => fun hv => chainI_holdR h (hv.keyed_inv.1 _ hr)
  | .key hr hx h => fun hv => chainV_holdR h (hv.keyed_inv.2 _ hr _ hx)

theorem chainI_holdR {C : Check} {i : Instance} {cs : List Place} (h : ChainI i cs) :
    HoldI C i → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .arg ha h => fun hi => chainT_holdR h (holdI_argR hi ha)

theorem chainF_holdR {C : Check} {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    HoldF C Φ → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .nil => fun _ _ hρ => absurd hρ List.not_mem_nil
  | .inst h => fun hF => chainI_holdR h hF.instance'
  | .bind hb _ h => fun hF => chainT_holdR h (hF.bound _ hb)

end

/-- **Every chain in what the rule of a reached place takes from its frame or makes is of places in
frames of made instances** (`madeC`, with the rows of the request of the setup of the place), at a
step of its rule over outcomes of the world: the instance of every place of such a chain is made by
the world, with its makers (`MadeI`). -/
theorem chainsHold_madeC {π : Place} {M : Memo} {rs : List Place} {o : Outcome}
    (hπ : OutcomeReach.Reached w A π) (hs : Step w.ctx M π rs o) (hv : Valid w M rs) :
    ∃ (c : Ctx) (L' : Limits), Setup c A L' ∧ (w = c.widening A L' ∨ w = c.accepting A L') ∧
      ChainsHold (fun cs => ∀ ρ ∈ cs, HoldF (madeC w A c.req) ρ.frame) M π := by
  obtain ⟨c, L', hS, hw, hF⟩ := reached_madeC hπ
  refine ⟨c, L', hS, hw, ?_⟩
  have hrq : ∀ k, c.req k ≠ none → Segment.position 0 ∉ k := fun k hk => by
    obtain ⟨p, l, d, D, m, rfl, hsi, -⟩ := hS.intake.1 k hk
    have := site_noZero (((Ctx.sitesRight c) p d).mp hsi)
    simp [this]
  have E : Env w A L' := by rcases hw with rfl | rfl; exacts [env_widening hS, env_accepting hS]
  have hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k := by
    rcases hw with rfl | rfl; exacts [open_widening, open_accepting]
  have hrq' : ∀ k v, w.ctx.req k = some v → c.req k = some v := by
    rcases hw with rfl | rfl
    · exact fun _ _ h => h
    · exact fun _ _ h => by simp [Ctx.accepting, Ctx.acceptingCh] at h
  have H := worldCheck_madeC (rq := c.req) E hO hrq'
  have hg := (reached_made_good hπ).1
  obtain ⟨Φ, e⟩ := π
  unfold ChainsHold
  cases e with
  | self => exact fun cs h => chainI_holdR h hF.instance'
  | binder k => exact fun v hb cs h => chainV_holdR h (HoldT.value_of_eq (hF.binder hb) rfl)
  | given l fb =>
    exact fun v hb cs h => chainV_holdR h (HoldT.value_of_eq (hF.instance'.argument hb) rfl)
  | apply f n args => exact fun a _ cs h => chainT_holdR h (.pending hF)
  | list es ty => exact fun e' _ cs h => chainT_holdR h (.pending hF)
  | map l b =>
    intro v ts hM hvl j t ht cs h
    have hmo : MayOut w ⟨Φ, l⟩ (.val v) := hv _ (by cases hs <;> simp) _ hM
    have hgl := (E.ranked.operand (l := l) hg (Or.inl (by simp [Expr.bodyOp?]))).1
    have htm : t ∈ ts := List.mem_of_getElem? ht
    have hO := hold_mayOut H E.ranked hmo hgl hF
    exact chainT_holdR h (.pending (hF.extend (hO.asList_inv hvl t htm)
      (H.list (π := ⟨Φ, l⟩) hgl hF hmo hvl htm) (j + 1)))
  | _ => trivial

end OutcomeChain

end Lemma.Ir
