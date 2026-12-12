module
public import Proofs.Query.RoomCountPath

/-! Layer 9 of the room (route B), gap 1 of lc-run-2, the run-level part: **the roots of every table
of a run of `query` or `must` are at most `Sw`** (`run_roots_query`, `run_roots_must`).

For a table `T` of a run (`Demand.Run`), with the class choice `firstMet T`:

- `T.Nodup`: `ins` adds a root only when its class is not in the table (`run_nodup`).
- Every root of `T` is at a site (`IsRoot`, `isRoot_site`).
- Every root of `T` is `PathOK` with at most `World.rowLimit` rows (`run_paths`), by induction on
  the run: the root a loop meets is a prefix of the path of a place of the loop of a place asked
  for, which holds the check `KC` (`asked_kc`, `askedMust_kc`, `loop_kc`: the loop swaps a root only
  for the first root met of its class, which is in the table, `PathOK` by the induction); the root
  the global walk meets is a prefix of the key of an instance `AInstanceAt` reaches (`aInst_hold`).
- So `RootsWay (firstMet T) T.toFinset` (`roots_way`): a root is a key `κ` and a row at the
  position `0`; the roots on `κ` are roots of `T`'s roots, the first of `T` with their keys
  (`GoodMet`), with at most `rowLimit` rows; its rows are `PathOK`.

Then `roots_card_le` with the third clause of `Ctx.Intake` (`ReqRowsIn`) gives `T.length ≤ Sw`. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}

/-! ## The entries -/

/-- The check of the paths without the regions. -/
def KP (w : World) (A : Annotations) (r : Key → Option ReqVal) : Check where
  inst i := OutcomeChain.OpenAt w A i ∧ PathOK w A r i.path
  bind _ _ := True

section Entry

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- The frame of every entry of an answer satisfies the check of the paths of a world of its
program and evidence in which the places of the answer are good and in frames of the regions. -/
theorem entry_kc_of (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hp : w.ctx.prog = c.prog) (hev : w.ctx.evidence = c.evidence)
    (hgood : ∀ e ∈ es, GoodP w A e.place) (hreg : ∀ e ∈ es, HoldF (Region w) e.place.frame)
    (he : e ∈ es) : HoldF (KC w A c.req) e.place.frame := by
  have hA := hT.1
  have hroot : (KP w A c.req).inst c.rootInstance := by
    have h0 : OutcomeChain.OpenAt w A (.mk w.ctx.prog.root [] []) :=
      fun l _ _ _ _ _ _ _ => Program.OpenTo.root l
    rw [hp] at h0
    exact ⟨h0, pathOK_nil⟩
  have hKP : HoldF (KP w A c.req) e.place.frame := by
    refine hold_all' (C := KP w A c.req) hA (TotalLaw.placedIn hT) (HoldI.mk hroot (by simp))
      (fun i x hi hM hF => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
      _ _ (List.mem_iff_getElem?.mp he).choose_spec
    have hmem := List.mem_of_getElem? hi
    obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hg := hgood _ hmem
    have hR := hreg _ hmem
    have hs := hA.2 i _ hi
    refine step_hold (C := KP w A c.req) hroot ?_ ?_ (fun _ _ _ _ _ _ _ => trivial) hM hF hs
    · intro f n args hx
      simp only at hx
      subst hx
      exact ⟨openAt_app hg, pathOK_app hF.instance'.holds.2 n _⟩
    · intro l fb D m dd n hx hD hm hTy hb hr j hj
      simp only at hx hD hb hr
      have hk : w.ctx.evidence.KeyOf w.ctx.prog (Φ.instance.path ++ [.label l]) := by
        rw [hp, hev]
        exact hS.intake.1 _ (by rw [hr]; simp)
      rw [← hp] at hD
      have hMS := (region_inst hR.instance').1
      have hgv := OutcomeChain.given_of_key hMS hk (OutcomeChain.keyOf_matches hk) hD hm
      have hI := hF.instance'.holds
      exact ⟨openAt_row (OutcomeChain.requestRows_of hI.1 hb hD hm hgv hTy) _,
        pathOK_row hI.2 (fun j' hj' => ⟨n, hr, by omega⟩) (opn_of_open hMS hI.1 hb hD hm hgv)⟩
  exact hold_monoF (C := OutcomeChain.bothC (Region w) (KP w A c.req)) (C' := KC w A c.req)
    (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h.1) (OutcomeChain.both_F (hreg e he) hKP)

/-- **The frame of every entry of an answer of `total` satisfies the check of the paths of the
widening world.** -/
theorem entry_kc_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (KC (c.widening A L) A c.req) e.place.frame :=
  entry_kc_of hS hT rfl rfl (answer_good_widening hS _ hT)
    (fun _ he => entry_region_widening hS hT he) he

/-- **The frame of every entry of an answer of `total` satisfies the check of the paths of the
accepting world.** -/
theorem entry_kc_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (KC (c.accepting A L) A c.req) e.place.frame :=
  entry_kc_of hS hT rfl rfl (answer_good_accepting hS _ hT)
    (fun _ he => entry_region_accepting hS hT he) he

end Entry

/-! ## The loop and the places asked for -/

section Asked

variable {T : List Key}

/-- **The loop keeps the check of the paths**, under a table whose roots are `PathOK`. -/
theorem loop_kc (E : Env w A L) (hI2 : ReqPos r) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) (hTP : ∀ x ∈ T, PathOK w A r x) {s s' : Nat}
    {π π' : Place} (h : Loop w T s π s' π') :
    HoldF (KC w A r) π.frame → HoldF (KC w A r) π'.frame := by
  induction h with
  | refl => exact id
  | @step s n s' π π' hf hs hin hb _ ih =>
    intro hF
    apply ih
    by_cases he : firstMet w T ((Place.path π).take n) = (Place.path π).take n
    · rw [next_self he]
      exact hF
    · rw [next_swap he]
      obtain ⟨dd, hR⟩ := (region_inst (kc_region hF).instance').2.1 n hf.1
      have hmem := List.mem_of_find?_eq_some (firstMet_met hin)
      exact kc_swap E hI2 (hch.rep _ dd hR) (hG _ hmem).2.1 (hTP _ hmem) hF (hb he)

theorem done_kc (E : Env w A L) (hI2 : ReqPos r) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) (hTP : ∀ x ∈ T, PathOK w A r x) {ρ c : Place}
    (hd : Done w T ρ c) (hF : HoldF (KC w A r) ρ.frame) : HoldF (KC w A r) c.frame :=
  loop_kc E hI2 hG hch hTP hd.choose_spec.1 hF

/-- What `must` needs at a good place in a frame that satisfies a check the world keeps is in such
a frame. -/
theorem mustNeeds_hold {C : Check} (E : Env w A L) (H : WorldCheck w A C) {π σ : Place}
    (hg : GoodP w A π) (hF : HoldF C π.frame) (h : MustNeeds w π σ) : HoldF C σ.frame := by
  cases h with
  | bound hb => exact pending_frame (hF.instance'.argument hb)
  | «name» hD hm => exact hF.instance'.frame _
  | binder ht _ => exact pending_frame (hF.binder ht)
  | and _ => exact hF
  | or _ => exact hF
  | choose _ => exact hF
  | strict _ => exact hF
  | operand => exact hF
  | member hj hD hm =>
    exact (HoldV.inst_inv (hold_mayOut H E.ranked hj (E.ranked.project hg).1 hF)).frame _

/-- **Every place that `ensure` asks for from a place of the check of the paths is of it**, under a
table whose roots are `PathOK`. -/
theorem asked_kc (E : Env w A L) (hI2 : ReqPos r)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) (hTP : ∀ x ∈ T, PathOK w A r x) {π₀ : Place}
    (hgood : ∀ ρ, Asked w T π₀ ρ → GoodP w A ρ) (h0 : HoldF (KC w A r) π₀.frame) {σ : Place}
    (h : Asked w T π₀ σ) : HoldF (KC w A r) σ.frame := by
  have H := worldCheck_kc E hrq
  induction h with
  | entry => exact h0
  | walk _ hl hf hw ih =>
    have hFπ := loop_kc E hI2 hG hch hTP hl ih
    obtain ⟨dd, hR⟩ := (region_inst (kc_region hFπ).instance').2.1 _ hf.1
    exact walk_hold E H (toRoot_keys (sited_iff.mpr ⟨dd, isRoot_site E hR⟩)) hw
  | demand hρ hd hq ih =>
    have hgc := (canon_props E hch (done_canon E hG hch (kc_region ih) hd)).1.mpr (hgood _ hρ)
    exact demands_hold E H hgc (done_kc E hI2 hG hch hTP hd ih) hq
  | global hρ hd hq hx ih =>
    have hgc := (canon_props E hch (done_canon E hG hch (kc_region ih) hd)).1.mpr (hgood _ hρ)
    have hFτ := demands_hold E H hgc (done_kc E hI2 hG hch hTP hd ih)
      (.read (Ren.openRead_mayRead hq))
    exact done_kc E hI2 hG hch hTP hx hFτ

/-- **Every place on the stack of `must` from a place of the check of the paths is of it**, under a
table whose roots are `PathOK`. -/
theorem askedMust_kc (E : Env w A L) (hI2 : ReqPos r)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) (hTP : ∀ x ∈ T, PathOK w A r x) {π₀ : Place}
    (hgood : ∀ ρ, AskedMust w T π₀ ρ → GoodP w A ρ) (h0 : HoldF (KC w A r) π₀.frame) {ρ : Place}
    (h : AskedMust w T π₀ ρ) : HoldF (KC w A r) ρ.frame := by
  have H := worldCheck_kc E hrq
  induction h with
  | entry => exact h0
  | need hρ hd hn ih =>
    have hgc := (canon_props E hch (done_canon E hG hch (kc_region ih) hd)).1.mpr (hgood _ hρ)
    exact mustNeeds_hold E H hgc (done_kc E hI2 hG hch hTP hd ih) hn

end Asked

/-! ## The tables of a run -/

theorem goodP_rows {π : Place} (h : GoodP w A π) : Key.rows (Place.path π) ≤ w.rowLimit := by
  obtain ⟨⟨i, bs, ow⟩, ex⟩ := π
  cases h with
  | mk _ hf =>
    cases hf with
    | mk hi _ =>
      cases hi with
      | mk hr _ => exact hr

theorem mem_ins {T : List Key} {R x : Key} (h : x ∈ ins w T R) : x ∈ T ∨ x = R := by
  unfold ins at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

/-- **The tables of a run hold every root once.** -/
theorem run_nodup {Ask : List Key → Place → Prop} {T : List Key} (h : Run w Ask T) : T.Nodup := by
  have key : ∀ {T : List Key} {R : Key}, T.Nodup → (ins w T R).Nodup := by
    intro T R hT
    unfold ins
    split
    · exact hT
    · rename_i hin
      refine List.nodup_append.mpr ⟨hT, List.nodup_singleton R, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      rintro rfl
      exact hin ⟨a, ha, sameKey_refl a⟩
  induction h with
  | nil => exact List.nodup_nil
  | meet _ _ _ _ ih => exact key ih
  | global _ _ _ _ _ _ _ _ _ ih => exact key ih

/-- **Every root of a table of a run is `PathOK`, with at most `World.rowLimit` rows**, when every
place the run asks for under a table of the run whose roots are `PathOK` is good and holds the check
of the paths. -/
theorem run_paths {Ask : List Key → Place → Prop} (E : Env w A L) (hI2 : ReqPos r)
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hgm : ∀ T, Run w Ask T → GoodMet w T)
    (hAsk : ∀ T, Run w Ask T → (∀ x ∈ T, PathOK w A r x) → ∀ ρ, Ask T ρ →
      HoldF (KC w A r) ρ.frame ∧ GoodP w A ρ)
    {T : List Key} (hR : Run w Ask T) : ∀ x ∈ T, PathOK w A r x ∧ Key.rows x ≤ w.rowLimit := by
  induction hR with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | @meet T ρ π s n hT hρ hl hf ih =>
    intro x hx
    rcases mem_ins hx with hx | rfl
    · exact ih x hx
    have hG := hgm T hT
    have hch := firstMet_choice E (goodMet_roots hG)
    have hTP : ∀ x ∈ T, PathOK w A r x := fun x hx => (ih x hx).1
    obtain ⟨hFρ, hgρ⟩ := hAsk T hT hTP ρ hρ
    have hFπ := loop_kc E hI2 hG hch hTP hl hFρ
    refine ⟨(kc_inst hFπ).2.2.prefix (List.take_prefix _ _), ?_⟩
    have hm := (state_good E hG hch hl (kc_region hFρ) hf).2.2.2
    exact (meets_props E hch hm).2.2.trans (goodP_rows hgρ)
  | @global T ρ c f κ i rs n hT hρ hd hf hi hs hn hu hfx ih =>
    intro x hx
    rcases mem_ins hx with hx | rfl
    · exact ih x hx
    have hP := (aInst_hold E (worldCheck_kc E hrq) hi hs).1.holds.2.2
    rw [aInst_path hi] at hP
    exact ⟨hP.prefix (List.take_prefix _ _), (globalRoot_good E hi hs hn).2.2⟩

/-- **The roots of a table the run keeps, each `PathOK` with at most `rowLimit` rows, are at sites
and on the way (`RootsWay`) under the first root met of each class.** -/
theorem roots_way (E : Env w A L) {T : List Key} (hG : GoodMet w T)
    (hP : ∀ x ∈ T, PathOK w A r x ∧ Key.rows x ≤ w.rowLimit) :
    (∀ R ∈ T, Sited w R) ∧ RootsWay w A r (firstMet w T) T.toFinset := by
  refine ⟨fun R hR => ?_, fun R hR => ?_⟩
  · obtain ⟨dd, hd⟩ := goodMet_roots hG R hR
    exact sited_iff.mpr ⟨dd, isRoot_site E hd⟩
  have hR' := List.mem_toFinset.mp hR
  obtain ⟨⟨dd, hd⟩, hok, hfx⟩ := hG R hR'
  obtain ⟨κ, l, rfl⟩ := hd.shape
  obtain ⟨hPR, hrows⟩ := hP _ hR'
  refine ⟨κ, l, rfl, ?_⟩
  have hPκ := hPR.prefix (List.prefix_append κ [.label l, .position 0])
  refine ⟨fun n hn => ?_, hPκ.req, hPκ.opn⟩
  have hle := hn.le_length
  have hn' : RootAt (κ ++ [.label l, .position 0]) n := (rootAt_append hle).mpr hn
  have hlt : n < (κ ++ [Segment.label l, Segment.position 0]).length := by simp; omega
  have he : (κ ++ [Segment.label l, Segment.position 0]).take n = κ.take n :=
    List.take_append_of_le_length hle
  have h1 := hok n hn'
  have h2 := firstMet_find (hfx n hn' hlt)
  rw [he] at h1 h2
  exact ⟨h1, h2, (rows_le_prefix ((List.take_prefix n κ).trans
    (List.prefix_append κ [.label l, .position 0]))).trans hrows⟩

/-- **A table of roots on the way, held once, has at most `Sw` roots.** -/
theorem length_le_Sw (E : Env w A L) {T : List Key} (hG : GoodMet w T) (hreq : ReqRowsIn r L.rows)
    (hnd : T.Nodup) (hP : ∀ x ∈ T, PathOK w A r x ∧ Key.rows x ≤ w.rowLimit) :
    T.length ≤ Sw w.ctx.prog A L.rows := by
  obtain ⟨hs, hX⟩ := roots_way E hG hP
  rw [← List.toFinset_card_of_nodup hnd]
  exact roots_card_le E (firstMet_choice E (goodMet_roots hG)) hreq hX
    (fun R hR => hs R (List.mem_toFinset.mp hR))

/-! ## The runs of `query` and `must` -/

section Runs

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- Every key in a query run's table satisfies the path and row-limit invariants. -/
theorem run_paths_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key}
    (hR : Run (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T) :
    ∀ x ∈ T, PathOK (c.widening A L) A c.req x ∧ Key.rows x ≤ (c.widening A L).rowLimit := by
  have E := env_widening hS
  have hI2 : ReqPos c.req := hS.intake.2.1
  have hrq : ∀ k v, (c.widening A L).ctx.req k = some v → c.req k = some v := fun _ _ h => h
  have hg0 : GoodP (c.widening A L) A e.place := answer_good_widening hS _ hT e he
  have hF0 := entry_region_widening hS hT he
  have hgm : ∀ T, Run (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T →
      GoodMet (c.widening A L) T := fun T h => (run_query hS hT he h).1
  exact run_paths E hI2 hrq hgm (fun T hRT hTP ρ hρ => by
    have hG := hgm T hRT
    have hch := firstMet_choice E (goodMet_roots hG)
    have hgood : ∀ σ, Asked (c.widening A L) T e.place σ → GoodP (c.widening A L) A σ :=
      fun σ hσ => demRaw_good E hch hg0 (asked_demRaw E hG hg0 hF0 hσ)
    exact ⟨asked_kc E hI2 hrq hG hch hTP hgood (entry_kc_widening hS hT he) hρ, hgood ρ hρ⟩) hR
/-- **The tables of the run of `query`**: every root once, at a site, on the way under the first
root met of each class, and at most `Sw` of them. -/
theorem run_roots_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key}
    (hR : Run (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T) :
    T.Nodup ∧ (∀ R ∈ T, Sited (c.widening A L) R) ∧
      RootsWay (c.widening A L) A c.req (firstMet (c.widening A L) T) T.toFinset ∧
      T.length ≤ Sw c.prog A L.rows := by
  have E := env_widening hS
  have hP := run_paths_query hS hT he hR
  have hG := (run_query hS hT he hR).1
  obtain ⟨hs, hX⟩ := roots_way E hG hP
  exact ⟨run_nodup hR, hs, hX, length_le_Sw E hG hS.intake.2.2 (run_nodup hR) hP⟩

/-- The paths of an accepting table have valid sites and stay within
the row limit, including paths reached from a must dependency. -/
theorem run_paths_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key}
    (hR : Run (c.accepting A L) (fun T ρ => AskedM (c.accepting A L) T e.place ρ) T) :
    ∀ x ∈ T, PathOK (c.accepting A L) A c.req x ∧ Key.rows x ≤ (c.accepting A L).rowLimit := by
  have E := env_accepting hS
  have hI2 : ReqPos c.req := hS.intake.2.1
  have hrq : ∀ k v, (c.accepting A L).ctx.req k = some v → c.req k = some v := fun _ _ h => by
    simp [Ctx.accepting, Ctx.acceptingCh] at h
  have hg0 : GoodP (c.accepting A L) A e.place := answer_good_accepting hS _ hT e he
  have hF0 := entry_region_accepting hS hT he
  have hgm : ∀ T, Run (c.accepting A L) (fun T ρ => AskedM (c.accepting A L) T e.place ρ) T →
      GoodMet (c.accepting A L) T := fun T h => (run_must hS hT he h).1
  exact run_paths E hI2 hrq hgm (fun T hRT hTP ρ hρ => by
    have hG := hgm T hRT
    have hch := firstMet_choice E (goodMet_roots hG)
    obtain ⟨ρ0, h1, h2⟩ := hρ
    have hgoodM : ∀ σ, AskedMust (c.accepting A L) T e.place σ → GoodP (c.accepting A L) A σ :=
      fun σ hσ => (mustChain_region E hG hch hg0 hF0 (askedMust_chain E hG hg0 hF0 hσ)).1
    obtain ⟨hgρ0, hFρ0⟩ := mustChain_region E hG hch hg0 hF0 (askedMust_chain E hG hg0 hF0 h1)
    have hgood : ∀ σ, Asked (c.accepting A L) T ρ0 σ → GoodP (c.accepting A L) A σ :=
      fun σ hσ => demRaw_good E hch hgρ0 (asked_demRaw E hG hgρ0 hFρ0 hσ)
    have hK0 := askedMust_kc E hI2 hrq hG hch hTP hgoodM (entry_kc_accepting hS hT he) h1
    exact ⟨asked_kc E hI2 hrq hG hch hTP hgood hK0 h2, hgood ρ h2⟩) hR

/-- **The tables of the run of `must`**: every root once, at a site, on the way under the first
root met of each class, and at most `Sw` of them. -/
theorem run_roots_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key}
    (hR : Run (c.accepting A L) (fun T ρ => AskedM (c.accepting A L) T e.place ρ) T) :
    T.Nodup ∧ (∀ R ∈ T, Sited (c.accepting A L) R) ∧
      RootsWay (c.accepting A L) A c.req (firstMet (c.accepting A L) T) T.toFinset ∧
      T.length ≤ Sw c.prog A L.rows := by
  have E := env_accepting hS
  have hP := run_paths_must hS hT he hR
  have hG := (run_must hS hT he hR).1
  obtain ⟨hs, hX⟩ := roots_way E hG hP
  exact ⟨run_nodup hR, hs, hX, length_le_Sw E hG hS.intake.2.2 (run_nodup hR) hP⟩

end Runs

end Lemma.Link.RoomCount
