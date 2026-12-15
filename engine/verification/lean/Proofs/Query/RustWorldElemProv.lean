module
public import Proofs.Query.RustWorldElemProvSwap
public import Proofs.Query.RustWorldEnsure8
public import Proofs.Query.RustWorldRulesDem

/-! Part EV of goal 5, run 1: **`ElemProv` for the runs of `query` and `must`.**

For a table `T` of a run and the places asked for `Ask`, every place asked for is in a frame of the
check `CS` (`asked_holdC`, `askedMust_holdC`): a binder at the position `0` with the pending thunk
`⟨Ψ, l⟩` and the operator `op` has `SP ⟨Ψ, op⟩`, so canonicalizing `⟨Ψ, op⟩` ends at the canonical
place of a place asked for. That is `ElemProv` (`elemProv_of`).

- The entry: `entry_holdC`. A walk: `walk_holdC`. A demand of the canonical place `c` of a place
  asked for: `c` is of `CS` (`done_holdC`) and computed, and what it reads is of `CS`
  (`hold_mayReadP` with the place predicate `PP`: a region and `SP`; `pcheck`).
- `PP` goes along the reads (`close_read`, `Ren.hold_mayRead` for the region), to the list of the
  binder of an element and to an operand (`sp_operand`: the computed place of the operator demands
  the computed place of the operand, `op_list_demands`, `picks_demands`, `listOf_demands`,
  `project_operand_demands`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

namespace ElemProvP

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits} {T : List Key} {Ask : Place → Prop}

/-- What the proof takes of a table of a run and the places asked for. -/
structure Hyps (w : World) (A : Annotations) (L : Limits) (T : List Key) (Ask : Place → Prop) :
    Prop where
  env : Demand.Env w A L
  met : GoodMet w T
  choice : ClassChoice w (firstMet w T)
  dem : ∀ a c σ, Ask a → Done w T a c → Demands w c σ → Ask σ
  comp : ∀ a c, Ask a → Done w T a c → OutcomeReach.Reached w A c ∧ GoodP w A c
  good : ∀ a, Ask a → GoodP w A a ∧ FramesSitedProof.HoldF (Region w) a.frame

/-- The place predicate: a frame of a region, and `SP`. -/
def PP (w : World) (T : List Key) (Ask : Place → Prop) (x : Place) : Prop :=
  FramesSitedProof.HoldF (Region w) x.frame ∧ SP w T Ask x

/-- **`SP` goes from an operator to an operand that its computed place demands.** -/
theorem sp_operand (H : Hyps w A L T Ask) {Φ : Frame} {x l : Expr}
    (hdem : ∀ Ψ, OutcomeReach.Reached w A ⟨Ψ, x⟩ → Demands w ⟨Ψ, x⟩ ⟨Ψ, l⟩)
    (hP : SP w T Ask ⟨Φ, x⟩) : SP w T Ask ⟨Φ, l⟩ := by
  intro c hd
  obtain ⟨a, ha, hda⟩ := hP _ (done_expr hd x)
  have hl : Ask ⟨c.frame, l⟩ := H.dem a _ _ ha hda (hdem _ (H.comp a _ ha hda).1)
  have he : c = ⟨c.frame, l⟩ := done_unique hd (done_expr hd l)
  rw [he]
  exact ⟨_, hl, done_self H.env H.met (done_expr hd l)⟩

/-- **The canonical place of a place asked for has `PP`.** -/
theorem pp_canon (H : Hyps w A L T Ask) {ρ c : Place} (hρ : Ask ρ) (hd : Done w T ρ c) :
    PP w T Ask c := by
  refine ⟨(loop_inv H.env H.met H.choice hd.choose_spec.1 (H.good ρ hρ).2 (fixedIn_zero T _)).1,
    fun c' hd' => ?_⟩
  obtain rfl := done_unique (done_self H.env H.met hd) hd'
  exact ⟨ρ, hρ, hd⟩

/-- **The check `CS` with the place predicate `PP` is as `hold_mayReadP` needs it.** -/
theorem pcheck (H : Hyps w A L T Ask) : PCheck w A (CS w T Ask) (PP w T Ask) where
  root := trivial
  app := fun _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := by intros; exact cs_succ _ _ _ _
  pend := fun _ _ hP _ l Ψ ht => by
    obtain ⟨rfl, rfl⟩ := Thunk.pending.inj ht
    exact hP.2
  own := fun hg _ hP ho =>
    ⟨Ren.hold_mayRead (worldCheck_region H.env) H.env.ranked (rread_mayRead (Or.inl ho)) hg hP.1,
      close_read H.env H.met H.choice H.env.openKey H.dem hP.1 (Or.inl ho) hP.2⟩
  read := fun hg _ hP hr hn =>
    ⟨Ren.hold_mayRead (worldCheck_region H.env) H.env.ranked hr hg hP.1,
      close_read H.env H.met H.choice H.env.openKey H.dem hP.1 (Or.inr ⟨hr, hn⟩) hP.2⟩
  elemList := fun {Φ k l Ψ op} hg hF hP hk => by
    obtain ⟨-, b, hb⟩ := elemAt_good hg (⟨rfl, hk⟩ : ElemAt ⟨Φ, .binder k⟩ k l Ψ op)
    exact ⟨Ren.pending_frame (Ren.bound_frame hP.1 hk),
      sp_operand H (fun _ hR => op_list_demands hR hb) (cs_elem hF hk)⟩
  operand := fun _ _ hP ho => by
    refine ⟨hP.1, sp_operand H (fun _ hR => ?_) hP.2⟩
    rcases ho with hx | rfl | rfl | ⟨n, ds, ty, rfl⟩
    · exact picks_demands hR hx
    · exact listOf_demands hR rfl
    · exact listOf_demands hR rfl
    · exact project_operand_demands hR
  unit := fun hu => unit_holdC H.env hu

/-- **Every place that `ensure` asks for from a place of `CS` is of `CS`.** -/
theorem asked_holdC (H : Hyps w A L T Ask) {π₀ : Place} (hA : ∀ σ, Asked w T π₀ σ → Ask σ)
    (h0 : FrameHold.HoldF (CS w T Ask) π₀.frame) {σ : Place} (h : Asked w T π₀ σ) :
    FrameHold.HoldF (CS w T Ask) σ.frame := by
  induction h with
  | entry => exact h0
  | walk _ _ _ hw => exact walk_holdC H.env hw
  | @demand ρ c σ hρ hd hq ih =>
    have hc := done_holdC H.env H.met H.choice hd (H.good ρ (hA ρ hρ)).2 ih
    cases hq with
    | read hr =>
      exact hold_mayReadP (pcheck H) H.env.ranked hr (H.comp ρ c (hA ρ hρ) hd).2 hc
        (pp_canon H (hA ρ hρ) hd)
    | unit _ hw => exact walk_holdC H.env hw
  | @global ρ c τ x hρ hd hq hx ih =>
    have hc := done_holdC H.env H.met H.choice hd (H.good ρ (hA ρ hρ)).2 ih
    have hτA : Asked w T π₀ τ := .demand hρ hd (.read (Ren.openRead_mayRead hq))
    have hτ := hold_mayReadP (pcheck H) H.env.ranked (Ren.openRead_mayRead hq)
      (H.comp ρ c (hA ρ hρ) hd).2 hc (pp_canon H (hA ρ hρ) hd)
    exact done_holdC H.env H.met H.choice hx (H.good τ (hA τ hτA)).2 hτ

/-- **Every place on the stack of `must` from a place of `CS` is of `CS`.** -/
theorem askedMust_holdC (H : Hyps w A L T Ask) {π₀ : Place}
    (hA : ∀ ρ, AskedMust w T π₀ ρ → Ask ρ) (h0 : FrameHold.HoldF (CS w T Ask) π₀.frame) {ρ : Place}
    (h : AskedMust w T π₀ ρ) : FrameHold.HoldF (CS w T Ask) ρ.frame := by
  induction h with
  | entry => exact h0
  | @need ρ c σ hρ hd hn ih =>
    have hc := done_holdC H.env H.met H.choice hd (H.good ρ (hA ρ hρ)).2 ih
    have hgc := (H.comp ρ c (hA ρ hρ) hd).2
    have hPc := pp_canon H (hA ρ hρ) hd
    cases hn with
    | bound hb => exact FrameHold.pending_frame (hc.instance'.argument hb)
    | «name» _ _ => exact hc.instance'.frame _
    | binder ht _ => exact FrameHold.pending_frame (hc.binder ht)
    | and _ => exact hc
    | or _ => exact hc
    | choose _ => exact hc
    | strict _ => exact hc
    | operand => exact hc
    | member hj _ _ =>
      have hPe := (pcheck H).operand hgc hc hPc (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩)))
      exact (HoldV.inst_inv (hold_mayOutP (pcheck H) H.env.ranked hj
        (H.env.ranked.project hgc).1 hc hPe)).frame _

/-- **`ElemProv` from `CS`** at every place asked for. -/
theorem elemProv_of {G : List Key → Prop} {Ask : List Key → Place → Prop}
    (hC : ∀ T ρ, G T → Ask T ρ → FrameHold.HoldF (CS w T (Ask T)) ρ.frame) : ElemProv w G Ask := by
  intro T ρ k l Ψ op c hG hρ he hd
  exact cs_elem (hC T ρ hG hρ) he.2 c hd

end ElemProvP

section Runs

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand ElemProvP

variable {A : Annotations} {L : Limits} {c : Lemma.Ir.Ctx} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry}

/-- **`ElemProv` for the run of an entry of `query`.** -/
theorem elemProv_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    ElemProv (c.widening A L) (QRun c A L e) (QAsk c A L e) := by
  have E := env_widening hS
  refine elemProv_of (fun T ρ hR hρ => ?_)
  obtain ⟨hG, hch, -, -, -, hcan, -⟩ := run_query hS hT he hR
  have hgood : ∀ a, Asked (c.widening A L) T e.place a →
      GoodP (c.widening A L) A a ∧ FramesSitedProof.HoldF (Region (c.widening A L)) a.frame :=
    fun a ha => (asked_query hS hT he).1 T hG a ha
  have H : Hyps (c.widening A L) A L T (QAsk c A L e T) :=
    { env := E, met := hG, choice := hch,
      dem := fun _ _ _ ha hd hq => .demand ha hd hq,
      comp := fun a c' ha hd =>
        ⟨⟨c, L, es, e, hS, Or.inl rfl, hT, he, OutcomeReach.reaching_demCanon hch (hcan a c' ha hd).1⟩,
          (same_canon E hG (hgood _ .entry).1 (hgood _ .entry).2 ha hd).1⟩,
      good := hgood }
  exact asked_holdC H (fun _ h => h) (entry_holdC hT he) hρ

/-- **`ElemProv` for the run of an entry of `must`.** -/
theorem elemProv_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    ElemProv (c.accepting A L) (MRun c A L e) (MAsk c A L e) := by
  have E := env_accepting hS
  have hg : GoodP (c.accepting A L) A e.place :=
    Lemma.Ir.QueryDepthW.Rank.answer_good_accepting hS _ hT e he
  have hF := entry_region_accepting hS hT he
  refine elemProv_of (fun T ρ hR hρ => ?_)
  obtain ⟨hG, hch, -, -, -, hcan, -⟩ := run_must hS hT he hR
  have hgF : ∀ ρ0, AskedMust (c.accepting A L) T e.place ρ0 →
      GoodP (c.accepting A L) A ρ0 ∧ FramesSitedProof.HoldF (Region (c.accepting A L)) ρ0.frame :=
    fun ρ0 h1 => mustChain_region E hG hch hg hF (askedMust_chain E hG hg hF h1)
  have H : Hyps (c.accepting A L) A L T (MAsk c A L e T) :=
    { env := E, met := hG, choice := hch,
      dem := fun a _ _ ha hd hq => by
        obtain ⟨ρ0, h1, h2⟩ := ha
        exact ⟨ρ0, h1, .demand h2 hd hq⟩,
      comp := fun a c' ha hd => by
        obtain ⟨σ', hσ', hc'⟩ := (hcan a c' ha hd).1
        obtain ⟨ρ0, h1, h2⟩ := ha
        obtain ⟨hg0, hF0⟩ := hgF ρ0 h1
        exact ⟨⟨c, L, es, e, hS, Or.inr rfl, hT, he,
          .canon hch (OutcomeReach.reaching_mustDem hch hσ') hc'⟩, (same_canon E hG hg0 hF0 h2 hd).1⟩,
      good := fun a ha => (asked_must hS hT he).1 T hG a ha }
  obtain ⟨ρ0, h1, h2⟩ := hρ
  exact asked_holdC H (fun σ h => ⟨ρ0, h1, h⟩)
    (askedMust_holdC H (fun ρ' h => ⟨ρ', h, .entry⟩) (entry_holdC hT he) h1) h2

end Runs

end Lemma.Link.QueryWorld
