module
public import Proofs.Query.RoomCountMustCount
public import Proofs.Query.RoomCountCntNodes
public import Proofs.Query.RoomCountCloseTerms
public import Proofs.Query.RustMustProjectSetL

/-! Layer 9 of the room (route B), lc-run-21: **the stack of `must` in the planner's terms**
(`machine.rs`, `must`, `push_needs`; the room entry `(Dc + Cm * rrSum) * bPlace` of
`Program.queryRoom`).

A run of `compute` at a place `t` that ends `Err` pushes the place it names and the places of
`wanted`: only a projection fills `wanted` (`project_set`), with at most one place per instance the
operand may be (`missing`, one per instance of `insts_of`). So the extra places of one push at `t`
are at most `nd t` (`RustMustProjectSetL`, rd-run-23): the instances the operand of a projection
may be, and `0` at every other place. The segment invariant of the stack (rd-run-22) bounds the stack by `1 + Σ (1 + extra)` over
the waiting places, which are canonical places of `must`.

- `sum_le_occsF`: the weighted count of `sum_le_occs` (RoomCountCntNodes) for any lift of places;
- `forall₂_zip`: the nodes of the bound and the planner's occurrences, paired by `zip`, agree;
- `canon_weight_accepting`: the weighted G14 for `must`: the weights of a finite set of canonical
  places of `must` sum to at most twice the occurrences' weights (two families, `Fam0`), when at
  each node the weight of a place lifted into it is at most the occurrence's;
- `occs_F_rd0_le`: `Σ o.F * rd0 ≤ rrSum` (the reads of the records at the concrete places);
- `must_stack_count`: `Σ_{t ∈ s} (1 + nd t) ≤ Dc + Cm * rrSum` for every finite set `s` of
  canonical places of `must`, from the premise `MustExtraNodes` (the instances the operand of a
  projection may be, at most the planner's concrete count `v` of the operand of its occurrence:
  the projection case of CNT, `cnt_sound`, in the accepting world);
- `must_stack_lt`: the stack and one push fit `Usize.max` under the planner's acceptance. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeChain
  Lemma.Ir.QueryDepthW.Family

/-! ## The extra places of a push -/

/-- `nd` (RustMustProjectSetL) is `0` at every place that is not a projection. -/
theorem nd_of_not_project (w : World) {t : Place}
    (h : ∀ e l ds ty, t.expr ≠ .project e l ds ty) : QueryMust.nd w t = 0 := by
  unfold QueryMust.nd
  split
  · rename_i e l ds ty hx
    exact absurd hx (h e l ds ty)
  · rfl

/-! ## The weighted count for any lift -/

/-- **The weighted count of a finite set of places for a lift `lf`** (`sum_le_occs` with `liftP`
replaced by any lift): the weights of `s` sum to at most the occurrences' weights when the places
whose lift is no place of the bound weigh nothing, and at each node the weights of the places lifted
into it sum to at most `Wt` of its occurrence. -/
theorem sum_le_occsF (lf : Place → Place) (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (s : Finset Place) (r : Place → Nat) (Wt : Occ → Nat)
    (hsz : ∀ π ∈ s, lf π ∉ BoundProof.rootPlaces P A N M I → r π = 0)
    (hnode : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccs P A N d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ s.filter (fun π => lf π = ⟨Φ, x.1.1⟩), r π).sum ≤ Wt x.2) :
    ∑ π ∈ s, r π ≤ ((occs P A N).map Wt).sum := by
  set RP := BoundProof.rootPlaces P A N M I
  let g : Place → Nat := fun q => ∑ π ∈ s.filter (fun π => lf π = q), r π
  have hsplit : ∑ π ∈ s, r π = ∑ π ∈ s.filter (fun π => lf π ∈ RP), r π := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun π => lf π ∈ RP)]
    have : ∑ π ∈ s.filter (fun π => ¬ lf π ∈ RP), r π = 0 :=
      Finset.sum_eq_zero fun π hπ =>
        hsz π (Finset.mem_filter.mp hπ).1 (Finset.mem_filter.mp hπ).2
    omega
  have hfib : ∑ π ∈ s.filter (fun π => lf π ∈ RP), r π = ∑ q ∈ RP.toFinset, g q := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun π => lf π ∈ RP))
      (t := RP.toFinset) (g := lf) (fun π hπ => List.mem_toFinset.mpr (Finset.mem_filter.mp hπ).2)]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [g, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext π
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, h3 ▸ List.mem_toFinset.mp hq, h3⟩
  have hlist : ∑ q ∈ RP.toFinset, g q ≤ (RP.map g).sum := by
    rw [Finset.sum_list_map_count]
    refine Finset.sum_le_sum fun q hq => ?_
    have : 1 ≤ RP.count q := List.count_pos_iff.mpr (List.mem_toFinset.mp hq)
    simp only [smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ this
  rw [hsplit, hfib]
  exact hlist.trans (rootPlaces_sum_le P A N M I g Wt hnode)

/-- Two lists related index by index are related at every pair of their `zip`. -/
theorem forall₂_zip {β γ : Type} {R : β → γ → Prop} {l₁ : List β} {l₂ : List γ}
    (h : List.Forall₂ R l₁ l₂) : ∀ x ∈ l₁.zip l₂, R x.1 x.2 := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact ih x hx

/-- **A node of the bound and its occurrence agree**: the expression, the frames and the evidence. -/
theorem rootNodes_zip_nodeOcc (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Finset Instance) (d : Nat) (ro : Option Nat × Expr × Ann) :
    ∀ x ∈ (rootNodes M I (P.framesOf A N d) ro).zip (rootOccs P A N d ro), NodeOcc x.1 x.2 :=
  forall₂_zip (occS_occWF P A N M _ _ _ _ _ _ _ _ _ _ _)

/-- A size place checks the size of a unit. -/
theorem sizeOfPlaces_expr {P : Program} {I : Nat → Finset Instance} {q : Place}
    (h : q ∈ sizeOfPlaces P I) : ∃ m u, q.expr = .sizeOf m u := by
  unfold sizeOfPlaces at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨-, -, -, -, -, -, r, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- **The node weight of an injective lift**: when at most one place of `s` lifts to each place
`⟨Φ, e⟩`, and each that lifts into the node weighs at most `ω`, the node's places weigh at most its
frames times `ω`. -/
theorem node_weight_le (lf : Place → Place) (s : Finset Place) (hinj : Set.InjOn lf (↑s : Set Place))
    (r : Place → Nat) (Fs : Finset Frame) (e : Expr) (ω : Nat)
    (hr : ∀ π ∈ s, ∀ Φ ∈ Fs, lf π = ⟨Φ, e⟩ → r π ≤ ω) :
    (Fs.toList.map fun Φ => ∑ π ∈ s.filter (fun π => lf π = ⟨Φ, e⟩), r π).sum ≤ Fs.card * ω := by
  have hone : ∀ Φ ∈ Fs, ∑ π ∈ s.filter (fun π => lf π = ⟨Φ, e⟩), r π ≤ ω := by
    intro Φ hΦ
    have hcard : (s.filter fun π => lf π = ⟨Φ, e⟩).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      obtain ⟨hx, hlx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hly⟩ := Finset.mem_filter.mp hy
      exact hinj hx hy (hlx.trans hly.symm)
    have hle : ∑ π ∈ s.filter (fun π => lf π = ⟨Φ, e⟩), r π ≤
        (s.filter fun π => lf π = ⟨Φ, e⟩).card * ω := by
      have := Finset.sum_le_card_nsmul (s.filter fun π => lf π = ⟨Φ, e⟩) r ω
        (fun π hπ => hr π (Finset.mem_filter.mp hπ).1 Φ hΦ (Finset.mem_filter.mp hπ).2)
      simpa using this
    calc _ ≤ (s.filter fun π => lf π = ⟨Φ, e⟩).card * ω := hle
      _ ≤ 1 * ω := Nat.mul_le_mul_right _ hcard
      _ = ω := one_mul ω
  have hsum : (Fs.toList.map fun Φ => ∑ π ∈ s.filter (fun π => lf π = ⟨Φ, e⟩), r π).sum ≤
      (Fs.toList.map fun _ => ω).sum :=
    List.sum_le_sum fun Φ hΦ => hone Φ (Finset.mem_toList.mp hΦ)
  simpa [Finset.length_toList] using hsum

/-! ## The reads at the concrete places -/

/-- **The reads of one run of the step at each concrete place of an occurrence are reads of its
records**: `Σ o.F * rd0 ≤ rrSum`. -/
theorem occs_F_rd0_le (P : Program) (A : Annotations) (N : Nat) :
    ((occs P A N).map fun o => o.F * rd0 P A N true o.C o.e o.a).sum ≤ rrSum P A N := by
  unfold rrSum
  refine List.sum_le_sum fun o _ => ?_
  unfold Occ.rr Occ.rdC
  omega

/-! ## The weighted G14 for `must` -/

variable {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}
  {ch : Key → Key} {rec : Place → ARec → Prop}

/-- **The node weights of `must`** for a weight `r` of the canonical places of the table of `must`:
for every finite set `s` of them, each family `b`, each node of the bound over the instances of
that family (`instSMb`, memo `MfM`) paired with its occurrence `o`, a place of `s` lifted
(`liftPM`) into a frame of the node weighs at most `ω o`. -/
def MustNodeWeights (c : Ctx) (A : Annotations) (L : Limits) (ch : Key → Key) (π₀ : Place)
    (rec : Place → ARec → Prop) (r : Place → Nat) (ω : Occ → Nat) : Prop :=
  ∀ s : Finset Place, (∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch π₀ rec) → ∀ b : Bool,
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb (c.accepting A L) (c.widening A L) A b s d)
        (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
    ∀ π ∈ s, ∀ Φ ∈ x.1.2.2.2.2, liftPM (c.accepting A L) π = ⟨Φ, x.1.1⟩ → r π ≤ ω x.2

/-- **The weighted G14 for `must`**: under the node weights `ω`, with the places whose lift is a
size place weighing nothing, the weights of every finite set of canonical places of the table of
`must` sum to at most twice `Σ o.F * ω o` (one count per family). -/
theorem canon_weight_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) (r : Place → Nat) (ω : Occ → Nat)
    (hW : MustNodeWeights c A L ch e.place rec r ω)
    (hsize : ∀ π, (∃ m u, π.expr = .sizeOf m u) → r π = 0) (s : Finset Place)
    (hsub : ∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch e.place rec) :
    ∑ π ∈ s, r π ≤ 2 * ((occs c.prog A L.rows).map fun o => o.F * ω o).sum := by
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
      ∑ π ∈ s.filter (fun π => decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = b),
        r π ≤ ((occs c.prog A L.rows).map fun o => o.F * ω o).sum := by
    intro b
    set sb := s.filter fun π =>
      decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = b
    have hsb : ∀ π ∈ sb, π ∈ s := fun π hπ => (Finset.mem_filter.mp hπ).1
    obtain ⟨hI, hn⟩ := instSMb_count hS hcw b fun d =>
      rowsSMb_card hS rfl hch (fun π hπ => (hcw π hπ).2) b d (rowsSM_rep0 hch s hsub d)
    refine sum_le_occsF (liftPM (c.accepting A L)) c.prog A L.rows (MfM c A L)
      (instSMb (c.accepting A L) (c.widening A L) A b s) sb r _ ?_ ?_
    · intro π hπ hnot
      obtain ⟨hπs, hb⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hg, hF⟩ := hcw π hπs
      have hmem := instSMb_self (w := c.accepting A L) (w' := c.widening A L) (A := A) hπs
      rw [hb] at hmem
      rcases cover_must hS L.rows _ hg (lpm_of_cwm hF) hmem with h1 | h1
      · exact absurd h1 hnot
      · exact hsize π (sizeOfPlaces_expr h1 : ∃ m u, (liftPM (c.accepting A L) π).expr = .sizeOf m u)
    · intro d D hD ro hro x hx
      have hocc := rootNodes_zip_nodeOcc c.prog A L.rows (MfM c A L)
        (instSMb (c.accepting A L) (c.widening A L) A b s d) d ro x hx
      have hcardF : x.1.2.2.2.2.card ≤ x.1.2.1 := hn d D hD ro hro x.1 (List.of_mem_zip hx).1
      have hw := node_weight_le (liftPM (c.accepting A L)) sb (hinj.mono fun π hπ => hsb π hπ) r
        x.1.2.2.2.2 x.1.1 (ω x.2) (fun π hπ Φ hΦ hl =>
          hW s hsub b d D hD ro hro x (by
            simpa [sb] using hx) π (hsb π hπ) Φ hΦ hl)
      rw [← hocc.2.1]
      exact hw.trans (Nat.mul_le_mul_right _ hcardF)
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun π => decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = true) r
  have h1 := hfam true
  have h2 := hfam false
  have hnot : (s.filter fun π =>
      ¬ decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = true) =
      s.filter fun π => decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = false := by
    ext π
    simp
  rw [hnot] at hsplit
  omega

/-! ## The stack of `must` -/

/-- **The extra places of a push at a projection are at most the concrete count of its operand**
(the projection case of CNT, `cnt_sound` for `v`, in the accepting world): at each node of the
bound over a family of the canonical places of `must`, a projection lifted into it has at most
`(kidCnt .. true o.C o.e o.a 0).v` instances its operand may be. -/
def MustExtraNodes (c : Ctx) (A : Annotations) (L : Limits) (ch : Key → Key) (π₀ : Place)
    (rec : Place → ARec → Prop) : Prop :=
  ∀ s : Finset Place, (∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch π₀ rec) → ∀ b : Bool,
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb (c.accepting A L) (c.widening A L) A b s d)
        (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
    ∀ π ∈ s, ∀ Φ ∈ x.1.2.2.2.2, liftPM (c.accepting A L) π = ⟨Φ, x.1.1⟩ →
      ∀ e' l ds ty, π.expr = .project e' l ds ty →
        Set.ncard {j : Instance | MayOut (c.accepting A L) ⟨π.frame, e'⟩ (.val (.inst j))} ≤
          (kidCnt c.prog A L.rows true x.2.C x.2.e x.2.a 0).v

/-- The extra places of a push weigh at most the reads of one run of the step at the occurrence. -/
theorem nd_nodeWeights (h : MustExtraNodes c A L ch π₀ rec) :
    MustNodeWeights c A L ch π₀ rec (QueryMust.nd (c.accepting A L))
      (fun o => rd0 c.prog A L.rows true o.C o.e o.a) := by
  intro s hs b d D hD ro hro x hx π hπ Φ hΦ hl
  have hocc := rootNodes_zip_nodeOcc c.prog A L.rows (MfM c A L)
    (instSMb (c.accepting A L) (c.widening A L) A b s d) d ro x hx
  have hex : π.expr = x.2.e := by
    have := congrArg Place.expr hl
    simp only [liftPM] at this
    rw [this, hocc.1]
  unfold QueryMust.nd
  split
  · rename_i e' l ds ty hp
    have hv := h s hs b d D hD ro hro x hx π hπ Φ hΦ hl e' l ds ty hp
    rw [hp] at hex
    show _ ≤ rd0 c.prog A L.rows true x.2.C x.2.e x.2.a
    rw [← hex] at hv ⊢
    simp only [rd0, rd]
    omega
  · exact Nat.zero_le _

/-- **The stack of `must` in the planner's terms**: for every finite set `s` of canonical places
of `must` (the waiting places of the segment invariant), `Σ_{t ∈ s} (1 + nd t)` is at most
`Dc + Cm * rrSum`: the places at most `Dc` (`canon_sub_accepting`), the extra places at most twice
the reads of one run of the step at the concrete places of the occurrences (`canon_weight_accepting`,
`occs_F_rd0_le`), under `MustExtraNodes`. -/
theorem must_stack_count (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a)
    (hX : MustExtraNodes c A L ch e.place rec) (s : Finset Place)
    (hsub : ∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch e.place rec) :
    ∑ t ∈ s, (1 + QueryMust.nd (c.accepting A L) t) ≤
      Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows := by
  have hc := canon_sub_accepting hS hT he hch hrep s hsub
  have hw := canon_weight_accepting hS hT he hch hrep (QueryMust.nd (c.accepting A L))
    (fun o => rd0 c.prog A L.rows true o.C o.e o.a) (nd_nodeWeights hX)
    (fun π ⟨m, u, hm⟩ => nd_of_not_project _ fun e' l ds ty h => by rw [hm] at h; cases h)
    s hsub
  have hr := occs_F_rd0_le c.prog A L.rows
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  unfold Cm
  omega

/-- **The stack of `must` and one push fit `Usize.max`**: a stack of at most `1 + X` places with
`X ≤ Dc + Cm * rrSum`, and a push of at most `X` more, under the planner's acceptance. -/
theorem must_stack_lt {P : Program} {A : Annotations} {N : Nat} (h64 : Aeneas.Std.Usize.max = 2 ^ 64 - 1)
    (hq : P.queryRoom A N ≤ roomCap) {X : Nat} (hX : X ≤ Dc P A N + Cm * rrSum P A N) :
    1 + X + X + 1 < Aeneas.Std.Usize.max := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, -⟩ := queryRoom_close_terms P A N
  unfold bPlace at h7
  unfold roomCap at hq
  rw [h64]
  omega

end Lemma.Link.RoomCount
