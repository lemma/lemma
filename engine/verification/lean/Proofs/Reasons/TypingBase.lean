module
public import Proofs.Reasons.TypingDecisions
public import Proofs.Reasons.ScopeSpot
public import Proofs.CommonRust

/-! The base of the proof of `Decide.reasonsTyping` (`engine/src/core/plan/typing_reasons.rs`): the shape of
the specification of each function (`TyAre`: reports that stand for the reasons that a predicate holds
of, each flagged by a predicate, each once), the room of the vector, the shared data, and the two
interfaces between the packages of the proof (`Piece` and `NoTypeSpec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-! ## What reports stand for -/

/-- The reports `new` are of the kind typing at the spot `sp`; their reasons are exactly those that
`Q` holds of, in the order `R`, and the flag of each is `F` of its reason. -/
def TyAre (R : Reason → Reason → Prop) (sp : plan.reports.Spot) (F : Reason → Prop) (new : List plan.reports.Report)
    (Q : Reason → Prop) : Prop :=
  (∀ r ∈ new, r.spot = sp ∧ r.rejection = plan.reports.Rejection.Typing ∧
    ∃ c, Q c ∧ ReasonRep r.reason c ∧ (r.secondary = true ↔ F c)) ∧
  (∀ c, Q c → ∃ r ∈ new, ReasonRep r.reason c) ∧
  new.Pairwise (fun r r' => ∀ c c', ReasonRep r.reason c → ReasonRep r'.reason c' → R c c')

variable {R : Reason → Reason → Prop}

theorem TyAre.nil (sp : plan.reports.Spot) (F : Reason → Prop) : TyAre R sp F [] (fun _ => False) :=
  ⟨by simp, by simp, List.Pairwise.nil⟩

theorem TyAre.single (sp : plan.reports.Spot) (F : Reason → Prop) (r : plan.reports.Report)
    (c : Reason) (hs : r.spot = sp) (hk : r.rejection = plan.reports.Rejection.Typing)
    (hc : ReasonRep r.reason c) (hf : r.secondary = true ↔ F c) :
    TyAre R sp F [r] (fun c' => c' = c) := by
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro r' hr'
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨hs, hk, c, rfl, hc, hf⟩
  · rintro c' rfl
    exact ⟨r, by simp, hc⟩

theorem TyAre.congr {sp : plan.reports.Spot} {F : Reason → Prop} {new : List plan.reports.Report}
    {Q Q' : Reason → Prop} (h : TyAre R sp F new Q) (hQ : ∀ c, Q c ↔ Q' c) : TyAre R sp F new Q' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, fun c hc => h2 c ((hQ c).mpr hc), h3⟩
  obtain ⟨a, b, c, hc, hrep, hf⟩ := h1 r hr
  exact ⟨a, b, c, (hQ c).mp hc, hrep, hf⟩

theorem TyAre.append {sp : plan.reports.Spot} {F : Reason → Prop} {n₁ n₂ : List plan.reports.Report}
    {Q₁ Q₂ : Reason → Prop} (h₁ : TyAre R sp F n₁ Q₁) (h₂ : TyAre R sp F n₂ Q₂)
    (hd : ∀ c c', Q₁ c → Q₂ c' → R c c') : TyAre R sp F (n₁ ++ n₂) (fun c => Q₁ c ∨ Q₂ c) := by
  obtain ⟨a1, b1, c1⟩ := h₁
  obtain ⟨a2, b2, c2⟩ := h₂
  refine ⟨fun r hr => ?_, fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hr with h | h
    · obtain ⟨s, kk, d, hd', hrep, hf⟩ := a1 r h
      exact ⟨s, kk, d, Or.inl hd', hrep, hf⟩
    · obtain ⟨s, kk, d, hd', hrep, hf⟩ := a2 r h
      exact ⟨s, kk, d, Or.inr hd', hrep, hf⟩
  · rcases hc with h | h
    · obtain ⟨r, hr, hrep⟩ := b1 c h
      exact ⟨r, List.mem_append.mpr (Or.inl hr), hrep⟩
    · obtain ⟨r, hr, hrep⟩ := b2 c h
      exact ⟨r, List.mem_append.mpr (Or.inr hr), hrep⟩
  · rw [List.pairwise_append]
    refine ⟨c1, c2, fun r hr r' hr' c c' hrc hrc' => ?_⟩
    obtain ⟨-, -, d, hd1, hrep, -⟩ := a1 r hr
    obtain ⟨-, -, d', hd2, hrep', -⟩ := a2 r' hr'
    have e1 := ReasonRep.unique hrep hrc
    have e2 := ReasonRep.unique hrep' hrc'
    exact e1 ▸ e2 ▸ hd d d' hd1 hd2

/-! ## The interface of a function that pushes reports

The reports that one function appends to the vector it is given stand for the reasons of a predicate. The
vector may hold up to `tyRoomIn` reports before, and the function appends up to `tyRoomNew`. -/

def tyRoomIn : Nat := Usize.max / 2 + 16 * nodeLimit

def tyRoomNew : Nat := 4 * nodeLimit

/-- `f` pushes reports for the reasons that `Q` holds of at the spot `sp`, in the order `R`, flagged by `F`. -/
def Piece (R : Reason → Reason → Prop) (sp : plan.reports.Spot) (F : Reason → Prop) (Q : Reason → Prop)
    (f : alloc.vec.Vec plan.reports.Report → Result (alloc.vec.Vec plan.reports.Report)) : Prop :=
  ∀ out : alloc.vec.Vec plan.reports.Report, out.val.length ≤ tyRoomIn →
    ∃ out' new, f out = .ok out' ∧ out'.val = out.val ++ new ∧ TyAre R sp F new Q ∧
      new.length ≤ tyRoomNew

/-! ## The reasons of the typing at a spot, filtered as `Reports` says -/

/-- The reasons of `Reports P A` of the kind typing at the spot `x`. -/
def TyQ (P : Program) (A : Annotations) (x : Spot) (c : Reason) : Prop :=
  Spot.Fails P A .typing x c ∧ (c.WalksExpression → Spot.RootFits P A x)

/-- The flag of `Reports` at the spot. -/
def TyF (P : Program) (A : Annotations) (x : Spot) (c : Reason) : Prop :=
  Spot.Secondary P A .typing x c

/-- From the reports that stand for the reasons of `TyQ` to the statement of `Decide.reasonsTyping`. -/
theorem tyAre_final (P : Program) (A : Annotations) (x : Spot) (sp : plan.reports.Spot)
    (hsp : SpotRep sp x) (new : List plan.reports.Report) (Q : Reason → Prop)
    (h : TyAre (RLt (rowAt P A .typing x)) sp (TyF P A x) new Q) (hQ : ∀ c, Q c ↔ TyQ P A x c) :
    (∀ r ∈ new, ∃ y ∈ Reports P A, y.kind = .typing ∧ y.spot = x ∧ ReportRep r y) ∧
    (∀ y ∈ Reports P A, y.kind = .typing → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
    new.Pairwise (fun r r' => ∀ y y', ReportRep r y → ReportRep r' y' → Report.Before P A y y') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, fun y hy hyk hys => ?_, ?_⟩
  · obtain ⟨hs, hk, c, hQc, hrep, hf⟩ := h1 r hr
    obtain ⟨hf1, hf3⟩ := (hQ c).mp hQc
    refine ⟨⟨x, .typing, c, r.secondary⟩, ⟨hf1, hf3, ?_⟩, rfl, rfl, ?_⟩
    · exact hf
    · refine ⟨?_, ?_, hrep, rfl⟩
      · rw [hs]; exact hsp
      · rw [hk]; rfl
  · obtain ⟨hf, hfw, hyc⟩ := hy
    rw [hyk, hys] at hf
    have hq : Q y.reason := (hQ _).mpr ⟨hf, by rw [hys] at hfw; exact hfw⟩
    obtain ⟨r, hr, hrep⟩ := h2 _ hq
    obtain ⟨hs, hk, c, hQc, hrep', hf'⟩ := h1 r hr
    have hc : c = y.reason := ReasonRep.unique hrep' hrep
    subst hc
    refine ⟨r, hr, ?_, ?_, hrep, ?_⟩
    · rw [hs]; exact hys ▸ hsp
    · rw [hk, hyk]; rfl
    · rw [hyk, hys] at hyc
      have : r.secondary = true ↔ y.secondary = true := hf'.trans hyc.symm
      cases h1' : r.secondary <;> cases h2' : y.secondary <;> simp_all
  · refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' y y' hy hy' => ?_) h3
    have at_spot {r : plan.reports.Report} {y : Report} (hr : r ∈ new) (hy : ReportRep r y) :
        y.spot = x ∧ y.kind = .typing := by
      obtain ⟨hs,hk,-⟩ := h1 r hr
      exact ⟨SpotRep.unique (hs ▸ hy.1) hsp,by rw [← hy.2.1,hk]; rfl⟩
    exact before_of_rLt (at_spot hr hy) (at_spot hr' hy') (hrr' _ _ hy.2.2.1 hy'.2.2.1)

end Lemma.Link
