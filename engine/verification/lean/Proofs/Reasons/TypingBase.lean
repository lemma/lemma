module
public import Proofs.Reasons.TypingDecisions
public import Proofs.Reasons.ScopeSpot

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
`Q` holds of, each once, and the flag of each is `F` of its reason. -/
def TyAre (sp : plan.reports.Spot) (F : Reason → Prop) (new : List plan.reports.Report)
    (Q : Reason → Prop) : Prop :=
  (∀ r ∈ new, r.spot = sp ∧ r.rejection = plan.reports.Rejection.Typing ∧
    ∃ c, Q c ∧ ReasonRep r.reason c ∧ (r.secondary = true ↔ F c)) ∧
  (∀ c, Q c → ∃ r ∈ new, ReasonRep r.reason c) ∧
  new.Pairwise (fun r r' => ∀ c, ReasonRep r.reason c → ¬ ReasonRep r'.reason c)

theorem TyAre.nil (sp : plan.reports.Spot) (F : Reason → Prop) : TyAre sp F [] (fun _ => False) :=
  ⟨by simp, by simp, List.Pairwise.nil⟩

theorem TyAre.single (sp : plan.reports.Spot) (F : Reason → Prop) (r : plan.reports.Report)
    (c : Reason) (hs : r.spot = sp) (hk : r.rejection = plan.reports.Rejection.Typing)
    (hc : ReasonRep r.reason c) (hf : r.secondary = true ↔ F c) :
    TyAre sp F [r] (fun c' => c' = c) := by
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro r' hr'
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨hs, hk, c, rfl, hc, hf⟩
  · rintro c' rfl
    exact ⟨r, by simp, hc⟩

theorem TyAre.congr {sp : plan.reports.Spot} {F : Reason → Prop} {new : List plan.reports.Report}
    {Q Q' : Reason → Prop} (h : TyAre sp F new Q) (hQ : ∀ c, Q c ↔ Q' c) : TyAre sp F new Q' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, fun c hc => h2 c ((hQ c).mpr hc), h3⟩
  obtain ⟨a, b, c, hc, hrep, hf⟩ := h1 r hr
  exact ⟨a, b, c, (hQ c).mp hc, hrep, hf⟩

/-- The flags of the reasons that `Q` holds of are the same by `F` and `F'`. -/
theorem TyAre.flag {sp : plan.reports.Spot} {F F' : Reason → Prop} {new : List plan.reports.Report}
    {Q : Reason → Prop} (h : TyAre sp F new Q) (hF : ∀ c, Q c → (F c ↔ F' c)) :
    TyAre sp F' new Q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, h2, h3⟩
  obtain ⟨a, b, c, hc, hrep, hf⟩ := h1 r hr
  exact ⟨a, b, c, hc, hrep, hf.trans (hF c hc)⟩

theorem TyAre.append {sp : plan.reports.Spot} {F : Reason → Prop} {n₁ n₂ : List plan.reports.Report}
    {Q₁ Q₂ : Reason → Prop} (h₁ : TyAre sp F n₁ Q₁) (h₂ : TyAre sp F n₂ Q₂)
    (hd : ∀ c, Q₁ c → Q₂ c → False) : TyAre sp F (n₁ ++ n₂) (fun c => Q₁ c ∨ Q₂ c) := by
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
    refine ⟨c1, c2, fun r hr r' hr' c hrc hrc' => ?_⟩
    obtain ⟨-, -, d, hd1, hrep, -⟩ := a1 r hr
    obtain ⟨-, -, d', hd2, hrep', -⟩ := a2 r' hr'
    have e1 := ReasonRep.unique hrep hrc
    have e2 := ReasonRep.unique hrep' hrc'
    exact hd d hd1 (by rw [e1, ← e2]; exact hd2) |>.elim

/-- The reasons that a list of reports stands for, one report for each. -/
theorem TyAre.toList {sp : plan.reports.Spot} {F : Reason → Prop} {new : List plan.reports.Report}
    {Q : Reason → Prop} (h : TyAre sp F new Q) :
    ∃ cs : List Reason, cs.Nodup ∧ (∀ c ∈ cs, Q c) ∧ cs.length = new.length := by
  obtain ⟨h1, -, h3⟩ := h
  let g : plan.reports.Report → Reason := fun r =>
    if hr : ∃ c, Q c ∧ ReasonRep r.reason c then hr.choose else .cycle
  have hg : ∀ r ∈ new, Q (g r) ∧ ReasonRep r.reason (g r) := by
    intro r hr
    have hex : ∃ c, Q c ∧ ReasonRep r.reason c := by
      obtain ⟨-, -, c, hc, hrep, -⟩ := h1 r hr
      exact ⟨c, hc, hrep⟩
    simp only [g, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine ⟨new.map g, ?_, ?_, by simp⟩
  · have hpw : new.Pairwise (fun r r' => g r ≠ g r') :=
      List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' heq =>
        hrr' (g r) (hg r hr).2 (heq ▸ (hg r' hr').2)) h3
    exact List.Pairwise.map g (fun a b h => h) hpw
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact (hg r hr).1

/-! ## Room in the vector -/

/-- Of a vector of `base` reports, no list of distinct reasons of `Q` is longer than what it has room
for. -/
def TyCap (base : Nat) (Q : Reason → Prop) : Prop :=
  ∀ cs : List Reason, cs.Nodup → (∀ c ∈ cs, Q c) → base + cs.length ≤ Usize.max

theorem TyCap.mono {base : Nat} {Q Q' : Reason → Prop} (h : TyCap base Q) (hs : ∀ c, Q' c → Q c) :
    TyCap base Q' := fun cs hn hq => h cs hn (fun c hc => hs c (hq c hc))

theorem TyCap.lt {base : Nat} {Q : Reason → Prop} (h : TyCap base Q) {c : Reason} (hc : Q c) :
    base < Usize.max := by
  have := h [c] (List.nodup_singleton c) (by simpa using hc)
  simp at this
  omega

/-- After some reports are pushed, the vector has room for the other reasons of `Q`. -/
theorem TyCap.after {base : Nat} {Q Q₁ : Reason → Prop} {sp : plan.reports.Spot}
    {F : Reason → Prop} {new : List plan.reports.Report} (h : TyCap base Q)
    (hn : TyAre sp F new Q₁) (hs : ∀ c, Q₁ c → Q c) :
    TyCap (base + new.length) (fun c => Q c ∧ ¬ Q₁ c) := by
  obtain ⟨cs₁, hnd, hq, hlen⟩ := hn.toList
  intro cs hcs hqs
  have hdisj : ∀ c ∈ cs₁, c ∉ cs := fun c hc hc' => (hqs c hc').2 (hq c hc)
  have := h (cs₁ ++ cs) (List.nodup_append.mpr ⟨hnd, hcs, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩)
    (fun c hc => by
      rcases List.mem_append.mp hc with h | h
      · exact hs c (hq c h)
      · exact (hqs c h).1)
  simp only [List.length_append] at this
  omega

/-- A report is pushed where the vector has room for it. -/
theorem TyCap.push_lt {base : Nat} {Q Q₁ : Reason → Prop} {sp : plan.reports.Spot}
    {F : Reason → Prop} {new : List plan.reports.Report} (h : TyCap base Q)
    (hn : TyAre sp F new Q₁) (hs : ∀ c, Q₁ c → Q c) {c : Reason} (hc : Q c) (hnot : ¬ Q₁ c) :
    base + new.length < Usize.max :=
  (h.after hn hs).lt ⟨hc, hnot⟩

/-- `Usize.max` is `2^64 - 1` on a 64 bit platform. -/
theorem usize_max_64 (hp : Platform64) : Usize.max = 2 ^ 64 - 1 := by
  have h : System.Platform.numBits = 64 := hp
  have h2 : UScalarTy.Usize.numBits = 64 := h
  simp [Usize.max, Usize.numBits, h2]

/-! ## The interface of a function that pushes reports

The reports that one function appends to the vector it is given stand for the reasons of a predicate. The
vector may hold up to `tyRoomIn` reports before, and the function appends up to `tyRoomNew`. -/

def tyRoomIn : Nat := 2 ^ 63 + 2 ^ 40

def tyRoomNew : Nat := 2 ^ 34

/-- `f` pushes reports for the reasons that `Q` holds of at the spot `sp`, flagged by `F`. -/
def Piece (sp : plan.reports.Spot) (F : Reason → Prop) (Q : Reason → Prop)
    (f : alloc.vec.Vec plan.reports.Report → Result (alloc.vec.Vec plan.reports.Report)) : Prop :=
  ∀ out : alloc.vec.Vec plan.reports.Report, out.val.length ≤ tyRoomIn →
    ∃ out' new, f out = .ok out' ∧ out'.val = out.val ++ new ∧ TyAre sp F new Q ∧
      new.length ≤ tyRoomNew

/-! ## The reasons of the typing at a spot, filtered as `Reports` says -/

/-- The reasons of `Reports P A L` of the kind typing at the spot `x`. -/
def TyQ (P : Program) (A : Annotations) (L : Limits) (x : Spot) (c : Reason) : Prop :=
  Spot.Fails P A L .typing x c ∧ (c.InExpression → ¬ P.TooManyOccurrences A) ∧
    (c.WalksExpression → Spot.RootFits P A x)

/-- The flag of `Reports` at the spot. -/
def TyF (P : Program) (A : Annotations) (L : Limits) (x : Spot) (c : Reason) : Prop :=
  Spot.Secondary P A L .typing x c

/-- From the reports that stand for the reasons of `TyQ` to the statement of `Decide.reasonsTyping`. -/
theorem tyAre_final (P : Program) (A : Annotations) (L : Limits) (x : Spot) (sp : plan.reports.Spot)
    (hsp : SpotRep sp x) (new : List plan.reports.Report) (Q : Reason → Prop)
    (h : TyAre sp (TyF P A L x) new Q) (hQ : ∀ c, Q c ↔ TyQ P A L x c) :
    (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = .typing ∧ y.spot = x ∧ ReportRep r y) ∧
    (∀ y ∈ Reports P A L, y.kind = .typing → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
    new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, fun y hy hyk hys => ?_, ?_⟩
  · obtain ⟨hs, hk, c, hQc, hrep, hf⟩ := h1 r hr
    obtain ⟨hf1, hf2, hf3⟩ := (hQ c).mp hQc
    refine ⟨⟨x, .typing, c, r.secondary⟩, ⟨hf1, hf2, hf3, ?_⟩, rfl, rfl, ?_⟩
    · exact hf
    · refine ⟨?_, ?_, hrep, rfl⟩
      · rw [hs]; exact hsp
      · rw [hk]; rfl
  · obtain ⟨hf, hfi, hfw, hyc⟩ := hy
    rw [hyk, hys] at hf
    have hq : Q y.reason := (hQ _).mpr ⟨hf, hfi, by rw [hys] at hfw; exact hfw⟩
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
  · refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' y hry hry' => ?_) h3
    exact hrr' y.reason hry.2.2.1 hry'.2.2.1

end Lemma.Link
