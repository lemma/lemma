module
public import Proofs.QueryDone
public import Proofs.QueryDepth
public import Proofs.QuerySimPairs
public import Proofs.StepAgree
public import Proofs.Steps.GivenWalk

/-! **Irrelevance** (RFC-violations §7): a request that agrees with `c` on `needed ∪ known` of a place
gives it the same outcome.

The places that the answer for `π` reaches through decided places (whose outcome holds no `present`
source) or pending ones have the same outcome in both answers, by strong induction on the position in
the answer of `c`, in the answer world of `c` (`answer_mayOut`, whose depth limit bounds the answer by
D1, `answer_depth`). A place reached or pending from `π` there relates to one reached or pending from `π` in the world of the requests that widen `c`
(`sim_reaches_answer`, `sim_pending_answer` with `c' = c`), whose key generalises it (`FRel.keyOf`,
`Key.Gen.matches`). A pending place
reads decided or pending places only, and the keys it consults agree (`Step.agree`). A decided place is compared with the request `mix c τ`, which keeps `c` and adds
the keys of `τ` that an extension may add: it widens `c`, a step of `τ` at a reached place is a step of
it, and its outcome keeps what the decided outcome owes (`Step.ob`), so it is that outcome. A key that
either request supplies has no position `0` and passes through at most `L.rows` rows (`Ctx.Intake`),
so it matches itself and is a key of the reach when a reached place consults it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryIrrelevance

/-- The key of a member with a `given` and no fallback, at a site, that no application binds: a key
that an extension may add (`NewKeysOk`). -/
def NK (c : Ctx) (k : Key) : Prop :=
  ∃ p l d D m, k = p ++ [.label l] ∧
    c.evidence.site p = some d ∧ c.prog.definitions[d]? = some D ∧ D.member l = some m ∧
    m.expr = .given l none ∧ ¬ c.evidence.Sealed p l

/-- The request of `c`, and that of `τ` at the keys that `c` does not supply and an extension may
add. -/
noncomputable def mix (c τ : Ctx) (k : Key) : Option ReqVal :=
  if c.req k ≠ none then c.req k else if NK c k then τ.req k else none

theorem mix_ext {c τ : Ctx} {k : Key} {v : ReqVal} (h : c.req k = some v) : mix c τ k = some v := by
  simp [mix, h]

theorem mix_new' {c τ : Ctx} {k : Key} (hc : c.req k = none) (hne : mix c τ k ≠ none) :
    NK c k ∧ τ.req k ≠ none := by
  by_cases hN : NK c k
  · simp only [mix, hc, hN, ne_eq, not_true_eq_false, ite_false, ite_true] at hne
    exact ⟨hN, hne⟩
  · simp [mix, hc, hN] at hne

theorem mix_new {c τ : Ctx} : NewKeysOk c (mix c τ) :=
  fun _ hc hne => (mix_new' hc hne).1

/-- A key that a request accepted within `N` rows supplies passes through at most `N` rows. -/
theorem Ctx.Intake.rows_le_of_req {c : Ctx} {N : Nat} (hI : c.Intake N) {k : Key}
    (hk : c.req k ≠ none) : Key.rows k ≤ N := by
  obtain ⟨S, hc, hS, -⟩ := Key.rows_le_card (c := c) k
    (fun q l j rest he => hI.2.1 k q l j rest hk he)
  obtain ⟨ks, hks, hsum⟩ := hI.2.2
  have hsub : S ⊆ ks := fun p hp => by
    obtain ⟨n', hr', -⟩ := hS p hp
    exact hks p (by rw [hr']; simp)
  calc Key.rows k ≤ S.card := hc
    _ = S.sum fun _ => 1 := by simp
    _ ≤ S.sum fun p => ((c.req p).map ReqVal.weight).getD 0 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨n', hr', h1⟩ := hS p hp
      simp [hr', ReqVal.weight, h1]
    _ ≤ ks.sum fun p => ((c.req p).map ReqVal.weight).getD 0 :=
      Finset.sum_le_sum_of_subset hsub
    _ ≤ N := hsum

/-- The outcomes of an answer of `c` are what its places may be in the answer world of `c`, and its
reads what they may read there. -/
theorem answer_sound {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      MayOut (c.answerWorld A L) e.place e.outcome ∧
        ∀ ρ ∈ e.reads, MayRead' (c.answerWorld A L) e.place ρ :=
  answer_mayOut hT.1 rfl (fun _ h => h) (answer_depth hS hT)
    (fun _ he => entry_not_element hS hT.1 hT.placedIn he)

/-- A list `L` and its row `j`, met at two places of one path: the same row, or one before the
other. -/
theorem split3 : ∀ {a b r1 r2 : Key} {l1 l2 j1 j2 : Nat},
    a ++ [.label l1, .position j1] ++ r1 = b ++ [.label l2, .position j2] ++ r2 →
    (a = b ∧ l1 = l2) ∨ (∃ m, b = a ++ [.label l1, .position j1] ++ m) ∨
      (∃ m, a = b ++ [.label l2, .position j2] ++ m)
  | [], [], _, _, _, _, _, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq, Segment.label.injEq] at h
    exact Or.inl ⟨rfl, h.1⟩
  | [], [_], _, _, _, _, _, _, h => by simp at h
  | [], _ :: _ :: b, _, _, _, _, _, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact Or.inr (Or.inl ⟨b, by simp⟩)
  | [_], [], _, _, _, _, _, _, h => by simp at h
  | _ :: _ :: a, [], _, _, _, _, _, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact Or.inr (Or.inr ⟨a, by simp⟩)
  | x :: a, y :: b, _, _, _, _, _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases split3 (by simpa using h) with ⟨rfl, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨m, by simp⟩)
    · exact Or.inr (Or.inr ⟨m, by simp⟩)

/-- A key of a member that a request can supply, which no extension may add, has a fallback. -/
theorem keyOfFallback_of_keyOf {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {k : Key} (hk : c.evidence.KeyOf c.prog k) (hN : ¬ NK c k) :
    c.evidence.KeyOfFallback c.prog k := by
  obtain ⟨p, l, d, D, m, rfl, hs, hD, hm, hg, -, hseal⟩ := hk
  have hmem := BoundProof.member_mem hm
  have hmo := (hS.definitionOk hD).2.1 m hmem.1
  have hgiv : ∀ x : Expr, x.IsGiven → ∃ l' fb, x = .given l' fb := by
    intro x hx
    cases x <;> simp_all [Expr.IsGiven]
  obtain ⟨l', fb, hme⟩ := hgiv _ hg
  have hl : l' = l := (hmo.2.2.2.2.2.1 l' fb hme).trans hmem.2
  subst hl
  cases fb with
  | none => exact absurd ⟨p, l', d, D, m, rfl, hs, hD, hm, hme, hseal⟩ hN
  | some x => exact ⟨p, l', d, D, m, x, rfl, hs, hD, hm, hme⟩

/-- The key of a `given` with a fallback of an answer is no key that an extension may add. -/
theorem not_nk_of_fallback {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) {e₀ : Entry} (he : e₀ ∈ es)
    {Φ : Frame} {l : Nat} {x : Expr} (hpl : e₀.place = ⟨Φ, .given l (some x)⟩) :
    ¬ NK c (Φ.instance.path ++ [.label l]) := by
  rintro ⟨p, l', d, D, m, hk, hsite, hD, hm, hexpr, -⟩
  obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
  subst hl'
  have hsd := framesSited' hS hT.1 hT.placedIn e₀ he d (by rw [hpl]; exact hsite)
  obtain ⟨D', m', hD', hm', hme'⟩ := given_member hS hT.1 hT.placedIn he hpl
  rw [hpl] at hsd
  have hdd : d = Φ.instance.definition := hsd
  rw [← hdd, hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rw [hexpr] at hme'
  cases hme'

/-- A value read with the wrong shape is the violation `shape`. -/
theorem ReadsSup.eq_raise_of_not_shape {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hn : ¬ Shape c i.definition l T rv) :
    o = c.raise Φ (.shape Tm) := by
  cases h with
  | wrong => rfl
  | bool => exact absurd Shape.boolean hn
  | num hf => exact absurd (Shape.number hf) hn
  | text hs => exact absurd hs hn
  | amount hs => exact absurd hs hn
  | ratio hs => exact absurd hs hn
  | range hs => exact absurd hs hn
  | list hs => exact absurd hs hn
  | rowsInst hS =>
    subst hS
    exact absurd Shape.rowsInst hn
  | rowsRow => exact absurd Shape.rowsRow hn

theorem ReadsItems.mem {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) {x : ReqVal} (hx : x ∈ xs) :
    ∃ rs' o', ReadsSup c M Φ i l Tm (.elem e) x rs' o' ∧ ∀ y ∈ rs', y ∈ rs := by
  induction xs generalizing rs os with
  | nil => simp at hx
  | cons x0 xs ih =>
    cases h with
    | cons hx' hr =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, _, hx', fun y hy => List.mem_append_left _ hy⟩
      · obtain ⟨rs', o', h1, h2⟩ := ih hr hx
        exact ⟨rs', o', h1, fun y hy => List.mem_append_right _ (h2 y hy)⟩

/-- A row key of a value of the right shape is of a path of an amount that the value reads, and
every row on that path gives a row key. -/
theorem readsSup_path {c : Ctx} {M : Memo} {rv : ReqVal} {k : Key} (hk : ReqVal.RowKey rv k) :
    ∀ {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rs : List Place} {o : Outcome},
    ReadsSup c M Φ i l Tm T rv rs o → Shape c i.definition l T rv →
    ∃ (fs : List (Key × Nat × Nat × Int)) (f : Key × Nat × Nat × Int) (w : Outcome)
      (os : List Outcome) (rj : List Place) (q : Key) (l' j : Nat) (rest : Key),
      f ∈ fs ∧ k = q ++ [.label l'] ∧ f.1 = q ++ [.label l', .position j] ++ rest ∧
      PathsReadW c M w (fs.map (·.1)) os rj ∧ (∀ x ∈ rj, x ∈ rs) ∧
      ∀ q₂ l₂ j₂ rest₂, f.1 = q₂ ++ [.label l₂, .position j₂] ++ rest₂ →
        ReqVal.RowKey rv (q₂ ++ [.label l₂]) := by
  induction hk with
  | amount hf hq =>
    intro Φ i l Tm T rs o h hs
    cases h with
    | wrong hn => exact absurd hs hn
    | amount _ hj _ _ =>
      exact ⟨_, _, _, _, _, _, _, _, _, hf, rfl, hq, hj, fun x hx => List.mem_append_left _ hx,
        fun _ _ _ _ h2 => ReqVal.RowKey.amount hf h2⟩
  | rangeLo _ ih =>
    intro Φ i l Tm T rs o h hs
    cases h with
    | wrong hn => exact absurd hs hn
    | range _ ha _ _ =>
      cases hs with
      | range ha' _ =>
        obtain ⟨fs, f, w, os, rj, q, l', j, rest, hf, hkq, hfq, hpw, hsub, hrow⟩ := ih ha ha'
        exact ⟨fs, f, w, os, rj, q, l', j, rest, hf, hkq, hfq, hpw,
          fun x hx => List.mem_append_left _ (hsub x hx),
          fun q₂ l₂ j₂ rest₂ h2 => ReqVal.RowKey.rangeLo (hrow q₂ l₂ j₂ rest₂ h2)⟩
  | rangeHi _ ih =>
    intro Φ i l Tm T rs o h hs
    cases h with
    | wrong hn => exact absurd hs hn
    | range _ _ hb _ =>
      cases hs with
      | range _ hb' =>
        obtain ⟨fs, f, w, os, rj, q, l', j, rest, hf, hkq, hfq, hpw, hsub, hrow⟩ := ih hb hb'
        exact ⟨fs, f, w, os, rj, q, l', j, rest, hf, hkq, hfq, hpw,
          fun x hx => List.mem_append_right _ (hsub x hx),
          fun q₂ l₂ j₂ rest₂ h2 => ReqVal.RowKey.rangeHi (hrow q₂ l₂ j₂ rest₂ h2)⟩
  | item hx _ ih =>
    intro Φ i l Tm T rs o h hs
    cases h with
    | wrong hn => exact absurd hs hn
    | list _ hi _ =>
      cases hs with
      | list _ hi' =>
        obtain ⟨rs', o', hx', hsub'⟩ := ReadsItems.mem hi hx
        obtain ⟨fs, f, w, os, rj, q, l', j, rest, hf, hkq, hfq, hpw, hsub, hrow⟩ := ih hx' (hi' _ hx)
        exact ⟨fs, f, w, os, rj, q, l', j, rest, hf, hkq, hfq, hpw,
          fun x hx => hsub' x (hsub x hx),
          fun q₂ l₂ j₂ rest₂ h2 => ReqVal.RowKey.item hx (hrow q₂ l₂ j₂ rest₂ h2)⟩

/-- A path that the request makes or may yet make, among those of an amount, is read. -/
theorem PathsReadW.read_of {c : Ctx} {M : Memo} {w : Outcome} {qs : List Key} {os : List Outcome}
    {rj : List Place} (h : PathsReadW c M w qs os rj) {q : Key} (hq : q ∈ qs)
    (hok : c.PathMade q ∨ c.PathPending q) :
    ∃ o r, PathRead c M q o r ∧ ∀ x ∈ r, x ∈ rj := by
  revert hq hok
  induction h with
  | nil => intro hq; simp at hq
  | read _ hp _ ih =>
    intro hq hok
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, _, hp, fun x hx => List.mem_append_left _ hx⟩
    · obtain ⟨o, r, h1, h2⟩ := ih hq hok
      exact ⟨o, r, h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩
  | wrong hw _ ih =>
    intro hq hok
    rcases List.mem_cons.mp hq with rfl | hq
    · exact absurd hok hw
    · exact ih hq hok

/-- A place reached from a place of the answer in the answer world of `c`, related to one reached
from it in the world of the requests that widen `c`. -/
theorem reach_sim {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {π ρ : Place}
    (hr : Reaches (c.answerWorld A L) π ρ) {Φ : Frame}
    {e : Expr} (hρ : ρ = ⟨Φ, e⟩) :
    ∃ Ψ, FRel (c.widening A L) Φ Ψ ∧ Reaches (c.widening A L) π ⟨Ψ, e⟩ := by
  subst hρ
  obtain ⟨ρ₂, hρ₂, hreach₂⟩ :=
    sim_reaches_answer hS hS (Widens.refl hS).1 hr (PRel.refl _ π)
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ₂
  exact ⟨Ψ, hΦ, hreach₂⟩

/-- A reached `given` that no argument binds and whose key has no position `0` consults its key, a
key of the reach. -/
theorem reach_key {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {π ρ : Place}
    (hr : Reaches (c.answerWorld A L) π ρ) {Φ : Frame}
    {l : Nat} {fb : Option Expr} (hρ : ρ = ⟨Φ, .given l fb⟩) (harg : Φ.instance.argument l = none)
    (h0 : Segment.position 0 ∉ Φ.keyOf l) : Reach c A L π (Φ.keyOf l) := by
  obtain ⟨Ψ, hΦ, hreach₂⟩ := reach_sim hS hr hρ
  exact ⟨_, Ψ.keyOf l, hreach₂,
    ⟨Ψ, l, fb, rfl, (IRel.argument_none (FRel.instance hΦ) l).mp harg, Or.inl rfl⟩,
    Key.Gen.matches (FRel.keyOf hΦ l) (Key.matches_self h0)⟩

/-- A row key with no position `0`, through at most `L.rows` rows, of a value of its shape that a
widening supplies to a reached `given` whose key has no position `0` is a key of the reach. -/
theorem reach_row {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {π ρ : Place}
    (hr : Reaches (c.answerWorld A L) π ρ) {Φ : Frame}
    {l : Nat} {fb : Option Expr} (hρ : ρ = ⟨Φ, .given l fb⟩) (harg : Φ.instance.argument l = none)
    (h0 : Segment.position 0 ∉ Φ.keyOf l) (hW : Widens c c') {rv : ReqVal} {D : Definition}
    {m : MemberDecl} (hrv : c'.req (Φ.keyOf l) = some rv)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hsh : Shape c' Φ.instance.definition l m.ty rv) {k : Key} (hrk : ReqVal.RowKey rv k)
    (hk0 : Segment.position 0 ∉ k) (hkr : Key.rows k ≤ L.rows) : Reach c A L π k := by
  obtain ⟨Ψ, hΦ, hreach₂⟩ := reach_sim hS hr hρ
  have hdef := IRel.definition (FRel.instance hΦ)
  refine ⟨_, k, hreach₂, ⟨Ψ, l, fb, rfl, (IRel.argument_none (FRel.instance hΦ) l).mp harg,
    Or.inr ⟨c', Φ.keyOf l, rv, D, m, hW, Key.Gen.matches (FRel.keyOf hΦ l) (Key.matches_self h0),
      hrv, ?_, hm, ?_, hrk, hkr⟩⟩, Key.matches_self hk0⟩
  · rw [hdef]; exact hD
  · rw [hdef]; exact hsh

/-- A `given` with no fallback that no argument binds, pending from a place of the answer in the
answer world of `c`, whose key matches a key that `c` does not supply, gives that key to `needed`. -/
theorem needed_of_pending {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {π : Place}
    {Φ : Frame} {l : Nat}
    (hp : Pending (c.answerWorld A L) π ⟨Φ, .given l none⟩) (harg : Φ.instance.argument l = none)
    {k : Key} (hm : Key.Matches (Φ.keyOf l) k) (hk : c.req k = none) : Needed c A L π k := by
  obtain ⟨ρ₂, hρ, hpend₂⟩ := sim_pending_answer hS hS (Widens.refl hS).1 hp (PRel.refl _ π)
  obtain ⟨Ψ, rfl, hΦ⟩ := QuerySim.prel_mk hρ
  exact ⟨Ψ, l, hpend₂, (IRel.argument_none (FRel.instance hΦ) l).mp harg,
    Key.Gen.matches (FRel.keyOf hΦ l) hm, hk⟩

/-- The key of a `given` of an entry of an answer has no position `0`. -/
theorem entry_key_no_zero {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) {e₀ : Entry} (he : e₀ ∈ es)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (hρ : e₀.place = ⟨Φ, .given l fb⟩) :
    Segment.position 0 ∉ Φ.keyOf l := by
  have := entry_path hS hT.1 hT.placedIn he
  rw [hρ] at this
  exact Frame.keyOf_no_zero this

section

variable {c τ : Ctx} {A : Annotations} {L : Limits} {π : Place}

/-- A key of the reach that `c` does not supply, and that no extension may add, `τ` does not supply
either. -/
theorem tau_none (hS : Setup c A L) (hSτ : Setup τ A L) (hp : τ.prog = c.prog)
    (ha : τ.ann = c.ann) (H : ∀ k, Needed c A L π k ∨ Known c A L π k → τ.req k = c.req k)
    {k : Key} (hr : Segment.position 0 ∉ k → Key.rows k ≤ L.rows → Reach c A L π k) (hc : c.req k = none) (hN : ¬ NK c k) :
    τ.req k = none := by
  by_contra hne
  have h0 := QuerySimGiven.no_zero_of_req ⟨_, hSτ.intake⟩ hne
  have hk := hSτ.intake.1 k hne
  rw [Ctx.evidence_eq hp ha, hp] at hk
  have := H k (Or.inr ⟨hr h0 (Ctx.Intake.rows_le_of_req hSτ.intake hne),
    Or.inr (keyOfFallback_of_keyOf hS hk hN)⟩)
  rw [hc] at this
  exact hne this

/-- On the reach, `τ` agrees with `mix c τ`. -/
theorem mix_agree (hS : Setup c A L) (hSτ : Setup τ A L) (hp : τ.prog = c.prog)
    (ha : τ.ann = c.ann) (H : ∀ k, Needed c A L π k ∨ Known c A L π k → τ.req k = c.req k)
    {k : Key} (hr : Segment.position 0 ∉ k → Key.rows k ≤ L.rows → Reach c A L π k) : τ.req k = mix c τ k := by
  by_cases hc : c.req k = none
  · by_cases hN : NK c k
    · simp [mix, hc, hN]
    · simp only [mix, hc, hN, ne_eq, not_true_eq_false, ite_false]
      exact tau_none hS hSτ hp ha H hr hc hN
  · simp only [mix, hc, ne_eq, not_false_eq_true, ite_true]
    exact H k (Or.inr ⟨hr (QuerySimGiven.no_zero_of_req ⟨_, hS.intake⟩ hc)
      (Ctx.Intake.rows_le_of_req hS.intake hc), Or.inl hc⟩)

/-- `mix c τ` widens `c`. -/
theorem widens_mix (hS : Setup c A L) (hSτ : Setup τ A L) (hp : τ.prog = c.prog)
    (ha : τ.ann = c.ann) : Widens c (c.withReq (mix c τ)) := by
  refine ⟨⟨rfl, rfl, rfl, fun k v h => mix_ext h, ?_⟩, ?_⟩
  · intro k hk hk'
    obtain ⟨p, l, d, D, m, h1, h2, h3, h4, h5, -⟩ := (mix_new' hk hk').1
    exact ⟨p, l, d, D, m, h1, h2, h3, h4, h5⟩
  · intro k hk
    by_cases hc : c.req k = none
    · have := hSτ.intake.1 k (mix_new' hc hk).2
      rw [Ctx.evidence_eq hp ha, hp] at this
      exact this
    · exact hS.intake.1 k hc

/-- A row key of the value that `c` supplies to a pending place, of a list without a fallback that
`c` does not supply, `τ` does not supply either: the first row on its path that `c` does not make is
read, as `present`, at a pending `given` whose key is `needed`. -/
theorem row_none {es : List Entry} (hS : Setup c A L) (hSτ : Setup τ A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (hp : τ.prog = c.prog) (ha : τ.ann = c.ann)
    (H : ∀ k, Needed c A L π k ∨ Known c A L π k → τ.req k = c.req k) {i : Nat} {e₀ : Entry}
    (he₀ : es[i]? = some e₀)
    (hreach : Reaches (c.answerWorld A L) π e₀.place)
    (hpend : Pending (c.answerWorld A L) π e₀.place) (hP : e₀.outcome.HasPresent) {Φ : Frame} {l : Nat}
    {fb : Option Expr} (hρ : e₀.place = ⟨Φ, .given l fb⟩) (harg : Φ.instance.argument l = none)
    {rv : ReqVal} (hrv : c.req (Φ.instance.path ++ [.label l]) = some rv) {k : Key}
    (hrk : ReqVal.RowKey rv k) (hck : c.req k = none) (hN : NK c k) : τ.req k = none := by
  by_contra hτk
  have hsound := answer_sound hS hT
  have hk0 : Segment.position 0 ∉ k := QuerySimGiven.no_zero_of_req ⟨_, hSτ.intake⟩ hτk
  have hK0 : Segment.position 0 ∉ Φ.keyOf l :=
    entry_key_no_zero hS hT (List.mem_of_getElem? he₀) hρ
  have hstep := hT.1.2 i e₀ he₀
  rw [hρ] at hstep
  generalize hrs : e₀.reads = rs at hstep
  generalize ho : e₀.outcome = o at hstep
  cases hstep with
  | givenBound hb _ =>
    rw [harg] at hb
    cases hb
  | givenFallback _ hr _ =>
    rw [hrv] at hr
    cases hr
  | givenPresent _ hr =>
    rw [hrv] at hr
    cases hr
  | @givenSupplied _ _ _ D m rv' _ _ _ hD' hm' hr hrd =>
    obtain rfl : rv = rv' := Option.some.inj (hrv.symm.trans hr)
    by_cases hsh : Shape c Φ.instance.definition l m.ty rv
    · obtain ⟨fs, f, w, os, rj, q, l', jj, rest, hf, hkq, hfq, hpw, hsub, hrow⟩ :=
        readsSup_path hrk hrd hsh
      obtain ⟨pN, lN, dN, DN, mN, hkN, hsN, hDN, hmN, hgN, hsealN⟩ := hN
      obtain ⟨rfl, hl⟩ := List.append_inj' (hkq.symm.trans hkN) (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
      subst hl
      have hck' : c.req (q ++ [.label l']) = none := hkq ▸ hck
      have hreachRow : ∀ q₂ l₂ j₂ rest₂, f.1 = q₂ ++ [.label l₂, .position j₂] ++ rest₂ →
          Segment.position 0 ∉ q₂ ++ [.label l₂] → Key.rows (q₂ ++ [.label l₂]) ≤ L.rows →
          Reach c A L π (q₂ ++ [.label l₂]) :=
        fun q₂ l₂ j₂ rest₂ h2 =>
          reach_row hS hreach hρ harg hK0 (Widens.refl hS) hrv hD' hm' hsh
            (hrow q₂ l₂ j₂ rest₂ h2)
      have hσq : (c.withReq (mix c τ)).PathMade q := by
        intro q₂ l₂ j₂ rest₂ hq₂
        obtain ⟨n, hn, hj⟩ := hSτ.intake.2.1 k q₂ l₂ j₂ (rest₂ ++ [.label l']) hτk
          (by rw [hkq, hq₂]; simp)
        refine ⟨n, ?_, hj⟩
        have := mix_agree hS hSτ hp ha H
          (hreachRow q₂ l₂ j₂ (rest₂ ++ [.label l', .position jj] ++ rest) (by rw [hfq, hq₂]; simp))
        show mix c τ _ = _
        rw [← this]
        exact hn
      have hpp : c.PathPending f.1 := by
        rcases pathMade_ext (fun _ _ h => mix_ext h) mix_new hσq with hm |
            ⟨q1, l1, j1, rest1, d1, D1, m1, hq1, hm1, hr1, hs1, hD1, hmm1, hg1, hseal1⟩
        · exact ⟨q, l', jj, rest, dN, DN, mN, hfq, hm, hck', hsN, hDN, hmN, hgN, hsealN⟩
        · exact ⟨q1, l1, j1, rest1 ++ ([.label l', .position jj] ++ rest), d1, D1, m1,
            by rw [hfq, hq1]; simp, hm1, hr1, hs1, hD1, hmm1, hg1, hseal1⟩
      obtain ⟨of, rf, hpr, hrf⟩ :=
        PathsReadW.read_of hpw (List.mem_map_of_mem (f := (·.1)) hf) (Or.inr hpp)
      cases hpr with
      | inst _ hmade =>
        obtain ⟨n, hn, -⟩ := hmade q l' jj rest hfq
        rw [hck'] at hn
        cases hn
      | @missing p i' _ l2 j2 D2 m2 rs2 hi hmade _ _ hg2 hb2 hr2 hq2 hM2 =>
        have hin : (⟨i'.frame l2, m2.expr⟩ : Place) ∈ e₀.reads := by
          rw [hrs]
          exact hsub _ (hrf _ (List.mem_append_right _ (List.mem_singleton_self _)))
        obtain ⟨kk, b, hkk, hb, hbp, hbo⟩ := Memo.ofEntries_take hM2
        have hmbp : MayBePresent (c.answerWorld A L) ⟨i'.frame l2, m2.expr⟩ := by
          refine ⟨b.outcome, hbp ▸ (hsound kk b hb).1, ?_⟩
          rw [hbo]
          simp [Outcome.HasPresent, Ctx.raise, Outcome.sources]
        have hpend' := Pending.read hpend ((hsound i e₀ he₀).2 _ hin) hmbp
        rw [hg2] at hpend'
        have hneed : Needed c A L π (p ++ [.label l2]) :=
          needed_of_pending hS hpend' hb2 (by
            have hpath := InstanceAt.path hi
            have hz : Segment.position 0 ∉ p ++ [.label l2] := by
              simpa using QuerySimGiven.InstanceAt.no_zero hi
            show Key.Matches (i'.path ++ [.label l2]) _
            rw [hpath]
            exact Key.matches_self hz) hr2
        have hτp := H _ (Or.inl hneed)
        rw [hr2] at hτp
        rcases split3 (hq2.symm.trans hfq) with ⟨rfl, rfl⟩ | ⟨mid, hmid⟩ | ⟨mid, hmid⟩
        · exact hτk (by rw [hkq]; exact hτp)
        · obtain ⟨n, hn, -⟩ := hSτ.intake.2.1 k p l2 j2 (mid ++ [.label l']) hτk
            (by rw [hkq, hmid]; simp)
          rw [hτp] at hn
          cases hn
        · obtain ⟨n, hn, -⟩ := hmade q l' jj mid hmid
          rw [hck'] at hn
          cases hn
    · have := ReadsSup.eq_raise_of_not_shape hrd hsh
      rw [ho, this] at hP
      simp [Outcome.HasPresent, Ctx.raise, Outcome.sources] at hP

/-- The places that the answer for `π` reaches through decided or pending places have the same
outcome in both answers. -/
theorem core {es esτ : List Entry} (hS : Setup c A L) (hSτ : Setup τ A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (hTτ : TotalLaw τ (τ.prog.bound A L.rows) esτ)
    (hp : τ.prog = c.prog) (hδ : τ.δ = c.δ) (ha : τ.ann = c.ann)
    (H : ∀ k, Needed c A L π k ∨ Known c A L π k → τ.req k = c.req k) :
    ∀ (i : Nat) (e₀ : Entry), es[i]? = some e₀ → Reaches (c.answerWorld A L) π e₀.place →
      (¬ e₀.outcome.HasPresent ∨ Pending (c.answerWorld A L) π e₀.place) →
      ∀ eτ ∈ esτ, eτ.place = e₀.place → eτ.outcome = e₀.outcome := by
  have hsound := answer_sound hS hT
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e₀ he₀ hreach hgood eτ heτ hpl
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp heτ
    have hstep := hT.1.2 i e₀ he₀
    have hstepτ := hTτ.1.2 j eτ hj
    rw [hpl] at hstepτ
    let M3 : Memo := fun r => if r ∈ e₀.reads then Memo.ofEntries (es.take i) r else none
    have hs3 : Step c M3 e₀.place e₀.reads e₀.outcome :=
      Step.congr hstep (fun r hr => by simp [M3, hr])
    have hrd : ∀ r a o', M3 r = some a → Memo.ofEntries (esτ.take j) r = some o' →
        (a.AllFinal ∨ Pending (c.answerWorld A L) π e₀.place) → o' = a := by
      intro r a o' h3 hτ hor
      have hin : r ∈ e₀.reads := by
        by_contra hn
        simp [M3, hn] at h3
      have hM' : Memo.ofEntries (es.take i) r = some a := by simpa [M3, hin] using h3
      obtain ⟨k, b, hk, hb, hbp, hbo⟩ := Memo.ofEntries_take hM'
      obtain ⟨k', b', -, hb', hbp', hbo'⟩ := Memo.ofEntries_take hτ
      subst hbo hbo'
      have hgood' : ¬ b.outcome.HasPresent ∨ Pending (c.answerWorld A L) π b.place := by
        by_cases hf : b.outcome.AllFinal
        · exact Or.inl fun h => (Outcome.hasPresent_iff_not_allFinal _).mp h hf
        · rcases hor with hf' | hpend
          · exact absurd hf' hf
          · right
            rw [hbp]
            refine Pending.read hpend ((hsound i e₀ he₀).2 r hin) ⟨b.outcome, hbp ▸ (hsound k b hb).1, ?_⟩
            exact (Outcome.hasPresent_iff_not_allFinal _).mpr hf
      exact ih k hk b hb (by rw [hbp]; exact .read hreach ((hsound i e₀ he₀).2 r hin)) hgood' b'
        (List.mem_of_getElem? hb') (hbp'.trans hbp.symm)
    by_cases hP : e₀.outcome.HasPresent
    · have hpend : Pending (c.answerWorld A L) π e₀.place := hgood.resolve_left (not_not.mpr hP)
      have hA : M3.Agree (Memo.ofEntries (esτ.take j)) := fun r a o' h3 hτ =>
        (hrd r a o' h3 hτ (Or.inr hpend)).symm
      refine ((Step.agree hp hδ ha hA hs3 hstepτ ?_).2).symm
      intro Φ l fb hρ harg
      have hK0 := entry_key_no_zero hS hT (List.mem_of_getElem? he₀) hρ
      have hrkg : Reach c A L π (Φ.instance.path ++ [.label l]) :=
        reach_key hS hreach hρ harg hK0
      refine ⟨?_, ?_⟩
      · cases hc : c.req (Φ.instance.path ++ [.label l]) with
        | some v =>
          have := H _ (Or.inr ⟨hrkg, Or.inl (by rw [hc]; simp)⟩)
          rwa [hc] at this
        | none =>
          by_cases hN : NK c (Φ.instance.path ++ [.label l])
          · cases fb with
            | some x => exact absurd hN (not_nk_of_fallback hS hT (List.mem_of_getElem? he₀) hρ)
            | none =>
              have := H (Φ.instance.path ++ [.label l])
                (Or.inl (needed_of_pending hS (hρ ▸ hpend) harg (Key.matches_self hK0) hc))
              rwa [hc] at this
          · exact tau_none hS hSτ hp ha H (fun _ _ => hrkg) hc hN
      · intro rv k D m hrv hD hm hsh hrk
        have hrk' : Segment.position 0 ∉ k → Key.rows k ≤ L.rows → Reach c A L π k :=
          reach_row hS hreach hρ harg hK0 (Widens.refl hS) hrv hD hm hsh hrk
        by_cases hck : c.req k = none
        · rw [hck]
          by_cases hN : NK c k
          · exact row_none hS hSτ hT hp ha H he₀ hreach hpend hP hρ harg hrv hrk hck hN
          · exact tau_none hS hSτ hp ha H hrk' hck hN
        · exact H k (Or.inr ⟨hrk' (QuerySimGiven.no_zero_of_req ⟨_, hS.intake⟩ hck)
            (Ctx.Intake.rows_le_of_req hS.intake hck), Or.inl hck⟩)
    · have hAF := Outcome.allFinal_of_not_hasPresent hP
      have hW := widens_mix hS hSτ hp ha
      have hτσ : Step (c.withReq (mix c τ)) (Memo.ofEntries (esτ.take j)) e₀.place eτ.reads
          eτ.outcome := by
        refine Step.ofAgree (r := τ.req) ?_ (by rw [Ctx.eq_withReq hp hδ ha] at hstepτ; exact hstepτ)
        intro Φ l fb hρ harg
        have hK0 := entry_key_no_zero hS hT (List.mem_of_getElem? he₀) hρ
        refine ⟨mix_agree hS hSτ hp ha H (fun _ _ => reach_key hS hreach hρ harg hK0), ?_⟩
        intro rv k D m hrv hD hm hsh hrk
        exact mix_agree hS hSτ hp ha H (reach_row hS hreach hρ harg hK0 hW hrv hD hm hsh hrk)
      have hR : M3.Rel (Memo.ofEntries (esτ.take j)) := by
        intro r a o' h3 hτ
        by_cases hf : a.AllFinal
        · rw [hrd r a o' h3 hτ (Or.inl hf)]
          exact Ob.refl _
        · refine Ob.triv ?_ hf
          intro v hv
          rw [hv] at hf
          exact hf (Outcome.allFinal_val v)
      have hg : ∀ Φ l x, e₀.place = ⟨Φ, .given l (some x)⟩ →
          c.req (Φ.instance.path ++ [.label l]) = none →
          mix c τ (Φ.instance.path ++ [.label l]) = none := by
        intro Φ l x hρ hnone
        simp [mix, hnone, not_nk_of_fallback hS hT (List.mem_of_getElem? he₀) hρ]
      exact (Step.ob hR (fun _ _ h => mix_ext h) mix_new hg hs3 hτσ).2 hAF

end

end QueryIrrelevance

open QueryIrrelevance in
/-- **Irrelevance**: a request that agrees with `c` on `needed ∪ known` of a place gives it the same
outcome. -/
theorem irrelevance (c τ : Ctx) (A : Annotations) (L : Limits) (es esτ : List Entry) :
    Irrelevance c τ A L es esτ := by
  intro hS hSτ hT hTτ hp hδ ha e he eτ heτ hpl H
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  refine core hS hSτ hT hTτ hp hδ ha H i e hi .here ?_ eτ heτ
    hpl.symm
  by_cases hP : e.outcome.HasPresent
  · exact Or.inr (.here ⟨e.outcome, (answer_sound hS hT i e hi).1, hP⟩)
  · exact Or.inl hP

end Lemma.Ir
