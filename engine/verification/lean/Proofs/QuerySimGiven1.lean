module
public import Proofs.QuerySimBasic

/-! The keys that a `given` consults, followed from a source world into a target world: a key that the target generalizes is the key itself or holds the
position `0`, which no request supplies; the rows of a path that the source makes are made in the
target, or the path is pending there; a path pending in the source is pending in the target; and
so a member that the source may yet supply, or whose value may still change, may in the target. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimGiven

/-! ## Keys -/

/-- A key that the target may make of a key is the key itself, or holds the position `0`. -/
theorem gen_eq_or_zero {w : World} {κ κ' : Key} (h : Key.Gen w κ κ') :
    κ' = κ ∨ Segment.position 0 ∈ κ' := by
  induction h with
  | nil => exact Or.inl rfl
  | same _ ih =>
    rcases ih with rfl | h0
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_left _ h0)
  | row _ _ _ => exact Or.inr (by simp [rowPath])
  | elem _ _ _ _ => exact Or.inr (by simp)

/-- A request that a plan accepts supplies no key with the position `0`. -/
theorem req_none_of_zero {c : Ctx} (hI : c.Intake) {k : Key}
    (h : Segment.position 0 ∈ k) : c.req k = none := by
  by_contra hn
  exact Evidence.KeyOf.no_zero (hI.legal k hn) h

/-- A `given` that no argument binds consults its own key. -/
theorem consults_key {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hb : Φ.instance.argument l = none) (h0 : Segment.position 0 ∉ Φ.keyOf l) :
    w.Consults ⟨Φ, .given l fb⟩ (Φ.keyOf l) :=
  ⟨Φ, l, fb, rfl, hb, Or.inl (Lemma.Ir.QueryFinitePattern.finP_matches_self h0)⟩

/-- A `given` whose key is supplied consults the keys of the lists whose rows its value names. -/
theorem consults_row {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hb : Φ.instance.argument l = none) (h0 : Segment.position 0 ∉ Φ.keyOf l) {rv : ReqVal}
    (hr : w.ctx.req (Φ.keyOf l) = some rv) {K : Key} (hK : ReqVal.RowKey rv K) :
    w.Consults ⟨Φ, .given l fb⟩ K :=
  ⟨Φ, l, fb, rfl, hb, Or.inr ⟨Φ.keyOf l, rv, Lemma.Ir.QueryFinitePattern.finP_matches_self h0, hr, hK⟩⟩

/-- A unit that a value names gives the keys of the rows on its path. -/
theorem rowKey_of_names {rv : ReqVal} {f : Key × Nat × Nat × Int} (h : rv.Names f) {q rest : Key}
    {l j : Nat} (hq : f.1 = q ++ [.label l, .position j] ++ rest) :
    ReqVal.RowKey rv (q ++ [.label l]) := by
  induction h with
  | amount hf => exact .amount hf hq
  | rangeLo _ ih => exact .rangeLo (ih hq)
  | rangeHi _ ih => exact .rangeHi (ih hq)
  | item hx _ ih => exact .item hx (ih hq)

/-- The key of a `given` of a related frame is the key of the source, or is supplied by no
request of the target. -/
theorem req_target_none {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ₁ Φ₂ : Frame} {l : Nat}
    {fb : Option Expr} (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ₁, .given l fb⟩)
    (hb : Φ₁.instance.argument l = none) (hΦ : FRel w₂ Φ₁ Φ₂)
    (hr : w₁.ctx.req (Φ₁.keyOf l) = none) : w₂.ctx.req (Φ₂.keyOf l) = none := by
  rcases gen_eq_or_zero (FRel.keyOf hΦ l) with he | h0
  · rw [he]
    by_cases h0 : Segment.position 0 ∈ Φ₁.keyOf l
    · exact req_none_of_zero hW.intake₂ h0
    · rcases (hag.keys _ (consults_key (fb := fb) hb h0)).2 with heq | ⟨hn, -⟩
      · rw [← heq, hr]
      · exact hn
  · exact req_none_of_zero hW.intake₂ h0

/-! ## The rows of a path -/

/-- The two worlds agree on the keys of the lists whose rows a path passes through. -/
def RowAgree (w₁ w₂ : World) (O₁ O₂ : Key → Prop) (q : Key) : Prop :=
  ∀ q' l j rest, q = q' ++ [.label l, .position j] ++ rest →
    KeyAgree w₁ w₂ O₁ O₂ (q' ++ [.label l])

theorem rowAgree_prefix {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {q p x : Key} (h : RowAgree w₁ w₂ O₁ O₂ q) (hq : q = p ++ x) :
    RowAgree w₁ w₂ O₁ O₂ p := by
  intro q' l j r e
  exact h q' l j (r ++ x) (by rw [hq, e]; simp)

theorem pending_append {c : Ctx} {p : Key} (h : c.PathPending p) (x : Key) :
    c.PathPending (p ++ x) := by
  obtain ⟨q', l, j, r, d, D, m, e, hm, hr, hs, hD, hmm, hg, hns⟩ := h
  exact ⟨q', l, j, r ++ x, d, D, m, by rw [e]; simp, hm, hr, hs, hD, hmm, hg, hns⟩

/-- A path that the target makes, the source makes, with the same rows. -/
theorem made_back {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {q : Key} (hA : RowAgree w₁ w₂ O₁ O₂ q) (hm : w₂.ctx.PathMade q) :
    w₁.ctx.PathMade q ∧ ∀ q' l j rest, q = q' ++ [.label l, .position j] ++ rest →
      w₂.ctx.req (q' ++ [.label l]) = w₁.ctx.req (q' ++ [.label l]) := by
  have heq : ∀ q' l j rest, q = q' ++ [.label l, .position j] ++ rest →
      w₂.ctx.req (q' ++ [.label l]) = w₁.ctx.req (q' ++ [.label l]) := by
    intro q' l j rest e
    obtain ⟨n, hn, -⟩ := hm q' l j rest e
    rcases (hA q' l j rest e).2 with h | ⟨h, -⟩
    · exact h.symm
    · rw [hn] at h; cases h
  refine ⟨fun q' l j rest e => ?_, heq⟩
  rw [← heq q' l j rest e]
  exact hm q' l j rest e

/-- A path that the source makes is made in the target, or pending there: the first row whose list
the two requests give differently is a row of a list that the target may yet give. -/
theorem made_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hsup : ∃ k rv, w₂.ctx.req k = some rv)
    {q : Key} (hA : RowAgree w₁ w₂ O₁ O₂ q) (hm : w₁.ctx.PathMade q) :
    w₂.ctx.PathMade q ∨ w₂.ctx.PathPending q := by
  by_cases hall : ∀ q' l j rest, q = q' ++ [.label l, .position j] ++ rest →
      w₁.ctx.req (q' ++ [.label l]) = w₂.ctx.req (q' ++ [.label l])
  · left
    intro q' l j rest e
    rw [← hall q' l j rest e]
    exact hm q' l j rest e
  · right
    have hex : ∃ n, ∃ q' l j rest, q'.length = n ∧ q = q' ++ [.label l, .position j] ++ rest ∧
        w₁.ctx.req (q' ++ [.label l]) ≠ w₂.ctx.req (q' ++ [.label l]) := by
      push Not at hall
      obtain ⟨q', l, j, rest, e, hne⟩ := hall
      exact ⟨_, q', l, j, rest, rfl, e, hne⟩
    obtain ⟨q', l, j, rest, hlen, e, hne⟩ := Nat.find_spec hex
    have hmade : w₂.ctx.PathMade q' := by
      intro a l₂ j₂ r₂ e₂
      have e' : q = a ++ [.label l₂, .position j₂] ++ (r₂ ++ [.label l, .position j] ++ rest) := by
        rw [e, e₂]; simp
      have hlt : a.length < Nat.find hex := by
        rw [← hlen, e₂]; simp
      have heq : w₁.ctx.req (a ++ [.label l₂]) = w₂.ctx.req (a ++ [.label l₂]) := by
        by_contra hne'
        exact Nat.find_min hex hlt ⟨a, l₂, j₂, _, rfl, e', hne'⟩
      rw [← heq]
      exact hm a l₂ j₂ _ e'
    rcases (hA q' l j rest e).2 with heq | ⟨hn, ho⟩
    · exact absurd heq hne
    · obtain ⟨k₀, rv₀, hk₀⟩ := hsup
      obtain ⟨p, l', d, D, m, hk, hs, hD, hm', hexp⟩ := hW.pend₂ _ k₀ rv₀ ho hk₀
      obtain ⟨p₁, l₁, d₁, D₁, m₁, hk₁, -, -, -, -, -, hseal⟩ := (hW.open₂ _ ho).2
      obtain ⟨hp, hl⟩ := List.append_inj' hk (by simp)
      obtain ⟨hp₁, hl₁⟩ := List.append_inj' hk₁ (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl hl₁
      subst hp hl hp₁ hl₁
      exact ⟨q', l, j, rest, d, D, m, e, hmade, hn, hs, hD, hm', hexp, hseal⟩

/-- A path pending in the source is pending in the target. -/
theorem pending_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hsup : ∃ k rv, w₂.ctx.req k = some rv)
    {q : Key} (hA : RowAgree w₁ w₂ O₁ O₂ q) (hp : w₁.ctx.PathPending q) : w₂.ctx.PathPending q := by
  obtain ⟨q', l, j, rest, d, D, m, e, hm, hr, hs, hD, hmm, hg, hns⟩ := hp
  have hev : w₂.ctx.evidence = w₁.ctx.evidence := Ctx.evidence_eq hW.prog.symm hW.ann.symm
  have hA' : RowAgree w₁ w₂ O₁ O₂ q' :=
    rowAgree_prefix hA (x := [.label l, .position j] ++ rest) (by rw [e]; simp)
  rcases made_sim hW hsup hA' hm with hm₂ | hp₂
  · have hr₂ : w₂.ctx.req (q' ++ [.label l]) = none := by
      rcases (hA q' l j rest e).2 with heq | ⟨hn, -⟩
      · rw [← heq]; exact hr
      · exact hn
    refine ⟨q', l, j, rest, d, D, m, e, hm₂, hr₂, ?_, ?_, hmm, hg, ?_⟩
    · rw [hev]; exact hs
    · rw [← hW.prog]; exact hD
    · rw [hev]; exact hns
  · rw [e, List.append_assoc]
    exact pending_append hp₂ _

/-- With no path pending in the target, the source and the target make the same paths, and the
source has none pending. -/
theorem made_iff {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hsup : ∃ k rv, w₂.ctx.req k = some rv)
    {q : Key} (hA : RowAgree w₁ w₂ O₁ O₂ q) (hn : ¬ w₂.ctx.PathPending q) :
    (w₁.ctx.PathMade q ↔ w₂.ctx.PathMade q) ∧ ¬ w₁.ctx.PathPending q := by
  refine ⟨⟨fun hm => ?_, fun hm => (made_back hA hm).1⟩,
    fun hp => hn (pending_sim hW hsup hA hp)⟩
  rcases made_sim hW hsup hA hm with h | h
  · exact h
  · exact absurd h hn

end QuerySimGiven

open QuerySimGiven

/-! ## Members the target may yet supply -/

/-- The target may yet supply the member of a related frame whose key in the source frame matches
a key that the target may yet supply. -/
theorem SimWorlds.supplies {w₁ w₂ : World} {O₁ O₂ : Key → Prop} (hW : SimWorlds w₁ w₂ O₁ O₂)
    {Φ₁ Φ₂ : Frame} {l : Nat} {fb : Option Expr}
    (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ₁, .given l fb⟩) (hb : Φ₁.instance.argument l = none)
    (hΦ : FRel w₂ Φ₁ Φ₂) {K : Key} (hm : Key.Matches (Φ₁.keyOf l) K) (ho : O₂ K) :
    w₂.Supplies Φ₂ l :=
  hW.sup₂ hΦ hag.sited ((IRel.argument_none (FRel.instance hΦ) l).mp hb) hm ho

theorem World.Supplies.sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop} (hW : SimWorlds w₁ w₂ O₁ O₂)
    {Φ₁ Φ₂ : Frame} {l : Nat}
    {fb : Option Expr} (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ₁, .given l fb⟩)
    (hb : Φ₁.instance.argument l = none) (hΦ : FRel w₂ Φ₁ Φ₂) (h : w₁.Supplies Φ₁ l) :
    w₂.Supplies Φ₂ l := by
  obtain ⟨k, hk, ho⟩ := hW.sup₁ _ _ h
  have hK := hag.keys k ⟨Φ₁, l, fb, rfl, hb, Or.inl hk⟩
  exact hW.supplies hag hb hΦ hk (hK.1 ho)

theorem World.Unsettled.sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ₁ Φ₂ : Frame} {l : Nat}
    {fb : Option Expr} {T : Ty} (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ₁, .given l fb⟩)
    (hb : Φ₁.instance.argument l = none) (hΦ : FRel w₂ Φ₁ Φ₂) (h : w₁.Unsettled Φ₁ l T) :
    w₂.Unsettled Φ₂ l T := by
  rcases h with hs | ⟨rv, f, hr, hsh, hf, hp⟩
  · exact Or.inl (World.Supplies.sim hW hag hb hΦ hs)
  · have h0 : Segment.position 0 ∉ Φ₁.keyOf l := no_zero_of_req hW.intake₁ (by rw [hr]; simp)
    rcases (hag.keys _ (consults_key (fb := fb) hb h0)).2 with heq | ⟨_, ho⟩
    · have hr₂ : w₂.ctx.req (Φ₁.keyOf l) = some rv := by rw [← heq, hr]
      have hK2 : Φ₂.keyOf l = Φ₁.keyOf l :=
        Key.Gen.eq_of_req (rest := []) hW.intake₂ (FRel.keyOf hΦ l) (by simp [hr₂])
      have hA : RowAgree w₁ w₂ O₁ O₂ f.1 := fun q' l' j rest e =>
        hag.keys _ (consults_row (fb := fb) hb h0 hr (rowKey_of_names hf e))
      refine Or.inr ⟨rv, f, by rw [hK2]; exact hr₂, ?_, hf,
        pending_sim hW ⟨_, _, hr₂⟩ hA hp⟩
      rw [IRel.definition (FRel.instance hΦ)]
      exact Shape.congr hW.prog hW.ann hsh
    · exact Or.inl (hW.supplies hag hb hΦ (Lemma.Ir.QueryFinitePattern.finP_matches_self h0) ho)

end Lemma.Ir
