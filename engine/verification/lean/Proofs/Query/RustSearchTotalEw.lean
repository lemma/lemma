module

public import Proofs.Query.RustLists1EwAbs

/-! Part C7a of goal 5 (`SearchTotal` with fixed entries): the search of `elementwise`
(`astep/lists.rs`), in the mode `values` at the place of the operator (`filter`, `sort`, `sum`,
`product`: `EwX`) with the one fixed entry of its list (`ewF`), has a step at every node of its tree.

The memo of a node is the list's value followed by witnesses of places of `ps`. Its extension
(`extend`) is total and typed: the list is a value the list place may have and no rigid value, so
it is typed (`outAll_of_not_rigid`); the witnesses of a mode other than `cond` are typed
(`memoTyW_witnesses_of_ne_cond`). The step is that of progress (`stepG_iter`, `stepG_fold`) over what
the typed total memo gives it (`worldReads`), and its outcome is of bounded dimension (`step_dim`). -/

@[expose] public section

namespace Lemma.Link.QuerySearch

open Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS
open Classical

variable {w : World} {A : Annotations} {LL : Limits}

/-- The memo of a node with the fixed entry of a list: the list's value at its place, else the
witnesses taken. -/
theorem node_ewF {fs : List LFrame} {ρ' : Place} {v : Value} {ρ : Place} {y : Outcome}
    (h : Memo.ofEntries (nodeEntries (ewF ρ' v) fs) ρ = some y) :
    (ρ = ρ' ∧ y = .val v) ∨ Memo.ofEntries (fs.filterMap chosenE) ρ = some y := by
  by_cases hρ : ρ' = ρ
  · subst hρ
    have hF : Memo.ofEntries (ewF ρ' v) ρ' = some (.val v) := by simp [ofEntries_ewF]
    have := ofEntries_append_some (new := fs.filterMap chosenE) hF
    rw [show nodeEntries (ewF ρ' v) fs = ewF ρ' v ++ fs.filterMap chosenE from rfl, this] at h
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  · have hF : Memo.ofEntries (ewF ρ' v) ρ = none := by simp [ofEntries_ewF, hρ]
    exact Or.inr (ofEntries_append_none hF h)

/-- The suffix of the memo consists of witnesses even with a fixed prefix. -/
theorem ew_witnesses {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode}
    {π : Place} {F : List Entry} {fs : List LFrame} (hr : Reach (SKF c R ps m π F) fs) :
    WitMemo c R m ps (Memo.ofEntries (fs.filterMap chosenE)) ∧
    ∀ ρ y, Memo.ofEntries (fs.filterMap chosenE) ρ = some y → ρ ∈ ps := by
  set N0 := Memo.ofEntries (fs.filterMap chosenE) with hN0
  have hfr := reachFrom_frames hr
  have hW0 : WitMemo c R m ps N0 := fun ρ _ y hy => by
    obtain ⟨f, hf, rfl, hfx⟩ := ofEntries_chosen hy
    rw [← (hfr f hf).2.1]
    exact List.mem_of_getElem? hfx
  have hdom0 : ∀ ρ y, N0 ρ = some y → ρ ∈ ps := fun ρ y hy => by
    obtain ⟨f, hf, rfl, -⟩ := ofEntries_chosen hy
    exact (hfr f hf).1
  exact ⟨hW0,hdom0⟩

/-- The list itself and every chosen element are typed in the original memo. -/
theorem ew_typed (H : Hyp w A LL) {R : Place → ARec} {ps : List Place} {m : Mode}
    (hm : m ≠ .cond) {π ρ : Place} {v : Value} {ts : List Thunk}
    (hmay : MayOut w ρ (.val v)) (hv : v.asList? = some ts)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    {fs : List LFrame} (hr : Reach (SKF w.ctx R ps m π (ewF ρ v)) fs) :
    ∀ r u, Memo.ofEntries (nodeEntries (ewF ρ v) fs) r = some (.val u) → OutAll w A r u := by
  obtain ⟨hW0,hdom0⟩ := ew_witnesses hr
  intro r u hu
  rcases node_ewF hu with ⟨rfl, hvu⟩ | h0
  · cases hvu
    exact outAll_of_not_rigid H hmay (not_rigid_of_asList hv)
  · exact memoTyW_witnesses_of_ne_cond H w.ctx hm hW0 hdom0 hA hg r u h0

/-- **`SearchTotal` of the search of `elementwise`**: at every node of the tree of the search in a
mode other than `cond` (`values` in `elementwise`) at an operator of `EwX`, with the fixed entry of
its list `v`, a value the list place may have, the extension of the memo has a step of the operator,
of bounded dimension. The records are exact at the places of `ps` (`hA`), which are good (`hg`), and
the place of the operator is good (`hgπ`). -/
theorem searchTotal_ew (H : Hyp w A LL) {R : Place → ARec} {ps : List Place} {m : Mode}
    (hm : m ≠ .cond) {Φ : Ir.Frame} {x l e : Expr} {v : Value} {ts : List Thunk} (hX : EwX x l e)
    (hmay : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A ⟨Φ, x⟩) :
    SearchTotal w.ctx ⟨Φ, x⟩ (kindOf w.ctx R ps m (stepRes w.ctx ⟨Φ, x⟩) (ewF ⟨Φ, l⟩ v))
      (ewF ⟨Φ, l⟩ v) := by
  intro fs hr
  set N := Memo.ofEntries (nodeEntries (ewF ⟨Φ, l⟩ v) fs) with hN
  set N0 := Memo.ofEntries (fs.filterMap chosenE) with hN0
  obtain ⟨hW0,hdom0⟩ := ew_witnesses hr
  -- the place of the operator, and its list typed as a list
  obtain ⟨d, Γ, ns, a, hP⟩ := Family.good_placeTyW hgπ
  have hs : ¬ x.IsSizeOf := by rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [Expr.IsSizeOf]
  have hb : x.bodyOp? = some (l, e) := by rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rfl
  obtain ⟨T0, hT0⟩ := typedP_of H hP hs
  obtain ⟨E0, T1, hlT, -⟩ := bodyOp_typed hT0 hb
  have hlnum : ∀ q, l ≠ .number q := by
    rintro q rfl
    obtain ⟨T', hsub, hP'⟩ := Typed.principal hlT
    cases hP'
    obtain ⟨E', hE'⟩ := Family.sub_elem hsub
    cases hE'
  -- the memo of the node is typed and gives literals their numbers
  have hty := ew_typed H hm hmay hv hA hg hr
  have hM : MemoTyW w.ctx.prog A (extend w.ctx N) :=
    memoTyW_of_outAll fun ρ u hu => extend_typed (Q := fun _ => True) H
      (fun ρ u hu _ => hty ρ u hu) ρ u hu trivial
  have hlit0 : LitMemo N0 := litMemo_witnesses w.ctx hW0 hdom0 hA
  have hlit : LitMemo (extend w.ctx N) := by
    intro Φ' q o ho
    rcases extend_cases w.ctx N ho with h' | ⟨-, rfl⟩
    · rcases node_ewF h' with ⟨hρ, -⟩ | h0
      · cases hρ
        exact absurd rfl (hlnum q)
      · exact hlit0 Φ' q o h0
    · exact fill_lit w.ctx Φ' q
  -- the step of the operator over the extension
  have G := worldReads H (extend_total w.ctx N) hM
    (fun _ _ he => by rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases he)
    (fun _ he => by rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases he) hP hs
  obtain ⟨rs, o, hst, -⟩ : ∃ rs o, Step w.ctx (extend w.ctx N) ⟨Φ, x⟩ rs o ∧ ∀ r ∈ rs, True := by
    rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
    · exact stepG_iter G trivial
    · exact stepG_iter G trivial
    · exact stepG_fold G trivial
    · exact stepG_fold G trivial
  exact ⟨extend w.ctx N, rs, o, fun y u hy => extend_of w.ctx hy, hst,
    step_dim H hM hlit hst (ewX_notElement hX) hP hs⟩

end Lemma.Link.QuerySearch
