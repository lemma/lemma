module

public import Proofs.Query.RustSearchNode
public import Proofs.Machine.PrefixStep
public import Proofs.Explains
public import Proofs.Defined

/-! The done leaves of the tree of `search` are the steps over memos of
witnesses (`WitOut`, `WitRead`).

The tree is `kindOf c R ps m (stepRes c π) []`: at a node, `stepRes` takes a step of the rule over
some extension of the memo of the node and gives done when the memo has every place it reads, else
the first place it reads that the memo has not.

- `need_det`: two steps of one place over two extensions of a memo `E` have the same first read
  missing in `E`, and when there is none, the same reads and outcome. This is `Step.div` (the rule is
  a decision tree on the outcomes it reads): where the two reads part, the memos differ, so `E` has
  no outcome there. So `stepRes` does not depend on the step it chooses (`stepRes_of`).
- A done leaf is a step over the memo of its node, a memo of witnesses of places
  of `ps`, with every place read in the memo.
- A step over a memo of witnesses is a done leaf, when every node of the tree
  has a step (`SearchTotal`) and no leaf misses a place (the `Ok` of `search`): the walk follows the
  witnesses of the memo down the tree.
- `leaves_witOutF`, `leaves_witReadF` (in `Proofs/Query/RustSearchLeavesF.lean`): with records `R`
  exact at the places of `ps`, the done outcomes and their reads are `WitOutF` and `WitReadF`. -/

@[expose] public section

namespace Lemma.Link.QuerySearch

open Lemma.Ir Lemma.Ir.AbsStep
open Classical

/-! ## The first place missing -/

theorem firstMissing_append (M : Memo) (b : List Place) : ∀ (a : List Place),
    firstMissing M (a ++ b) = (firstMissing M a).or (firstMissing M b)
  | [] => by simp [firstMissing]
  | r :: a => by
    simp only [List.cons_append, firstMissing]
    by_cases hr : M r = none
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      exact firstMissing_append M b a

theorem firstMissing_some {M : Memo} {q : Place} : ∀ {rs : List Place},
    firstMissing M rs = some q → q ∈ rs ∧ M q = none
  | [], h => by simp [firstMissing] at h
  | r :: rs, h => by
    simp only [firstMissing] at h
    by_cases hr : M r = none
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, hr⟩
    · simp only [hr, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := firstMissing_some h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-! ## The need is the same over every extension -/

/-- **Need determinism**: two steps of one place over two extensions of `E` have the same first read
that `E` has no outcome of; when there is none, they read the same places and give the same
outcome. -/
theorem need_det {c : Ctx} {E M1 M2 : Memo} (h1E : ∀ x v, E x = some v → M1 x = some v)
    (h2E : ∀ x v, E x = some v → M2 x = some v) {π : Place} {rs1 rs2 : List Place}
    {o1 o2 : Outcome} (h1 : Step c M1 π rs1 o1) (h2 : Step c M2 π rs2 o2) :
    firstMissing E rs1 = firstMissing E rs2 ∧ (firstMissing E rs1 = none → rs1 = rs2 ∧ o1 = o2) := by
  rcases Step.div h1 h2 with heq | ⟨w, a, b, ha, hb, x, hx, hne⟩
  · subst heq
    refine ⟨rfl, fun hn => ⟨rfl, ?_⟩⟩
    have hall := firstMissing_none_iff.mp hn
    have hon : M2.EqOn M1 rs1 := by
      intro r hr
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
      rw [h1E r v hv, h2E r v hv]
    exact (Step.det (Memo.Agree.refl' M1) h1 (Step.congr h2 hon)).2
  · have hEx : E x = none := by
      by_contra hn
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hn
      exact hne (by rw [h1E x v hv, h2E x v hv])
    have hw : firstMissing E w ≠ none := fun h => firstMissing_none_iff.mp h x hx hEx
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hw
    rw [ha, hb, firstMissing_append, firstMissing_append, hq]
    exact ⟨rfl, fun h => by simp at h⟩

/-- **What `stepRes` gives**, from any step of an extension of the memo: done with its reads and
outcome when the memo has every place it reads, else the first place missing. -/
theorem stepRes_of {c : Ctx} {π : Place} {es : List Entry} {M : Memo} {rs : List Place}
    {o : Outcome} (hext : ExtOf es M) (hs : Step c M π rs o)
    (hex : ∃ M' rs' o', ExtOf es M' ∧ Step c M' π rs' o' ∧ o'.DimBounded) :
    (firstMissing (Memo.ofEntries es) rs = none → stepRes c π es = .done rs o) ∧
      ∀ q, firstMissing (Memo.ofEntries es) rs = some q → stepRes c π es = .need q := by
  have hex' : ∃ x : Memo × List Place × Outcome, ExtOf es x.1 ∧ Step c x.1 π x.2.1 x.2.2 ∧
      x.2.2.DimBounded := by
    obtain ⟨M', rs', o', h1, h2, h3⟩ := hex
    exact ⟨(M', rs', o'), h1, h2, h3⟩
  obtain ⟨hx1, hx2, -⟩ := Classical.choose_spec hex'
  have hS : stepRes c π es = match firstMissing (Memo.ofEntries es) (Classical.choose hex').2.1 with
      | none => .done (Classical.choose hex').2.1 (Classical.choose hex').2.2
      | some q => .need q := by
    simp only [stepRes, hex', ↓reduceDIte]
    rfl
  obtain ⟨hfm, hdone⟩ := need_det hx1 hext hx2 hs
  refine ⟨fun hn => ?_, fun q hq => ?_⟩
  · rw [← hfm] at hn
    obtain ⟨h1, h2⟩ := hdone hn
    rw [hS, hn, h1, h2]
  · rw [← hfm] at hq
    rw [hS, hq]

/-- **A done `stepRes`** is a step of an extension with every read in the memo, its outcome bounded. -/
theorem stepRes_done {c : Ctx} {π : Place} {es : List Entry} {rs : List Place} {o : Outcome}
    (h : stepRes c π es = .done rs o) :
    ∃ M', ExtOf es M' ∧ Step c M' π rs o ∧ o.DimBounded ∧
      firstMissing (Memo.ofEntries es) rs = none := by
  unfold stepRes at h
  split at h
  · rename_i hex
    obtain ⟨hx1, hx2, hx3⟩ := Classical.choose_spec hex
    split at h
    · rename_i hfm
      cases h
      exact ⟨_, hx1, hx2, hx3, hfm⟩
    · cases h
  · cases h

/-- **A need of `stepRes`** at a node with a step is the first missing read of a step of an
extension. -/
theorem stepRes_need {c : Ctx} {π : Place} {es : List Entry} {q : Place}
    (h : stepRes c π es = .need q)
    (hex : ∃ M' rs' o', ExtOf es M' ∧ Step c M' π rs' o' ∧ o'.DimBounded) :
    ∃ M' rs o, ExtOf es M' ∧ Step c M' π rs o ∧ firstMissing (Memo.ofEntries es) rs = some q := by
  obtain ⟨M', rs', o', h1, h2, h3⟩ := hex
  obtain ⟨hd, hn⟩ := stepRes_of h1 h2 ⟨M', rs', o', h1, h2, h3⟩
  refine ⟨M', rs', o', h1, h2, ?_⟩
  cases hfm : firstMissing (Memo.ofEntries es) rs' with
  | none => rw [hd hfm] at h; cases h
  | some q' => rw [hn q' hfm] at h; cases h; rfl

/-! ## The memo of a node -/

/-- An outcome of the memo of the chosen entries of frames is the witness taken by one of them. -/
theorem ofEntries_chosen {fs : List LFrame} {ρ : Place} {x : Outcome}
    (h : Memo.ofEntries (fs.filterMap chosenE) ρ = some x) :
    ∃ f ∈ fs, f.p = ρ ∧ f.ws[f.t]? = some x := by
  unfold Memo.ofEntries at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some he
  have hp : e.place = ρ := by simpa using List.find?_some he
  obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp hmem
  simp only [chosenE, Option.map_eq_some_iff] at hfe
  obtain ⟨o, ho, rfl⟩ := hfe
  exact ⟨f, hf, hp, ho⟩

/-- The memo of a child: the memo of the node and the witness taken. -/
theorem nodeEntries_snoc (fixedL : List Entry) (fs : List LFrame) {q : Place} {ws : List Outcome}
    {i : Nat} {x : Outcome} (hi : ws[i]? = some x) :
    nodeEntries fixedL (fs ++ [⟨q, ws, i⟩]) = nodeEntries fixedL fs ++ [⟨q, x, []⟩] := by
  simp [nodeEntries, List.filterMap_append, chosenE, hi]

theorem ofEntries_snoc_new {l : List Entry} {e : Entry} (h : Memo.ofEntries l e.place = none) :
    Memo.ofEntries (l ++ [e]) e.place = some e.outcome := by
  unfold Memo.ofEntries at h ⊢
  rw [Option.map_eq_none_iff] at h
  rw [List.find?_append, h]
  simp

theorem countP_lt {α : Type} {p r : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x → r x) →
    (∃ x ∈ l, r x ∧ ¬ p x) → l.countP p < l.countP r
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | y :: l, hpr, ⟨x, hx, hrx, hpx⟩ => by
    have hle : l.countP p ≤ l.countP r :=
      List.countP_mono_left fun z hz => hpr z (List.mem_cons_of_mem _ hz)
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hrx, ↓reduceIte, Bool.not_eq_true] at hpx ⊢
      simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hlt := countP_lt (fun z hz => hpr z (List.mem_cons_of_mem _ hz)) ⟨x, hx, hrx, hpx⟩
      by_cases hpy : p y = true
      · simp [hpy, hpr y List.mem_cons_self hpy]; omega
      · simp only [Bool.not_eq_true] at hpy
        simp only [hpy, Bool.false_eq_true, ↓reduceIte]
        split <;> omega

/-! ## The done leaves -/

section Leaves

variable {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode} {π : Place}

/-- The tree of `search` at `π` with no fixed entries. -/
noncomputable abbrev SK (c : Ctx) (R : Place → ARec) (ps : List Place) (m : Mode) (π : Place) :
    List LFrame → TNode Place Outcome Lbl :=
  kindOf c R ps m (stepRes c π) []

theorem kindOf_done {S : List Entry → SRes} {fixedL : List Entry} {fs : List LFrame}
    {rs : List Place} {o : Outcome} (h : kindOf c R ps m S fixedL fs = .leaf (.done rs o)) :
    S (nodeEntries fixedL fs) = .done rs o := by
  unfold kindOf at h
  split at h
  · cases h; assumption
  · split at h
    · split at h <;> cases h
    · cases h

theorem kindOf_miss {S : List Entry → SRes} {fixedL : List Entry} {fs : List LFrame}
    {q : Place} (h : kindOf c R ps m S fixedL fs = .leaf (.miss q)) :
    S (nodeEntries fixedL fs) = .need q ∧ q ∉ ps := by
  unfold kindOf at h
  split at h
  · cases h
  · rename_i q' hq'
    split at h
    · split at h <;> cases h
    · cases h; exact ⟨hq', by assumption⟩

/-- The miss leaves of the `Ok` of `search`: none. -/
theorem no_miss_of_missed {K : List LFrame → TNode Place Outcome Lbl}
    (h : ∀ q, ¬ Missed K (fun gs => Reach K gs ∧ (K gs).IsLeaf) q) :
    ∀ fs q, Reach K fs → K fs ≠ .leaf (.miss q) :=
  fun fs q hr hk => h q ⟨fs, ⟨hr, by rw [hk]; trivial⟩, hk⟩

/-- **A miss leaf** is a node whose step needs a place without a set. -/
theorem missed_iff {K : List LFrame → TNode Place Outcome Lbl} (hK : K = SK c R ps m π) (q : Place) :
    Missed K (fun gs => Reach K gs ∧ (K gs).IsLeaf) q ↔
      ∃ gs, Reach K gs ∧ stepRes c π (nodeEntries [] gs) = .need q ∧ q ∉ ps := by
  subst hK
  constructor
  · rintro ⟨gs, ⟨hr, -⟩, hk⟩
    exact ⟨gs, hr, kindOf_miss hk⟩
  · rintro ⟨gs, hr, hS, hq⟩
    have hk : SK c R ps m π gs = .leaf (.miss q) := by
      simp only [SK, kindOf, hS, hq, ↓reduceIte]
    exact ⟨gs, ⟨hr, by rw [hk]; trivial⟩, hk⟩

end Leaves

end Lemma.Link.QuerySearch
