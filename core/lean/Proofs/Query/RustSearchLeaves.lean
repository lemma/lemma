module

public import Proofs.Query.RustSearchNode
public import Proofs.Machine.PrefixStep
public import Proofs.Explains
public import Proofs.Defined

/-! Part C7a of goal 5 (item 4a): the done leaves of the tree of `search` are the steps over memos of
witnesses (`WitOut`, `WitRead`).

The tree is `kindOf c R ps m (stepRes c π) []`: at a node, `stepRes` takes a step of the rule over
some extension of the memo of the node and gives done when the memo has every place it reads, else
the first place it reads that the memo has not.

- `need_det`: two steps of one place over two extensions of a memo `E` have the same first read
  missing in `E`, and when there is none, the same reads and outcome. This is `Step.div` (the rule is
  a decision tree on the outcomes it reads): where the two reads part, the memos differ, so `E` has
  no outcome there. So `stepRes` does not depend on the step it chooses (`stepRes_of`).
- `leaf_done_sound`: a done leaf is a step over the memo of its node, a memo of witnesses of places
  of `ps`, with every place read in the memo.
- `leaf_done_complete`: a step over a memo of witnesses is a done leaf, when every node of the tree
  has a step (`SearchTotal`) and no leaf misses a place (the `Ok` of `search`): the walk follows the
  witnesses of the memo down the tree.
- `leaves_witOut`, `leaves_witRead`: with records `R` exact at the places of `ps`, the done outcomes
  within the depth limit and their reads are `WitOut` and `WitRead`. -/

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

theorem firstMissing_none_iff {M : Memo} {rs : List Place} :
    firstMissing M rs = none ↔ ∀ r ∈ rs, M r ≠ none := by
  refine ⟨firstMissing_none, fun h => ?_⟩
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [firstMissing, h r List.mem_cons_self, ↓reduceIte]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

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

theorem nodeEntries_nil (fs : List LFrame) : nodeEntries [] fs = fs.filterMap chosenE := by
  simp [nodeEntries]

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

/-- **A done leaf is a step over a memo of witnesses** (of places of `ps`, every read in it). -/
theorem leaf_done_sound {gs : List LFrame} (hr : Reach (SK c R ps m π) gs) {rs : List Place}
    {o : Outcome} (hk : SK c R ps m π gs = .leaf (.done rs o)) :
    ∃ M, WitMemo c R m rs M ∧ (∀ ρ ∈ rs, ρ ∈ ps) ∧ Step c M π rs o ∧ o.DimBounded := by
  obtain ⟨M', hext, hs, hdim, hfm⟩ := stepRes_done (kindOf_done hk)
  have hall := firstMissing_none_iff.mp hfm
  have hfr := reachFrom_frames hr
  rw [nodeEntries_nil] at hall hext
  refine ⟨Memo.ofEntries (gs.filterMap chosenE), ?_, ?_, ?_, hdim⟩
  · intro ρ _ x hx
    obtain ⟨f, hf, rfl, hfx⟩ := ofEntries_chosen hx
    obtain ⟨-, hw, -⟩ := hfr f hf
    rw [← hw]
    exact List.mem_of_getElem? hfx
  · intro ρ hρ
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hall ρ hρ)
    obtain ⟨f, hf, rfl, -⟩ := ofEntries_chosen hx
    exact (hfr f hf).1
  · refine Step.congr hs fun r hr => ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
    rw [hv, hext r v hv]

/-- The walk of the completeness: from a node whose memo the memo `M` extends. -/
theorem leaf_walk (hTot : SearchTotal c π (SK c R ps m π) [])
    (hnm : ∀ fs q, Reach (SK c R ps m π) fs → SK c R ps m π fs ≠ .leaf (.miss q))
    {M : Memo} {rs : List Place} {o : Outcome} (hW : WitMemo c R m rs M) (hs : Step c M π rs o) :
    ∀ (n : Nat) (fs : List LFrame), Reach (SK c R ps m π) fs →
      ExtOf (nodeEntries [] fs) M →
      rs.countP (fun r => (Memo.ofEntries (nodeEntries [] fs) r).isNone) ≤ n →
      ∃ gs, Reach (SK c R ps m π) gs ∧ SK c R ps m π gs = .leaf (.done rs o) := by
  intro n
  induction n with
  | zero =>
    intro fs hr hext hn
    have hfm : firstMissing (Memo.ofEntries (nodeEntries [] fs)) rs = none := by
      refine firstMissing_none_iff.mpr fun r hr' hnone => ?_
      have : 0 < rs.countP (fun r => (Memo.ofEntries (nodeEntries [] fs) r).isNone) :=
        List.countP_pos_iff.mpr ⟨r, hr', by simp [hnone]⟩
      omega
    have hd := (stepRes_of hext hs (hTot fs hr)).1 hfm
    exact ⟨fs, hr, by simp only [SK, kindOf, hd]⟩
  | succ n ih =>
    intro fs hr hext hn
    set E := Memo.ofEntries (nodeEntries [] fs) with hE
    obtain ⟨hd, hneed⟩ := stepRes_of hext hs (hTot fs hr)
    cases hfm : firstMissing E rs with
    | none => exact ⟨fs, hr, by simp only [SK, kindOf, hd hfm]⟩
    | some q =>
      have hq := hneed q hfm
      obtain ⟨hqrs, hEq⟩ := firstMissing_some hfm
      by_cases hqps : q ∈ ps
      · obtain ⟨x, hx⟩ := hs.defd q hqrs
        have hxw := hW q hqrs x hx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hxw
        have hne : witnesses c q (R q).rep m ≠ [] := List.ne_nil_of_mem hxw
        have hK : SK c R ps m π fs = .branch q (witnesses c q (R q).rep m) := by
          simp only [SK, kindOf, hq, hqps, hne, ↓reduceIte]
        have hil : i < (witnesses c q (R q).rep m).length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at hi
          cases hi
        have hr' := reach_snoc hr hK hil
        have hes := nodeEntries_snoc [] fs (q := q) hi
        refine ih _ hr' ?_ ?_
        · intro r v hv
          rw [hes] at hv
          rcases Memo.ofEntries_snoc hv with hv | ⟨rfl, rfl⟩
          · exact hext r v hv
          · exact hx
        · have hlt : rs.countP (fun r => (Memo.ofEntries (nodeEntries [] (fs ++
              [⟨q, witnesses c q (R q).rep m, i⟩])) r).isNone) <
              rs.countP (fun r => (E r).isNone) := by
            refine countP_lt (fun r _ h => ?_) ⟨q, hqrs, by simp [hEq], ?_⟩
            · rw [hes] at h
              simp only [Option.isNone_iff_eq_none] at h ⊢
              by_contra hc
              obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hc
              have := ofEntries_le_append (nodeEntries [] fs) [⟨q, x, []⟩] r v hv
              rw [h] at this
              cases this
            · rw [hes]
              have := ofEntries_snoc_new (l := nodeEntries [] fs) (e := ⟨q, x, []⟩) hEq
              simp only at this
              simp [this]
          omega
      · have hK : SK c R ps m π fs = .leaf (.miss q) := by
          simp only [SK, kindOf, hq, hqps, ↓reduceIte]
        exact absurd hK (hnm fs q hr)

/-- **A step over a memo of witnesses is a done leaf**, when every node has a step and no leaf
misses a place. -/
theorem leaf_done_complete (hTot : SearchTotal c π (SK c R ps m π) [])
    (hnm : ∀ fs q, Reach (SK c R ps m π) fs → SK c R ps m π fs ≠ .leaf (.miss q))
    {M : Memo} {rs : List Place} {o : Outcome} (hW : WitMemo c R m rs M) (hs : Step c M π rs o) :
    ∃ gs, Reach (SK c R ps m π) gs ∧ SK c R ps m π gs = .leaf (.done rs o) :=
  leaf_walk hTot hnm hW hs _ [] (.nil _) (fun x v hv => by simp [nodeEntries, Memo.ofEntries] at hv)
    le_rfl

/-- **No leaf misses a place** when every step of the rule reads only places of `ps` and every node
has a step. -/
theorem no_miss (hTot : SearchTotal c π (SK c R ps m π) [])
    (hreads : ∀ M rs o, Step c M π rs o → ∀ ρ ∈ rs, ρ ∈ ps) :
    ∀ fs q, Reach (SK c R ps m π) fs → SK c R ps m π fs ≠ .leaf (.miss q) := by
  intro fs q hr hk
  obtain ⟨hS, hq⟩ := kindOf_miss hk
  obtain ⟨M', rs, o, -, hs, hfm⟩ := stepRes_need hS (hTot fs hr)
  exact hq (hreads M' rs o hs q (firstMissing_some hfm).1)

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

/-! ## In the world -/

section World

variable {w : World} {R : Place → ARec} {ps : List Place} {m : Mode} {π : Place}

/-- **The done outcomes of the reachable leaves are `WitOut`.** -/
theorem leaves_witOut (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal w.ctx π (SK w.ctx R ps m π) [])
    (hnm : ∀ fs q, Reach (SK w.ctx R ps m π) fs → SK w.ctx R ps m π fs ≠ .leaf (.miss q))
    (o : Outcome) :
    DoneOut (SK w.ctx R ps m π) w.depthLimit
        (fun gs => Reach (SK w.ctx R ps m π) gs ∧ (SK w.ctx R ps m π gs).IsLeaf) o ↔
      WitOut w R m π o := by
  constructor
  · rintro ⟨gs, rs, ⟨hr, -⟩, hk, hd⟩
    obtain ⟨M, hW, hps, hs, -⟩ := leaf_done_sound hr hk
    exact ⟨hel, M, rs, hW, fun ρ h => hA ρ (hps ρ h), hs, hd⟩
  · rintro ⟨-, M, rs, hW, -, hs, hd⟩
    obtain ⟨gs, hr, hk⟩ := leaf_done_complete hTot hnm hW hs
    exact ⟨gs, rs, ⟨hr, by rw [hk]; trivial⟩, hk, hd⟩

/-- **Their reads are `WitRead`.** -/
theorem leaves_witRead (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hel : ¬ π.IsElement)
    (hTot : SearchTotal w.ctx π (SK w.ctx R ps m π) [])
    (hnm : ∀ fs q, Reach (SK w.ctx R ps m π) fs → SK w.ctx R ps m π fs ≠ .leaf (.miss q))
    (ρ : Place) :
    DoneRead (SK w.ctx R ps m π) w.depthLimit
        (fun gs => Reach (SK w.ctx R ps m π) gs ∧ (SK w.ctx R ps m π gs).IsLeaf) ρ ↔
      WitRead w R m π ρ := by
  constructor
  · rintro ⟨gs, rs, o, ⟨hr, -⟩, hk, hd, hρ⟩
    obtain ⟨M, hW, hps, hs, -⟩ := leaf_done_sound hr hk
    exact ⟨hel, M, rs, o, hW, fun ρ h => hA ρ (hps ρ h), hs, hd, hρ⟩
  · rintro ⟨-, M, rs, o, hW, -, hs, hd, hρ⟩
    obtain ⟨gs, hr, hk⟩ := leaf_done_complete hTot hnm hW hs
    exact ⟨gs, rs, o, ⟨hr, by rw [hk]; trivial⟩, hk, hd, hρ⟩

end World

end Lemma.Link.QuerySearch
