module
public import Proofs.Query.RustGraphKnownConsults

/-! Part C6b of goal 5: one `given` of the loops of `reach_graph` and `known_graph`. What the
direct runs (`DirSem`) and the walks (`WalkSem`) of the `given`s so far spell, and the members
walked (`WalkedSem`); `consults_rows` of the next `given` keeps them for the `given`s with it
(`cons_step`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph Lemma.Link.RoomUnit Lemma.Link.QueryClose

/-- The direct runs spell the row keys of the `given`s `gs` that the ends keep. -/
def DirSem (w : World) (L : Limits) (gs : List AGiven) (ends : eval.query.graph.Ends)
    (direct : List BRun) : Prop :=
  ∀ k, (∃ q ∈ direct, List.Forall₂ SegPat.Spells q.2.1 k) ↔
    ∃ g ∈ gs, SupKeys w.ctx L g k ∧ EndsF w.ctx.prog w.ctx.ann ends k

/-- The walks spell the open walks of the `given`s `gs` that a request may yet supply. -/
def WalkSem (w : World) (L : Limits) (gs : List AGiven) (ends : eval.query.graph.Ends)
    (walks : List WPart) : Prop :=
  ∀ k, (∃ w' ∈ walks, WSem w'.Ed L.rows w'.sel w.ctx.prog.root 0 k) ↔
    ∃ g ∈ gs, g.opens = true ∧ OpenWalk w.ctx L g.definition g.label (EndsSel w.ctx.prog ends) k

/-- The members walked are those of the `given`s `gs` that a request may yet supply, of a member;
one entry each at most. -/
def WalkedSem (w : World) (gs : List AGiven) (walked : eval.table.KeyTable) : Prop :=
  WfKeyTable walked ∧
    (∀ d l, keyGet walked d l 0 ≠ none ↔ ∃ g ∈ gs, g.opens = true ∧ d = g.definition ∧
      l = g.label ∧ ∃ D m, w.ctx.prog.definitions[g.definition]? = some D ∧
        D.member g.label = some m) ∧
    walked.entries.val.length ≤ gs.length

open Classical in
/-- Each member whose site walk reaches a unit is visited at most once per builder. -/
noncomputable def walkSites (c : Ctx) (gs : List AGiven) : Finset (Nat × Nat) :=
  ((gs.filter fun g => decide (g.opens = true ∧ WalkSite c g.definition g.label)).map
    fun g => (g.definition, g.label)).toFinset

/-- Chains of the given instances and walks from distinct eligible members. -/
noncomputable def givenGraphParts (c : Ctx) (steps : Nat) (gs : List AGiven) : Nat :=
  (gs.map fun g => g.inst.length + 1).sum + (walkSites c gs).card * (3 * steps)

@[simp] theorem givenGraphParts_nil (c : Ctx) (steps : Nat) : givenGraphParts c steps [] = 0 := by
  simp [givenGraphParts, walkSites]

theorem walkSites_snoc (c : Ctx) (steps : Nat) (gs : List AGiven) (g : AGiven)
    {w : World} {walked : eval.table.KeyTable} (wc : w.ctx = c) (wk : WalkedSem w gs walked) :
    (walkSites c (gs ++ [g])).card * (3 * steps) = (walkSites c gs).card * (3 * steps) +
      walkCharge c g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) steps := by
  classical
  by_cases gate : g.opens = true ∧ WalkSite c g.definition g.label
  · have mem : (g.definition, g.label) ∈ walkSites c gs ↔ keyGet walked g.definition g.label 0 ≠ none := by
      rw [wk.2.1]
      simp only [walkSites, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Prod.mk.injEq]
      obtain ⟨⟨D, m, dim, hd, hm, -⟩, -⟩ := gate.2
      constructor
      · rintro ⟨p, ⟨hp, op, -⟩, d, l⟩
        exact ⟨p, hp, op, d.symm, l.symm, D, m, by rwa [wc, d], by rwa [l]⟩
      · rintro ⟨p, hp, op, d, l, -⟩
        exact ⟨p, ⟨hp, op, d ▸ l ▸ gate.2⟩, d.symm, l.symm⟩
    have next : walkSites c (gs ++ [g]) = insert (g.definition, g.label) (walkSites c gs) := by
      ext k
      simp [walkSites, List.filter_append, gate]
    rw [next]
    by_cases hit : keyGet walked g.definition g.label 0 = none
    · have fresh : (g.definition, g.label) ∉ walkSites c gs := fun h => mem.mp h hit
      simp [Finset.card_insert_of_notMem fresh, walkCharge, gate.1, gate.2, hit, Nat.add_mul]
    · simp [Finset.insert_eq_of_mem (mem.mpr hit), walkCharge, hit]
  · have next : walkSites c (gs ++ [g]) = walkSites c gs := by
      simp [walkSites, gate]
    have skip : ¬ (g.opens = true ∧ keyGet walked g.definition g.label 0 = none ∧
        WalkSite c g.definition g.label) := fun h => gate ⟨h.1, h.2.2⟩
    simp [next, walkCharge, skip]

theorem givenGraphParts_snoc (c : Ctx) (steps : Nat) (gs : List AGiven) (g : AGiven)
    {w : World} {walked : eval.table.KeyTable} (wc : w.ctx = c) (wk : WalkedSem w gs walked) :
    givenGraphParts c steps (gs ++ [g]) = givenGraphParts c steps gs + (g.inst.length + 1) +
      walkCharge c g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) steps := by
  simp [givenGraphParts, walkSites_snoc c steps gs g wc wk]
  omega

theorem givenGraphParts_take (c : Ctx) (steps : Nat) (gs : List AGiven) (i : Nat) :
    givenGraphParts c steps (gs.take i) ≤ givenGraphParts c steps gs := by
  classical
  have sub : walkSites c (gs.take i) ⊆ walkSites c gs := by
    intro k hk
    simp only [walkSites, List.mem_toFinset, List.mem_map, List.mem_filter] at hk ⊢
    obtain ⟨g, ⟨hg, ok⟩, rfl⟩ := hk
    exact ⟨g, ⟨List.mem_of_mem_take hg, ok⟩, rfl⟩
  have len := congrArg (fun l : List AGiven => (l.map fun g => g.inst.length + 1).sum)
    (List.take_append_drop i gs)
  simp only [List.map_append, List.sum_append] at len
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (Finset.card_le_card sub))

/-- The suffix catalogue for member runs has one destination. Zero identifies
that destination for counting in either pass, including before the end exists. -/
noncomputable def memberBuilt (gs : List AGiven) : Built := ⟨givenRuns 0 gs, []⟩

theorem suffixSlots_destination (ps : List SegPat) (p : List SegPat) (z t : Nat) :
    (p, t) ∈ suffixSlots z ps ↔ t = z ∧ (p, 0) ∈ suffixSlots 0 ps := by
  induction ps with
  | nil => simp [suffixSlots]
  | cons x xs ih =>
    simp only [suffixSlots, Finset.mem_insert, Prod.mk.injEq, ih]
    tauto

/-- All previously selected member runs end at the actual common end in this
builder. A fresh proper suffix maps injectively to an unpaid catalogue slot. -/
theorem member_growth {a gs E direct walks root rows A} (parts : Parts a gs E direct walks root rows A)
    (k : Key) :
    suffixGrowth A k E 0 ≤ suffixGrowth (memberBuilt gs) k 0 0 := by
  classical
  unfold suffixGrowth newSuffixCount
  apply Finset.card_le_card_of_injOn (fun p => (p.1, 0))
  · rintro ⟨p, t⟩ hm
    obtain ⟨inSlot, absent⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨rfl, mem⟩ := (suffixSlots_destination ..).mp inSlot
    refine Finset.mem_sdiff.mpr ⟨mem, fun h => absent ?_⟩
    obtain ⟨r, hr, slot⟩ := mem_runSlots.mp h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    refine mem_runSlots.mpr ⟨chainRun (g.node, ownKey g, t),
      (parts.runs _).mpr (.inr (.inl (List.mem_map_of_mem hg))), ?_⟩
    exact (suffixSlots_destination ..).mpr ⟨rfl, slot⟩
  · rintro ⟨p, t⟩ hp ⟨p', t'⟩ hp' eq
    have h := ((suffixSlots_destination ..).mp (Finset.mem_sdiff.mp hp).1).1
    have h' := ((suffixSlots_destination ..).mp (Finset.mem_sdiff.mp hp').1).1
    exact Prod.ext (Prod.mk.inj eq).1 (h.trans h'.symm)

noncomputable def memberDebit (sel : AGiven → Bool) (gs : List AGiven) (g : AGiven) : Nat :=
  (if sel g then suffixGrowth (memberBuilt (gs.filter sel)) (ownKey g) 0 0 else 0) + 1

/-- Per prefix, reserve one first edge per visit, proper suffixes of selected
member keys, and three insertions for each inspected edge of a fresh site walk. -/
noncomputable def givenBudget (sel : AGiven → Bool) (c : Ctx) (steps : Nat) (gs : List AGiven) : Nat :=
  (runSlots (givenRuns 0 (gs.filter sel))).card + gs.length + (walkSites c gs).card * (3 * steps)

@[simp] theorem givenBudget_nil (sel : AGiven → Bool) (c : Ctx) (steps : Nat) :
    givenBudget sel c steps [] = 0 := by simp [givenBudget, givenRuns, runSlots, walkSites]

theorem givenBudget_snoc (sel : AGiven → Bool) (c : Ctx) (steps : Nat) (gs : List AGiven) (g : AGiven)
    {w : World} {walked : eval.table.KeyTable} (wc : w.ctx = c) (wk : WalkedSem w gs walked) :
    givenBudget sel c steps (gs ++ [g]) = givenBudget sel c steps gs + memberDebit sel gs g +
      walkCharge c g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) steps := by
  have walks := walkSites_snoc c steps gs g wc wk
  have inc := suffixGrowth_append (memberBuilt (gs.filter sel)) g.node (ownKey g) 0
  cases h : sel g <;> simp [givenBudget, memberDebit, List.filter_append, h, givenRuns,
    memberBuilt, chainRun] at inc ⊢ <;> omega

theorem givenBudget_mono {gs hs : List AGiven} (sub : gs ⊆ hs) (len : gs.length ≤ hs.length)
    {sel sel' : AGiven → Bool} (incl : ∀ g ∈ gs, sel g = true → sel' g = true)
    (c : Ctx) (steps : Nat) : givenBudget sel c steps gs ≤ givenBudget sel' c steps hs := by
  have cat : givenRuns 0 (gs.filter sel) ⊆ givenRuns 0 (hs.filter sel') := by
    intro r hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    obtain ⟨mem, yes⟩ := List.mem_filter.mp hg
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨sub mem, incl g mem yes⟩)
  have slots : runSlots (givenRuns 0 (gs.filter sel)) ⊆ runSlots (givenRuns 0 (hs.filter sel')) :=
    fun r hr => let ⟨q, hq, m⟩ := mem_runSlots.mp hr; mem_runSlots.mpr ⟨q, cat hq, m⟩
  have sites : walkSites c gs ⊆ walkSites c hs := by
    intro p hp
    simp only [walkSites, List.mem_toFinset, List.mem_map, List.mem_filter] at hp ⊢
    obtain ⟨g, ⟨hg, ok⟩, rfl⟩ := hp
    exact ⟨g, ⟨sub hg, ok⟩, rfl⟩
  exact Nat.add_le_add (Nat.add_le_add (Finset.card_le_card slots) len)
    (Nat.mul_le_mul_right _ (Finset.card_le_card sites))

theorem givenBudget_take (sel : AGiven → Bool) (c : Ctx) (steps : Nat) (gs : List AGiven) (i : Nat) :
    givenBudget sel c steps (gs.take i) ≤ givenBudget allSel c steps gs :=
  givenBudget_mono (sel := sel) (sel' := allSel) (List.take_subset i gs) (by simp) (fun _ _ _ => rfl) c steps

theorem exists_mem_append' {α : Type} {p : α → Prop} (l1 l2 : List α) :
    (∃ x ∈ l1 ++ l2, p x) ↔ (∃ x ∈ l1, p x) ∨ ∃ x ∈ l2, p x := by
  simp only [List.mem_append, or_and_right, exists_or]

theorem dirSem_nil (w : World) (L : Limits) (ends : eval.query.graph.Ends) :
    DirSem w L [] ends [] := fun k => by simp

theorem walkSem_nil (w : World) (L : Limits) (ends : eval.query.graph.Ends) :
    WalkSem w L [] ends [] := fun k => by simp

section Step

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place}
  {a : AClosed} {gsel : List AGiven} {direct : List BRun} {walks : List WPart}
  {b : eval.query.graph.GraphBuilder} {A : Built} {E : Nat}

/-- **`consults_rows` of the next `given`** keeps the meaning of the runs, the walks and the
members walked, for the `given`s with it. -/
theorem cons_step (hC : CEnv nodes W w L heap ps)
    {x : eval.query.machine.GivenAt} {g : AGiven}
    (hg : GivenRep W.ctx.request.values.val heap ps x g)
    (inClosure : g ∈ a.givens)
    (hgd : g.place.frame.instance.definition = g.definition)
    (hgc : ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    (ends : eval.query.graph.Ends) {gs : List AGiven} {walked : eval.table.KeyTable}
    (hwk : WalkedSem w gs walked) (hgl : gs.length + 2 ≤ Usize.max)
    (I : PState a gsel direct walks w.ctx.prog.root L.rows b A E) {B : Nat} (hS : Sz b (B + rowParts (emittedPool w.ctx L a) direct))
    (hD : DirSem w L gs ends direct) (hW : WalkSem w L gs ends walks)
    (hroom : B + rowBudget w.ctx L a + walkCharge w.ctx g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) (TW W w.ctx L.rows) + 4 ≤ Usize.max)
    (hheap : heap.cells.val.length < Usize.max) :
    eval.query.graph.consults_rows W heap b x walked ends ⦃ r =>
      r.1 = W ∧ HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length ∧
      ConsultSite W w.ctx L g ends walked r.2.2.1 ∧
      ∃ direct' walks' A' E', PState a gsel direct' walks' w.ctx.prog.root L.rows r.2.2.1 A' E' ∧
        Sz r.2.2.1 (B + rowParts (emittedPool w.ctx L a) direct' + walkCharge w.ctx g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) (TW W w.ctx L.rows)) ∧
        DirSem w L (gs ++ [g]) ends direct' ∧ WalkSem w L (gs ++ [g]) ends walks' ∧
        WalkedSem w (gs ++ [g]) r.2.2.2 ⦄ := by
  obtain ⟨hwf, hwg, hwl⟩ := hwk
  refine spec_mono (consults_rows_spec hC hg inClosure hgd hgc ends walked hwf (by omega) I hS hroom
    hheap) ?_
  rintro r ⟨h1, hx, hw, hc, site, ⟨dnew, wnew, A', E', hP, hS', hdn, hwn⟩, hwf', hwg', hwl'⟩
  refine ⟨h1, hx, hw, hc, site, direct ++ dnew, walks ++ wnew, A', E', hP, hS', fun k => ?_,
    fun k => ?_, hwf', fun d l => ?_, by simp; omega⟩
  · rw [exists_mem_append', hD k, hdn k]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨g', hg', h⟩ | h)
      · exact ⟨g', Or.inl hg', h⟩
      · exact ⟨g, Or.inr rfl, h⟩
    · rintro ⟨g', hg' | rfl, h⟩
      · exact Or.inl ⟨g', hg', h⟩
      · exact Or.inr h
  · rw [exists_mem_append', hW k, hwn k]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨g', hg', h⟩ | ⟨h1, h2, -⟩)
      · exact ⟨g', Or.inl hg', h⟩
      · exact ⟨g, Or.inr rfl, h1, h2⟩
    · rintro ⟨g', hg' | rfl, h1, h2⟩
      · exact Or.inl ⟨g', hg', h1, h2⟩
      · by_cases hk : keyGet walked g'.definition g'.label 0 = none
        · exact Or.inr ⟨h1, h2, hk⟩
        · obtain ⟨g'', hg'', h1', hd, hl, -⟩ := (hwg _ _).mp hk
          rw [hd, hl] at h2
          exact Or.inl ⟨g'', hg'', h1', h2⟩
  · rw [hwg' d l, hwg d l]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨g', hg', h⟩ | h)
      · exact ⟨g', Or.inl hg', h⟩
      · exact ⟨g, Or.inr rfl, h⟩
    · rintro ⟨g', hg' | rfl, h⟩
      · exact Or.inl ⟨g', hg', h⟩
      · exact Or.inr h

end Step

end Lemma.Link.QueryGraphKnown
