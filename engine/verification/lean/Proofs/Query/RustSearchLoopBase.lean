module

public import Proofs.Query.RustSearchTree
public import Proofs.Query.RustSearchRank
public import Proofs.Query.RustSearchAdd

/-! Part C7a of goal 5 (the `search` loop of `astep.rs`): the tree that the loop walks, in the Lean,
and what the loop keeps of the leaves it has visited.

- `SRes`: what the rule of the place searched gives over a memo of entries, as the Lean: done with
  the places read and the outcome, or the place it needs (`S` below is a function of the entries).
- `kindOf`: the node of the tree for frames `fs`: over the memo of the fixed entries and the
  witnesses taken (`nodeEntries`), a done step is a leaf `done`; a place needed without a set is a
  leaf `miss`; a place needed with a set is a branch over its witnesses in the mode, or a leaf
  `empty` when it has none (the Rust `ws.is_empty()`).
- `FramesRep`: the frames of the Rust choices stand for frames of the Lean; `nextF` of the Rust is
  `tnext` of the Lean (`nextF_rep`).
- `DoneOut`, `DoneRead`, `Missed`: the outcomes within the depth limit, the reads and the places
  missing of the leaves of a set `V`; `*_insert` say what visiting one more leaf adds. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec Lemma.Ir Lemma.Ir.AbsStep
open Classical

/-- What the rule of the place searched gives over a memo, as the Lean. -/
inductive SRes where
  | done (rs : List Place) (o : Outcome)
  | need (q : Place)

/-- The label of a leaf of the search. -/
inductive Lbl where
  | done (rs : List Place) (o : Outcome)
  | miss (q : Place)
  | empty

/-- A frame of the Lean: a place read, its witnesses, the index of the one taken. -/
abbrev LFrame := TFrame Place Outcome

/-- The entry of a frame: its place and the witness taken (no reads: the memo keeps none). -/
def chosenE (f : LFrame) : Option Entry := f.ws[f.t]?.map fun o => ⟨f.p, o, []⟩

/-- The entries of the memo of a node: the fixed entries, then one per frame. -/
def nodeEntries (fixedL : List Entry) (fs : List LFrame) : List Entry := fixedL ++ fs.filterMap chosenE

/-- The node of the frames `fs`: what the rule gives over their memo. -/
noncomputable def kindOf (c : Ctx) (R : Place → ARec) (ps : List Place) (m : Mode)
    (S : List Entry → SRes) (fixedL : List Entry) (fs : List LFrame) : TNode Place Outcome Lbl :=
  match S (nodeEntries fixedL fs) with
  | .done rs o => .leaf (.done rs o)
  | .need q =>
    if q ∈ ps then
      (if witnesses c q (R q).rep m = [] then .leaf .empty else .branch q (witnesses c q (R q).rep m))
    else .leaf (.miss q)

section Kind

variable {c : Ctx} {R : Place → ARec} {ps : List Place} {m : Mode} {S : List Entry → SRes}
  {fixedL : List Entry}

theorem kindOf_branch {fs : List LFrame} {q : Place} {ws : List Outcome}
    (h : kindOf c R ps m S fixedL fs = .branch q ws) :
    S (nodeEntries fixedL fs) = .need q ∧ q ∈ ps ∧ ws = witnesses c q (R q).rep m ∧ ws ≠ [] := by
  unfold kindOf at h
  split at h
  · cases h
  · rename_i q' hq'
    by_cases hp : q' ∈ ps
    · simp only [hp, ↓reduceIte] at h
      by_cases he : witnesses c q' (R q').rep m = []
      · simp [he] at h
      · simp only [he, ↓reduceIte, TNode.branch.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hq', hp, rfl, he⟩
    · simp [hp] at h

/-- Every frame of a node is a place with a set, its witnesses in the mode, and an index of one. -/
theorem reachFrom_frames {pre fs : List LFrame}
    (h : ReachFrom (kindOf c R ps m S fixedL) pre fs) :
    ∀ f ∈ fs, f.p ∈ ps ∧ f.ws = witnesses c f.p (R f.p).rep m ∧ f.t < f.ws.length := by
  induction h with
  | nil => simp
  | cons h1 h2 _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨-, hp, hw, -⟩ := kindOf_branch h1
      exact ⟨hp, hw, h2⟩
    · exact ih g hg

end Kind

/-- The entries of frames whose indices are in range: one per frame. -/
theorem filterMap_chosenE {fs : List LFrame} (h : ∀ f ∈ fs, f.t < f.ws.length) :
    (fs.filterMap chosenE).map (·.place) = fs.map (·.p) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have : chosenE f = some ⟨f.p, f.ws[f.t], []⟩ := by
      simp [chosenE, List.getElem?_eq_getElem hf]
    simp only [List.filterMap_cons, this, List.map_cons]
    rw [ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-! ## The Rust frames -/

/-- A frame of the Rust stands for a frame of the Lean: its place, its witnesses, the same index. -/
def FrameR (nodes : List ir.program.Node) (heap : eval.heap.Heap) (f : Frame) (g : LFrame) : Prop :=
  PlaceRep nodes heap f.place g.p ∧ List.Forall₂ (OutcomeRep nodes heap) f.ws g.ws ∧ f.t = g.t

def FramesRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (fs : List Frame)
    (gs : List LFrame) : Prop :=
  List.Forall₂ (FrameR nodes heap) fs gs

theorem framesRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {fs : List Frame} {gs : List LFrame}
    (h : FramesRep nodes heap fs gs) : FramesRep nodes heap' fs gs :=
  h.imp fun _ _ hf => ⟨Lists.placeMono hx hf.1, hf.2.1.imp fun _ _ ho => Lists.outcomeMono hx ho,
    hf.2.2⟩

theorem frameR_next {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Frame} {g : LFrame}
    (h : FrameR nodes heap f g) : FrameR nodes heap f.next g.next :=
  ⟨h.1, h.2.1, by simp [Frame.next, TFrame.next, h.2.2]⟩

/-- **`nextF` of the Rust frames is `tnext` of the Lean frames.** -/
theorem nextF_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ {fs : List Frame} {gs : List LFrame}, FramesRep nodes heap fs gs →
      (nextF fs = none ↔ tnext gs = none) ∧
      ∀ fs', nextF fs = some fs' → ∃ gs', tnext gs = some gs' ∧ FramesRep nodes heap fs' gs' := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil =>
    intro gs h
    cases h
    simp [nextF_nil, tnext_nil]
  | append_singleton pre f ih =>
    intro gs h
    obtain ⟨gpre, g, rfl, hpre, hfg⟩ := forall₂_snoc_inv h
    have hlen : f.ws.length = g.ws.length := hfg.2.1.length_eq
    have ht : f.t = g.t := hfg.2.2
    by_cases hm : f.t + 1 < f.ws.length
    · have hm' : g.t + 1 < g.ws.length := by omega
      rw [nextF_move hm, tnext_move hm']
      refine ⟨by simp, fun fs' hf' => ⟨_, rfl, ?_⟩⟩
      cases hf'
      exact List.rel_append hpre (.cons (frameR_next hfg) .nil)
    · have hm' : ¬ g.t + 1 < g.ws.length := by omega
      rw [nextF_drop hm, tnext_drop hm']
      exact ih hpre

/-! ## The indices of the choices -/

/-- The choices hold the indices of their frames. -/
theorem choicesRep_ts {c : eval.query.astep.Choices} {fs gs : List Frame} (h : ChoicesRep c fs)
    (h' : ChoicesRep c gs) : fs.map (·.t) = gs.map (·.t) := by
  have hl : fs.length = gs.length := by rw [← h.2.2.1, h'.2.2.1]
  apply List.ext_getElem (by simpa using hl)
  intro i hi hi'
  simp only [List.length_map] at hi hi'
  simp only [List.getElem_map]
  obtain ⟨-, s, e, k, hs, -, hk, -, -, hkv⟩ := h.2.2.2.2.2 i fs[i] (List.getElem?_eq_getElem hi)
  obtain ⟨-, s', e', k', hs', -, hk', -, -, hkv'⟩ :=
    h'.2.2.2.2.2 i gs[i] (List.getElem?_eq_getElem hi')
  rw [hs] at hs'
  rw [hk] at hk'
  cases hs'
  cases hk'
  omega

theorem rankAux_ts (B : Nat) : ∀ (h : Nat) {fs gs : List Frame}, fs.map (·.t) = gs.map (·.t) →
    rankAux B h fs = rankAux B h gs
  | _, [], [], _ => rfl
  | _, [], _ :: _, hm => by simp at hm
  | _, _ :: _, [], hm => by simp at hm
  | h, f :: fs, g :: gs, hm => by
    simp only [List.map_cons, List.cons.injEq] at hm
    simp only [rankAux, hm.1, rankAux_ts B (h - 1) hm.2]

/-- The position of the node of the choices (`rankAux` of any frames they hold). -/
noncomputable def rankC (B D : Nat) (c : eval.query.astep.Choices) : Nat :=
  if h : ∃ fs, ChoicesRep c fs then rankAux B D (Classical.choose h) else 0

theorem rankC_eq {B D : Nat} {c : eval.query.astep.Choices} {fs : List Frame}
    (h : ChoicesRep c fs) : rankC B D c = rankAux B D fs := by
  have he : ∃ fs, ChoicesRep c fs := ⟨fs, h⟩
  simp only [rankC, he, ↓reduceDIte]
  exact rankAux_ts B D (choicesRep_ts (Classical.choose_spec he) h)

/-! ## What the leaves visited give -/

section Acc

variable {K : List LFrame → TNode Place Outcome Lbl} {lim : Nat}

/-- The outcomes within the depth limit of the done leaves of `V`. -/
def DoneOut (K : List LFrame → TNode Place Outcome Lbl) (lim : Nat) (V : List LFrame → Prop)
    (o : Outcome) : Prop :=
  ∃ gs rs, V gs ∧ K gs = .leaf (.done rs o) ∧ o.DepthLE lim

/-- Their reads. -/
def DoneRead (K : List LFrame → TNode Place Outcome Lbl) (lim : Nat) (V : List LFrame → Prop)
    (ρ : Place) : Prop :=
  ∃ gs rs o, V gs ∧ K gs = .leaf (.done rs o) ∧ o.DepthLE lim ∧ ρ ∈ rs

/-- The places missing of the leaves of `V`. -/
def Missed (K : List LFrame → TNode Place Outcome Lbl) (V : List LFrame → Prop) (q : Place) : Prop :=
  ∃ gs, V gs ∧ K gs = .leaf (.miss q)

variable {V V' : List LFrame → Prop} {fs : List LFrame}

theorem doneOut_insert (hV : ∀ gs, V' gs ↔ V gs ∨ gs = fs) (o : Outcome) :
    DoneOut K lim V' o ↔ DoneOut K lim V o ∨ ∃ rs, K fs = .leaf (.done rs o) ∧ o.DepthLE lim := by
  constructor
  · rintro ⟨gs, rs, hg, hk, hd⟩
    rcases (hV gs).mp hg with hg | rfl
    · exact Or.inl ⟨gs, rs, hg, hk, hd⟩
    · exact Or.inr ⟨rs, hk, hd⟩
  · rintro (⟨gs, rs, hg, hk, hd⟩ | ⟨rs, hk, hd⟩)
    · exact ⟨gs, rs, (hV gs).mpr (Or.inl hg), hk, hd⟩
    · exact ⟨fs, rs, (hV fs).mpr (Or.inr rfl), hk, hd⟩

theorem doneRead_insert (hV : ∀ gs, V' gs ↔ V gs ∨ gs = fs) (ρ : Place) :
    DoneRead K lim V' ρ ↔ DoneRead K lim V ρ ∨
      ∃ rs o, K fs = .leaf (.done rs o) ∧ o.DepthLE lim ∧ ρ ∈ rs := by
  constructor
  · rintro ⟨gs, rs, o, hg, hk, hd, hρ⟩
    rcases (hV gs).mp hg with hg | rfl
    · exact Or.inl ⟨gs, rs, o, hg, hk, hd, hρ⟩
    · exact Or.inr ⟨rs, o, hk, hd, hρ⟩
  · rintro (⟨gs, rs, o, hg, hk, hd, hρ⟩ | ⟨rs, o, hk, hd, hρ⟩)
    · exact ⟨gs, rs, o, (hV gs).mpr (Or.inl hg), hk, hd, hρ⟩
    · exact ⟨fs, rs, o, (hV fs).mpr (Or.inr rfl), hk, hd, hρ⟩

theorem missed_insert (hV : ∀ gs, V' gs ↔ V gs ∨ gs = fs) (q : Place) :
    Missed K V' q ↔ Missed K V q ∨ K fs = .leaf (.miss q) := by
  constructor
  · rintro ⟨gs, hg, hk⟩
    rcases (hV gs).mp hg with hg | rfl
    · exact Or.inl ⟨gs, hg, hk⟩
    · exact Or.inr hk
  · rintro (⟨gs, hg, hk⟩ | hk)
    · exact ⟨gs, (hV gs).mpr (Or.inl hg), hk⟩
    · exact ⟨fs, (hV fs).mpr (Or.inr rfl), hk⟩

theorem doneOut_congr (hV : ∀ gs, V' gs ↔ V gs) (o : Outcome) :
    DoneOut K lim V' o ↔ DoneOut K lim V o := by
  simp only [DoneOut, hV]

theorem doneRead_congr (hV : ∀ gs, V' gs ↔ V gs) (ρ : Place) :
    DoneRead K lim V' ρ ↔ DoneRead K lim V ρ := by
  simp only [DoneRead, hV]

theorem missed_congr (hV : ∀ gs, V' gs ↔ V gs) (q : Place) : Missed K V' q ↔ Missed K V q := by
  simp only [Missed, hV]

end Acc

end Lemma.Link.QuerySearch
