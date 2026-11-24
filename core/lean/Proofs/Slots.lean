import Proofs.LibraryFinite
import Specification.Frames

/-! Places and their slots (`core/src/tables.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning Specification

/-- A place is valid: its term is of the scope of its frame. -/
def Valid (p : Program) (frames : List Frame) (pl : Place) : Prop :=
  ∃ frame node, frames[pl.frame.val]? = some frame ∧ p.terms.val[pl.term.val]? = some node ∧
    frame.scope = node.scope

theorem Valid.extend {p : Program} {frames : List Frame} {pl : Place} (more : List Frame)
    (h : Valid p frames pl) : Valid p (frames ++ more) pl := by
  obtain ⟨f, node, hf, hn, hs⟩ := h
  exact ⟨f, node, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1, hf], hn, hs⟩

/-- A number as an index. -/
noncomputable def index (n : Nat) : Usize :=
  open Classical in
  if h : ∃ u : Usize, u.val = n then h.choose else 0#usize

theorem index_val {n : Nat} (h : ∃ u : Usize, u.val = n) : (index n).val = n := by
  unfold index
  rw [dite_eq_left h]
  exact h.choose_spec

theorem index_usize (u : Usize) : index u.val = u := by
  have := index_val ⟨u, rfl⟩
  scalar_tac

/-- The places of a frame. -/
noncomputable def framePlaces (p : Program) (i : Nat) (frame : Frame) : List Place :=
  ((List.range p.terms.val.length).filter fun j =>
    decide ((p.terms.val[j]?).map (·.scope) = some frame.scope)).map fun j => ⟨index i, index j⟩

theorem framePlaces_length (p : Program) (i : Nat) (frame : Frame) :
    (framePlaces p i frame).length = sizeOf p frame.scope.val := by
  unfold framePlaces Specification.sizeOf
  rw [List.length_map]
  have key : ∀ (l : List Node), ((List.range l.length).filter fun j =>
      decide ((l[j]?).map (·.scope) = some frame.scope)).length =
      (l.filter fun node => decide (node.scope.val = frame.scope.val)).length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l x ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.filter_append, List.length_append, List.length_append, ← ih]
      congr 1
      · congr 1
        apply List.filter_congr
        intro j hj
        rw [List.mem_range] at hj
        rw [List.getElem?_append_left hj]
      · have hx : (l ++ [x])[l.length]? = some x := by simp
        have hiff : x.scope = frame.scope ↔ x.scope.val = frame.scope.val := by
          constructor
          · intro h; rw [h]
          · intro h; scalar_tac
        by_cases h : x.scope = frame.scope
        · simp [h]
        · have h' : ¬ x.scope.val = frame.scope.val := fun hv => h (hiff.mpr hv)
          simp [h, h']
  exact key _

/-- The places of all frames. -/
noncomputable def placesOf (p : Program) (frames : List Frame) : Finset Place :=
  open Classical in
  ((frames.mapIdx fun i frame => framePlaces p i frame).flatten).toFinset

theorem placesOf_card (p : Program) (frames : List Frame) :
    (placesOf p frames).card ≤ (frames.map fun frame => sizeOf p frame.scope.val).sum := by
  classical
  unfold placesOf
  refine le_trans (List.toFinset_card_le _) (le_of_eq ?_)
  rw [List.length_flatten]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [framePlaces_length]

theorem mem_placesOf {p : Program} {frames : List Frame} {pl : Place} (h : Valid p frames pl) :
    pl ∈ placesOf p frames := by
  classical
  obtain ⟨f, node, hf, hn, hs⟩ := h
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hnl, hne⟩ := List.getElem?_eq_some_iff.mp hn
  unfold placesOf
  rw [List.mem_toFinset, List.mem_flatten]
  refine ⟨framePlaces p pl.frame.val f, ?_, ?_⟩
  · rw [List.mem_iff_getElem]
    exact ⟨pl.frame.val, by simpa using hfl, by simp [hfe]⟩
  · unfold framePlaces
    rw [List.mem_map]
    refine ⟨pl.term.val, ?_, by rw [index_usize, index_usize]⟩
    rw [List.mem_filter, List.mem_range]
    exact ⟨hnl, by simp [hn, hs]⟩

theorem placesOf_mono (p : Program) (frames more : List Frame) :
    placesOf p frames ⊆ placesOf p (frames ++ more) := by
  classical
  intro pl h
  unfold placesOf at h ⊢
  rw [List.mem_toFinset] at h ⊢
  rw [List.mapIdx_append, List.flatten_append]
  exact List.mem_append_left _ h

/-! ## Slots -/

/-- The slot of a place. -/
def slotOf (layout : Layout) (frames : List Frame) (pl : Place) : Nat :=
  match frames[pl.frame.val]?, layout.positions.val[pl.term.val]? with
  | some frame, some k => frame.base.val + k.val
  | _, _ => 0

theorem slotOf_extend {layout : Layout} {frames : List Frame} {pl : Place} (more : List Frame)
    (h : pl.frame.val < frames.length) :
    slotOf layout (frames ++ more) pl = slotOf layout frames pl := by
  unfold slotOf
  rw [List.getElem?_append_left h]

/-- Where the places of the frames are. -/
structure BasesOk (p : Program) (frames : List Frame) : Prop where
  base : ∀ (i : Nat) (frame : Frame), frames[i]? = some frame → frame.base.val =
    ((frames.take i).map fun frame => sizeOf p frame.scope.val).sum

variable {p : Program} {layout : Layout} {frames : List Frame}

theorem position_lt (hl : IsLayout p layout) {e : Nat} {node : Node} {k : Usize}
    (hn : p.terms.val[e]? = some node) (hk : layout.positions.val[e]? = some k) :
    k.val < sizeOf p node.scope.val := by
  rw [hl.position e node k hn hk]
  unfold Specification.sizeOf
  obtain ⟨hlt, hne⟩ := List.getElem?_eq_some_iff.mp hn
  have hiff : ∀ n : Node, decide (n.scope = node.scope) = decide (n.scope.val = node.scope.val) := by
    intro n
    rw [decide_eq_decide]
    constructor
    · intro h; rw [h]
    · intro h; scalar_tac
  simp only [hiff]
  conv_rhs => rw [← List.take_append_drop e p.terms.val, List.filter_append, List.length_append,
    List.drop_eq_getElem_cons hlt, hne]
  simp

theorem position_inj (hl : IsLayout p layout) {e e' : Nat} {node node' : Node} {k : Usize}
    (hn : p.terms.val[e]? = some node) (hk : layout.positions.val[e]? = some k)
    (hn' : p.terms.val[e']? = some node') (hk' : layout.positions.val[e']? = some k)
    (hs : node.scope = node'.scope) : e = e' := by
  have key : ∀ (a b : Nat) (n n' : Node), a < b → p.terms.val[a]? = some n →
      p.terms.val[b]? = some n' → n.scope = n'.scope →
      ((p.terms.val.take a).filter fun x => decide (x.scope = n.scope)).length <
      ((p.terms.val.take b).filter fun x => decide (x.scope = n'.scope)).length := by
    intro a b n n' hab ha hb hsc
    rw [hsc]
    obtain ⟨hlt, hne⟩ := List.getElem?_eq_some_iff.mp ha
    have hsplit : p.terms.val.take b = p.terms.val.take a ++ ((p.terms.val.drop a).take (b - a)) := by
      conv_lhs => rw [show b = a + (b - a) by omega, List.take_add]
    rw [hsplit, List.filter_append, List.length_append, List.drop_eq_getElem_cons hlt, hne,
      show b - a = (b - a - 1) + 1 by omega, List.take_succ_cons]
    simp [hsc]
  have h1 := hl.position e node k hn hk
  have h2 := hl.position e' node' k hn' hk'
  rcases Nat.lt_trichotomy e e' with h | h | h
  · have := key e e' node node' h hn hn' hs
    omega
  · exact h
  · have := key e' e node' node h hn' hn hs.symm
    omega

theorem sum_take_le {l : List Nat} {i j : Nat} (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  rw [show j = i + (j - i) by omega, List.take_add, List.sum_append]
  omega

theorem slot_bounds (hl : IsLayout p layout) {pl : Place}
    (h : Valid p frames pl) : ∃ frame k, frames[pl.frame.val]? = some frame ∧
      layout.positions.val[pl.term.val]? = some k ∧
      slotOf layout frames pl = frame.base.val + k.val ∧ k.val < sizeOf p frame.scope.val := by
  obtain ⟨f, node, hf, hn, hs⟩ := h
  have hlt := (List.getElem?_eq_some_iff.mp hn).1
  have hk : layout.positions.val[pl.term.val]? =
      some (layout.positions.val[pl.term.val]'(by rw [hl.positions]; exact hlt)) :=
    List.getElem?_eq_getElem _
  refine ⟨f, _, hf, hk, by unfold slotOf; rw [hf, hk], ?_⟩
  rw [hs]
  exact position_lt hl hn hk

theorem base_succ_le (hb : BasesOk p frames) {i : Nat} {frame : Frame}
    (hf : frames[i]? = some frame) : frame.base.val + sizeOf p frame.scope.val =
      ((frames.take (i + 1)).map fun frame => sizeOf p frame.scope.val).sum := by
  obtain ⟨hlt, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  rw [hb.base i frame hf, List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
    hfe]
  simp

theorem slot_lt (hl : IsLayout p layout) (hb : BasesOk p frames) {pl : Place}
    (h : Valid p frames pl) : slotOf layout frames pl <
      (frames.map fun frame => sizeOf p frame.scope.val).sum := by
  obtain ⟨f, k, hf, hk, hs, hlt⟩ := slot_bounds hl h
  have h1 := base_succ_le hb hf
  have h2 : ((frames.take (pl.frame.val + 1)).map fun frame => sizeOf p frame.scope.val).sum ≤
      (frames.map fun frame => sizeOf p frame.scope.val).sum := by
    rw [List.map_take]
    have := sum_take_le (l := frames.map fun frame => sizeOf p frame.scope.val)
      (i := pl.frame.val + 1) (j := max (pl.frame.val + 1) frames.length) (by omega)
    rwa [List.take_of_length_le (i := max _ _) (by simp)] at this
  omega

theorem slot_inj (hl : IsLayout p layout) (hb : BasesOk p frames) {pl pl' : Place}
    (h : Valid p frames pl) (h' : Valid p frames pl')
    (he : slotOf layout frames pl = slotOf layout frames pl') : pl = pl' := by
  obtain ⟨f, k, hf, hk, hs, hlt⟩ := slot_bounds hl h
  obtain ⟨f', k', hf', hk', hs', hlt'⟩ := slot_bounds hl h'
  have key : ∀ (i j : Nat) (a b : Frame), i < j → frames[i]? = some a → frames[j]? = some b →
      a.base.val + sizeOf p a.scope.val ≤ b.base.val := by
    intro i j a b hij ha hb'
    rw [base_succ_le hb ha, hb.base j b hb', List.map_take, List.map_take]
    exact sum_take_le hij
  have hframe : pl.frame.val = pl'.frame.val := by
    rcases Nat.lt_trichotomy pl.frame.val pl'.frame.val with hx | hx | hx
    · have := key _ _ _ _ hx hf hf'; omega
    · exact hx
    · have := key _ _ _ _ hx hf' hf; omega
  have hff : f = f' := by
    rw [hframe, hf'] at hf
    exact (Option.some.inj hf).symm
  subst hff
  have hkk : k = k' := by scalar_tac
  subst hkk
  obtain ⟨g, node, hg, hn, hgs⟩ := h
  obtain ⟨g', node', hg', hn', hgs'⟩ := h'
  rw [hf] at hg
  rw [hf'] at hg'
  have e1 := Option.some.inj hg
  have e2 := Option.some.inj hg'
  subst e1 e2
  have hterm := position_inj hl hn hk hn' hk' (hgs.symm.trans hgs')
  obtain ⟨a, b⟩ := pl
  obtain ⟨a', b'⟩ := pl'
  simp only at hframe hterm
  rw [show a = a' by scalar_tac, show b = b' by scalar_tac]

end Lemma.Proofs
