import LemmaVerified.Basic
import LemmaVerified.LibraryFinite
import LemmaVerified.Rules

/-! The number of places of the frames that an evaluation makes (`CORE.md` 6.6). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Rules

/-- The scope of a frame. -/
def scopeAt (p : Program) (frame : Frame) : Option Scope := p.scopes.val[frame.scope.val]?

/-- How the frames of an evaluation are made: each in one way, and once. -/
structure FrameTree (p : Program) (frames : List Frame) : Prop where
  /-- A frame has a scope of the program. -/
  scope : ∀ frame ∈ frames, scopeAt p frame ≠ none
  /-- The first frame is the only one of the root binding terms. -/
  root : ∀ (i : Nat) frame, frames[i]? = some frame → scopeAt p frame = some .Root → i = 0
  /-- An instance frame is of the root instance, or of an application at a place. -/
  instance' : ∀ (i : Nat) frame d, frames[i]? = some frame →
    scopeAt p frame = some (.Definition d) →
    (frame.origin = .Root ∧ i = 2 ∧ p.root = d) ∨
    ∃ place node application caller, frame.origin = .Application place ∧
      p.terms.val[place.term.val]? = some node ∧ node.term = .Apply application ∧
      application.definition = d ∧ frames[place.frame.val]? = some caller ∧
      caller.scope = node.scope
  /-- An application at a place makes one instance. -/
  once : ∀ (i j : Nat) frame frame' d d' place, frames[i]? = some frame →
    frames[j]? = some frame' → scopeAt p frame = some (.Definition d) →
    scopeAt p frame' = some (.Definition d') → frame.origin = .Application place →
    frame'.origin = .Application place → i = j
  /-- The frame for the providers of an instance is made before the instance frame. -/
  provider : ∀ (i : Nat) frame d, frames[i]? = some frame →
    scopeAt p frame = some (.Provider d) →
    ∃ frame', frames[i + 1]? = some frame' ∧ scopeAt p frame' = some (.Definition d)
  /-- The frame for the predicates of a parameter is of its place in an instance frame. -/
  predicate : ∀ (i : Nat) frame d x, frames[i]? = some frame →
    scopeAt p frame = some (.Predicate d x) →
    ∃ place frame' definition parameter, frame.origin = .Predicate place ∧
      frames[place.frame.val]? = some frame' ∧ scopeAt p frame' = some (.Definition d) ∧
      p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term
  /-- The place of a parameter makes one such frame. -/
  predicateOnce : ∀ (i j : Nat) frame frame' place, frames[i]? = some frame →
    frames[j]? = some frame' → frame.origin = .Predicate place →
    frame'.origin = .Predicate place → i = j

/-! ## The premises, read -/

theorem firstOf_none {a b c : Prop} (h : firstOf a b c = none) : a := by
  unfold firstOf at h
  by_contra ha
  simp [ha] at h

theorem term_scoped {p : Program} (hp : ∀ site, failing p site = none) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) : Scoped p e node := by
  have h := hp (.Term e)
  simp only [failing, he] at h
  exact firstOf_none h

theorem root_scoped {p : Program} (hp : ∀ site, failing p site = none) : RootScoped p :=
  firstOf_none (hp .Program)

theorem eq_root {scope : Scope} (h : definitionOf scope = none) : scope = .Root := by
  cases scope <;> simp [definitionOf] at h ⊢

/-! ## Positions of frames -/

open Classical in
/-- The positions of the frames that a property holds of. -/
noncomputable def positions (frames : List Frame) (P : Frame → Prop) : Finset Nat :=
  (Finset.range frames.length).filter fun i => ∃ frame, frames[i]? = some frame ∧ P frame

theorem mem_positions {frames : List Frame} {P : Frame → Prop} {i : Nat} :
    i ∈ positions frames P ↔ ∃ frame, frames[i]? = some frame ∧ P frame := by
  simp only [positions, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨frame, hi, -⟩
  exact (List.getElem?_eq_some_iff.mp hi).1

/-- Positions that each have another one to themselves are no more than those others. -/
theorem card_positions_le {s t : Finset Nat} {R : Nat → Nat → Prop}
    (total : ∀ i ∈ s, ∃ j ∈ t, R i j)
    (once : ∀ i ∈ s, ∀ i' ∈ s, ∀ j, R i j → R i' j → i = i') : s.card ≤ t.card := by
  classical
  choose! g hg using total
  refine Finset.card_le_card_of_injOn g (fun i hi => (hg i hi).1) ?_
  intro i hi i' hi' hij
  refine once i hi i' hi' (g i) (hg i hi).2 ?_
  rw [hij]
  exact (hg i' hi').2

/-- The number of frames of a scope. -/
noncomputable def framesAt (frames : List Frame) (s : Nat) : Nat :=
  (positions frames fun frame => frame.scope.val = s).card

/-- The positions of the instance frames of a definition. -/
noncomputable def instancesOf (p : Program) (frames : List Frame) (d : Usize) : Finset Nat :=
  positions frames fun frame => scopeAt p frame = some (.Definition d)

/-- The frames are summed by scope. -/
theorem sum_frames_le (frames : List Frame) (g : Nat → Nat) {N : Nat}
    (hN : ∀ frame ∈ frames, frame.scope.val < N) :
    (frames.map fun frame => g frame.scope.val).sum ≤
      ∑ s ∈ Finset.range N, framesAt frames s * g s := by
  rw [← Fin.sum_univ_fun_getElem frames fun frame => g frame.scope.val,
    ← Finset.sum_fiberwise_of_maps_to' (t := Finset.range N)
      (g := fun i : Fin frames.length => frames[i.val].scope.val)
      (fun i _ => Finset.mem_range.mpr (hN _ (List.getElem_mem i.isLt))) g]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ (Finset.card_le_card_of_injOn Fin.val ?_ ?_)
  · intro i hi
    have hs : frames[i.val].scope.val = s := by simpa using hi
    exact mem_positions.mpr ⟨_, List.getElem?_eq_getElem i.isLt, hs⟩
  · intro i _ j _ hij
    exact Fin.ext hij

/-! ## The frames of a scope -/

section

variable {p : Program} {frames : List Frame}

theorem scopeAt_eq {frame : Frame} {s : Nat} (h : frame.scope.val = s) :
    scopeAt p frame = p.scopes.val[s]? := by
  rw [scopeAt, h]

/-- The root binding terms have one frame. -/
theorem framesAt_root (h : FrameTree p frames) {s : Nat} (hs : p.scopes.val[s]? = some .Root) :
    framesAt frames s ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨frame, hi, hf⟩ := mem_positions.mp hi
  obtain ⟨frame', hj, hf'⟩ := mem_positions.mp hj
  rw [h.root i frame hi ((scopeAt_eq hf).trans hs), h.root j frame' hj ((scopeAt_eq hf').trans hs)]

/-- Any other scope has no more frames than its definition has instances. -/
theorem framesAt_le (h : FrameTree p frames) {s : Nat} {scope : Scope} {d : Usize}
    (hs : p.scopes.val[s]? = some scope) (hd : definitionOf scope = some d) :
    framesAt frames s ≤ (instancesOf p frames d).card := by
  have at' : ∀ i ∈ positions frames (fun frame => frame.scope.val = s),
      ∃ frame, frames[i]? = some frame ∧ scopeAt p frame = some scope := by
    intro i hi
    obtain ⟨frame, hi, hf⟩ := mem_positions.mp hi
    exact ⟨frame, hi, (scopeAt_eq hf).trans hs⟩
  cases scope with
  | Root => simp [definitionOf] at hd
  | Definition d' =>
    obtain rfl : d' = d := by simpa [definitionOf] using hd
    exact Finset.card_le_card fun i hi => mem_positions.mpr (at' i hi)
  | Provider d' =>
    obtain rfl : d' = d := by simpa [definitionOf] using hd
    refine card_positions_le (R := fun i j => j = i + 1) (fun i hi => ?_) (by omega)
    obtain ⟨frame, hi, hf⟩ := at' i hi
    obtain ⟨frame', hi', hf'⟩ := h.provider i frame d' hi hf
    exact ⟨i + 1, mem_positions.mpr ⟨frame', hi', hf'⟩, rfl⟩
  | Predicate d' x =>
    obtain rfl : d' = d := by simpa [definitionOf] using hd
    refine card_positions_le
      (R := fun i j => ∃ frame place definition parameter, frames[i]? = some frame ∧
        frame.origin = .Predicate place ∧ place.frame.val = j ∧
        p.definitions.val[d'.val]? = some definition ∧
        definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term)
      (fun i hi => ?_) ?_
    · obtain ⟨frame, hi, hf⟩ := at' i hi
      obtain ⟨place, frame', definition, parameter, ho, hf', hd', hdef, hx, ht⟩ :=
        h.predicate i frame d' x hi hf
      exact ⟨place.frame.val, mem_positions.mpr ⟨frame', hf', hd'⟩, frame, place, definition,
        parameter, hi, ho, rfl, hdef, hx, ht⟩
    · rintro i - i' - j ⟨f, ⟨pf, pt⟩, def', par, hi, ho, hj, hdef, hx, ht⟩
        ⟨f', ⟨pf', pt'⟩, def'', par', hi', ho', hj', hdef', hx', ht'⟩
      obtain rfl : def' = def'' := Option.some.inj (hdef.symm.trans hdef')
      obtain rfl : par = par' := Option.some.inj (hx.symm.trans hx')
      obtain rfl : pf = pf' := UScalar.eq_of_val_eq (hj.trans hj'.symm)
      obtain rfl : pt = pt' := ht.trans ht'.symm
      exact h.predicateOnce i i' f f' _ hi hi' ho ho'

/-- The positions of the instance frames of the application that a term is. -/
noncomputable def instancesAt (p : Program) (frames : List Frame) (d e : Usize) : Finset Nat :=
  positions frames fun frame => scopeAt p frame = some (.Definition d) ∧
    ∃ place, frame.origin = .Application place ∧ place.term = e ∧ ∃ node caller,
      p.terms.val[e.val]? = some node ∧ frames[place.frame.val]? = some caller ∧
      caller.scope = node.scope

/-- An application makes one instance per frame of its scope. -/
theorem instancesAt_le (h : FrameTree p frames) {d e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    (instancesAt p frames d e).card ≤ framesAt frames node.scope.val := by
  refine card_positions_le
    (R := fun i j => ∃ frame place, frames[i]? = some frame ∧
      scopeAt p frame = some (.Definition d) ∧ frame.origin = .Application place ∧
      place.term = e ∧ place.frame.val = j)
    (fun i hi => ?_) ?_
  · obtain ⟨frame, hi, hf, place, ho, ht, node', caller, he', hc, hs⟩ := mem_positions.mp hi
    obtain rfl : node' = node := Option.some.inj (he'.symm.trans he)
    exact ⟨place.frame.val, mem_positions.mpr ⟨caller, hc, congrArg _ hs⟩, frame, place, hi, hf,
      ho, ht, rfl⟩
  · rintro i - i' - j ⟨f, ⟨pf, pt⟩, hi, hf, ho, ht, hj⟩ ⟨f', ⟨pf', pt'⟩, hi', hf', ho', ht', hj'⟩
    obtain rfl : pf = pf' := UScalar.eq_of_val_eq (hj.trans hj'.symm)
    obtain rfl : pt = pt' := ht.trans ht'.symm
    exact h.once i i' f f' d d _ hi hi' hf hf' ho ho'

/-! ## The instances of a definition -/

/-- The terms of a list of applications that apply a definition. -/
def applying (p : Program) (applications : List Usize) (d : Usize) : Finset Usize :=
  (applications.filter fun e => (appliedBy p e).map (·.val) = some d.val).toFinset

theorem mem_applying {applications : List Usize} {d e : Usize} :
    e ∈ applying p applications d ↔ e ∈ applications ∧ appliedBy p e = some d := by
  simp only [applying, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨d', hd', hv⟩ := Option.map_eq_some_iff.mp h
  rw [hd', UScalar.eq_of_val_eq hv]

theorem card_applying (applications : List Usize) (d : Usize) :
    (applying p applications d).card ≤ applicationsOf p applications d.val :=
  List.toFinset_card_le _

/-- What the instance frames of a definition are of: the root, an application among those of the
root binding terms, or one among those of a later definition. -/
theorem instance_cases (hp : ∀ site, failing p site = none) (h : FrameTree p frames) {d : Usize}
    {i : Nat} (hi : i ∈ instancesOf p frames d) :
    (p.root = d ∧ i = 2) ∨
    (∃ e ∈ applying p p.applications.val d, i ∈ instancesAt p frames d e) ∨
    ∃ d' : Fin p.definitions.val.length, d.val < d'.val ∧
      ∃ e ∈ applying p (p.definitions.val[d']).applications.val d,
        i ∈ instancesAt p frames d e := by
  obtain ⟨frame, hi, hf⟩ := mem_positions.mp hi
  rcases h.instance' i frame d hi hf with ⟨-, h2, hr⟩ |
    ⟨place, node, application, caller, ho, hn, ha, hd, hc, hs⟩
  · exact .inl ⟨hr, h2⟩
  right
  have at' : i ∈ instancesAt p frames d place.term :=
    mem_positions.mpr ⟨frame, hi, hf, place, ho, rfl, node, caller, hn, hc, hs⟩
  have by' : appliedBy p place.term = some d := by simp [appliedBy, hn, ha, hd]
  obtain ⟨scope, -, -, hm⟩ := term_scoped hp hn
  rw [ha] at hm
  have hm := hm.1
  unfold ApplicationScoped at hm
  split at hm
  · exact .inl ⟨place.term, mem_applying.mpr ⟨List.mem_of_getElem? hm.2, by'⟩, at'⟩
  · rename_i d' _
    obtain ⟨hlt, definition, hdef, hl⟩ := hm
    obtain ⟨hd', rfl⟩ := List.getElem?_eq_some_iff.mp hdef
    exact .inr ⟨⟨d'.val, hd'⟩, hd ▸ hlt, place.term,
      mem_applying.mpr ⟨List.mem_of_getElem? hl, by'⟩, at'⟩

/-- A frame is of an instance of a definition of the program. -/
theorem instancesOf_eq_empty (hp : ∀ site, failing p site = none) (h : FrameTree p frames)
    {d : Usize} (hd : p.definitions.val.length ≤ d.val) : instancesOf p frames d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨frame, hi, hf⟩ := mem_positions.mp hi
  rcases h.instance' i frame d hi hf with ⟨-, -, hr⟩ |
    ⟨place, node, application, caller, ho, hn, ha, hd', -, -⟩
  · have := (root_scoped hp).2.1
    rw [hr] at this
    omega
  · obtain ⟨scope, -, -, hm⟩ := term_scoped hp hn
    rw [ha] at hm
    obtain ⟨-, -, callee, hc, -⟩ := hm
    have := (List.getElem?_eq_some_iff.mp hc).1
    rw [hd'] at this
    omega

/-- The scope of an application of a list is of its owner. -/
theorem listed_scope {applications : List Usize} {o : Option Usize}
    (hl : ApplicationsListed p applications o) {d e : Usize}
    (he : e ∈ applying p applications d) : ∃ node scope, p.terms.val[e.val]? = some node ∧
      p.scopes.val[node.scope.val]? = some scope ∧ definitionOf scope = o := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (mem_applying.mp he).1
  obtain ⟨node, scope, -, hn, hs, ho, -⟩ := hl k e hk
  exact ⟨node, scope, hn, hs, ho⟩

theorem definition_listed (hp : ∀ site, failing p site = none) {d : Usize}
    (hd : d.val < p.definitions.val.length) :
    ApplicationsListed p (p.definitions.val[d.val]).applications.val (some d) := by
  have hs := hp (.Definition d)
  simp only [failing, List.getElem?_eq_getElem hd] at hs
  exact (firstOf_none hs).2.2.2.2.2.2

/-- No definition has more instances than are counted. -/
theorem instancesOf_le (hp : ∀ site, failing p site = none) (h : FrameTree p frames)
    {instances : Nat → Nat} (hc : IsCount p instances) (d : Usize) :
    (instancesOf p frames d).card ≤ instances d.val := by
  classical
  rcases Nat.lt_or_ge d.val p.definitions.val.length with hd | hd
  swap
  · simp [instancesOf_eq_empty hp h hd]
  induction hk : p.definitions.val.length - d.val using Nat.strong_induction_on generalizing d with
  | _ k ih =>
    subst hk
    have hcover : instancesOf p frames d ⊆
        (if p.root.val = d.val then {2} else ∅) ∪
        (applying p p.applications.val d).biUnion (instancesAt p frames d) ∪
        (Finset.univ : Finset (Fin p.definitions.val.length)).biUnion fun d' =>
          if d.val < d'.val then
            (applying p (p.definitions.val[d']).applications.val d).biUnion
              (instancesAt p frames d)
          else ∅ := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_biUnion]
      rcases instance_cases hp h hi with ⟨hr, rfl⟩ | hi | ⟨d', hlt, hi⟩
      · left; left; simp [hr]
      · exact .inl (.inr hi)
      · refine .inr ⟨d', Finset.mem_univ _, ?_⟩
        rw [ite_eq_left hlt]
        exact Finset.mem_biUnion.mpr hi
    refine (Finset.card_le_card hcover).trans ?_
    rw [hc d.val]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
    · split <;> simp
    · refine (Finset.card_biUnion_le_card_mul _ _ 1 fun e he => ?_).trans
        (by simpa using card_applying p.applications.val d)
      obtain ⟨node, scope, hn, hs, ho⟩ := listed_scope (root_scoped hp).2.2 he
      exact (instancesAt_le h hn).trans (framesAt_root h (hs.trans (congrArg _ (eq_root ho))))
    · rw [← Fin.sum_univ_def]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d' _ => ?_)
      split
      swap
      · simp
      rename_i hlt
      obtain ⟨u, hu⟩ := exists_index p.definitions d'.isLt
      have hu' : u.val < p.definitions.val.length := hu ▸ d'.isLt
      refine (Finset.card_biUnion_le_card_mul _ _ (instances d'.val) fun e he => ?_).trans ?_
      · obtain rfl : d' = ⟨u.val, hu'⟩ := Fin.ext hu.symm
        obtain ⟨node, scope, hn, hs, ho⟩ := listed_scope (definition_listed hp hu') he
        have := ih _ (by simp only at hlt; omega) u hu' rfl
        exact (instancesAt_le h hn).trans ((framesAt_le h hs ho).trans this)
      · rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (card_applying _ _)

end

/-! ## The bound -/

/-- The frames of an evaluation have no more places than the bound. -/
theorem places_bound {p : Program} (hp : ∀ site, failing p site = none)
    {frames : List Frame} (h : FrameTree p frames) {n : Nat} (hn : IsBound p n) :
    (frames.map fun frame => sizeOf p frame.scope.val).sum ≤ n := by
  obtain ⟨instances, hc, rfl⟩ := hn
  have hN : ∀ frame ∈ frames, frame.scope.val < p.scopes.val.length := by
    intro frame hf
    have := h.scope frame hf
    rw [scopeAt] at this
    by_contra hge
    exact this (List.getElem?_eq_none (Nat.le_of_not_lt hge))
  refine (sum_frames_le frames (Rules.sizeOf p) hN).trans ?_
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range fun s => framesAt frames s * sizeOf p s]
  refine Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ ?_
  have hs : p.scopes.val[s.val]? = some p.scopes.val[s.val] := List.getElem?_eq_getElem s.isLt
  unfold framesOf
  split
  · rename_i ho
    exact framesAt_root h (hs.trans (congrArg _ (eq_root ho)))
  · rename_i d ho
    exact (framesAt_le h hs ho).trans (instancesOf_le hp h hc d)

end Lemma.Proofs
