import LemmaVerified.OwnersFrames

/-! The instance that a path denotes in a frame of an answer (`CORE.md` 3.3, 7.9). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Rules

/-! ## Paths -/

/-- The entry of the place has the instance as its value. -/
def InstanceAt (answer : Answer) (pl : Place) (w : Usize) : Prop :=
  ∃ e ∈ answer.entries.val, e.place = pl ∧ out e.analysis.outcome = .value (.instance w)

/-- The instance that the root of a path denotes in a frame. -/
inductive RootAt (p : Program) (answer : Answer) (φ : Usize) : Root → Usize → Prop
  /-- The instance of the frame. -/
  | own {f} : answer.frames.val[φ.val]? = some f → RootAt p answer φ .Own f.instance
  /-- A field of the instance of the frame. -/
  | field {f definition l x w} : answer.frames.val[φ.val]? = some f →
      definitionAt p answer.frames.val f.instance = some definition →
      (fields definition)[l.val]? = some x → InstanceAt answer ⟨f.instance, x.2.2⟩ w →
      RootAt p answer φ (.Field l) w
  /-- A variable that is bound to a value. -/
  | ready {f k b w} : answer.frames.val[φ.val]? = some f → f.variables.val[k.val]? = some b →
      bound b = .ready (.instance w) → RootAt p answer φ (.Variable k) w
  /-- A variable that is bound to a place. -/
  | place {f k b pl w} : answer.frames.val[φ.val]? = some f → f.variables.val[k.val]? = some b →
      bound b = .place pl → InstanceAt answer pl w → RootAt p answer φ (.Variable k) w

/-- The instance that a root followed by labels denotes in a frame: every label is of a field of the
instance so far. -/
inductive LabelsAt (p : Program) (answer : Answer) (φ : Usize) (root : Root) :
    List Usize → Usize → Prop
  | root {w} : RootAt p answer φ root w → LabelsAt p answer φ root [] w
  | field {labels v definition label x w} : LabelsAt p answer φ root labels v →
      definitionAt p answer.frames.val v = some definition →
      fieldOf definition label = some x → InstanceAt answer ⟨v, x.2.2⟩ w →
      LabelsAt p answer φ root (labels ++ [label]) w

/-- The instance that a path denotes in a frame. -/
def PathAt (p : Program) (answer : Answer) (φ : Usize) (path : Path) (w : Usize) : Prop :=
  LabelsAt p answer φ path.root path.labels.val w

section

variable {p : Program} {request : Request} {limits : Limits} {answer : Answer}

/-! ## A path denotes one instance -/

theorem entry_unique (h : IsAnswer p request answer) {e e' : Entry}
    (he : e ∈ answer.entries.val) (he' : e' ∈ answer.entries.val) (hp : e.place = e'.place) :
    e = e' := List.inj_on_of_nodup_map h.once he he' hp

theorem InstanceAt.unique (h : IsAnswer p request answer) {pl : Place} {w w' : Usize}
    (hw : InstanceAt answer pl w) (hw' : InstanceAt answer pl w') : w = w' := by
  obtain ⟨e, he, hp, hv⟩ := hw
  obtain ⟨e', he', hp', hv'⟩ := hw'
  obtain rfl := entry_unique h he he' (hp.trans hp'.symm)
  rw [hv] at hv'
  cases hv'
  rfl

theorem RootAt.unique (h : IsAnswer p request answer) {φ : Usize} {root : Root} {w w' : Usize}
    (hw : RootAt p answer φ root w) (hw' : RootAt p answer φ root w') : w = w' := by
  cases hw with
  | own h1 =>
    cases hw' with
    | own h2 => rw [Option.some.inj (h1.symm.trans h2)]
  | field h1 h2 h3 h4 =>
    cases hw' with
    | field k1 k2 k3 k4 =>
      obtain rfl := Option.some.inj (h1.symm.trans k1)
      obtain rfl := Option.some.inj (h2.symm.trans k2)
      obtain rfl := Option.some.inj (h3.symm.trans k3)
      exact h4.unique h k4
  | ready h1 h2 h3 =>
    cases hw' with
    | ready k1 k2 k3 =>
      obtain rfl := Option.some.inj (h1.symm.trans k1)
      obtain rfl := Option.some.inj (h2.symm.trans k2)
      rw [h3] at k3
      cases k3
      rfl
    | place k1 k2 k3 k4 =>
      obtain rfl := Option.some.inj (h1.symm.trans k1)
      obtain rfl := Option.some.inj (h2.symm.trans k2)
      rw [h3] at k3
      cases k3
  | place h1 h2 h3 h4 =>
    cases hw' with
    | ready k1 k2 k3 =>
      obtain rfl := Option.some.inj (h1.symm.trans k1)
      obtain rfl := Option.some.inj (h2.symm.trans k2)
      rw [h3] at k3
      cases k3
    | place k1 k2 k3 k4 =>
      obtain rfl := Option.some.inj (h1.symm.trans k1)
      obtain rfl := Option.some.inj (h2.symm.trans k2)
      rw [h3] at k3
      cases k3
      exact h4.unique h k4

theorem LabelsAt.last {φ : Usize} {root : Root} {all : List Usize} {w : Usize}
    (h : LabelsAt p answer φ root all w) : (all = [] ∧ RootAt p answer φ root w) ∨
      ∃ labels label v definition x, all = labels ++ [label] ∧ LabelsAt p answer φ root labels v ∧
        definitionAt p answer.frames.val v = some definition ∧
        fieldOf definition label = some x ∧ InstanceAt answer ⟨v, x.2.2⟩ w := by
  cases h with
  | root h1 => exact .inl ⟨rfl, h1⟩
  | field h1 h2 h3 h4 => exact .inr ⟨_, _, _, _, _, rfl, h1, h2, h3, h4⟩

theorem LabelsAt.unique (h : IsAnswer p request answer) {φ : Usize} {root : Root}
    {labels : List Usize} {w w' : Usize} (hw : LabelsAt p answer φ root labels w)
    (hw' : LabelsAt p answer φ root labels w') : w = w' := by
  induction hw generalizing w' with
  | root h1 =>
    rcases hw'.last with ⟨-, k1⟩ | ⟨labels, label, v, definition, x, hl, -⟩
    · exact h1.unique h k1
    · simp at hl
  | field h1 h2 h3 h4 ih =>
    rcases hw'.last with ⟨hl, -⟩ | ⟨labels, label, v, definition, x, hl, k1, k2, k3, k4⟩
    · simp at hl
    · obtain ⟨rfl, h5⟩ := List.append_inj' hl rfl
      obtain rfl := List.singleton_inj.mp h5
      obtain rfl := ih k1
      obtain rfl := Option.some.inj (h2.symm.trans k2)
      obtain rfl := Option.some.inj (h3.symm.trans k3)
      exact h4.unique h k4

/-- A path denotes at most one instance in a frame. -/
theorem PathAt.unique (h : IsAnswer p request answer) {φ : Usize} {path : Path} {w w' : Usize}
    (hw : PathAt p answer φ path w) (hw' : PathAt p answer φ path w') : w = w' :=
  LabelsAt.unique h hw hw'

/-! ## Paths in two frames -/

/-- A path denotes in a frame what another does in another frame. -/
def Leads (p : Program) (answer : Answer) (φ : Usize) (path : Path) (φ' : Usize) (path' : Path) :
    Prop := ∀ w, PathAt p answer φ path w → PathAt p answer φ' path' w

theorem Leads.trans {φ φ' φ'' : Usize} {a b c : Path} (h : Leads p answer φ a φ' b)
    (h' : Leads p answer φ' b φ'' c) : Leads p answer φ a φ'' c := fun w hw => h' w (h w hw)

theorem Leads.fits {φ : Usize} {a b : Path} (h : PathFits a b) : Leads p answer φ a φ b := by
  intro w hw
  unfold PathAt at hw ⊢
  rw [← h.1, ← h.2.1]
  exact hw

/-- Frames in which the root denotes the same. -/
theorem Leads.root {φ φ' : Usize} {path : Path}
    (h : ∀ w, RootAt p answer φ path.root w → RootAt p answer φ' path.root w) :
    Leads p answer φ path φ' path := by
  intro w hw
  unfold PathAt at hw ⊢
  generalize path.labels.val = labels at hw ⊢
  induction hw with
  | root h1 => exact .root (h _ h1)
  | field _ h2 h3 h4 ih => exact .field ih h2 h3 h4

/-- The root is not a variable that the first frame does not have. -/
def RootWithin (root : Root) (count : Nat) : Prop := ∀ k, root = .Variable k → k.val < count

/-- Frames of one instance, of which the second has the variables of the first. -/
theorem RootAt.outer {φ k : Usize} {f g : Frame} (hf : answer.frames.val[φ.val]? = some f)
    (hg : answer.frames.val[k.val]? = some g) (hi : g.instance = f.instance) {more : List Bound}
    (hv : g.variables.val = f.variables.val ++ more) {root : Root}
    (hr : RootWithin root f.variables.val.length) (w : Usize) :
    RootAt p answer φ root w ↔ RootAt p answer k root w := by
  have var : ∀ {u : Usize}, root = .Variable u → g.variables.val[u.val]? = f.variables.val[u.val]? := by
    intro u hu
    rw [hv, List.getElem?_append_left (hr u hu)]
  constructor
  · intro h
    cases h with
    | own h1 =>
      obtain rfl := Option.some.inj (h1.symm.trans hf)
      rw [← hi]
      exact .own hg
    | field h1 h2 h3 h4 =>
      obtain rfl := Option.some.inj (h1.symm.trans hf)
      rw [← hi] at h2 h4
      exact .field hg h2 h3 h4
    | ready h1 h2 h3 =>
      obtain rfl := Option.some.inj (h1.symm.trans hf)
      exact .ready hg ((var rfl).trans h2) h3
    | place h1 h2 h3 h4 =>
      obtain rfl := Option.some.inj (h1.symm.trans hf)
      exact .place hg ((var rfl).trans h2) h3 h4
  · intro h
    cases h with
    | own h1 =>
      obtain rfl := Option.some.inj (h1.symm.trans hg)
      rw [hi]
      exact .own hf
    | field h1 h2 h3 h4 =>
      obtain rfl := Option.some.inj (h1.symm.trans hg)
      rw [hi] at h2 h4
      exact .field hf h2 h3 h4
    | ready h1 h2 h3 =>
      obtain rfl := Option.some.inj (h1.symm.trans hg)
      exact .ready hf ((var rfl).symm.trans h2) h3
    | place h1 h2 h3 h4 =>
      obtain rfl := Option.some.inj (h1.symm.trans hg)
      exact .place hf ((var rfl).symm.trans h2) h3 h4

/-- Frames of one instance, for a path whose root is not a variable. -/
theorem RootAt.same_instance {φ k : Usize} {f g : Frame}
    (hf : answer.frames.val[φ.val]? = some f) (hg : answer.frames.val[k.val]? = some g)
    (hi : g.instance = f.instance) {root : Root} (hr : RootWithin root 0) (w : Usize)
    (h : RootAt p answer φ root w) : RootAt p answer k root w := by
  cases h with
  | own h1 =>
    obtain rfl := Option.some.inj (h1.symm.trans hf)
    rw [← hi]
    exact .own hg
  | field h1 h2 h3 h4 =>
    obtain rfl := Option.some.inj (h1.symm.trans hf)
    rw [← hi] at h2 h4
    exact .field hg h2 h3 h4
  | ready => exact absurd (hr _ rfl) (by omega)
  | place => exact absurd (hr _ rfl) (by omega)

/-! ## Terms that spell paths -/

/-- The value of a term that spells a path is the instance that the path denotes. -/
theorem spells_at (h : IsAnswer p request answer) {φ e : Usize} {root : Root} {labels : List Usize}
    (hs : Spells p e root labels) {w : Usize} (hw : InstanceAt answer ⟨φ, e⟩ w) :
    LabelsAt p answer φ root labels w := by
  induction hs generalizing w with
  | own hn ht =>
    obtain ⟨x, hx, hp, hv⟩ := hw
    obtain ⟨node, f, hn', -, -, reads, -, hrule⟩ := h.ruled x hx
    rw [hp] at hn' hrule
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    rw [ht] at hrule
    obtain ⟨f', hf', ha, -⟩ := hrule
    have hv' : (reading x.analysis).outcome = .value (.instance w) := hv
    rw [ha] at hv'
    cases hv'
    exact .root (.own hf')
  | field hn ht =>
    obtain ⟨x, hx, hp, hv⟩ := hw
    obtain ⟨node, f, hn', -, -, reads, -, hrule⟩ := h.ruled x hx
    rw [hp] at hn' hrule
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    rw [ht] at hrule
    obtain ⟨f', definition, y, hf', hd, hy, ha, -⟩ := hrule
    have hv' : (reading x.analysis).outcome = .value (.instance w) := hv
    rw [ha] at hv'
    exact .root (.field hf' hd hy (analysisAt_value hv'))
  | «variable» hn ht =>
    obtain ⟨x, hx, hp, hv⟩ := hw
    obtain ⟨node, f, hn', -, -, reads, -, hrule⟩ := h.ruled x hx
    rw [hp] at hn' hrule
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    rw [ht] at hrule
    obtain ⟨f', b, hf', hb, hforce⟩ := hrule
    have hv' : (reading x.analysis).outcome = .value (.instance w) := hv
    cases hbb : bound b with
    | ready y =>
      rw [hbb] at hforce
      simp only [force, Prod.mk.injEq] at hforce
      rw [hforce.1] at hv'
      cases hv'
      exact .root (.ready hf' hb hbb)
    | place pl =>
      rw [hbb] at hforce
      simp only [force, Prod.mk.injEq] at hforce
      rw [hforce.1] at hv'
      exact .root (.place hf' hb hbb (analysisAt_value hv'))
  | project hn ht _ ih =>
    obtain ⟨x, hx, hp, hv⟩ := hw
    obtain ⟨node, f, hn', -, -, reads, -, hrule⟩ := h.ruled x hx
    rw [hp] at hn' hrule
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    rw [ht] at hrule
    have hv' : (reading x.analysis).outcome = .value (.instance w) := hv
    simp only [Rule, ProjectRule] at hrule
    split at hrule
    · rename_i hnone
      rw [hrule.1] at hv'
      simp [instanceOf, hv'] at hnone
    · rename_i i hi
      obtain ⟨definition, y, hd, hy, ha, -⟩ := hrule
      rw [ha, Explanation.dependent_outcome] at hv'
      refine .field (ih ?_) hd hy (analysisAt_value hv')
      unfold instanceOf at hi
      split at hi
      · rename_i j hj
        cases hi
        exact analysisAt_value hj
      · cases hi

/-! ## Paths of a callee -/

/-- A label after the labels of a path, in the instance that they denote. -/
theorem LabelsAt.append_own {φ i : Usize} {root : Root} {before after : List Usize} {g : Frame}
    (hb : LabelsAt p answer φ root before i) (hg : answer.frames.val[i.val]? = some g)
    (hi : g.instance = i) {w : Usize} (h : LabelsAt p answer i .Own after w) :
    LabelsAt p answer φ root (before ++ after) w := by
  induction h with
  | root h1 =>
    cases h1 with
    | own h1 =>
      obtain rfl := Option.some.inj (h1.symm.trans hg)
      rw [List.append_nil, hi]
      exact hb
  | field _ h2 h3 h4 ih =>
    rw [← List.append_assoc]
    exact .field ih h2 h3 h4

theorem LabelsAt.append_field {φ i l : Usize} {root : Root} {before after : List Usize} {g : Frame}
    (hb : LabelsAt p answer φ root before i) (hg : answer.frames.val[i.val]? = some g)
    (hi : g.instance = i) {definition : Definition} {x : Usize × Ty × Usize}
    (hd : definitionAt p answer.frames.val i = some definition)
    (hx : (fields definition)[l.val]? = some x) (hf : fieldOf definition x.1 = some x) {w : Usize}
    (h : LabelsAt p answer i (.Field l) after w) :
    LabelsAt p answer φ root (before ++ x.1 :: after) w := by
  induction h with
  | root h1 =>
    cases h1 with
    | field h1 h2 h3 h4 =>
      obtain rfl := Option.some.inj (h1.symm.trans hg)
      rw [hi] at h2 h4
      obtain rfl := Option.some.inj (h2.symm.trans hd)
      obtain rfl := Option.some.inj (h3.symm.trans hx)
      exact .field hb hd hf h4
  | field _ h2 h3 h4 ih =>
    rw [← List.cons_append, ← List.append_assoc]
    exact .field ih h2 h3 h4

end

end Lemma.Proofs
