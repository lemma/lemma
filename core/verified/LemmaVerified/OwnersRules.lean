import LemmaVerified.OwnersPaths

/-! The owners of the values that the rules of the terms give, from those of the values that they
read (`CORE.md` 12, theorem 1). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Rules

/-! ## Values owned by the instance of a path -/

/-- The value is a measure with the owner, or a range with an end that is one. -/
inductive HasOwner : Val → Option Usize → Prop
  | measure {q F owner} : HasOwner (.measure q F owner) owner
  | lower {a b owner} : HasOwner a owner → HasOwner (.range a b) owner
  | upper {a b owner} : HasOwner b owner → HasOwner (.range a b) owner

/-- The measures of the value are owned by the instance that the path denotes in the frame. -/
def Owns (p : Program) (answer : Answer) (φ : Usize) (path : Path) (v : Val) : Prop :=
  ∀ owner, HasOwner v owner → ∃ w, owner = some w ∧ PathAt p answer φ path w

/-- The origin of a type of measures, or of ranges of them. -/
def originOf : Base → Option Owned
  | .Measure m => some m.owned
  | .Range (.Measure m) => some m.owned
  | _ => none

/-- An element of a list whose measures are owned by the instance that the path denotes in the
frame. -/
def ElementOwns (p : Program) (answer : Answer) (φ : Usize) (path : Path) : Thunk → Prop
  | .ready v => Owns p answer φ path v
  | .place pl => ∀ node, p.terms.val[pl.term.val]? = some node → ∃ path',
      originOf node.ty.base = some (.By path') ∧ Leads p answer pl.frame path' φ path

/-- A value whose measures, those of its elements too, are owned by the instance that the path
denotes in the frame. -/
structure AllOwned (p : Program) (answer : Answer) (φ : Usize) (path : Path) (v : Val) : Prop where
  owns : Owns p answer φ path v
  elements : ∀ es, v = .list es → ∀ x ∈ es, ElementOwns p answer φ path x

/-- The value of a place is owned by the instance that the path of the type of its term denotes. -/
def PlaceOwned (p : Program) (answer : Answer) (pl : Place) (v : Val) : Prop :=
  ∀ node path, p.terms.val[pl.term.val]? = some node →
    originOf node.ty.base = some (.By path) → AllOwned p answer pl.frame path v

/-- The values of the places that are read are. -/
def ReadsOwned (p : Program) (answer : Answer) (α : Analyses) (reads : List (Place × Bool)) : Prop :=
  ∀ x ∈ reads, ∀ v, (α x.1).outcome = .value v → PlaceOwned p answer x.1 v

section

variable {p : Program} {request : Request} {limits : planning.Limits} {answer : Answer}
  {α : Analyses} {φ φ' : Usize} {path path' : Path} {v : Val}

theorem Owns.lead (h : Owns p answer φ path v) (hl : Leads p answer φ path φ' path') :
    Owns p answer φ' path' v := by
  intro owner ho
  obtain ⟨w, hw, hp⟩ := h owner ho
  exact ⟨w, hw, hl w hp⟩

theorem ElementOwns.lead {x : Thunk} (h : ElementOwns p answer φ path x)
    (hl : Leads p answer φ path φ' path') : ElementOwns p answer φ' path' x := by
  cases x with
  | ready v => exact Owns.lead h hl
  | place pl =>
    intro node hn
    obtain ⟨a, ha, hla⟩ := h node hn
    exact ⟨a, ha, hla.trans hl⟩

theorem AllOwned.lead (h : AllOwned p answer φ path v) (hl : Leads p answer φ path φ' path') :
    AllOwned p answer φ' path' v :=
  ⟨h.owns.lead hl, fun es he x hx => (h.elements es he x hx).lead hl⟩

/-- A value that is no list. -/
theorem AllOwned.item (h : Owns p answer φ path v) (hl : ∀ es, v ≠ .list es) :
    AllOwned p answer φ path v := ⟨h, fun es he => absurd he (hl es)⟩

/-- A list. -/
theorem AllOwned.list {es : List Thunk} (h : ∀ x ∈ es, ElementOwns p answer φ path x) :
    AllOwned p answer φ path (.list es) := by
  refine ⟨fun owner ho => (by cases ho), fun es' he x hx => ?_⟩
  cases he
  exact h x hx

theorem AllOwned.measure {q : ℚ} {F w : Usize} (h : PathAt p answer φ path w) :
    AllOwned p answer φ path (.measure q F (some w)) := by
  refine .item (fun owner ho => ?_) (by simp)
  cases ho
  exact ⟨w, rfl, h⟩

/-! ## Types with a path -/

theorem owned_fits {a b : Owned} (h : OwnedFits a b) (hb : b = .By path) :
    ∃ path', a = .By path' ∧ PathFits path' path := by
  cases h with
  | none => cases hb
  | by' h =>
    cases hb
    exact ⟨_, rfl, h⟩
  | several => cases hb

theorem origin_fits {a b : Base} (h : BaseFits a b) (hb : originOf b = some (.By path)) :
    ∃ path', originOf a = some (.By path') ∧ PathFits path' path := by
  cases h with
  | measure h =>
    simp only [originOf, Option.some.injEq] at hb ⊢
    exact owned_fits h.2 hb
  | range h =>
    cases h with
    | measure h =>
      simp only [originOf, Option.some.injEq] at hb ⊢
      exact owned_fits h.2 hb
    | _ => simp [originOf] at hb
  | _ => simp [originOf] at hb

theorem origin_kind {T : Ty} {k : Rules.Kind} (h : kindOfType T = some k) :
    originOf T.base ≠ some (.By path) := by
  unfold kindOfType at h
  split at h
  · intro ho
    unfold originOf at ho
    split at ho <;> rename_i hb
    · rw [hb] at h; simp [baseKind] at h
    · rw [hb] at h; simp [baseKind] at h
    · simp at ho
  · cases h

theorem origin_free {T : Ty} (h : Free T) : originOf T.base ≠ some (.By path) := by
  intro ho
  unfold originOf at ho
  split at ho <;> rename_i m hb
  · exact h.2 m (by simp [measureOf, hb]) ⟨path, by simpa using ho⟩
  · exact h.2 m (by simp [measureOf, hb]) ⟨path, by simpa using ho⟩
  · simp at ho

theorem origin_root {scope : Usize} {T : Ty} (h : WellFormedType p scope T)
    (ho : originOf T.base = some (.By path)) :
    RootWithin path.root (variablesOf p scope).length := by
  have hm : ∀ m, MeasureIn p scope m → m.owned = .By path →
      RootWithin path.root (variablesOf p scope).length := by
    rintro m ⟨-, -, h⟩ hmo k hk
    unfold OwnedIn at h
    rw [hmo] at h
    have := h.1
    rw [hk] at this
    exact this
  unfold originOf at ho
  unfold WellFormedType at h
  split at ho <;> rename_i hb
  · rw [hb] at h; exact hm _ h (by simpa using ho)
  · rw [hb] at h; exact hm _ h (by simpa using ho)
  · simp at ho

/-- A place that is read with a term whose type fits. -/
theorem ReadsOwned.pass {reads : List (Place × Bool)} (h : ReadsOwned p answer α reads) {pl : Place}
    {b : Bool} (hr : (pl, b) ∈ reads) (hv : (α pl).outcome = .value v) {T : Base} {node : Node}
    (hn : p.terms.val[pl.term.val]? = some node) (hf : BaseFits node.ty.base T)
    (ho : originOf T = some (.By path)) :
    ∃ path', PathFits path' path ∧ AllOwned p answer pl.frame path' v := by
  obtain ⟨path', hp', hfits⟩ := origin_fits hf ho
  exact ⟨path', hfits, h _ hr v hv node path' hn hp'⟩

/-- The same, in the frame itself. -/
theorem ReadsOwned.same {reads : List (Place × Bool)} (h : ReadsOwned p answer α reads) {e : Usize}
    {b : Bool} (hr : ((⟨φ, e⟩ : Place), b) ∈ reads) (hv : (α ⟨φ, e⟩).outcome = .value v)
    {T : Base} {node : Node} (hn : p.terms.val[e.val]? = some node) (hf : BaseFits node.ty.base T)
    (ho : originOf T = some (.By path)) : AllOwned p answer φ path v := by
  obtain ⟨path', hfits, hown⟩ := h.pass hr hv hn hf ho
  exact hown.lead (.fits hfits)

/-! ## Combinators -/

theorem strict_value {ps : List Place} {f : List Val → Out}
    (h : (strict (ps.map α) f).outcome = .value v) : ∃ vs,
      List.Forall₂ (fun pl v => (α pl).outcome = .value v) ps vs ∧ f vs = .value v ∧
      ∀ pl ∈ ps, (pl, true) ∈ primitiveReads α ps := by
  simp only [strict, Explanation.analysis_outcome] at h
  have hall : ∀ a ∈ readUntil Reading.Definitive (ps.map α), a.isValue := by
    intro a ha
    cases ho : a.outcome with
    | value w => exact ⟨w, ho⟩
    | veto r =>
      obtain ⟨r', hr'⟩ := Stability.strictOut_vetoes (f := f) ha ⟨r, ho⟩
      rw [h] at hr'
      cases hr'
  have nhard : ∀ a : Reading, a.isValue → ¬ a.Hard := by
    rintro a ⟨w, hw⟩ hh
    exact hh (by simp [Reading.hard, hw])
  have heq := Provenance.readUntil_eq (stops := Reading.Definitive) (l := ps.map α)
    fun a ha hd => nhard a (hall a ha) hd.2
  rw [heq] at hall h
  rw [Stability.strictOut_values hall] at h
  refine ⟨_, ?_, h, fun pl hpl => ?_⟩
  · clear h heq
    induction ps with
    | nil => exact .nil
    | cons pl ps ih =>
      obtain ⟨w, hw⟩ := hall (α pl) (by simp)
      rw [List.map_cons, List.filterMap_cons_some (b := w) (by simp [Reading.value?, hw])]
      exact .cons hw (ih fun a ha => hall a (by simp only [List.map_cons, List.mem_cons]; exact .inr ha))
  · unfold primitiveReads walkReads
    rw [heq, Provenance.demandUntil_eq fun a ha => nhard a (hall a ha)]
    clear h heq hall
    induction ps with
    | nil => simp at hpl
    | cons q ps ih =>
      rcases List.mem_cons.mp hpl with rfl | hpl
      · simp
      · simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
        exact .inr (ih hpl)

theorem choose_value {ps : List (Place × Place)} {d : Option Place} {w : Bool}
    (h : (choose α ps d).outcome = .value v) : ∃ pl b, (pl, b) ∈ chooseReads α ps d w ∧
      (α pl).outcome = .value v ∧ (d = some pl ∨ ∃ c, (c, pl) ∈ ps) := by
  induction ps generalizing w with
  | nil =>
    cases d with
    | none => simp [choose, ending, fixed] at h
    | some d => exact ⟨d, w, by simp [chooseReads, endingReads], h, .inl rfl⟩
  | cons cb ps ih =>
    obtain ⟨c, b⟩ := cb
    simp only [choose, Explanation.branch_outcome] at h
    have rest : ∀ u, (choose α ps d).outcome = .value v →
        (∀ x, x ∈ chooseReads α ps d u → x ∈ chooseReads α ((c, b) :: ps) d w) →
        ∃ pl b', (pl, b') ∈ chooseReads α ((c, b) :: ps) d w ∧ (α pl).outcome = .value v ∧
          (d = some pl ∨ ∃ c', (c', pl) ∈ (c, b) :: ps) := by
      intro u hr hsub
      obtain ⟨pl, b', h1, h2, h3⟩ := ih (w := u) hr
      refine ⟨pl, b', hsub _ h1, h2, ?_⟩
      rcases h3 with h3 | ⟨c', h3⟩
      · exact .inl h3
      · exact .inr ⟨c', List.mem_cons_of_mem _ h3⟩
    split at h
    · rename_i hc
      by_cases hs : (α c).Settled
      · exact ⟨b, w, by simp [chooseReads, hs, hc], h, .inr ⟨c, by simp⟩⟩
      · exact ⟨b, w && true, by simp [chooseReads, hs, hc], h, .inr ⟨c, by simp⟩⟩
    · rename_i x hx hc
      have hx' : x ≠ .boolean true := hx
      by_cases hs : (α c).Settled
      · refine rest w h fun y hy => ?_
        simp [chooseReads, hs, hc, hx', hy]
      · refine rest (w && true) h fun y hy => ?_
        simp only [chooseReads, hs, ite_false, List.mem_cons]
        refine .inr (.inr ?_)
        simpa [hc, hx'] using hy
    · cases h

/-! ## Values and frames -/

theorem EvalAnswer.framesOk (h : EvalAnswer p limits request answer) :
    FramesOk p request answer.frames.val := by
  obtain ⟨plan, owners, t, outlets, rfl, -, -, hok, rfl⟩ := h.table
  exact hok.made

/-- The value of a place has the type of its term. -/
theorem EvalAnswer.value_typed (h : EvalAnswer p limits request answer) {pl : Place}
    (hv : (analysisAt answer.entries.val pl).outcome = .value v) {node : Node}
    (hn : p.terms.val[pl.term.val]? = some node) :
    ∃ key w, val w = v ∧ ValueIs p answer.frames.val key w node.ty := by
  obtain ⟨e, he, rfl, hve⟩ := analysisAt_value hv
  have ht := h.typed he node hn
  cases ho : e.analysis.outcome with
  | Veto r => rw [ho] at hve; simp [out] at hve
  | Value w =>
    rw [ho] at hve
    simp only [out, Out.value.injEq] at hve
    exact ⟨_, w, hve, ht w ho⟩

theorem item_not_list (i : Item) (es : List Thunk) : item i ≠ .list es := by
  cases i <;> simp [item, measureVal]

theorem value_no_list {frames : List Frame} {key : Key} {w : Value} {T : Ty}
    (h : ValueIs p frames key w T) (hl : T.list = none) : ∀ es, val w ≠ .list es := by
  cases h with
  | item => exact fun es => item_not_list _ es
  | list h => exact absurd hl h

theorem value_list {frames : List Frame} {key : Key} {w : Value} {T : Ty}
    (h : ValueIs p frames key w T) (hl : T.list ≠ none) : ∃ es : alloc.vec.Vec Element,
      val w = .list (es.val.map element) := by
  cases h with
  | item h => exact absurd h hl
  | list => exact ⟨_, rfl⟩

/-- The definition of the instance of a frame. -/
theorem frame_definition (hp : ∀ site, failing p site = none) {frames : List Frame} {i : Nat}
    {f : Frame} {scope : Scope} (hf : FrameOk p frames i f scope) {d : Usize}
    (hd : definitionOf scope = some d) : ∃ inst definition,
      frames[f.instance.val]? = some inst ∧ inst.instance = f.instance ∧
      p.definitions.val[d.val]? = some definition ∧
      definitionAt p frames f.instance = some definition ∧
      scopeDefinition p f.scope = some definition := by
  obtain ⟨inst, definition, h1, h2, h3, h4, -⟩ := hf.instance' d hd
  refine ⟨inst, definition, h1, h2, h3, ?_, ?_⟩
  · have hs := (scopes_of hp h3).1
    unfold definitionAt
    simp [h1, h4, hs, definitionOf, h3]
  · have := hf.atScope
    unfold scopeAt at this
    simp [scopeDefinition, this, hd, h3]

theorem scopeDefinition_some {scope : Usize} {definition : Definition}
    (h : scopeDefinition p scope = some definition) : ∃ s d, p.scopes.val[scope.val]? = some s ∧
      definitionOf s = some d ∧ p.definitions.val[d.val]? = some definition := by
  unfold scopeDefinition at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, d, hd, h⟩ := h
  exact ⟨s, d, hs, hd, h⟩

/-- The fields of a definition have the types that they are declared with. -/
theorem field_typed (hp : ∀ site, failing p site = none) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {x : Usize × Ty × Usize}
    (hx : x ∈ fields definition) : HasType p x.2.2 x.2.1 ∧
      ∀ path, originOf x.2.1.base = some (.By path) → RootWithin path.root 0 := by
  obtain ⟨⟨-, -, hv, -⟩, -, hty⟩ := premises_definition hp hd
  have wf : ∀ T, WellFormedType p definition.scope T → ∀ path, originOf T.base = some (.By path) →
      RootWithin path.root 0 := by
    intro T hT path ho
    have := origin_root hT ho
    rwa [hv] at this
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, -, -, -, -, h6, -⟩ := hty.1 q hq
    exact ⟨h6, wf _ h1⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := hty.2.1 q hq
    exact ⟨h2, wf _ h1⟩

/-- The field at a position is the one of its label. -/
theorem field_label (hp : ∀ site, failing p site = none) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {l : Usize} {x : Usize × Ty × Usize}
    (hx : (fields definition)[l.val]? = some x) : fieldOf definition x.1 = some x := by
  obtain ⟨⟨-, -, -, -, hnd, -⟩, -, -⟩ := premises_definition hp hd
  have hm := List.mem_of_getElem? hx
  unfold fieldOf
  cases hf : (fields definition).find? (fun f => f.1 = x.1) with
  | none => exact absurd (List.find?_eq_none.mp hf x hm) (by simp)
  | some y =>
    have hy := List.find?_some hf
    simp only [decide_eq_true_eq] at hy
    rw [List.inj_on_of_nodup_map hnd (List.mem_of_find?_eq_some hf) hm hy]

/-! ## Reads of other places -/

/-- 7.9: a field of the instance of the frame. -/
theorem read_owned (hp : ∀ site, failing p site = none) {place : Place} {f : Frame} {scope : Scope}
    {node : Node} {l : Usize} (hf : answer.frames.val[place.frame.val]? = some f)
    (hok : FrameOk p answer.frames.val place.frame.val f scope) (hs : f.scope = node.scope)
    (ht : node.term = .Read l) (hty : Typed p node) {a : Reading} {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val α place a reads node.term)
    (hreads : ReadsOwned p answer α reads) (hv : a.outcome = .value v)
    (ho : originOf node.ty.base = some (.By path)) : AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨f', definition, x, hf', hd, hx, ha, hre⟩ := hr
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  obtain ⟨definition', x', hd', hx', hsub⟩ := hty
  rw [← hs] at hd'
  obtain ⟨s, d, hsc, hdo, hdd⟩ := scopeDefinition_some hd'
  obtain rfl : s = scope := by
    have := hok.atScope
    unfold scopeAt at this
    exact Option.some.inj (hsc.symm.trans this)
  obtain ⟨inst, D, h1, h2, h3, h4, -⟩ := frame_definition hp hok hdo
  obtain rfl := Option.some.inj (h3.symm.trans hdd)
  obtain rfl := Option.some.inj (h4.symm.trans hd)
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  obtain ⟨⟨n, hn, hfit⟩, hroot⟩ := field_typed hp hdd (List.mem_of_getElem? hx)
  obtain ⟨b, hb, hbf⟩ := origin_fits hsub.2 ho
  subst hre
  rw [ha] at hv
  obtain ⟨c, hcf, hown⟩ := hreads.pass List.mem_cons_self hv hn hfit.2 hb
  refine hown.lead ((Leads.fits hcf).trans (Leads.trans (Leads.root fun w hw => ?_) (.fits hbf)))
  exact hw.same_instance h1 hf h2.symm (hroot b hb) w

/-- 7.9: a projection. -/
theorem project_owned (h : EvalAnswer p limits request answer)
    (hp : ∀ site, failing p site = none) {place : Place} {node : Node} {e label : Usize}
    {ds : alloc.vec.Vec Usize} (ht : node.term = .Project e label ds) (hty : Typed p node)
    {a : Reading} {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) place a reads node.term)
    (hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨⟨operand, hon, hol, hob⟩, hlift⟩ := hty
  simp only [Rule, ProjectRule] at hr
  have hinst : ∀ {i : Usize}, instanceOf (analysisAt answer.entries.val ⟨place.frame, e⟩) = some i →
      (analysisAt answer.entries.val ⟨place.frame, e⟩).outcome = .value (.instance i) := by
    intro i hi
    unfold instanceOf at hi
    split at hi
    · rename_i j hj
      cases hi
      exact hj
    · cases hi
  split at hr
  · rename_i hnone
    rw [hr.1] at hv
    obtain ⟨key, w, rfl, hw⟩ := h.value_typed hv hon
    generalize operand.ty = T at hol hob hw
    obtain ⟨list, base⟩ := T
    simp only at hol hob
    exfalso
    cases hw with
    | item _ hi =>
      simp only at hi
      cases hob with
      | instance' => cases hi <;> simp_all [baseKind, instanceOf, val, item]
      | rowInstance => cases hi <;> simp_all [baseKind, instanceOf, val, item]
    | list hl => exact hl hol
  · rename_i i hi
    obtain ⟨definition, x, hd, hx, ha, hre⟩ := hr
    have hvi := hinst hi
    -- the definition of the instance
    obtain ⟨g, d, hg, hgs, hmem⟩ : ∃ g d, answer.frames.val[i.val]? = some g ∧
        scopeAt p g = some (.Definition d) ∧ d ∈ ds.val := by
      obtain ⟨key, w, hwv, hw⟩ := h.value_typed hvi hon
      generalize operand.ty = T at hob hw
      cases hw with
      | item _ hii =>
        rename_i it _
        cases it <;> simp [val, item, measureVal] at hwv
        subst hwv
        generalize T.base = B at hob hii
        cases hii with
        | instance' q1 q2 q3 =>
          cases hob with
          | instance' q4 => exact ⟨_, _, q1, q2, q4 _ q3⟩
        | row q1 q2 =>
          cases hob with
          | rowInstance q4 => exact ⟨_, _, q1, q2, q4⟩
      | list => simp [val] at hwv
    obtain ⟨scope, hgok⟩ := h.framesOk.each _ _ hg
    obtain rfl : scope = .Definition d := Option.some.inj (hgok.atScope.symm.trans hgs)
    have hgi : g.instance = i := UScalar.eq_of_val_eq (hgok.own d rfl)
    obtain ⟨inst, D, -, -, h3, h4, -⟩ := frame_definition hp hgok rfl
    rw [hgi, hd] at h4
    obtain rfl := Option.some.inj h4
    obtain ⟨D', x', hD', hx', hfits⟩ := hlift d hmem
    obtain rfl := Option.some.inj (h3.symm.trans hD')
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    -- the origin of the field
    have hxm : x ∈ fields definition := by
      unfold fieldOf at hx
      exact List.mem_of_find?_eq_some hx
    obtain ⟨⟨n, hn, hfit⟩, -⟩ := field_typed hp h3 hxm
    rw [ha, Explanation.dependent_outcome] at hv
    subst hre
    have lifted : ∀ (m m' : MeasureType), originOf x.2.1.base = some m.owned →
        LiftOwned p e definition m.owned m'.owned → m'.owned = .By path →
        AllOwned p answer place.frame path v := by
      intro m m' hm hlo hm'
      unfold LiftOwned at hlo
      split at hlo
      · rename_i inner hinner
        rw [hinner] at hm
        rcases hlo with hlo | ⟨path', before, after, hlo, -, hjoin, hlab, hsp⟩
        · rw [hm'] at hlo; cases hlo
        · rw [hm'] at hlo
          cases hlo
          obtain ⟨c, hcf, hown⟩ := hreads.pass (List.mem_cons_of_mem _ List.mem_cons_self) hv hn
            hfit.2 hm
          refine hown.lead ((Leads.fits hcf).trans fun w hw => ?_)
          have hbefore := spells_at h.isAnswer hsp (analysisAt_value hvi)
          unfold PathAt at hw ⊢
          rw [hlab]
          unfold joined at hjoin
          split at hjoin <;> rename_i hroot
          · cases hjoin
            rw [hroot] at hw
            exact hbefore.append_own hg hgi hw
          · rename_i l
            obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hjoin
            rw [hroot] at hw
            exact hbefore.append_field hg hgi hd hy (field_label hp h3 hy) hw
          · cases hjoin
      · rename_i hnb
        rw [hm'] at hlo
        obtain ⟨c, hc, -⟩ := owned_fits hlo rfl
        exact absurd hc (hnb c)
    unfold LiftFits at hfits
    split at hfits
    · rename_i m hm
      obtain ⟨-, m', hm', -, hlo⟩ := hfits
      rw [hm'] at ho
      exact lifted m m' (by rw [hm]; rfl) hlo (by simpa [originOf] using ho)
    · rename_i m hm
      obtain ⟨-, m', hm', -, hlo⟩ := hfits
      rw [hm'] at ho
      exact lifted m m' (by rw [hm]; rfl) hlo (by simpa [originOf] using ho)
    · rename_i hn1 hn2
      obtain ⟨b, hb, -⟩ := origin_fits hfits.1.2 ho
      exfalso
      unfold originOf at hb
      split at hb
      · rename_i m hm; exact hn1 m hm
      · rename_i m hm; exact hn2 m hm
      · simp at hb

end

end Lemma.Proofs
