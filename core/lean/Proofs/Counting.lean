import Proofs.Basic
import Proofs.LibraryFinite
import Specification.Frames

/-! The number of places of the frames that an evaluation makes (`CORE.md` 6.6). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Specification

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

theorem root_listed {p : Program} (hp : ∀ site, failing p site = none) :
    ApplicationsListed p p.applications.val none := by
  obtain ⟨-, -, -, -, hl, -⟩ := root_scoped hp
  exact hl

theorem eq_root {scope : Scope} (h : definitionOf scope = none) : scope = .Root := by
  cases scope <;> simp [definitionOf] at h ⊢

/-- An application is not in the body of a list operator, and is named by its position. -/
theorem applied_scoped {p : Program} (hp : ∀ site, failing p site = none) {e : Usize} {node : Node}
    {application : Application} (he : p.terms.val[e.val]? = some node)
    (ha : node.term = .Apply application) : ∃ scope, p.scopes.val[node.scope.val]? = some scope ∧
      ApplicationScoped p e scope application ∧
      application.definition.val < p.definitions.val.length := by
  obtain ⟨scope, hs, -, hm⟩ := term_scoped hp he
  rw [ha] at hm
  obtain ⟨hm, -, callee, hc, -⟩ := hm
  exact ⟨scope, hs, hm, (List.getElem?_eq_some_iff.mp hc).1⟩

/-- An application is at its name among the applications of the owner of its scope. -/
theorem application_owned {p : Program} {e : Usize} {scope : Scope} {application : Application}
    (hm : ApplicationScoped p e scope application) {owner : intake.Owner}
    (ho : owner.definition = definitionOf scope) :
    (ownApplications p owner)[application.name.val]? = some e := by
  obtain ⟨-, hm⟩ := hm
  unfold ownApplications
  rw [ho]
  split at hm
  · exact hm.2
  · obtain ⟨-, definition, hdef, hl⟩ := hm
    simp only [hdef]
    exact hl

/-! ## How frames are made, read -/

/-- The scope is not that of the body of a list operator. -/
def NotBody (scope : Scope) : Prop := ∀ e d, scope ≠ .Body e d

section

variable {p : Program} {request : Request} {frames : List Frame}

theorem _root_.Lemma.Specification.FrameTree.atRoot (h : FrameTree p request frames) {i : Nat} {f : Frame}
    (hi : frames[i]? = some f) (hs : scopeAt p f = some .Root) :
    f.origin = .Root ∧ f.part = some 0#usize := by
  simpa only [Made, hs] using h.made i f hi

theorem _root_.Lemma.Specification.FrameTree.atDefinition (h : FrameTree p request frames) {i : Nat} {f : Frame} {d : Usize}
    (hi : frames[i]? = some f) (hs : scopeAt p f = some (.Definition d)) :
    IsMade p request frames i d f.origin f.part := by
  simpa only [Made, hs] using h.made i f hi

theorem _root_.Lemma.Specification.FrameTree.atProvider (h : FrameTree p request frames) {i : Nat} {f : Frame} {d : Usize}
    (hi : frames[i]? = some f) (hs : scopeAt p f = some (.Provider d)) :
    IsMade p request frames i d f.origin f.part ∧
      ∃ (j : Nat) (f' : Frame), frames[j]? = some f' ∧
        scopeAt p f' = some (.Definition d) ∧ f'.origin = f.origin := by
  simpa only [Made, hs] using h.made i f hi

theorem _root_.Lemma.Specification.FrameTree.atPredicate (h : FrameTree p request frames) {i : Nat} {f : Frame} {d x : Usize}
    (hi : frames[i]? = some f) (hs : scopeAt p f = some (.Predicate d x)) :
    ∃ place caller definition parameter,
      f.origin = .Predicate place ∧ frames[place.frame.val]? = some caller ∧
      place.frame.val < i ∧ scopeAt p caller = some (.Definition d) ∧
      p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term ∧
      f.part = caller.part := by
  simpa only [Made, hs] using h.made i f hi

theorem _root_.Lemma.Specification.FrameTree.atBody (h : FrameTree p request frames) {i : Nat} {f : Frame} {e d : Usize}
    (hi : frames[i]? = some f) (hs : scopeAt p f = some (.Body e d)) :
    ∃ place j caller node each list,
      f.origin = .Element place j ∧ place.term = e ∧
      frames[place.frame.val]? = some caller ∧ place.frame.val < i ∧
      p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧ caller.scope = node.scope ∧
      p.terms.val[each.list.val]? = some list ∧ j.val < lengthOf list.ty := by
  simpa only [Made, hs] using h.made i f hi

/-- A frame has a scope of the program. -/
theorem _root_.Lemma.Specification.FrameTree.hasScope (h : FrameTree p request frames) {i : Nat} {f : Frame}
    (hi : frames[i]? = some f) : ∃ scope, scopeAt p f = some scope := by
  have hm := h.made i f hi
  unfold Made at hm
  cases hs : scopeAt p f with
  | none => rw [hs] at hm; exact hm.elim
  | some scope => exact ⟨scope, rfl⟩

/-- The instance frames of a definition have its scope. -/
theorem instance_scope (h : FrameTree p request frames) {i j : Nat} {f g : Frame} {d : Usize}
    (hi : frames[i]? = some f) (hj : frames[j]? = some g)
    (hf : scopeAt p f = some (.Definition d)) (hg : scopeAt p g = some (.Definition d)) :
    f.scope = g.scope := by
  obtain ⟨definition, hd, hs⟩ := h.own i f d hi hf
  obtain ⟨definition', hd', hs'⟩ := h.own j g d hj hg
  obtain rfl : definition = definition' := Option.some.inj (hd.symm.trans hd')
  exact hs.trans hs'.symm

theorem instance_once (h : FrameTree p request frames) {i j : Nat}
    {f g : Frame} {d : Usize} (hi : frames[i]? = some f) (hj : frames[j]? = some g)
    (hf : scopeAt p f = some (.Definition d)) (hg : scopeAt p g = some (.Definition d))
    (ho : f.origin = g.origin) : i = j :=
  h.once i j f g hi hj (instance_scope h hi hj hf hg) ho

/-! ## The parts of frames -/

variable {rows : Nat} {owners : List intake.Owner}

/-- The owner of the part of an instance. -/
def OwnerOf (owner : intake.Owner) (d : Usize) (origin : Origin) : Prop :=
  owner.definition = some d ∧
  (∀ place, origin = .Application place → owner.application = some place.term) ∧
  (origin = .Root → owner.application = none) ∧
  ∀ place j, origin = .Row place j → owner.application = none

/-- The part of an instance, from the part of the frame that makes it. -/
theorem made_cases (hp : ∀ site, failing p site = none)
    {i : Nat} {d m : Usize} {origin : Origin}
    (callers : ∀ k < i, ∀ g n scope, frames[k]? = some g → g.part = some n →
      scopeAt p g = some scope → NotBody scope →
      ∃ owner, owners[n.val]? = some owner ∧ owner.definition = definitionOf scope)
    (hm : IsMade p request frames i d origin (some m)) :
    (origin = .Root ∧ p.root = d ∧ m = 1#usize) ∨
    (∃ place node application caller scope n owner, origin = .Application place ∧
      p.terms.val[place.term.val]? = some node ∧ node.term = .Apply application ∧
      application.definition = d ∧ frames[place.frame.val]? = some caller ∧
      place.frame.val < i ∧ caller.scope = node.scope ∧ scopeAt p caller = some scope ∧
      NotBody scope ∧ caller.part = some n ∧
      refOf request (.child n.val application.name.val) = some m ∧
      owners[n.val]? = some owner ∧
      (ownApplications p owner)[application.name.val]? = some place.term) ∨
    (∃ place j caller d' definition x parameter n owner, origin = .Row place j ∧
      frames[place.frame.val]? = some caller ∧ place.frame.val < i ∧
      scopeAt p caller = some (.Definition d') ∧ p.definitions.val[d'.val]? = some definition ∧
      definition.parameters.val[x]? = some parameter ∧ place.term = parameter.given ∧
      rowDefinition parameter.declared = some d ∧ caller.part = some n ∧
      refOf request (.row n.val x j.val) = some m ∧
      owners[n.val]? = some owner ∧ owner.definition = some d') := by
  cases origin with
  | Root =>
    obtain ⟨hr, h1⟩ := hm
    exact .inl ⟨rfl, hr, Option.some.inj h1⟩
  | Application place =>
    obtain ⟨node, application, caller, hn, ha, hd, hc, hlt, hs, hpart⟩ := hm
    obtain ⟨n, hcn, hchild⟩ := hpart m rfl
    obtain ⟨scope, hscope, happ, -⟩ := applied_scoped hp hn ha
    have hat : scopeAt p caller = some scope := by rw [scopeAt, hs, hscope]
    obtain ⟨owner, howner, hdef⟩ := callers _ hlt caller n scope hc hcn hat happ.1
    exact .inr (.inl ⟨place, node, application, caller, scope, n, owner, rfl, hn, ha, hd, hc, hlt,
      hs, hat, happ.1, hcn, hchild, howner, application_owned happ hdef⟩)
  | Row place j =>
    obtain ⟨caller, d', definition, x, parameter, n, m', hc, hlt, hat, hdef, hx, ht, hr, hcn, hm',
      hrow⟩ := hm
    obtain rfl := Option.some.inj hm'
    obtain ⟨owner, howner, hod⟩ := callers _ hlt caller n _ hc hcn hat (by intro e d; simp)
    exact .inr (.inr ⟨place, j, caller, d', definition, x, parameter, n, owner, rfl, hc, hlt, hat,
      hdef, hx, ht, hr, hcn, hrow, howner, hod⟩)
  | Predicate place => exact hm.elim
  | Element place j => exact hm.elim

theorem made_owner (hp : ∀ site, failing p site = none) (ho : OwnersOk p rows request owners)
    {i : Nat} {d m : Usize} {origin : Origin}
    (callers : ∀ k < i, ∀ g n scope, frames[k]? = some g → g.part = some n →
      scopeAt p g = some scope → NotBody scope →
      ∃ owner, owners[n.val]? = some owner ∧ owner.definition = definitionOf scope)
    (hm : IsMade p request frames i d origin (some m)) :
    ∃ owner, owners[m.val]? = some owner ∧ OwnerOf owner d origin := by
  rcases made_cases hp callers hm with ⟨rfl, hr, rfl⟩ |
    ⟨place, node, application, caller, scope, n, owner, rfl, hn, ha, hd, -, -, -, -, -, -, href,
      howner, hown⟩ |
    ⟨place, j, caller, d', definition, x, parameter, n, owner, rfl, -, -, -, hdef, hx, -, hr, -,
      href, howner, hod⟩
  · exact ⟨_, ho.instance', by simp [OwnerOf, hr]⟩
  · obtain ⟨-, -, other, hother, e, d', he, hd', rfl⟩ := ho.ref _ m owner href howner
    obtain rfl : e = place.term := Option.some.inj (he.symm.trans hown)
    have hby : appliedBy p place.term = some d := by simp [appliedBy, hn, ha, hd]
    obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hby)
    refine ⟨_, hother, by simp [OwnerOf]⟩
  · obtain ⟨-, -, other, hother, d₁, definition₁, parameter₁, d₂, h₁, h₂, h₃, h₄, rfl⟩ :=
      ho.ref _ m owner href howner
    obtain rfl : d₁ = d' := Option.some.inj (h₁.symm.trans hod)
    obtain rfl : definition₁ = definition := Option.some.inj (h₂.symm.trans hdef)
    obtain rfl : parameter₁ = parameter := Option.some.inj (h₃.symm.trans hx)
    obtain rfl : d₂ = d := Option.some.inj (h₄.symm.trans hr)
    refine ⟨_, hother, by simp [OwnerOf]⟩

/-- The part of a frame that is not of a body has an owner of the definition of its scope. -/
theorem part_owner (hp : ∀ site, failing p site = none) (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) {i : Nat} {f : Frame} {m : Usize} {scope : Scope}
    (hi : frames[i]? = some f) (hm : f.part = some m) (hs : scopeAt p f = some scope)
    (hb : NotBody scope) :
    ∃ owner, owners[m.val]? = some owner ∧ owner.definition = definitionOf scope := by
  induction i using Nat.strong_induction_on generalizing f m scope with
  | _ i ih =>
    have callers : ∀ k < i, ∀ g n scope, frames[k]? = some g → g.part = some n →
        scopeAt p g = some scope → NotBody scope →
        ∃ owner, owners[n.val]? = some owner ∧ owner.definition = definitionOf scope :=
      fun k hk _ _ _ hg hn hs hb => ih k hk hg hn hs hb
    cases scope with
    | Root =>
      obtain rfl := Option.some.inj ((h.atRoot hi hs).2.symm.trans hm)
      exact ⟨_, ho.root, rfl⟩
    | Definition d =>
      have hmade := h.atDefinition hi hs
      rw [hm] at hmade
      obtain ⟨owner, howner, hd, -⟩ := made_owner hp ho callers hmade
      exact ⟨owner, howner, hd⟩
    | Provider d =>
      have hmade := (h.atProvider hi hs).1
      rw [hm] at hmade
      obtain ⟨owner, howner, hd, -⟩ := made_owner hp ho callers hmade
      exact ⟨owner, howner, hd⟩
    | Predicate d x =>
      obtain ⟨place, caller, _, _, -, hc, hlt, hat, -, -, -, hpart⟩ := h.atPredicate hi hs
      exact callers _ hlt caller m (.Definition d) hc (hpart.symm.trans hm) hat
        (by intro e d; simp)
    | Body e d => exact (hb e d rfl).elim

/-- The owner of the part of an instance is of the application that makes it, if one does. -/
theorem instance_owner (hp : ∀ site, failing p site = none) (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) {i : Nat} {d m : Usize} {origin : Origin}
    (hm : IsMade p request frames i d origin (some m)) :
    ∃ owner, owners[m.val]? = some owner ∧ OwnerOf owner d origin :=
  made_owner hp ho (fun _ _ _ _ _ hg hn hs hb => part_owner hp ho h hg hn hs hb) hm

/-- The part of an instance frame has an owner of its definition, with the application that makes
the instance, or none for the root instance and for a row. -/
theorem definition_part_owner (hp : ∀ site, failing p site = none)
    (ho : OwnersOk p rows request owners) (h : FrameTree p request frames) {i : Nat} {f : Frame}
    {d m : Usize} (hi : frames[i]? = some f) (hm : f.part = some m)
    (hs : scopeAt p f = some (.Definition d)) :
    ∃ owner, owners[m.val]? = some owner ∧ OwnerOf owner d f.origin := by
  have hmade := h.atDefinition hi hs
  rw [hm] at hmade
  exact instance_owner hp ho h hmade

/-- The instances of a part have one origin. -/
theorem made_once (hp : ∀ site, failing p site = none) (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) {i j : Nat} {d m : Usize}
    {origin origin' : Origin}
    (callers : ∀ k < i, ∀ l f g n scope, frames[k]? = some f → frames[l]? = some g →
      f.scope = g.scope → scopeAt p f = some scope → NotBody scope → f.part = some n →
      g.part = some n → k = l)
    (hm : IsMade p request frames i d origin (some m))
    (hm' : IsMade p request frames j d origin' (some m)) : origin = origin' := by
  have hc := made_cases hp (fun _ _ _ _ _ hg hn hs hb => part_owner hp ho h hg hn hs hb) hm
  have hc' := made_cases hp (fun _ _ _ _ _ hg hn hs hb => part_owner hp ho h hg hn hs hb) hm'
  obtain ⟨owner, howner, -, happ, -⟩ := instance_owner hp ho h hm
  obtain ⟨owner', howner', -, happ', -⟩ := instance_owner hp ho h hm'
  obtain rfl : owner = owner' := Option.some.inj (howner.symm.trans howner')
  have first : ∀ (r : Ref) o, refOf request r = some m → owners[r.part]? = some o →
      m ≠ 1#usize := by
    rintro r o hr hro rfl
    have := (ho.ref r _ o hr hro).2.1
    simp at this
  rcases hc with ⟨rfl, -, h1⟩ |
    ⟨⟨pf, pt⟩, node, application, caller, scope, n, o, rfl, hn, ha, -, hf, hlt, hs, hat, hb, hpart,
      href, hown, -⟩ |
    ⟨⟨pf, pt⟩, k, caller, d₁, definition, x, parameter, n, o, rfl, hf, hlt, hat, hdef, hx, ht, -,
      hpart, href, hown, hod⟩ <;>
  rcases hc' with ⟨rfl, -, h1'⟩ |
    ⟨⟨pf', pt'⟩, node', application', caller', scope', n', o', rfl, hn', ha', -, hf', -, hs', -, -,
      hpart', href', hown', -⟩ |
    ⟨⟨pf', pt'⟩, k', caller', d₁', definition', x', parameter', n', o', rfl, hf', -, hat', hdef',
      hx', ht', -, hpart', href', hown', hod'⟩
  · rfl
  · exact (first _ o' href' hown' h1).elim
  · exact (first _ o' href' hown' h1).elim
  · exact (first _ o href hown h1').elim
  · have hr := ho.once _ _ m href href'
    obtain rfl : n = n' := UScalar.eq_of_val_eq (by injection hr)
    obtain rfl : pt = pt' := Option.some.inj ((happ _ rfl).symm.trans (happ' _ rfl))
    obtain rfl : node = node' := Option.some.inj (hn.symm.trans hn')
    have hk := callers _ hlt _ caller caller' n scope hf hf' (hs.trans hs'.symm) hat hb hpart hpart'
    obtain rfl : pf = pf' := UScalar.eq_of_val_eq hk
    rfl
  · have hr := ho.once _ _ m href href'
    cases hr
  · exact (first _ o href hown h1').elim
  · have hr := ho.once _ _ m href href'
    cases hr
  · have hr := ho.once _ _ m href href'
    obtain ⟨hr1, rfl, hr3⟩ := Ref.row.inj hr
    obtain rfl : n = n' := UScalar.eq_of_val_eq hr1
    obtain rfl : k = k' := UScalar.eq_of_val_eq hr3
    obtain rfl : o = o' := Option.some.inj (hown.symm.trans hown')
    obtain rfl : d₁ = d₁' := Option.some.inj (hod.symm.trans hod')
    obtain rfl : definition = definition' := Option.some.inj (hdef.symm.trans hdef')
    obtain rfl : parameter = parameter' := Option.some.inj (hx.symm.trans hx')
    have hk := callers _ hlt _ caller caller' n _ hf hf' (instance_scope h hf hf' hat hat') hat
      (by intro e d; simp) hpart hpart'
    obtain rfl : pf = pf' := UScalar.eq_of_val_eq hk
    obtain rfl : pt = pt' := ht.trans ht'.symm
    rfl

/-- A scope that is not of a body has one frame per part. -/
theorem part_once (hp : ∀ site, failing p site = none) (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) {i j : Nat} {f g : Frame} {m : Usize}
    {scope : Scope} (hi : frames[i]? = some f) (hj : frames[j]? = some g)
    (hfg : f.scope = g.scope) (hs : scopeAt p f = some scope) (hb : NotBody scope)
    (hf : f.part = some m) (hg : g.part = some m) : i = j := by
  induction i using Nat.strong_induction_on generalizing j f g m scope with
  | _ i ih =>
    have callers : ∀ k < i, ∀ l f g n scope, frames[k]? = some f → frames[l]? = some g →
        f.scope = g.scope → scopeAt p f = some scope → NotBody scope → f.part = some n →
        g.part = some n → k = l :=
      fun k hk _ _ _ _ _ hf hg hfg hs hb hn hn' => ih k hk hf hg hfg hs hb hn hn'
    have hs' : scopeAt p g = some scope := by rw [scopeAt, ← hfg]; exact hs
    refine h.once i j f g hi hj hfg ?_
    cases scope with
    | Root => rw [(h.atRoot hi hs).1, (h.atRoot hj hs').1]
    | Definition d =>
      have hmade := h.atDefinition hi hs
      have hmade' := h.atDefinition hj hs'
      rw [hf] at hmade
      rw [hg] at hmade'
      exact made_once hp ho h callers hmade hmade'
    | Provider d =>
      have hmade := (h.atProvider hi hs).1
      have hmade' := (h.atProvider hj hs').1
      rw [hf] at hmade
      rw [hg] at hmade'
      exact made_once hp ho h callers hmade hmade'
    | Predicate d x =>
      obtain ⟨⟨pf, pt⟩, caller, definition, parameter, hor, hc, hlt, hat, hdef, hx, ht, hpart⟩ :=
        h.atPredicate hi hs
      obtain ⟨⟨pf', pt'⟩, caller', definition', parameter', hor', hc', -, hat', hdef', hx', ht',
        hpart'⟩ := h.atPredicate hj hs'
      have hk := callers _ hlt _ caller caller' m _ hc hc' (instance_scope h hc hc' hat hat') hat
        (by intro e d; simp) (hpart.symm.trans hf) (hpart'.symm.trans hg)
      obtain rfl : pf = pf' := UScalar.eq_of_val_eq hk
      obtain rfl : definition = definition' := Option.some.inj (hdef.symm.trans hdef')
      obtain rfl : parameter = parameter' := Option.some.inj (hx.symm.trans hx')
      obtain rfl : pt = pt' := ht.trans ht'.symm
      rw [hor, hor']
    | Body e d => exact (hb e d rfl).elim

end

/-! ## Positions of frames -/

open Classical in
/-- The positions of a list that a property holds at. -/
noncomputable def positions {α : Type} (l : List α) (P : α → Prop) : Finset Nat :=
  (Finset.range l.length).filter fun i => ∃ a, l[i]? = some a ∧ P a

theorem mem_positions {α : Type} {l : List α} {P : α → Prop} {i : Nat} :
    i ∈ positions l P ↔ ∃ a, l[i]? = some a ∧ P a := by
  simp only [positions, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨a, hi, -⟩
  exact (List.getElem?_eq_some_iff.mp hi).1

theorem card_positions_filter {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (positions l P).card ≤ (l.filter fun a => decide (P a)).length := by
  induction l using List.reverseRecOn with
  | nil => simp [positions]
  | append_singleton l a ih =>
    have hsub : positions (l ++ [a]) P ⊆
        positions l P ∪ (if P a then {l.length} else ∅) := by
      intro i hi
      obtain ⟨b, hb, hP⟩ := mem_positions.mp hi
      rw [Finset.mem_union]
      rcases Nat.lt_or_ge i l.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hb
        exact .inl (mem_positions.mpr ⟨b, hb, hP⟩)
      · right
        have hlt := (List.getElem?_eq_some_iff.mp hb).1
        rw [List.length_append, List.length_singleton] at hlt
        obtain rfl : i = l.length := by omega
        obtain rfl : a = b := by simpa using hb
        simp [hP]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [List.filter_append, List.length_append]
    refine Nat.add_le_add ih ?_
    by_cases hP : P a <;> simp [hP]

/-- Positions that each have another one to themselves are no more than those others. -/
theorem card_positions_le {β : Type} {s : Finset Nat} {t : Finset β} {R : Nat → β → Prop}
    (total : ∀ i ∈ s, ∃ j ∈ t, R i j)
    (once : ∀ i ∈ s, ∀ i' ∈ s, ∀ j, R i j → R i' j → i = i') : s.card ≤ t.card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have : Nonempty β := ⟨(total i₀ hi₀).choose⟩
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

variable {p : Program} {request : Request} {frames : List Frame}

theorem scopeAt_eq {frame : Frame} {s : Nat} (h : frame.scope.val = s) :
    scopeAt p frame = p.scopes.val[s]? := by
  rw [scopeAt, h]

theorem mem_framesAt {s : Nat} {scope : Scope} (hs : p.scopes.val[s]? = some scope) {i : Nat}
    (hi : i ∈ positions frames fun frame => frame.scope.val = s) :
    ∃ frame, frames[i]? = some frame ∧ frame.scope.val = s ∧ scopeAt p frame = some scope := by
  obtain ⟨frame, hi, hf⟩ := mem_positions.mp hi
  exact ⟨frame, hi, hf, (scopeAt_eq hf).trans hs⟩

/-- Frames of one scope with one origin are one frame. -/
theorem origin_once (h : FrameTree p request frames) {s i j : Nat} {f g : Frame}
    (hi : frames[i]? = some f) (hj : frames[j]? = some g) (hf : f.scope.val = s)
    (hg : g.scope.val = s) (ho : f.origin = g.origin) : i = j :=
  h.once i j f g hi hj (UScalar.eq_of_val_eq (hf.trans hg.symm)) ho

/-- The root binding terms have one frame. -/
theorem framesAt_root (h : FrameTree p request frames) {s : Nat}
    (hs : p.scopes.val[s]? = some .Root) : framesAt frames s ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨f, hi, hf, hfs⟩ := mem_framesAt hs hi
  obtain ⟨g, hj, hg, hgs⟩ := mem_framesAt hs hj
  exact origin_once h hi hj hf hg ((h.atRoot hi hfs).1.trans (h.atRoot hj hgs).1.symm)

/-- A scope that is not of a body has no more frames than its definition has instances. -/
theorem framesAt_le (h : FrameTree p request frames) {s : Nat} {scope : Scope}
    {d : Usize} (hs : p.scopes.val[s]? = some scope) (hb : NotBody scope)
    (hd : definitionOf scope = some d) :
    framesAt frames s ≤ (instancesOf p frames d).card := by
  cases scope with
  | Root => simp [definitionOf] at hd
  | Definition d' =>
    obtain rfl : d' = d := by simpa [definitionOf] using hd
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨f, hi, -, hf⟩ := mem_framesAt hs hi
    exact mem_positions.mpr ⟨f, hi, hf⟩
  | Provider d' =>
    obtain rfl : d' = d := by simpa [definitionOf] using hd
    refine card_positions_le (R := fun i j => ∃ f g, frames[i]? = some f ∧
      f.scope.val = s ∧ frames[j]? = some g ∧ g.origin = f.origin) (fun i hi => ?_) ?_
    · obtain ⟨f, hi, hfs, hf⟩ := mem_framesAt hs hi
      obtain ⟨-, j, g, hj, hg, ho⟩ := h.atProvider hi hf
      exact ⟨j, mem_positions.mpr ⟨g, hj, hg⟩, f, g, hi, hfs, hj, ho⟩
    · rintro i - i' - j ⟨f, g, hi, hf, hj, ho⟩ ⟨f', g', hi', hf', hj', ho'⟩
      obtain rfl : g = g' := Option.some.inj (hj.symm.trans hj')
      exact origin_once h hi hi' hf hf' (ho.symm.trans ho')
  | Predicate d' x =>
    obtain rfl : d' = d := by simpa [definitionOf] using hd
    refine card_positions_le
      (R := fun i j => ∃ frame place definition parameter, frames[i]? = some frame ∧
        frame.scope.val = s ∧ frame.origin = .Predicate place ∧ place.frame.val = j ∧
        p.definitions.val[d'.val]? = some definition ∧
        definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term)
      (fun i hi => ?_) ?_
    · obtain ⟨frame, hi, hfs, hf⟩ := mem_framesAt hs hi
      obtain ⟨place, caller, definition, parameter, ho, hc, -, hd', hdef, hx, ht, -⟩ :=
        h.atPredicate hi hf
      exact ⟨place.frame.val, mem_positions.mpr ⟨caller, hc, hd'⟩, frame, place, definition,
        parameter, hi, hfs, ho, rfl, hdef, hx, ht⟩
    · rintro i - i' - j ⟨f, ⟨pf, pt⟩, def', par, hi, hf, ho, hj, hdef, hx, ht⟩
        ⟨f', ⟨pf', pt'⟩, def'', par', hi', hf', ho', hj', hdef', hx', ht'⟩
      obtain rfl : def' = def'' := Option.some.inj (hdef.symm.trans hdef')
      obtain rfl : par = par' := Option.some.inj (hx.symm.trans hx')
      obtain rfl : pf = pf' := UScalar.eq_of_val_eq (hj.trans hj'.symm)
      obtain rfl : pt = pt' := ht.trans ht'.symm
      exact origin_once h hi hi' hf hf' (ho.trans ho'.symm)
  | Body e d' => exact (hb e d' rfl).elim

/-- The positions of the instance frames of the application that a term is. -/
noncomputable def instancesAt (p : Program) (frames : List Frame) (d e : Usize) : Finset Nat :=
  positions frames fun frame => scopeAt p frame = some (.Definition d) ∧
    ∃ place, frame.origin = .Application place ∧ place.term = e ∧ ∃ node caller,
      p.terms.val[e.val]? = some node ∧ frames[place.frame.val]? = some caller ∧
      caller.scope = node.scope

/-- An application makes one instance per frame of its scope. -/
theorem instancesAt_le (h : FrameTree p request frames) {d e : Usize}
    {node : Node} (he : p.terms.val[e.val]? = some node) :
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
    exact instance_once h hi hi' hf hf' (ho.trans ho'.symm)

/-- The positions of the frames of the root instance. -/
noncomputable def rootInstances (p : Program) (frames : List Frame) (d : Usize) : Finset Nat :=
  positions frames fun frame => scopeAt p frame = some (.Definition d) ∧ frame.origin = .Root ∧
    p.root = d

theorem rootInstances_le (h : FrameTree p request frames) (d : Usize) :
    (rootInstances p frames d).card ≤ if p.root.val = d.val then 1 else 0 := by
  split
  · refine Finset.card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨f, hi, hf, ho, -⟩ := mem_positions.mp hi
    obtain ⟨g, hj, hg, ho', -⟩ := mem_positions.mp hj
    exact instance_once h hi hj hf hg (ho.trans ho'.symm)
  · rename_i hr
    refine le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i hi => ?_))
    obtain ⟨f, -, -, -, hd⟩ := mem_positions.mp hi
    exact hr (congrArg _ hd)

/-- The positions of the instance frames of the rows of a request. -/
noncomputable def rowInstances (p : Program) (frames : List Frame) (d : Usize) : Finset Nat :=
  positions frames fun frame => scopeAt p frame = some (.Definition d) ∧
    ∃ place j, frame.origin = .Row place j

/-- The rows of a request are within its limit. -/
theorem rowInstances_le (hp : ∀ site, failing p site = none) {rows : Nat}
    {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) (d : Usize) :
    (rowInstances p frames d).card ≤ rowsOf p rows d.val := by
  unfold rowsOf
  split
  · refine le_trans ?_ ho.rows
    refine le_trans ?_ (card_positions_filter (owners.drop 2) fun owner => owner.application = none)
    refine card_positions_le (R := fun i k => ∃ f m, frames[i]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ f.part = some m ∧ m.val = 2 + k) (fun i hi => ?_) ?_
    · obtain ⟨f, hi, hf, place, j, hor⟩ := mem_positions.mp hi
      have hmade := h.atDefinition hi hf
      obtain ⟨m, hm⟩ : ∃ m, f.part = some m := by
        rw [hor] at hmade
        obtain ⟨_, _, _, _, _, _, m, -, -, -, -, -, -, -, -, hm, -⟩ := hmade
        exact ⟨m, hm⟩
      rw [hm] at hmade
      obtain ⟨owner, howner, -, -, -, happ⟩ := instance_owner hp ho h hmade
      have hge : 2 ≤ m.val := by
        rcases made_cases hp (fun _ _ _ _ _ hg hn hs hb => part_owner hp ho h hg hn hs hb)
          hmade with ⟨hr, -⟩ | ⟨_, _, _, _, _, _, _, ha, -⟩ |
          ⟨_, _, _, _, _, _, _, _, o, -, -, -, -, -, -, -, -, -, href, hown, -⟩
        · rw [hor] at hr; cases hr
        · rw [hor] at ha; cases ha
        · exact (ho.ref _ m o href hown).2.1
      refine ⟨m.val - 2, mem_positions.mpr ⟨owner, ?_, happ place j hor⟩, f, m, hi, hf, hm,
        by omega⟩
      rw [List.getElem?_drop, Nat.add_sub_cancel' hge]
      exact howner
    · rintro i - i' - k ⟨f, m, hi, hf, hm, hk⟩ ⟨f', m', hi', hf', hm', hk'⟩
      obtain rfl : m = m' := UScalar.eq_of_val_eq (hk.trans hk'.symm)
      exact part_once hp ho h hi hi' (instance_scope h hi hi' hf hf') hf
        (by intro e d; simp) hm hm'
  · rename_i hnone
    refine le_of_eq (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i hi => ?_))
    obtain ⟨f, hi, hf, place, j, hor⟩ := mem_positions.mp hi
    have hmade := h.atDefinition hi hf
    rw [hor] at hmade
    obtain ⟨_, _, definition, x, parameter, _, _, -, -, -, hdef, hx, -, hr, -⟩ := hmade
    exact hnone ⟨definition, List.mem_of_getElem? hdef, parameter, List.mem_of_getElem? hx,
      by simp [hr]⟩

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

/-- What the instance frames of a definition are of: the root, a row, an application among those
of the root binding terms, or one among those of a later definition. -/
theorem instance_cases (hp : ∀ site, failing p site = none) (h : FrameTree p request frames)
    {d : Usize} {i : Nat} (hi : i ∈ instancesOf p frames d) :
    i ∈ rootInstances p frames d ∨ i ∈ rowInstances p frames d ∨
    (∃ e ∈ applying p p.applications.val d, i ∈ instancesAt p frames d e) ∨
    ∃ d' : Fin p.definitions.val.length, d.val < d'.val ∧
      ∃ e ∈ applying p (p.definitions.val[d']).applications.val d,
        i ∈ instancesAt p frames d e := by
  obtain ⟨frame, hi, hf⟩ := mem_positions.mp hi
  have hmade := h.atDefinition hi hf
  cases ho : frame.origin with
  | Root =>
    rw [ho] at hmade
    exact .inl (mem_positions.mpr ⟨frame, hi, hf, ho, hmade.1⟩)
  | Row place j => exact .inr (.inl (mem_positions.mpr ⟨frame, hi, hf, place, j, ho⟩))
  | Predicate place => rw [ho] at hmade; exact hmade.elim
  | Element place j => rw [ho] at hmade; exact hmade.elim
  | Application place =>
    rw [ho] at hmade
    obtain ⟨node, application, caller, hn, ha, hd, hc, -, hs, -⟩ := hmade
    right; right
    have at' : i ∈ instancesAt p frames d place.term :=
      mem_positions.mpr ⟨frame, hi, hf, place, ho, rfl, node, caller, hn, hc, hs⟩
    have by' : appliedBy p place.term = some d := by simp [appliedBy, hn, ha, hd]
    obtain ⟨scope, -, ⟨-, hm⟩, -⟩ := applied_scoped hp hn ha
    split at hm
    · exact .inl ⟨place.term, mem_applying.mpr ⟨List.mem_of_getElem? hm.2, by'⟩, at'⟩
    · rename_i d' _
      obtain ⟨hlt, definition, hdef, hl⟩ := hm
      obtain ⟨hd', rfl⟩ := List.getElem?_eq_some_iff.mp hdef
      exact .inr ⟨⟨d'.val, hd'⟩, hd ▸ hlt, place.term,
        mem_applying.mpr ⟨List.mem_of_getElem? hl, by'⟩, at'⟩

/-- A frame is of an instance of a definition of the program. -/
theorem instancesOf_eq_empty (h : FrameTree p request frames) {d : Usize}
    (hd : p.definitions.val.length ≤ d.val) : instancesOf p frames d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨frame, hi, hf⟩ := mem_positions.mp hi
  obtain ⟨definition, hdef, -⟩ := h.own i frame d hi hf
  have := (List.getElem?_eq_some_iff.mp hdef).1
  omega

/-- The scope of an application of a list is of its owner, and not of a body. -/
theorem listed_scope (hp : ∀ site, failing p site = none) {applications : List Usize}
    {o : Option Usize} (hl : ApplicationsListed p applications o) {d e : Usize}
    (he : e ∈ applying p applications d) : ∃ node scope, p.terms.val[e.val]? = some node ∧
      p.scopes.val[node.scope.val]? = some scope ∧ NotBody scope ∧ definitionOf scope = o := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (mem_applying.mp he).1
  obtain ⟨node, scope, application, hn, hs, ho, ha, -⟩ := hl k e hk
  obtain ⟨scope', hs', hm, -⟩ := applied_scoped hp hn ha
  obtain rfl : scope = scope' := Option.some.inj (hs.symm.trans hs')
  exact ⟨node, scope, hn, hs, hm.1, ho⟩

theorem definition_listed (hp : ∀ site, failing p site = none) {d : Usize}
    (hd : d.val < p.definitions.val.length) :
    ApplicationsListed p (p.definitions.val[d.val]).applications.val (some d) := by
  have hs := hp (.Definition d)
  simp only [failing, List.getElem?_eq_getElem hd] at hs
  exact (firstOf_none hs).2.2.2.2.2.2.2.2

/-- No definition has more instances than are counted. -/
theorem instancesOf_le (hp : ∀ site, failing p site = none) {rows : Nat}
    {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) {instances : Nat → Nat}
    (hc : IsCount p rows instances) (d : Usize) :
    (instancesOf p frames d).card ≤ instances d.val := by
  classical
  rcases Nat.lt_or_ge d.val p.definitions.val.length with hd | hd
  swap
  · simp [instancesOf_eq_empty h hd]
  induction hk : p.definitions.val.length - d.val using Nat.strong_induction_on generalizing d with
  | _ k ih =>
    subst hk
    have hcover : instancesOf p frames d ⊆
        rootInstances p frames d ∪ rowInstances p frames d ∪
        (applying p p.applications.val d).biUnion (instancesAt p frames d) ∪
        (Finset.univ : Finset (Fin p.definitions.val.length)).biUnion fun d' =>
          if d.val < d'.val then
            (applying p (p.definitions.val[d']).applications.val d).biUnion
              (instancesAt p frames d)
          else ∅ := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_biUnion]
      rcases instance_cases hp h hi with hi | hi | hi | ⟨d', hlt, hi⟩
      · exact .inl (.inl (.inl hi))
      · exact .inl (.inl (.inr hi))
      · exact .inl (.inr hi)
      · refine .inr ⟨d', Finset.mem_univ _, ?_⟩
        rw [ite_eq_left hlt]
        exact Finset.mem_biUnion.mpr hi
    refine (Finset.card_le_card hcover).trans ?_
    rw [hc d.val]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (rootInstances_le h d)
          (rowInstances_le hp ho h d))) ?_)) ?_)
    · refine (Finset.card_biUnion_le_card_mul _ _ 1 fun e he => ?_).trans
        (by simpa using card_applying p.applications.val d)
      obtain ⟨node, scope, hn, hs, -, hr⟩ := listed_scope hp (root_listed hp) he
      exact (instancesAt_le h hn).trans (framesAt_root h (hs.trans (congrArg _ (eq_root hr))))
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
        obtain ⟨node, scope, hn, hs, hb, hr⟩ := listed_scope hp (definition_listed hp hu') he
        have := ih _ (by simp only at hlt; omega) u hu' rfl
        exact (instancesAt_le h hn).trans ((framesAt_le h hs hb hr).trans this)
      · rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (card_applying _ _)

/-! ## The frames of every scope -/

/-- The positions of the frames of a scope, among the first frames. -/
noncomputable def firstOfScope (frames : List Frame) (k s : Nat) : Finset Nat :=
  positions (frames.take k) fun frame => frame.scope.val = s

theorem firstOfScope_subset {k s : Nat} :
    firstOfScope frames k s ⊆ positions frames fun frame => frame.scope.val = s := by
  intro i hi
  obtain ⟨f, hi, hf⟩ := mem_positions.mp hi
  refine mem_positions.mpr ⟨f, ?_, hf⟩
  rw [List.getElem?_take] at hi
  split at hi
  · exact hi
  · simp at hi

/-- No scope has more frames than are counted, among the first frames. -/
theorem firstOfScope_le (hp : ∀ site, failing p site = none) {rows : Nat}
    {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) {instances counted : Nat → Nat}
    (hc : IsCount p rows instances) (hf : IsFrames p instances counted) (k : Nat) {s : Nat}
    {scope : Scope} (hs : p.scopes.val[s]? = some scope) :
    (firstOfScope frames k s).card ≤ counted s := by
  induction k generalizing s scope with
  | zero => simp [firstOfScope, positions]
  | succ k ih =>
    rw [hf s scope hs]
    have whole := Finset.card_le_card (firstOfScope_subset (frames := frames) (k := k + 1) (s := s))
    cases scope with
    | Root => exact whole.trans (framesAt_root h hs)
    | Definition d =>
      exact (whole.trans (framesAt_le h hs (by intro e d; simp) rfl)).trans
        (instancesOf_le hp ho h hc d)
    | Provider d =>
      exact (whole.trans (framesAt_le h hs (by intro e d; simp) rfl)).trans
        (instancesOf_le hp ho h hc d)
    | Predicate d x =>
      exact (whole.trans (framesAt_le h hs (by intro e d; simp) rfl)).trans
        (instancesOf_le hp ho h hc d)
    | Body e d =>
      have made : ∀ i ∈ firstOfScope frames (k + 1) s, ∃ f place j caller node each list,
          i < k + 1 ∧ frames[i]? = some f ∧ f.scope.val = s ∧ f.origin = .Element place j ∧
          place.term = e ∧ frames[place.frame.val]? = some caller ∧ place.frame.val < i ∧
          p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧ caller.scope = node.scope ∧
          p.terms.val[each.list.val]? = some list ∧ j.val < lengthOf list.ty := by
        intro i hi
        obtain ⟨f, hif, hfs, hat⟩ := mem_framesAt hs (firstOfScope_subset hi)
        obtain ⟨place, j, caller, node, each, list, hm⟩ := h.atBody hif hat
        have hlt : i < k + 1 := by
          obtain ⟨g, hg, -⟩ := mem_positions.mp hi
          have := (List.getElem?_eq_some_iff.mp hg).1
          rw [List.length_take] at this
          omega
        exact ⟨f, place, j, caller, node, each, list, hlt, hif, hfs, hm⟩
      rcases (firstOfScope frames (k + 1) s).eq_empty_or_nonempty with hempty | ⟨i₀, hi₀⟩
      · simp [hempty]
      obtain ⟨_, _, _, _, node, each, list, -, -, -, -, -, -, -, hn, he, -, hl, -⟩ := made i₀ hi₀
      obtain ⟨outer, houter, -⟩ := term_scoped hp hn
      simp only [framesOf, hn, he, hl]
      refine le_trans ?_ (Nat.mul_le_mul_right _ (ih houter))
      rw [← Finset.card_range (lengthOf list.ty), ← Finset.card_product]
      refine card_positions_le (R := fun i q => ∃ f place j, frames[i]? = some f ∧
        f.scope.val = s ∧ f.origin = .Element place j ∧ place.term = e ∧
        q = (place.frame.val, j.val)) (fun i hi => ?_) ?_
      · obtain ⟨f, place, j, caller, node', each', list', hlt, hif, hfs, hor, ht, hcall, hlt', hn',
          he', hcs, hl', hj⟩ := made i hi
        obtain rfl : node = node' := Option.some.inj (hn.symm.trans hn')
        obtain rfl : each = each' := Term.Each.inj (he.symm.trans he')
        obtain rfl : list = list' := Option.some.inj (hl.symm.trans hl')
        refine ⟨(place.frame.val, j.val), Finset.mem_product.mpr
          ⟨mem_positions.mpr ⟨caller, ?_, congrArg _ hcs⟩, Finset.mem_range.mpr hj⟩, f, place, j,
          hif, hfs, hor, ht, rfl⟩
        rw [List.getElem?_take_of_lt (by omega)]
        exact hcall
      · rintro i - i' - q ⟨f, ⟨pf, pt⟩, j, hi, hfs, hor, ht, hq⟩
          ⟨f', ⟨pf', pt'⟩, j', hi', hfs', hor', ht', hq'⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hq.symm.trans hq')
        obtain rfl : pf = pf' := UScalar.eq_of_val_eq h1
        obtain rfl : j = j' := UScalar.eq_of_val_eq h2
        obtain rfl : pt = pt' := ht.trans ht'.symm
        exact origin_once h hi hi' hfs hfs' (hor.trans hor'.symm)

/-- No scope has more frames than are counted. -/
theorem framesAt_counted (hp : ∀ site, failing p site = none) {rows : Nat}
    {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    (h : FrameTree p request frames) {instances counted : Nat → Nat}
    (hc : IsCount p rows instances) (hf : IsFrames p instances counted) {s : Nat} {scope : Scope}
    (hs : p.scopes.val[s]? = some scope) : framesAt frames s ≤ counted s := by
  have := firstOfScope_le hp ho h hc hf frames.length hs
  rwa [firstOfScope, List.take_length] at this

end

/-! ## The bound -/

/-- The frames of an evaluation, and their places, are no more than the bound. -/
theorem places_bound {p : Program} (hp : ∀ site, failing p site = none) {rows : Nat}
    {request : Request} {owners : List intake.Owner} (ho : OwnersOk p rows request owners)
    {frames : List Frame} (h : FrameTree p request frames) {n : Nat}
    (hn : IsBound p rows n) :
    (frames.map fun frame => sizeOf p frame.scope.val + 1).sum ≤ n := by
  obtain ⟨instances, counted, hc, hf, rfl⟩ := hn
  have hN : ∀ frame ∈ frames, frame.scope.val < p.scopes.val.length := by
    intro frame hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨scope, hs⟩ := h.hasScope hi
    exact (List.getElem?_eq_some_iff.mp hs).1
  refine (sum_frames_le frames (fun s => Specification.sizeOf p s + 1) hN).trans ?_
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_le_sum fun s hs => Nat.mul_le_mul_right _ ?_
  exact framesAt_counted hp ho h hc hf (List.getElem?_eq_getElem (Finset.mem_range.mp hs))

end Lemma.Proofs
