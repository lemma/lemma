import Proofs.Written
import Specification.Written

/-! An accepted request has a meaning (`CORE.md` 7.2). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

namespace WrittenRequests

variable {p : Program} {limits : Limits} {request : Request}

/-! ## Values -/

theorem written_end {e : GivenEnd} {x : EndType} {T : Ty} (h : EndShape p e x)
    (hT : T.base = .Range x) : ∃ v, WrittenEnd (measureOf T ≠ none) e v := by
  cases h with
  | number => exact ⟨_, .number⟩
  | ratio => exact ⟨_, .ratio⟩
  | date hd => exact ⟨_, .date hd⟩
  | time => exact ⟨_, .time⟩
  | magnitude => exact ⟨_, .magnitude (by simp [measureOf, hT])⟩

theorem written_item {i : GivenItem} {T : Ty} (h : ItemShape p i T.base) :
    ∃ v, WrittenItem (measureOf T ≠ none) i v := by
  generalize hT : T.base = b at h
  cases h with
  | boolean => exact ⟨_, .boolean⟩
  | number => exact ⟨_, .number⟩
  | ratio => exact ⟨_, .ratio⟩
  | magnitude => exact ⟨_, .magnitude (by simp [measureOf, hT])⟩
  | text => exact ⟨_, .text⟩
  | date _ hd => exact ⟨_, .date hd⟩
  | time => exact ⟨_, .time⟩
  | range ha hb =>
    obtain ⟨_, ha⟩ := written_end ha hT
    obtain ⟨_, hb⟩ := written_end hb hT
    exact ⟨_, .range ha hb⟩

theorem written_items {T : Ty} : ∀ {is : List GivenItem}, (∀ i ∈ is, ItemShape p i T.base) →
    ∃ vs, List.Forall₂ (WrittenItem (measureOf T ≠ none)) is vs
  | [], _ => ⟨[], .nil⟩
  | i :: is, h => by
    obtain ⟨v, hv⟩ := written_item (h i (List.mem_cons_self ..))
    obtain ⟨vs, hvs⟩ := written_items (is := is) fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨v :: vs, .cons hv hvs⟩

theorem written_given {g : Given} {T : Ty} (h : (∃ n, g = .Invalid n) ∨ Shape p g T) :
    ∃ v, WrittenGiven (measureOf T ≠ none) g v := by
  rcases h with ⟨n, rfl⟩ | h
  · exact ⟨_, .invalid⟩
  cases h with
  | item _ hi =>
    obtain ⟨v, hv⟩ := written_item hi
    exact ⟨_, .item hv⟩
  | list _ _ _ _ hall =>
    obtain ⟨vs, hvs⟩ := written_items hall
    exact ⟨_, .list hvs⟩
  | rows => exact ⟨_, .rows⟩

/-! ## Labels -/

/-- The label of a parameter determines its place in the definition. -/
theorem label_place (hp : Premises p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {x y : Nat} {q r : Parameter}
    (hx : definition.parameters.val[x]? = some q) (hy : definition.parameters.val[y]? = some r)
    (h : q.label.val = r.label.val) : x = y := by
  obtain ⟨⟨-, -, -, -, hn, -⟩, -⟩ := premises_definition hp hd
  have hn' : (definition.parameters.val.map (·.label)).Nodup := by
    unfold fields at hn
    rw [List.map_append, List.map_map] at hn
    exact (List.nodup_append.mp hn).1
  have hl : x < (definition.parameters.val.map (·.label)).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hx).1
  refine (List.Nodup.getElem?_inj hl hn').mp ?_
  rw [List.getElem?_map, List.getElem?_map, hx, hy]
  exact congrArg some (UScalar.eq_of_val_eq h)

/-! ## Paths -/

/-- The path of a part is not only that of the root binding terms. -/
theorem path_not_root {part : Option Usize} {path : Meaning.Key} {d : Usize}
    (h : PartOf p request part path d) : path ≠ [.root] := by
  intro hr
  cases h with
  | root => cases hr
  | child =>
    have := (List.append_eq_singleton_iff.mp hr)
    simp at this
  | row =>
    have := congrArg List.length hr
    simp at this
  | rootChild => simp at hr

/-- The path of a part determines the part and the definition. -/
theorem part_unique (hp : Premises p) {part part' : Option Usize} {path path' : Meaning.Key}
    {d d' : Usize} (h : PartOf p request part path d) (h' : PartOf p request part' path' d')
    (he : path = path') : part = part' ∧ d = d' := by
  induction h generalizing part' path' d' with
  | root =>
    cases h' with
    | root => exact ⟨rfl, rfl⟩
    | child => simp at he
    | row => simp at he
    | rootChild => cases he
  | child hpart hd hk hn ha ih =>
    cases h' with
    | root => simp at he
    | child hpart' hd' hk' hn' ha' =>
      obtain ⟨hpath, hs⟩ := List.append_inj' he rfl
      obtain ⟨rfl, rfl⟩ := ih hpart' hpath
      simp only [List.cons.injEq, Meaning.Segment.application.injEq, and_true] at hs
      subst hs
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      rw [hk] at hk'
      obtain rfl := Option.some.inj hk'
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [ha] at ha'
      obtain rfl := Term.Apply.inj ha'
      exact ⟨rfl, rfl⟩
    | row =>
      have := congrArg List.getLast? he
      simp at this
    | rootChild =>
      have he' : _ ++ [Meaning.Segment.application _] = [.root] ++ [.application _] := he
      exact absurd (List.append_inj' he' rfl).1 (path_not_root hpart)
  | row hpart hd hx hr hj ih =>
    cases h' with
    | root => simp at he
    | child =>
      have := congrArg List.getLast? he
      simp at this
    | row hpart' hd' hx' hr' hj' =>
      obtain ⟨hpath, hs⟩ := List.append_inj' he rfl
      obtain ⟨hpe, rfl⟩ := ih hpart' hpath
      obtain rfl := Option.some.inj hpe
      simp only [List.cons.injEq, Meaning.Segment.label.injEq, Meaning.Segment.position.injEq,
        Nat.add_right_cancel_iff, and_true] at hs
      obtain ⟨hlabel, rfl⟩ := hs
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      obtain rfl := label_place hp hd hx hx' hlabel
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      rw [hr] at hr'
      rw [hj] at hj'
      exact ⟨hj', Option.some.inj hr'⟩
    | rootChild =>
      have := congrArg List.getLast? he
      simp at this
  | rootChild hk hn ha =>
    cases h' with
    | root => cases he
    | child hpart' =>
      have he' : [.root] ++ [.application _] = _ ++ [Meaning.Segment.application _] := he
      exact absurd (List.append_inj' he' rfl).1.symm (path_not_root hpart')
    | row =>
      have := congrArg List.getLast? he
      simp at this
    | rootChild hk' hn' ha' =>
      simp only [List.cons.injEq, Meaning.Segment.application.injEq, and_true, true_and] at he
      subst he
      rw [hk] at hk'
      obtain rfl := Option.some.inj hk'
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [ha] at ha'
      obtain rfl := Term.Apply.inj ha'
      exact ⟨rfl, rfl⟩

/-! ## Owners -/

theorem applied_by {e : Usize} {node : Node} {a : Application}
    (hn : p.terms.val[e.val]? = some node) (ha : node.term = .Apply a) :
    appliedBy p e = some a.definition := by
  simp [appliedBy, hn, ha]

/-- A part has the definition of its owner. -/
theorem part_owner {rows : Nat} {owners : List evaluation.intake.Owner}
    (ho : OwnersOk p rows request owners) {part : Option Usize} {path : Meaning.Key} {d : Usize}
    (h : PartOf p request part path d) : ∀ n : Usize, part = some n →
      ∃ owner, owners[n.val]? = some owner ∧ owner.definition = some d := by
  have owned : ∀ {r : Ref} {c : Usize}, refOf request r = some c → ∃ owner other,
      owners[r.part]? = some owner ∧ owners[c.val]? = some other ∧ OwnerFits p owner r other := by
    intro r c hc
    have hl := Intake.ref_part hc
    rw [← ho.length] at hl
    obtain ⟨-, -, other, hother, hfit⟩ := ho.ref r c _ hc (List.getElem?_eq_getElem hl)
    exact ⟨_, other, List.getElem?_eq_getElem hl, hother, hfit⟩
  induction h with
  | root =>
    intro n hn
    obtain rfl := Option.some.inj hn
    exact ⟨_, ho.instance', rfl⟩
  | @child part path d definition k e node a hpart hd hk hn ha ih =>
    intro n hc
    obtain ⟨m, hm, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨owner, hown, hod⟩ := ih m hm
    obtain ⟨owner', other, hown', hother, e', d', he', hd', rfl⟩ := owned (r := .child m.val k) hc
    rw [Ref.part, hown] at hown'
    obtain rfl := Option.some.inj hown'
    simp only [ownApplications, hod, hd, hk] at he'
    obtain rfl := Option.some.inj he'
    rw [applied_by hn ha] at hd'
    exact ⟨_, hother, hd'.symm⟩
  | @row part path d definition d' x j m parameter hpart hd hx hr hj ih =>
    intro n hc
    obtain rfl := Option.some.inj hc
    obtain ⟨owner, hown, hod⟩ := ih part rfl
    obtain ⟨owner', other, hown', hother, d₁, D₁, q, d₂, h1, h2, h3, h4, rfl⟩ :=
      owned (r := .row part.val x j) hj
    rw [Ref.part, hown] at hown'
    obtain rfl := Option.some.inj hown'
    rw [hod] at h1
    obtain rfl := Option.some.inj h1
    rw [hd] at h2
    obtain rfl := Option.some.inj h2
    rw [hx] at h3
    obtain rfl := Option.some.inj h3
    rw [hr] at h4
    exact ⟨_, hother, h4.symm⟩
  | @rootChild k e node a hk hn ha =>
    intro n hc
    obtain ⟨owner', other, hown', hother, e', d', he', hd', rfl⟩ := owned (r := .child 0 k) hc
    rw [Ref.part, ho.root] at hown'
    obtain rfl := Option.some.inj hown'
    simp only [ownApplications, hk] at he'
    obtain rfl := Option.some.inj he'
    rw [applied_by hn ha] at hd'
    exact ⟨_, hother, hd'.symm⟩

/-- What a part gives is invalid, or has the shape of its parameter. -/
theorem given_shape {rows : Nat} {owners : List evaluation.intake.Owner}
    (ho : OwnersOk p rows request owners) {part : Option Usize} {path : Meaning.Key} {d x : Usize}
    {definition : Definition} {parameter : Parameter} {g : Given}
    (h : PartOf p request part path d) (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter)
    (hg : givenIn request part x = some g) : (∃ n, g = .Invalid n) ∨ Shape p g parameter.declared := by
  unfold givenIn at hg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨n, rfl, q, hq, value, hv, rfl⟩ := hg
  obtain ⟨owner, hown, hod⟩ := part_owner ho h n rfl
  exact ho.shaped n.val q owner d definition x.val parameter g hq hown hod hd hx hv

/-! ## Requests -/

/-- What a request gives at a key. -/
def Gives (p : Program) (request : Request) (key : Meaning.Key) (v : Meaning.Given) : Prop :=
  ∃ part path d definition, ∃ x : Usize, ∃ parameter g, PartOf p request part path d ∧
    p.definitions.val[d.val]? = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    key = path ++ [.label parameter.label.val] ∧ givenIn request part x = some g ∧
    WrittenGiven (measureOf parameter.declared ≠ none) g v

/-- What a request gives at the key of a parameter is what it gives the parameter. -/
theorem gives_one (hp : Premises p) {part : Option Usize} {path : Meaning.Key} {d x : Usize}
    {definition : Definition} {parameter : Parameter} {v : Meaning.Given}
    (h : PartOf p request part path d) (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter)
    (hg : Gives p request (path ++ [.label parameter.label.val]) v) :
    ∃ g, givenIn request part x = some g ∧
      WrittenGiven (measureOf parameter.declared ≠ none) g v := by
  obtain ⟨part', path', d', definition', x', parameter', g, h', hd', hx', hk, hgiven, hw⟩ := hg
  obtain ⟨hpath, hl⟩ := List.append_inj' hk rfl
  obtain ⟨rfl, rfl⟩ := part_unique hp h h' hpath
  simp only [List.cons.injEq, Meaning.Segment.label.injEq, and_true] at hl
  rw [hd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain rfl : x = x' := UScalar.eq_of_val_eq (label_place hp hd hx hx' hl)
  rw [hx] at hx'
  obtain rfl := Option.some.inj hx'
  exact ⟨g, hgiven, hw⟩

open Classical in
/-- The meaning of a request. -/
noncomputable def meant (p : Program) (request : Request) : Meaning.Request :=
  ⟨dateOf request.instant, fun key =>
    if h : ∃ v, Gives p request key v then some h.choose else none⟩

theorem meant_written (hp : Premises p) {rows : Nat} {owners : List evaluation.intake.Owner}
    (ho : OwnersOk p rows request owners) : WrittenRequest p request (meant p request) := by
  refine ⟨rfl, fun part path d definition x parameter h hd hx => ?_⟩
  by_cases hv : ∃ v, Gives p request (path ++ [.label parameter.label.val]) v
  · obtain ⟨g, hg, hw⟩ := gives_one hp h hd hx hv.choose_spec
    simp only [meant, hg, dite_eq_left hv]
    exact hw
  · cases hg : givenIn request part x with
    | none => simp only [meant, dite_eq_right hv]
    | some g =>
      obtain ⟨v, hw⟩ := written_given (given_shape ho h hd hx hg)
      exact absurd ⟨v, part, path, d, definition, x, parameter, g, h, hd, hx, rfl, hg, hw⟩ hv

end WrittenRequests

/-- An accepted request has a meaning. -/
theorem request_means : RequestMeans := by
  intro p rk limits plan sent request hplan hintake
  obtain ⟨rfl, -, owners, hs⟩ := accepted_setting hplan hintake
  exact ⟨_, WrittenRequests.meant_written hs.premises hs.owners⟩

end Lemma.Proofs
