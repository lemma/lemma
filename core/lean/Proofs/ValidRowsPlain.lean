import Proofs.ValidFits

/-! Part 3b of `TreesValid`: the types of nodes (6.3), but for primitives, measures, list operators,
projections and applications. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidRowsPlain

open Specification Arranging ir.program WrittenTypes ValidFits

theorem date_of {d : WrittenDate} (h : ((dateOf d.date).placed d.placed 0).Valid)
    (ha : d.placed = false → Calendar.ValidOffset (Calendar.offset d.date)) :
    Calendar.ValidDate d.date := by
  cases hp : d.placed with
  | true =>
    rw [hp] at h
    exact (valid_means d.date).mp h
  | false =>
    rw [hp] at h
    have ho := ha hp
    refine (valid_means d.date).mp ?_
    rw [Meaning.Date.Valid, offset_means']
    rw [← offset_means'] at ho ⊢
    unfold Calendar.ValidOffset at ho
    unfold Meaning.Date.placed at h
    generalize dateOf d.date = x at *
    cases x <;> simp [Meaning.Date.Valid, Meaning.Date.at, Meaning.Date.wall,
      Meaning.Date.offset] at * <;> omega

theorem time_of {t : WrittenTime} (h : ((timeOf t.time).placed t.placed 0).Valid)
    (ha : t.placed = false → Calendar.ValidOffset t.time.offset.val) :
    Calendar.ValidTime t.time := by
  cases hp : t.placed with
  | true =>
    rw [hp] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, h3, h4⟩
  | false =>
    rw [hp] at h
    obtain ⟨h1, h2, -⟩ := h
    exact ⟨h1, h2, ha hp⟩

theorem text_of {t : alloc.vec.Vec U32} (h : Meaning.IsText (pointsOf t.val)) :
    Specification.IsText t.val := by
  intro c hc
  exact h.1 c.val (List.mem_map_of_mem hc)

theorem same_subtype {c : Nat} {a b : Ty} (h : writtenType c a = writtenType c b) : Subtype b a := by
  refine Valid.subtype_of (c := c) ?_
  rw [h]
  exact type_refl _

theorem branches_of {p : Program} {P : Meaning.Program} {Γ : Meaning.Scope} {c : Nat} {s : Usize}
    {Q : Branch → Meaning.Term × Meaning.Term → Prop} {bs : List Branch}
    {ts : List (Meaning.Term × Meaning.Term)} {T : Ty} (hbs : List.Forall₂ Q bs ts)
    (h : List.Forall₂ (Valid.Shown p P c s) (bs.flatMap fun b => [b.condition, b.body])
      (ts.flatMap fun b => [⟨Γ, b.1, .item .boolean⟩, ⟨Γ, b.2, writtenType c T⟩])) :
    ∀ b ∈ bs, HasKind p b.condition .Boolean ∧ Specification.HasType p b.body T := by
  induction hbs with
  | nil => simp
  | cons _ _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    cases h with
    | cons h2 h =>
      cases h with
      | cons h3 h =>
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Valid.shown_kind h2 (k := .Boolean) rfl, Valid.shown_type h3 rfl⟩
        · exact ih h b hb

end Lemma.Proofs.ValidRowsPlain

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program WrittenTypes ValidFits ValidRowsPlain

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {e : Usize}
  {node : Node} {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
  {literals : List LiteralUse}

/-- The terms that this file types. -/
def IsPlain : Term → Prop
  | .Boolean _ | .Number _ | .Ratio _ | .Text _ | .Date _ | .Time _ | .Instant | .Own | .Read _
  | .Binder _ | .Implicit _ | .Veto _ _ | .Probe _ | .Junction _ _ | .Choose _ _ | .List _
  | .End _ _ => True
  | _ => False

/-- Every case by the rule of its term. The converse of the first part of `WrittenTypes.typed`. A number
is exact since it is arranged and fits. A date and a time that the request places have an offset that is
one, since they are arranged. The type of an implicit parameter has no path, so it is the same here. -/
theorem typed_plain (h : NodeAt p P S R e node Γ T parts body literals) (ht : IsPlain node.term) :
    Typed p node := by
  have hP := h.written
  have hS := h.signature
  have hf := form_at h.term h.found
  have hr := h.rule
  have hop := h.operands
  have harr := h.termArranged
  have hscope := h.scope
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr
  unfold Typed
  cases htt : node.term with
  | Boolean b =>
    rw [htt] at hf
    cases hf
    cases hr
    exact kind_of (k := .Boolean) hτ
  | Number r =>
    rw [htt] at hf harr
    cases hf
    cases hr with
    | number h1 => exact ⟨kind_of (k := .Number) hτ, exact_of harr h1⟩
  | Ratio r =>
    rw [htt] at hf harr
    cases hf
    cases hr with
    | ratio h1 => exact ⟨kind_of (k := .Ratio) hτ, exact_of harr h1⟩
  | Text t =>
    rw [htt] at hf
    cases hf
    cases hr with
    | text h1 => exact ⟨kind_of (k := .Text) hτ, text_of h1⟩
  | Date d =>
    rw [htt] at hf harr
    cases hf
    cases hr with
    | date h1 => exact ⟨kind_of (k := .Date) hτ, date_of h1 harr⟩
  | Time t =>
    rw [htt] at hf harr
    cases hf
    cases hr with
    | time h1 => exact ⟨kind_of (k := .Time) hτ, time_of h1 harr⟩
  | Instant =>
    rw [htt] at hf
    cases hf
    cases hr
    exact kind_of (k := .Date) hτ
  | Own =>
    rw [htt] at hf
    cases hf
    cases hr with
    | self h1 =>
      obtain ⟨d, definition, rfl, h2, -⟩ := scope_in hscope h1
      obtain ⟨hl, hb⟩ := item_eq hτ
      obtain ⟨ds, hds, hn⟩ := base_inst hb
      exact ⟨d, h2, hl, ds, hds, mem_numbers.mp (by rw [hn]; simp)⟩
  | Read l =>
    rw [htt] at hf
    cases hf with
    | parameter hl =>
      cases hr with
      | parameter h1 h2 h3 =>
        obtain ⟨d, definition, rfl, -, hdef, hsd, hc⟩ := scope_in hscope h1
        rw [hc] at hl
        have hq := List.getElem?_eq_getElem hl
        rw [hS.parameter _ _ _ _ hdef hq, hc] at hτ
        have hsub := same_subtype hτ
        refine ⟨definition, ((definition.parameters.val[l.val]).label, _,
          (definition.parameters.val[l.val]).term), hsd, ?_, hsub⟩
        rw [fields, List.getElem?_append_left (by simpa using hl), List.getElem?_map, hq]
        rfl
    | @result _ r hl =>
      cases hr with
      | result h1 h2 h3 =>
        obtain ⟨d, definition, rfl, -, hdef, hsd, hc⟩ := scope_in hscope h1
        obtain ⟨definition', hdef', hw⟩ := definition_for hP h2
        rw [hdef] at hdef'
        obtain rfl := Option.some.inj hdef'
        have := hw.results.length_eq
        have hr' : r < definition.outlets.val.length := by omega
        have hq := List.getElem?_eq_getElem hr'
        rw [hc] at hl
        rw [hS.result _ _ _ _ hdef hq, hc] at hτ
        have hsub := same_subtype hτ
        refine ⟨definition, ((definition.outlets.val[r]).label, _,
          (definition.outlets.val[r]).body), hsd, ?_, hsub⟩
        rw [fields, List.getElem?_append_right (by simp; omega), List.getElem?_map,
          List.length_map, hl, Nat.add_sub_cancel_left, hq]
        rfl
  | Binder k =>
    rw [htt] at hf
    cases hf
    cases hr with
    | binder h1 =>
      rw [hscope.binders, List.getElem?_map] at h1
      obtain ⟨v, hv, hvt⟩ := Option.map_eq_some_iff.mp h1
      exact ⟨v, hv, subtype_of (c := WrittenTypes.countOf p Γ) (by rw [hvt, hτ]; exact type_refl _)⟩
  | Implicit g =>
    rw [htt] at hf
    cases hf
    cases hr with
    | implicit h1 =>
      have hg := h1
      rw [implicits_length hP] at h1
      have hi := List.getElem?_eq_getElem h1
      obtain ⟨⟨-, hfree⟩, -⟩ := h.typed.implicits _ _ (List.getElem?_eq_getElem hg)
      rw [hS.implicit _ _ hi] at hτ hfree
      refine ⟨_, hi, subtype_of (c := WrittenTypes.countOf p Γ) ?_⟩
      rw [hτ, free_written hfree]
      exact type_refl _
  | Veto k m => trivial
  | Probe a =>
    rw [htt] at hf hop
    cases hf
    cases hr
    obtain ⟨y, -, hshown⟩ := forall_mem' hop (List.mem_singleton.mpr rfl)
    obtain ⟨n, hn, -⟩ := hshown.node
    exact ⟨kind_of (k := .Boolean) hτ, (List.getElem?_eq_some_iff.mp hn).1⟩
  | Junction β es =>
    rw [htt] at hf hop
    cases hf
    cases hr
    refine ⟨kind_of (k := .Boolean) hτ, fun a ha => ?_⟩
    obtain ⟨y, hy, hshown⟩ := forall_mem' hop ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    exact shown_kind hshown (k := .Boolean) rfl
  | Choose d bs =>
    rw [htt] at hf hop
    cases hf with
    | choose hd hbs =>
      cases hr
      subst hτ
      rw [operandsOf] at hop
      cases hop with
      | cons h1 hop =>
        exact ⟨shown_type h1 rfl, branches_of hbs hop⟩
  | List es =>
    rw [htt] at hf hop
    cases hf with
    | list hts =>
      cases hr
      obtain ⟨hl, hn, hb⟩ := list_eq hτ
      refine ⟨hl, by rw [hn, hts.length_eq], fun a ha => ?_⟩
      obtain ⟨y, hy, hshown⟩ := forall_mem' hop ha
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
      obtain ⟨n, hn, -, -, -, hfit⟩ := hshown.node
      obtain ⟨hl', hb'⟩ := item_of hfit
      exact ⟨n, hn, hl', hl, base_fits_of (by rw [hb]; exact hb')⟩
  | End last a =>
    rw [htt] at hf hop
    cases hf
    cases hr
    obtain ⟨y, hy, hshown⟩ := forall_mem' hop (List.mem_singleton.mpr rfl)
    rw [List.mem_singleton] at hy
    subst hy
    obtain ⟨n, hn, hl, -, hb⟩ := shown_list hshown rfl
    obtain ⟨hl', hb'⟩ := item_eq hτ
    exact ⟨n, hn, hl, hl', base_fits_of (by rw [hb']; exact hb)⟩
  | _ =>
    rw [htt] at ht
    exact ht.elim

end Lemma.Proofs.Valid
