module
public import Proofs.Plan.TypingRustLoops
public import Proofs.Plan.TypingRustScope

/-! The small forms of `forms.rs`: the element type of a type, the boolean test, the text, the
ranges and the lists of types read by index. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

/-- The `i`th of the kids and of the types they stand for. -/
theorem typ_kid {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (i : Usize) (hi : i.val < ks.length) :
    ∃ t T, Slice.index_usize kids i = ok t ∧ ks[i.val]? = some T ∧ TyRep t T := by
  obtain ⟨a, b, ha, hb, hr⟩ := typ_forall₂_nth hk i.val (by rw [hk.length_eq]; exact hi)
  exact ⟨a, b, typ_slice_index kids i a ha, hb, hr⟩

theorem typ_elem_of (N : TypesNeeds) {t : ir.syntax.Ty} {T : Ty} (h : TyRep t T) :
    ∃ o, plan.typing.forms.elem_of t = .ok o ∧ OptRep ElemRep o (Typing.elemOf T) := by
  unfold plan.typing.forms.elem_of
  cases t with
  | Elem e =>
    obtain ⟨E, rfl, he⟩ := typ_tyRep_elem h
    obtain ⟨e', he', hr⟩ := N.cloneElem _ _ he
    exact ⟨some e', by simp [he'], by simpa [Typing.elemOf, OptRep] using hr⟩
  | List e =>
    obtain ⟨E, rfl, he⟩ := typ_tyRep_list h
    exact ⟨none, by simp, by simp [Typing.elemOf, OptRep]⟩
  | Keyed s ps =>
    obtain ⟨s', qs, rfl, _⟩ := typ_tyRep_keyed h
    exact ⟨none, by simp, by simp [Typing.elemOf, OptRep]⟩

theorem typ_is_elem_boolean {t : ir.syntax.Ty} {T : Ty} (h : TyRep t T) :
    Decides (plan.typing.forms.is_elem_boolean t) (T = .elem .boolean) := by
  unfold plan.typing.forms.is_elem_boolean
  cases t with
  | Elem e =>
    obtain ⟨E, rfl, he⟩ := typ_tyRep_elem h
    cases e <;> cases E <;> simp_all [ElemRep, Decides]
  | List e =>
    obtain ⟨E, rfl, he⟩ := typ_tyRep_list h
    exact ⟨false, rfl, by simp⟩
  | Keyed s ps =>
    obtain ⟨s', qs, rfl, _⟩ := typ_tyRep_keyed h
    exact ⟨false, rfl, by simp⟩

theorem typ_forall_getElem {α : Type} (l : List α) (P : α → Prop) :
    (∀ j, j < l.length → ∃ x, l[j]? = some x ∧ P x) ↔ ∀ x ∈ l, P x := by
  constructor
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, hp⟩ := h j hj
    rw [List.getElem?_eq_getElem hj] at hy
    cases hy; exact hp
  · intro h j hj
    exact ⟨l[j], by simp, h _ (List.getElem_mem hj)⟩

theorem typ_all_boolean {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) :
    plan.typing.forms.all_boolean kids ⦃ r => r = true ↔ ∀ k ∈ ks, k = .elem .boolean ⦄ := by
  unfold plan.typing.forms.all_boolean plan.typing.forms.all_boolean_loop
  have hn : (Slice.len kids).val = ks.length := by simpa using hk.length_eq
  have := typ_loop_all (n := ks.length) (ok1 := true) (Slice.len kids) hn
    (fun i => do let t ← Slice.index_usize kids i; plan.typing.forms.is_elem_boolean t)
    (fun j => ∃ T, ks[j]? = some T ∧ T = .elem .boolean) ?_
    (fun ok1 i => plan.typing.forms.all_boolean_loop.body kids ok1 i) ?_ 0#usize (by simp)
  · refine spec_mono this ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    constructor
    · intro h
      rw [← typ_forall_getElem]
      intro j hj; exact h j (Nat.zero_le _) hj
    · intro h j _ hj
      exact (typ_forall_getElem ks (· = .elem .boolean)).mpr h j hj
  · intro _ i hi
    obtain ⟨t, T, ht, hT, hr⟩ := typ_kid hk i hi
    rw [ht]
    simp only [bind_ok]
    obtain ⟨b, hb, hbi⟩ := typ_is_elem_boolean hr
    rw [hb]
    simp only [spec_ok]
    constructor
    · intro h; exact ⟨T, hT, hbi.mp h⟩
    · rintro ⟨T', hT', h⟩
      rw [hT] at hT'; cases hT'; exact hbi.mpr h
  · intro ok1 i
    unfold plan.typing.forms.all_boolean_loop.body
    simp

theorem typ_valid_points (s : Slice U32) :
    plan.typing.forms.valid_points s ⦃ r => r = true ↔
      ∀ x ∈ s.val.map (·.val), x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000) ⦄ := by
  unfold plan.typing.forms.valid_points plan.typing.forms.valid_points_loop
  have hn : (Slice.len s).val = s.val.length := by simp
  have := typ_loop_all (n := s.val.length) (ok1 := true) (Slice.len s) hn
    (fun i => do
      let x ← Slice.index_usize s i
      if x < 55296#u32 then ok true
      else if 57343#u32 < x then ok (x < 1114112#u32) else ok false)
    (fun j => ∃ x, s.val[j]? = some x ∧ (x.val < 0xD800 ∨ (0xDFFF < x.val ∧ x.val < 0x110000))) ?_
    (fun ok1 i => plan.typing.forms.valid_points_loop.body s ok1 i) ?_ 0#usize (by simp)
  · refine spec_mono this ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨z, hz, hp⟩ := h j (Nat.zero_le _) hj
      rw [List.getElem?_eq_getElem hj] at hz
      cases hz; exact hp
    · intro h j _ hj
      exact ⟨s.val[j], by simp, h _ (List.mem_map_of_mem (List.getElem_mem hj))⟩
  · intro _ i hi
    have hs : s.val[i.val]? = some s.val[i.val] := by simp [hi]
    rw [typ_slice_index s i _ hs]
    simp only [bind_ok]
    generalize s.val[i.val] = x at hs ⊢
    split_ifs with h1 h2
    · simp only [spec_ok]
      refine ⟨fun _ => ⟨x, hs, ?_⟩, fun _ => trivial⟩
      scalar_tac
    · simp only [spec_ok, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨x, hs, by scalar_tac⟩
      · rintro ⟨y, hy, hh⟩
        rw [hs] at hy; cases hy; scalar_tac
    · simp only [spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨y, hy, hh⟩
        rw [hs] at hy; cases hy; scalar_tac
  · intro ok1 i
    unfold plan.typing.forms.valid_points_loop.body
    simp

/-- `elem_of` by the shape of the type. -/
theorem typ_elem_of_cases (N : TypesNeeds) {t : ir.syntax.Ty} {T : Ty} (h : TyRep t T) :
    (∃ E e, T = .elem E ∧ plan.typing.forms.elem_of t = .ok (some e) ∧ ElemRep e E) ∨
    ((∀ E, T ≠ .elem E) ∧ plan.typing.forms.elem_of t = .ok none) := by
  obtain ⟨o, ho, hr⟩ := typ_elem_of N h
  cases T with
  | elem E =>
    simp only [Typing.elemOf] at hr
    obtain ⟨e, rfl⟩ : ∃ e, o = some e := by cases o <;> simp_all [OptRep]
    exact Or.inl ⟨E, e, rfl, ho, hr⟩
  | list E =>
    simp only [Typing.elemOf] at hr
    have : o = none := by cases o <;> simp_all [OptRep]
    subst this
    exact Or.inr ⟨fun E => by simp, ho⟩
  | keyed s ps =>
    simp only [Typing.elemOf] at hr
    have : o = none := by cases o <;> simp_all [OptRep]
    subst this
    exact Or.inr ⟨fun E => by simp, ho⟩

/-- The type of a range from the least types of its ends. -/
def typRange : Ty → Ty → Option Ty
  | .elem a, .elem b =>
    if a = b then
      match a with
      | .number => some (.elem (.range .number))
      | .measure m => some (.elem (.range (.measure m)))
      | _ => none
    else none
  | _, _ => none

theorem typ_range_type (N : TypesNeeds) {lo hi : ir.syntax.Ty} {K0 K1 : Ty}
    (h0 : TyRep lo K0) (h1 : TyRep hi K1) :
    ∃ o, plan.typing.forms.range_type lo hi = .ok o ∧ OptRep TyRep o (typRange K0 K1) := by
  unfold plan.typing.forms.range_type
  rcases typ_elem_of_cases N h0 with ⟨E, a, rfl, ha, hae⟩ | ⟨hn, ha⟩
  · rcases typ_elem_of_cases N h1 with ⟨F, b, rfl, hb, hbf⟩ | ⟨hn, hb⟩
    · rw [ha, hb]
      simp only [bind_ok]
      obtain ⟨c, hc, hci⟩ := N.sameElem a b E F hae hbf
      rw [hc]
      simp only [bind_ok]
      by_cases hcb : c = true
      · have hEF : E = F := hci.mp hcb
        subst hEF
        simp only [hcb, ↓reduceIte, typRange]
        cases a <;> cases E
        all_goals try (exfalso; revert hae; simp [ElemRep]; done)
        · exact ⟨none, by simp, by simp [OptRep]⟩
        · exact ⟨some (.Elem (.Range .Number)), by simp, by simp [OptRep, TyRep, ElemRep, RangeOfRep]⟩
        · exact ⟨none, by simp, by simp [OptRep]⟩
        · rename_i m M
          obtain ⟨m', hm', hmr⟩ := N.cloneMeas _ _ hae
          exact ⟨some (.Elem (.Range (.Measure m'))), by simp [hm'], hmr⟩
        · exact ⟨none, by simp, by simp [OptRep]⟩
        · exact ⟨none, by simp, by simp [OptRep]⟩
        · exact ⟨none, by simp, by simp [OptRep]⟩
      · have hEF : ¬ E = F := fun e => hcb (hci.mpr e)
        simp [hcb, typRange, hEF, OptRep]
    · rw [ha, hb]
      simp [typRange, OptRep]
      cases K1 <;> simp_all
  · rw [ha]
    simp only [bind_ok]
    obtain ⟨o1, ho1, _⟩ := typ_elem_of N h1
    rw [ho1]
    cases K0 <;> simp_all [typRange, OptRep]

def typLower : Ty → Option Ty
  | .elem (.range r) => some (.elem r.elem)
  | _ => none

theorem typ_lower_type (N : TypesNeeds) {r : ir.syntax.Ty} {K : Ty} (h : TyRep r K) :
    ∃ o, plan.typing.forms.lower_type r = .ok o ∧ OptRep TyRep o (typLower K) := by
  unfold plan.typing.forms.lower_type
  rcases typ_elem_of_cases N h with ⟨E, e, rfl, he, her⟩ | ⟨hn, he⟩
  · rw [he]
    simp only [bind_ok]
    cases e <;> cases E
    all_goals try (exfalso; revert her; simp [ElemRep]; done)
    · exact ⟨none, by simp, by simp [typLower, OptRep]⟩
    · exact ⟨none, by simp, by simp [typLower, OptRep]⟩
    · exact ⟨none, by simp, by simp [typLower, OptRep]⟩
    · exact ⟨none, by simp, by simp [typLower, OptRep]⟩
    · rename_i ra RR
      obtain ⟨e', he', her'⟩ := N.rangeElem _ _ her
      exact ⟨some (.Elem e'), by simp [he'], her'⟩
    · exact ⟨none, by simp, by simp [typLower, OptRep]⟩
    · exact ⟨none, by simp, by simp [typLower, OptRep]⟩
  · rw [he]
    cases K <;> simp_all [typLower, OptRep]

def typMember : Ty → Ty → Option Ty
  | .elem a, .elem (.range r) => if a = r.elem then some (.elem .boolean) else none
  | _, _ => none

theorem typ_member_type (N : TypesNeeds) {x r : ir.syntax.Ty} {K0 K1 : Ty} (h0 : TyRep x K0)
    (h1 : TyRep r K1) :
    ∃ o, plan.typing.forms.member_type x r = .ok o ∧ OptRep TyRep o (typMember K0 K1) := by
  unfold plan.typing.forms.member_type
  obtain ⟨o1, ho1, -⟩ := typ_elem_of N h1
  rcases typ_elem_of_cases N h0 with ⟨E, a, rfl, ha, hae⟩ | ⟨hn, ha⟩
  · rcases typ_elem_of_cases N h1 with ⟨F, e, rfl, he, hef⟩ | ⟨hn, he⟩
    · rw [ha, he]
      simp only [bind_ok]
      cases e <;> cases F
      all_goals try (exfalso; revert hef; simp [ElemRep]; done)
      · exact ⟨none, by simp, by simp [typMember, OptRep]⟩
      · exact ⟨none, by simp, by simp [typMember, OptRep]⟩
      · exact ⟨none, by simp, by simp [typMember, OptRep]⟩
      · exact ⟨none, by simp, by simp [typMember, OptRep]⟩
      · rename_i ra RR
        obtain ⟨e', he', her'⟩ := N.rangeElem _ _ hef
        simp only [he', bind_ok]
        obtain ⟨c, hc, hci⟩ := N.sameElem a e' E RR.elem hae her'
        rw [hc]
        simp only [bind_ok]
        by_cases hcb : c = true
        · simp only [hcb, ↓reduceIte]
          exact ⟨some (.Elem .Boolean), by simp, by simp [typMember, hci.mp hcb, OptRep, TyRep, ElemRep]⟩
        · have : ¬ E = RR.elem := fun e => hcb (hci.mpr e)
          exact ⟨none, by simp [hcb], by simp [typMember, this, OptRep]⟩
      · exact ⟨none, by simp, by simp [typMember, OptRep]⟩
      · exact ⟨none, by simp, by simp [typMember, OptRep]⟩
    · rw [ha, he]
      simp only [bind_ok]
      cases K1 <;> simp_all [typMember, OptRep]
  · rw [ha, ho1]
    simp only [bind_ok]
    cases K0 <;> simp_all [typMember, OptRep]

end Lemma.Link
