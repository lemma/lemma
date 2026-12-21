module
public import Proofs.Plan.TypingRustForms4
public import Proofs.Plan.TypesClone

/-! `lookup` of `Typer::combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

theorem typ_keys_count_ok (kids parts : Usize) :
    plan.typing.forms.keys_count_ok kids parts ⦃ r =>
      r = true ↔ (kids.val ≠ 0 ∧ kids.val - 1 = parts.val) ⦄ := by
  unfold plan.typing.forms.keys_count_ok
  by_cases h0 : kids = 0#usize
  · subst h0
    simp
  · have : kids.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    have hb : (kids != 0#usize) = true := by simpa using h0
    simp only [hb, ↓reduceIte]
    step as ⟨i, hi⟩
    by_cases hp : i = parts
    · simp only [hp, ↓reduceIte, spec_ok]
      constructor
      · intro _; exact ⟨this, by rw [← hi, hp]⟩
      · intro _; trivial
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨_, h⟩
        exact absurd (UScalar.eq_of_val_eq (by omega)) hp

theorem check_key_scalar (P : Program) (d : Nat) (k : Ty) (q : KeyPart) :
    Typing.check P d k (.elem q.elem) ↔ k = .elem q.elem := by
  refine ⟨?_, Or.inl⟩
  rintro (eq | ⟨sub, -⟩)
  · exact eq
  cases sub with
  | refl => rfl
  | elem h =>
    cases q <;> rename_i part <;> cases part <;>
      simp only [KeyPart.elem,Part.elem] at h <;> cases h <;> rfl

theorem matches_part_eq (t : ir.syntax.Ty) (p : ir.syntax.Part) :
    plan.types.matches_part t p =
      (do let e ← plan.types.part_elem p
          ir.syntax.same_ty t (.Elem e)) := by
  cases t with
  | Elem e => cases e <;> cases p <;>
      simp [plan.types.matches_part,plan.types.part_elem,Tt_clone_meas,
        ir.syntax.same_ty,ir.syntax.same_elem]
  | _ => cases p <;> simp [plan.types.matches_part,plan.types.part_elem,
      Tt_clone_meas,ir.syntax.same_ty]

theorem matches_key_eq (t : ir.syntax.Ty) (p : ir.syntax.KeyPart) :
    plan.typing.forms.matches_key t p =
      (do let e ← plan.types.key_part_elem p
          ir.syntax.same_ty t (.Elem e)) := by
  cases p <;> simp [plan.typing.forms.matches_key,plan.types.key_part_elem,matches_part_eq]

theorem typ_keys_ok (N : TypesNeeds) (P : Program) (D : Nat)
    {ps : alloc.vec.Vec ir.syntax.KeyPart} {qs : List KeyPart}
    (hps : List.Forall₂ KeyPartRep ps.val qs) {kids : Slice ir.syntax.Ty} {k : Ty} {tl : List Ty}
    (hk : List.Forall₂ TyRep kids.val (k :: tl)) :
    ∃ b, plan.typing.forms.Typer.keys_ok (alloc.vec.Vec.deref ps) kids = .ok b ∧
      (b = true ↔ Typing.keysOk P D qs tl) := by
  unfold plan.typing.forms.Typer.keys_ok plan.typing.forms.Typer.keys_ok_loop
  obtain ⟨c, hc, hci⟩ := Lemma.Proofs.spec_imp_exists (typ_keys_count_ok (Slice.len kids)
    (Slice.len (alloc.vec.Vec.deref ps)))
  dsimp only
  rw [hc]
  simp only [bind_ok]
  have hkl : kids.val.length = tl.length + 1 := by simpa using hk.length_eq
  have hpl : ps.val.length = qs.length := hps.length_eq
  have hn : (Slice.len (alloc.vec.Vec.deref ps)).val = qs.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]; exact hpl
  have hkv : (Slice.len kids).val = tl.length + 1 := by simpa using hkl
  have hcnt : c = true ↔ tl.length = qs.length := by
    rw [hci, hkv, hn]
    omega
  have hl := typ_loop_all (n := qs.length) (ok1 := c) (Slice.len (alloc.vec.Vec.deref ps)) hn
    (fun i => do
      let i2 ← 1#usize + i
      let t ← Slice.index_usize kids i2
      let kp ← Slice.index_usize (alloc.vec.Vec.deref ps) i
      plan.typing.forms.matches_key t kp)
    (fun j => ∃ K Q, (k :: tl)[1 + j]? = some K ∧ qs[j]? = some Q ∧
      Typing.check P D K (.elem Q.elem)) ?_
    (fun ok1 i => plan.typing.forms.Typer.keys_ok_loop.body (alloc.vec.Vec.deref ps)
      kids ok1 i) (by typ_body plan.typing.forms.Typer.keys_ok_loop.body) 0#usize (by simp)
  · obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists hl
    refine ⟨b, hb, ?_⟩
    rw [hbi, hcnt]
    simp only [Typing.keysOk]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      refine (typ_zip_forall tl qs h1 (fun K Q => Typing.check P D K (.elem Q.elem))).mpr ?_
      intro j hj
      obtain ⟨K, Q, hK, hQ, hc'⟩ := h2 j (Nat.zero_le _) (by omega)
      exact ⟨K, Q, by simpa [show 1 + j = j + 1 by omega] using hK, hQ, hc'⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j _ hj => ?_⟩
      have h2' := (typ_zip_forall tl qs h1 (fun K Q => Typing.check P D K (.elem Q.elem))).mp h2
      obtain ⟨K, Q, hK, hQ, hc'⟩ := h2' j (by omega)
      exact ⟨K, Q, by simpa [show 1 + j = j + 1 by omega] using hK, hQ, hc'⟩
  · intro hc1 i hi
    have hi1 : 1 + i.val ≤ Usize.max := by
      have h1 := hcnt.mp hc1
      have h2 : kids.val.length ≤ Usize.max := kids.property
      have h3 : ps.val.length = qs.length := hpl
      omega
    step as ⟨i2, hi2⟩
    have hlq : tl.length = qs.length := hcnt.mp hc1
    obtain ⟨t, K, ht, hK, hkr⟩ := typ_kid hk i2 (by simp only [List.length_cons]; omega)
    rw [ht]
    simp only [bind_ok]
    obtain ⟨kp, Q, hkp, hQ, hkq⟩ := typ_forall₂_nth hps i.val (by omega)
    have hkp' : Slice.index_usize (alloc.vec.Vec.deref ps) i = ok kp := by
      apply typ_slice_index; simpa [alloc.vec.Vec.deref] using hkp
    rw [hkp']
    simp only [bind_ok]
    obtain ⟨e, he, her⟩ := N.keyPartElem _ _ hkq
    rw [matches_key_eq,he]
    simp only [bind_ok]
    refine spec_mono (PremSpec_of_decides (N.sameTy t (.Elem e) K (.elem Q.elem) hkr her)) ?_
    intro b hb
    rw [hb, ← check_key_scalar P D K Q]
    have hi2v : i2.val = 1 + i.val := by omega
    constructor
    · intro h
      exact ⟨K, Q, by rw [← hi2v]; simpa using hK, hQ, h⟩
    · rintro ⟨K', Q', hK', hQ', h⟩
      rw [← hi2v] at hK'
      rw [hK] at hK'; cases hK'
      rw [hQ] at hQ'; cases hQ'
      exact h

/-- The table operand is checked before copying its instance set. -/
theorem typ_lookup_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    {bs : List Ty} {x : Expr} {xs : List Expr} (hI : PlanInputs rp ra P A)
    (hD : NatRep self.definition D) {kids : Slice ir.syntax.Ty} {k : Ty} {tl : List Ty}
    (hk : List.Forall₂ TyRep kids.val (k :: tl)) :
    ∃ t, Slice.index_usize kids 0#usize = ok t ∧
    ∃ b, plan.typing.forms.Typer.lookup_keys t kids = ok b ∧
    ∃ base, directBase self rp t () = ok (.Ok base,()) ∧
      OptRep TyRep (if b then base.map ir.syntax.Ty.Elem else none)
        (Typing.comb P ⟨D, bs⟩ (.lookup x xs) (k :: tl)) := by
  obtain ⟨t, K, ht, hK, hkr⟩ := typ_kid hk 0#usize (by simp)
  have hKk : K = k := by simpa using hK.symm
  subst hKk
  obtain ⟨base, call, rep⟩ := typ_list_base N self hI hD hkr
  refine ⟨t,ht,?_⟩
  cases t with
  | Elem e =>
    obtain ⟨E, rfl, -⟩ := typ_tyRep_elem hkr
    exact ⟨false,rfl,base,call,by simp [Typing.comb,OptRep]⟩
  | List e =>
    obtain ⟨E, rfl, -⟩ := typ_tyRep_list hkr
    exact ⟨false,rfl,base,call,by simp [Typing.comb,OptRep]⟩
  | Keyed s ps =>
    obtain ⟨s', qs, rfl, hs, hps⟩ := typ_tyRep_keyed hkr
    obtain ⟨b, hb, hi⟩ := typ_keys_ok N P D hps hk
    refine ⟨b,hb,base,call,?_⟩
    change OptRep ElemRep base (if Ty.WF P D (.elem (.inst s')) then some (.inst s') else none) at rep
    by_cases check : b = true
    · simp [check,Typing.comb,hi.mp check]
      split at rep <;> rename_i wf <;> cases base <;> simp_all [OptRep,TyRep]
    · have failed := mt hi.mpr check
      simp [check,Typing.comb,failed,OptRep]

end Lemma.Link
