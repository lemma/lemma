module
public import Proofs.Plan.TypingFormsE

/-! `comb` is the least head: `prim` and `unit`. -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

theorem addType_ni {a b E : Elem} (h : addType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [addType, Elem.kind?, Elem.NoInstance]

theorem mulType_ni {a b E : Elem} (h : mulType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [mulType, Elem.kind?, Elem.NoInstance]

theorem divType_ni {a b E : Elem} (h : divType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [divType, Elem.kind?, Elem.NoInstance]

theorem powType_ni {a b : Elem} {l : Option ℚ} {E : Elem} (h : powType a b l = some E) :
    a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [powType, Elem.kind?, Elem.NoInstance]

theorem roundType_ni {ts : List Elem} {E : Elem} (h : roundType ts = some E) :
    ∀ t ∈ ts, t.NoInstance := by
  intro t ht
  rcases ts with _ | ⟨a, _ | ⟨s, _ | ⟨x, xs⟩⟩⟩
  · simp at ht
  · simp at ht; subst ht
    rcases t with _|_|_|(_|_)|_|_|_ <;> simp_all [roundType, Elem.kind?, Elem.NoInstance]
  · simp at ht
    rcases ht with rfl | rfl
    · rcases t with _|_|_|(_|_)|_|_|_ <;> rcases s with _|_|_|(_|_)|_|_|_ <;>
        simp_all [roundType, Elem.kind?, Elem.NoInstance]
    · rcases a with _|_|_|(_|_)|_|_|_ <;> rcases t with _|_|_|(_|_)|_|_|_ <;>
        simp_all [roundType, Elem.kind?, Elem.NoInstance]
  · simp [roundType] at h

theorem cmp_ni {a b E : Elem} (h : (if a = b ∧ a.Ordered then some Elem.boolean else none) = some E) :
    a.NoInstance ∧ b.NoInstance := by
  split at h
  · rename_i hc
    obtain ⟨rfl, ho⟩ := hc
    exact ⟨elem_noInstance_of_ordered ho, elem_noInstance_of_ordered ho⟩
  · simp at h

theorem is_ni {a b E : Elem}
    (h : (if a = b ∧ (a = Elem.boolean ∨ a = Elem.text ∨ a.Ordered) then some Elem.boolean
      else none) = some E) : a.NoInstance ∧ b.NoInstance := by
  split at h
  · rename_i hc
    obtain ⟨rfl, ho⟩ := hc
    rcases ho with rfl | rfl | ho
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨elem_noInstance_of_ordered ho, elem_noInstance_of_ordered ho⟩
  · simp at h

theorem opType_ni {op : Op} {args : List (Elem × Option ℚ)} {E : Elem}
    (h : opType op args = some E) : ∀ p ∈ args, p.1.NoInstance := by
  intro p hp
  unfold opType at h
  split at h
  all_goals first
    | exact roundType_ni h p.1 (List.mem_map_of_mem hp)
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | rfl
       all_goals first
         | exact (addType_ni h).1 | exact (addType_ni h).2
         | exact (mulType_ni h).1 | exact (mulType_ni h).2
         | exact (divType_ni h).1 | exact (divType_ni h).2
         | exact (powType_ni h).1 | exact (powType_ni h).2
         | exact (cmp_ni h).1 | exact (cmp_ni h).2
         | exact (is_ni h).1 | exact (is_ni h).2
         | trivial)
    | (simp at h)

theorem opType_zip_ni {op : Op} {ts : List Elem} {ls : List (Option ℚ)} {E : Elem}
    (h : opType op (ts.zip ls) = some E) (hl : ts.length = ls.length) :
    ∀ t ∈ ts, t.NoInstance := by
  intro t ht
  have key : ∀ (ts : List Elem) (ls : List (Option ℚ)), ts.length = ls.length → t ∈ ts →
      ∃ l, (t, l) ∈ ts.zip ls := by
    intro ts
    induction ts with
    | nil => intro ls _ ht; simp at ht
    | cons a ts ih =>
      intro ls hl ht
      cases ls with
      | nil => simp at hl
      | cons l ls =>
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨l, by simp⟩
        · obtain ⟨l', hl'⟩ := ih ls (by simpa using hl) ht
          exact ⟨l', by simp [hl']⟩
  obtain ⟨l, hl'⟩ := key ts ls hl ht
  exact opType_ni h _ hl'

theorem formOk_prim (op : Op) (es : List Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) es kids) :
    FormOk P Γ (.prim op es) kids := by
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨ts, E, hl, hts, ho, hw, rfl⟩ := h
    have hn := opType_zip_ni ho (by simp [hl])
    have hkE := kids_of_typed_zip hk ts hl.symm hts hn
    subst hkE
    refine ⟨_, ?_, Ty.Sub.refl _⟩
    simp only [comb, mapM_elemOf_map, ho]
    rw [ite_of ⟨hw, by simp [hl]⟩]
  · simp only [comb] at h
    cases hm : kids.mapM elemOf with
    | none => simp [hm] at h
    | some ts =>
      cases ho : opType op (ts.zip (es.map Expr.lit?)) with
      | none => simp [hm, ho] at h
      | some E =>
        simp only [hm, ho] at h
        split at h
        · rename_i hc
          simp only [Option.some.injEq] at h; subst h
          have hkE := mapM_elemOf hm
          subst hkE
          obtain ⟨hl, hz⟩ := typed_zip_of_kids hk
          exact ⟨ts, E, hl.symm, hz, ho, hc.1, rfl⟩
        · simp at h

/-! ### Units -/

theorem instanceSet_cases {D : Nat} {k : Ty} {s : Finset Nat} (h : instanceSet P D k = some s) :
    k = .elem (.inst s) ∨ ∃ d, k = .elem (.row d) ∧ s = {d} ∧ Elem.WF P D (.inst {d}) := by
  rcases k with e | _ | _
  · rcases e with _ | _ | _ | _ | _ | s' | d
    all_goals try (simp [instanceSet] at h; done)
    · simp only [instanceSet, Option.some.injEq] at h; subst h; exact Or.inl rfl
    · simp only [instanceSet] at h
      split at h
      · rename_i hw
        simp only [Option.some.injEq] at h; subst h
        exact Or.inr ⟨d, rfl, rfl, hw⟩
      · simp at h
  · simp [instanceSet] at h
  · simp [instanceSet] at h

theorem instanceSet_of_typed {D : Nat} {k : Ty} {s : Finset Nat} (hs : Elem.WF P D (.inst s))
    (h : Ty.Sub k (.elem (.inst s))) :
    ∃ s0, instanceSet P D k = some s0 ∧ s0 ⊆ s := by
  obtain ⟨a, rfl, ha⟩ := tySub_elem_inv h
  cases ha with
  | refl => exact ⟨s, by simp [instanceSet], subset_rfl⟩
  | inst h => exact ⟨_, by simp [instanceSet], h⟩
  | row hd =>
    rename_i d
    have hw : Elem.WF P D (.inst {d}) :=
      ⟨Finset.singleton_nonempty _, fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact hs.2 d hd⟩
    exact ⟨{d}, by simp [instanceSet, hw], Finset.singleton_subset_iff.mpr hd⟩

theorem exists_zip {α β γ : Type} {R : α → β → Prop} {W : α → γ → Prop} {C : α → β → Prop}
    {as : List α} {ks : List β} (h : List.Forall₂ R as ks)
    (hWC : ∀ a k, R a k → ((∃ s, W a s) ↔ C a k)) :
    (∃ ss : List γ, ss.length = as.length ∧ ∀ p ∈ as.zip ss, W p.1 p.2) ↔
      ∀ p ∈ as.zip ks, C p.1 p.2 := by
  induction h with
  | nil => simp
  | @cons a k as ks hr _ ih =>
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, ← ih]
    constructor
    · rintro ⟨ss, hl, hw⟩
      cases ss with
      | nil => simp at hl
      | cons s ss =>
        simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.length_cons,
          Nat.add_right_cancel_iff] at hl hw
        exact ⟨(hWC a k hr).mp ⟨s, hw.1⟩, ss, hl, hw.2⟩
    · rintro ⟨hc, ss, hl, hw⟩
      obtain ⟨s, hs⟩ := (hWC a k hr).mpr hc
      exact ⟨s :: ss, by simp [hl], by simpa [List.zip_cons_cons, hs] using hw⟩

theorem formOk_unit (hΓ : Scope.WF P Γ) (fs : List (Expr × Nat × Nat × Int)) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) (fs.map (·.1)) kids) :
    FormOk P Γ (.unit fs) kids := by
  have hk' := forall₂_map_left hk
  have hlen : fs.length = kids.length := hk'.length_eq
  have hex := exists_zip
    (W := fun f s => Typed P Γ f.1 (.elem (.inst s)) ∧
      ∀ d ∈ s, ((P.definitions[d]?).bind (·.size f.2.1 f.2.2.1)).isSome)
    (C := fun f k => ∃ s, instanceSet P Γ.definition k = some s ∧
      ∀ d ∈ s, ((P.definitions[d]?).bind (·.size f.2.1 f.2.2.1)).isSome) hk' (by
    intro f k hr
    constructor
    · rintro ⟨s, hty, hsz⟩
      obtain ⟨s0, hs0, hss⟩ := instanceSet_of_typed (Typed.wf hty hΓ) (hr.2 _ hty)
      exact ⟨s0, hs0, fun d hd => hsz d (hss hd)⟩
    · rintro ⟨s, hs, hsz⟩
      refine ⟨s, ?_, hsz⟩
      rcases instanceSet_cases hs with rfl | ⟨d, rfl, rfl, hw⟩
      · exact hr.1
      · exact Typed.sub hr.1 (Ty.Sub.elem (Elem.Sub.row (Finset.mem_singleton_self d))) hw)
  have hA := zip_iff (as := fs) (ks := kids)
    (S := fun f _ => f.2.1 < P.measures.length ∧ f.2.2.2 ≠ 0)
    (U := fun f => f.2.1 < P.measures.length ∧ f.2.2.2 ≠ 0) hk' (fun _ _ _ => Iff.rfl)
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨hne, hf, ⟨ss, hl, h4, h5⟩, hone, hd, hw, rfl⟩ := h
    have hC := hex.mp ⟨ss, hl, fun p hp => ⟨h4 p hp, h5 p hp⟩⟩
    have hA' := hA.mpr hf
    simp only [comb, unitTy]
    rw [ite_of ⟨hne, hlen, fun p hp => ⟨(hA' p hp).1, (hA' p hp).2, hC p hp⟩, hone, hd, hw⟩]
  · simp only [comb, unitTy] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      have hA' := hA.mp fun p hp => ⟨(hc.2.2.1 p hp).1, (hc.2.2.1 p hp).2.1⟩
      have hC := hex.mpr fun p hp => (hc.2.2.1 p hp).2.2
      obtain ⟨ss, hl, hw⟩ := hC
      exact ⟨hc.1, hA', ⟨ss, hl, fun p hp => (hw p hp).1, fun p hp => (hw p hp).2⟩,
        hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, rfl⟩
    · simp at h

end Lemma.Ir.Typing
