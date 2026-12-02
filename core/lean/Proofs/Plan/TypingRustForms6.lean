module
public import Proofs.Plan.TypingRustForms5

/-! `keys_of_definitions`, `unique` and `index` of `Typer::combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- The key parts a definition declares, if it declares a key. -/
def kpOf (P : Program) (d : Nat) : Option (List KeyPart) :=
  (P.definitions[d]?).bind fun D => if D.key = [] then none else D.keyParts

theorem typ_keyParts_iff (P : Program) (s : Finset Nat) (ps : List KeyPart) :
    KeyParts P s ps ↔ s.Nonempty ∧ ∀ d ∈ s, kpOf P d = some ps := by
  unfold KeyParts kpOf
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd => ?_⟩
    obtain ⟨D, hD, hk, hp⟩ := h2 d hd
    simp [hD, hk, hp]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd => ?_⟩
    have := h2 d hd
    cases hD : P.definitions[d]? with
    | none => simp [hD] at this
    | some D =>
      by_cases hk : D.key = []
      · simp [hD, hk] at this
      · simp [hD, hk] at this
        exact ⟨D, rfl, hk, this⟩

theorem typ_merge_key_parts (N : TypesNeeds) (common ps : Option (alloc.vec.Vec ir.syntax.KeyPart))
    {Q : Option (List KeyPart)}
    (hps : OptRep (fun (v : alloc.vec.Vec ir.syntax.KeyPart) q => List.Forall₂ KeyPartRep v.val q) ps Q)
    {pc : Option (List KeyPart)}
    (hc : OptRep (fun (v : alloc.vec.Vec ir.syntax.KeyPart) q => List.Forall₂ KeyPartRep v.val q)
      common pc) :
    ∃ r, plan.typing.forms.merge_key_parts common ps = .ok r ∧
      (Q = none → r.1 = false ∧ r.2 = common) ∧
      (∀ q, Q = some q → pc = none → r.1 = true ∧ r.2 = ps) ∧
      (∀ q c, Q = some q → pc = some c → r.2 = common ∧ (r.1 = true ↔ c = q)) := by
  unfold plan.typing.forms.merge_key_parts
  cases ps with
  | none =>
    have hQ := typ_optRep_none hps
    subst hQ
    exact ⟨(false, common), by simp, fun _ => ⟨rfl, rfl⟩, fun q h => by simp at h,
      fun q c h => by simp at h⟩
  | some p =>
    obtain ⟨q, hq, hpq⟩ := typ_optRep_some hps
    subst hq
    cases common with
    | none =>
      have := typ_optRep_none hc
      subst this
      exact ⟨(true, some p), by simp, fun h => by simp at h, fun q' h _ => ⟨rfl, rfl⟩,
        fun q' c h h' => by simp at h'⟩
    | some cv =>
      obtain ⟨c, hc', hcc⟩ := typ_optRep_some hc
      subst hc'
      obtain ⟨b, hb, hbi⟩ := N.sameKeyParts (alloc.vec.Vec.deref cv) (alloc.vec.Vec.deref p) c q
        (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hcc)
        (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hpq)
      refine ⟨(b, some cv), by simp [hb], fun h => by simp at h, fun q' h h' => by simp at h',
        fun q' c' h h' => ?_⟩
      cases h; cases h'
      exact ⟨rfl, hbi⟩

/-- The invariant of the loop of `keys_of_definitions`. -/
def KeysInv (P : Program) (sv : alloc.vec.Vec Usize)
    (q : Option (alloc.vec.Vec ir.syntax.KeyPart) × Bool × Usize) : Prop :=
  q.2.2.val ≤ sv.val.length ∧
    (q.2.1 = true → (q.2.2.val = 0 ∧ q.1 = none) ∨ ∃ cv ps, q.1 = some cv ∧
      List.Forall₂ KeyPartRep cv.val ps ∧ 0 < q.2.2.val ∧
      ∀ j, j < q.2.2.val → ∃ x, sv.val[j]? = some x ∧ kpOf P x.val = some ps) ∧
    (q.2.1 = false → ¬ ∃ ps, ∀ j, j < q.2.2.val → ∃ x, sv.val[j]? = some x ∧
      kpOf P x.val = some ps)

theorem keysInv_false (P : Program) (sv : alloc.vec.Vec Usize) (common : Option (alloc.vec.Vec ir.syntax.KeyPart))
    (i i4 : Usize) (hn : i.val + 1 ≤ sv.val.length) (hi4 : i4.val = i.val + 1)
    (h : ¬ ∃ ps, ∀ j, j < i.val + 1 → ∃ x, sv.val[j]? = some x ∧ kpOf P x.val = some ps) :
    KeysInv P sv (common, false, i4) ∧ sv.val.length - i4.val < sv.val.length - i.val := by
  refine ⟨⟨by dsimp only; omega, fun h => by simp at h, fun _ => by dsimp only; rw [hi4]; exact h⟩,
    by omega⟩

theorem keysInv_true (P : Program) (sv : alloc.vec.Vec Usize) (cv : alloc.vec.Vec ir.syntax.KeyPart)
    (ps : List KeyPart) (i i4 : Usize) (hn : i.val + 1 ≤ sv.val.length) (hi4 : i4.val = i.val + 1)
    (hr : List.Forall₂ KeyPartRep cv.val ps)
    (h : ∀ j, j < i.val + 1 → ∃ x, sv.val[j]? = some x ∧ kpOf P x.val = some ps) :
    KeysInv P sv (some cv, true, i4) ∧ sv.val.length - i4.val < sv.val.length - i.val := by
  refine ⟨⟨by dsimp only; omega, fun _ => Or.inr ⟨cv, ps, rfl, hr, by dsimp only; omega,
    by dsimp only; rw [hi4]; exact h⟩, fun h => by simp at h⟩, by omega⟩

theorem typ_keys_loop (N : TypesNeeds) {rp ra P A} (hI : PlanInputs rp ra P A)
    {sv : alloc.vec.Vec Usize} {sl : Finset Nat} (hs : SetRep sv sl) (hne : sv.val ≠ []) :
    plan.typing.forms.keys_of_definitions_loop rp (alloc.vec.Vec.deref sv) none true 0#usize ⦃ r =>
      (r.2 = true → ∃ cv ps, r.1 = some cv ∧ List.Forall₂ KeyPartRep cv.val ps ∧
        ∀ d ∈ sl, kpOf P d = some ps) ∧
      (r.2 = false → ¬ ∃ ps, ∀ d ∈ sl, kpOf P d = some ps) ⦄ := by
  unfold plan.typing.forms.keys_of_definitions_loop plan.typing.forms.keys_of_definitions_loop.body
  have hlen : (alloc.vec.Vec.deref sv).val.length = sv.val.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hset := fun (Pr : Nat → Prop) => typ_setrep_forall hs Pr
  have hpost : ∀ (q : Option (alloc.vec.Vec ir.syntax.KeyPart) × Bool × Usize),
      KeysInv P sv q → (q.2.1 = false ∨ q.2.2.val = sv.val.length) →
      (q.2.1 = true → ∃ cv ps, q.1 = some cv ∧ List.Forall₂ KeyPartRep cv.val ps ∧
        ∀ d ∈ sl, kpOf P d = some ps) ∧
      (q.2.1 = false → ¬ ∃ ps, ∀ d ∈ sl, kpOf P d = some ps) := by
    rintro ⟨common, ok1, i⟩ ⟨hi, h1, h2⟩ hdone
    simp only at hi h1 h2 hdone ⊢
    constructor
    · intro hok
      have hiend : i.val = sv.val.length := by
        rcases hdone with h | h
        · rw [hok] at h; simp at h
        · exact h
      rcases h1 hok with ⟨h0, -⟩ | ⟨cv, ps, hc, hr, -, hall⟩
      · exfalso; apply hne; exact List.length_eq_zero_iff.mp (by omega)
      · refine ⟨cv, ps, hc, hr, ?_⟩
        rw [← hset (fun d => kpOf P d = some ps)]
        intro j hj
        exact hall j (by omega)
    · intro hok ⟨ps, hps⟩
      apply h2 hok
      refine ⟨ps, fun j hj => ?_⟩
      have := (hset (fun d => kpOf P d = some ps)).mpr hps j (by omega)
      exact this
  apply loop.spec_decr_nat
    (measure := fun (q : Option (alloc.vec.Vec ir.syntax.KeyPart) × Bool × Usize) =>
      sv.val.length - q.2.2.val)
    (inv := KeysInv P sv)
  · rintro ⟨common, ok1, i⟩ hinv
    have hinv' := hinv
    obtain ⟨hi, h1, h2⟩ := hinv
    simp only at hi h1 h2 ⊢
    by_cases hok : ok1 = true
    · subst hok
      simp only [↓reduceIte]
      split_ifs with hl
      · have hs' : i.val < sv.val.length := by simpa [alloc.vec.Vec.deref] using hl
        step as ⟨i2, hi2⟩
        have hget : sv.val[i.val]? = some i2 := by
          rw [hi2]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
        have hxN : NatRep i2 i2.val := ⟨rfl, hs.2.1 _ (by
          simp only [ids, List.mem_map]; exact ⟨i2, List.mem_of_getElem? hget, rfl⟩)⟩
        have fail : kpOf P i2.val = none → ¬ ∃ ps, ∀ j, j < i.val + 1 →
            ∃ x, sv.val[j]? = some x ∧ kpOf P x.val = some ps := by
          intro hk ⟨ps, hps⟩
          obtain ⟨x, hx, hkx⟩ := hps i.val (by omega)
          rw [hget] at hx; cases hx
          rw [hk] at hkx; simp at hkx
        obtain ⟨hD1, hD2⟩ := typ_def_of hI.1 hxN
        cases hD : P.definitions[i2.val]? with
        | none =>
          have hkp : kpOf P i2.val = none := by simp [kpOf, hD]
          have hn := hD2 hD
          have hnlt : ¬ i2 < alloc.vec.Vec.len rp.definitions := by
            intro hlt
            have : i2.val < rp.definitions.val.length := hlt
            have := List.getElem?_eq_none_iff.mp hn
            omega
          simp only [hnlt, ↓reduceIte, bind_ok, Bool.false_eq_true]
          step as ⟨i4, hi4⟩
          exact keysInv_false P sv common i i4 (by omega) hi4 (fail hkp)
        | some D =>
          obtain ⟨rd, hrd, hdef⟩ := hD1 D hD
          have hlt : i2 < alloc.vec.Vec.len rp.definitions := by
            have : i2.val < rp.definitions.val.length := by
              by_contra hc; rw [List.getElem?_eq_none_iff.mpr (by omega)] at hrd; simp at hrd
            exact this
          simp only [hlt, ↓reduceIte, typ_vec_index_usize _ _ _ hrd, bind_ok,
            alloc.vec.Vec.is_empty]
          have hkl : rd.key.val.length = D.key.length := hdef.2.1.length_eq
          by_cases hk : D.key = []
          · have hkp : kpOf P i2.val = none := by simp [kpOf, hD, hk]
            have : rd.key.length = 0 := by simp [alloc.vec.Vec.length, hk] at hkl ⊢; omega
            simp only [this, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, bind_ok, not_true_eq_false]
            step as ⟨i4, hi4⟩
            exact keysInv_false P sv common i i4 (by omega) hi4 (fail hkp)
          · have hne' : ¬ rd.key.length = 0 := by
              intro h; apply hk
              have h' : rd.key.val.length = 0 := h
              have : D.key.length = 0 := by omega
              exact List.length_eq_zero_iff.mp this
            have hkp : kpOf P i2.val = D.keyParts := by simp [kpOf, hD, hk]
            simp only [hne', decide_false, decide_true, ↓reduceIte,
              not_false_eq_true,
              Bool.false_eq_true]
            obtain ⟨ps, hps, hpsr⟩ := typ_key_parts N hdef
            rw [hps]
            simp only [bind_ok]
            have hc : ∃ pc, OptRep (fun (v : alloc.vec.Vec ir.syntax.KeyPart) q =>
                List.Forall₂ KeyPartRep v.val q) common pc ∧
                (pc = none ∧ i.val = 0 ∨ ∃ c, pc = some c ∧ 0 < i.val ∧
                  ∃ cv, common = some cv ∧ ∀ j, j < i.val → ∃ x, sv.val[j]? = some x ∧
                    kpOf P x.val = some c) := by
              rcases h1 rfl with ⟨h0, rfl⟩ | ⟨cv, c, rfl, hr, hpos, hall⟩
              · exact ⟨none, trivial, Or.inl ⟨rfl, h0⟩⟩
              · exact ⟨some c, hr, Or.inr ⟨c, rfl, hpos, cv, rfl, hall⟩⟩
            obtain ⟨pc, hcr, hcc⟩ := hc
            obtain ⟨⟨ok4, common2⟩, hm, hm1, hm2, hm3⟩ := typ_merge_key_parts N common ps hpsr hcr
            simp only at hm1 hm2 hm3
            rw [hm]
            simp only [bind_ok]
            step as ⟨i4, hi4⟩
            cases hQ : D.keyParts with
            | none =>
              rw [hQ] at hm1
              have hkp' : kpOf P i2.val = none := by rw [hkp, hQ]
              obtain ⟨hm1a, -⟩ := hm1 rfl
              rw [hm1a]
              exact keysInv_false P sv _ i i4 (by omega) hi4 (fail hkp')
            | some q =>
              rw [hQ] at hm2 hm3
              rcases hcc with ⟨hpc, h0⟩ | ⟨c, hpc, hpos, cv, hcv, hall⟩
              · obtain ⟨hm2a, hm2b⟩ := hm2 q rfl hpc
                rw [hm2a]
                rw [hQ] at hpsr
                obtain ⟨pv, hpv, hpvr⟩ := typ_optRep_some' hpsr
                subst hpv
                rw [hm2b]
                exact keysInv_true P sv pv q i i4 (by omega) hi4 hpvr (fun j hj => by
                  have : j = 0 := by omega
                  subst this
                  exact ⟨i2, by rw [h0] at hget; exact hget, by rw [hkp, hQ]⟩)
              · obtain ⟨hm3a, hm3b⟩ := hm3 q c rfl hpc
                rw [hm3a, hcv]
                by_cases hb : ok4 = true
                · have hcq : c = q := hm3b.mp hb
                  subst hcq
                  simp only [hb]
                  have hcvr : List.Forall₂ KeyPartRep cv.val c := by
                    rw [hcv] at hcr; rw [hpc] at hcr; exact hcr
                  exact keysInv_true P sv cv c i i4 (by omega) hi4 hcvr (fun j hj => by
                    by_cases hji : j < i.val
                    · exact hall j hji
                    · have : j = i.val := by omega
                      subst this
                      exact ⟨i2, hget, by rw [hkp, hQ]⟩)
                · have hcq : ¬ c = q := fun h => hb (hm3b.mpr h)
                  have hbf : ok4 = false := by simpa using hb
                  simp only [hbf]
                  refine keysInv_false P sv _ i i4 (by omega) hi4 ?_
                  rintro ⟨ps', hps'⟩
                  obtain ⟨x0, hx0, hk0⟩ := hps' 0 (by omega)
                  obtain ⟨x0', hx0', hk0'⟩ := hall 0 hpos
                  rw [hx0] at hx0'; cases hx0'
                  rw [hk0] at hk0'; cases hk0'
                  obtain ⟨xi, hxi, hki⟩ := hps' i.val (by omega)
                  rw [hget] at hxi; cases hxi
                  rw [hkp, hQ] at hki
                  exact hcq (Option.some.inj hki).symm
      · have : i.val = sv.val.length := by
          have : ¬ i.val < sv.val.length := by simpa [alloc.vec.Vec.deref] using hl
          omega
        refine (spec_ok _).mpr ?_
        exact ⟨fun h => (hpost _ hinv' (Or.inr this)).1 h, fun h => (hpost _ hinv' (Or.inr this)).2 h⟩
    · have hf : ok1 = false := by simpa using hok
      subst hf
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      exact ⟨fun h => (hpost _ hinv' (Or.inl rfl)).1 h, fun h => (hpost _ hinv' (Or.inl rfl)).2 h⟩
  · exact ⟨by simp, fun _ => Or.inl ⟨by simp, rfl⟩, fun h => by simp at h⟩

theorem typ_keyParts_unique {P : Program} {s : Finset Nat} {ps qs : List KeyPart}
    (h1 : KeyParts P s ps) (h2 : KeyParts P s qs) : ps = qs := by
  rw [typ_keyParts_iff] at h1 h2
  obtain ⟨d, hd⟩ := h1.1
  have a := h1.2 d hd
  have b := h2.2 d hd
  rw [a] at b
  exact Option.some.inj b

theorem typ_keys_loop_empty (rp : ir.program.Program) (sv : alloc.vec.Vec Usize) :
    plan.typing.forms.keys_of_definitions_loop rp (alloc.vec.Vec.deref sv) none false 0#usize ⦃ r =>
      r.2 = false ∧ r.1 = none ⦄ := by
  unfold plan.typing.forms.keys_of_definitions_loop plan.typing.forms.keys_of_definitions_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Option (alloc.vec.Vec ir.syntax.KeyPart) × Bool × Usize) => 0)
    (inv := fun q => q.2.1 = false ∧ q.1 = none)
  · rintro ⟨common, ok1, i⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1; subst h2
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (spec_ok _).mpr ?_
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- `keys_of_definitions` is `Typing.keyParts`. -/
theorem typ_keys_of_definitions (N : TypesNeeds) {rp ra P A} (hI : PlanInputs rp ra P A)
    {sv : alloc.vec.Vec Usize} {sl : Finset Nat} (hs : SetRep sv sl) :
    ∃ o, plan.typing.forms.keys_of_definitions rp (alloc.vec.Vec.deref sv) = .ok o ∧
      OptRep (fun (v : alloc.vec.Vec ir.syntax.KeyPart) ps => List.Forall₂ KeyPartRep v.val ps) o
        (Typing.keyParts P sl) := by
  unfold plan.typing.forms.keys_of_definitions
  by_cases hne : sv.val = []
  · have hsl : sl = ∅ := by
      obtain ⟨_, _, rfl⟩ := hs
      simp [ids, hne]
    have hemp : core.slice.Slice.is_empty (alloc.vec.Vec.deref sv) = ok true := by
      simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, alloc.vec.Vec.val]
      exact hne
    rw [hemp]
    simp only [bind_ok]
    obtain ⟨⟨c, ok1⟩, hx, hok, hc⟩ := typ_spec_ok (typ_keys_loop_empty rp sv)
    simp only [not_true_eq_false, decide_false]
    rw [hx]
    simp only at hok hc
    subst hok
    refine ⟨none, by simp, ?_⟩
    have : ¬ ∃ ps, KeyParts P sl ps := by
      rintro ⟨ps, h1, -⟩
      rw [hsl] at h1; simp at h1
    simp [Typing.keyParts, this, OptRep]
  · have hemp : core.slice.Slice.is_empty (alloc.vec.Vec.deref sv) = ok false := by
      simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, alloc.vec.Vec.val]
      exact fun h => hne h
    rw [hemp]
    simp only [bind_ok]
    obtain ⟨⟨c, ok1⟩, hx, hpost⟩ := typ_spec_ok (typ_keys_loop N hI hs hne)
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true]
    rw [hx]
    have hnon : sl.Nonempty := by
      obtain ⟨_, _, rfl⟩ := hs
      cases hl : sv.val with
      | nil => exact absurd hl hne
      | cons a t => exact ⟨a.val, by simp [ids, hl]⟩
    cases ok1 with
    | true =>
      simp only at hpost
      obtain ⟨cv, ps, hc, hr, hall⟩ := hpost.1 trivial
      subst hc
      obtain ⟨v, hv, hvr⟩ := N.cloneKeyParts (alloc.vec.Vec.deref cv) ps
        (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hr)
      have hKP : KeyParts P sl ps := (typ_keyParts_iff P sl ps).mpr ⟨hnon, hall⟩
      have hex : ∃ ps, KeyParts P sl ps := ⟨ps, hKP⟩
      refine ⟨some v, by simp [hv], ?_⟩
      simp only [Typing.keyParts, hex, ↓reduceDIte]
      rw [typ_keyParts_unique hex.choose_spec hKP]
      exact hvr
    | false =>
      simp only at hpost
      have := hpost.2 trivial
      refine ⟨none, by simp, ?_⟩
      have hno : ¬ ∃ ps, KeyParts P sl ps := by
        rintro ⟨ps, hps⟩
        rw [typ_keyParts_iff] at hps
        exact this ⟨ps, hps.2⟩
      simp [Typing.keyParts, hno, OptRep]

theorem typ_keyed_parts_of (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer)
    (hI : PlanInputs rp ra P A) {e : ir.syntax.Elem} {E : Elem} (he : ElemRep e E) :
    ∃ o, plan.typing.forms.Typer.keyed_parts_of self rp e = .ok o ∧
      OptRep (fun (v : alloc.vec.Vec ir.syntax.KeyPart) ps => List.Forall₂ KeyPartRep v.val ps) o
        (match E.instDefs with
          | some s => Typing.keyParts P s
          | none => none) := by
  unfold plan.typing.forms.Typer.keyed_parts_of
  obtain ⟨o, ho, hor⟩ := N.instDefs _ _ he
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none => rw [hor]; exact ⟨none, by simp, trivial⟩
  | some v =>
    obtain ⟨s, hs, hsv⟩ := hor
    rw [hs]
    exact typ_keys_of_definitions N hI hsv

/-- The type of `unique` and `index` from the least type of the operand. -/
noncomputable def uniqueRes (P : Program) (D : Nat) (index : Bool) (KL : Ty) : Option Ty :=
  match Typing.listBase P D KL with
  | none => none
  | some e0 =>
    match e0.instDefs with
    | none => none
    | some s =>
      match Typing.keyParts P s with
      | none => none
      | some ps =>
        if index then (if Ty.WF P D (.keyed s ps) then some (.keyed s ps) else none)
        else some (.elem .boolean)

theorem typ_unique_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {l : ir.syntax.Ty}
    {KL : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (hl : TyRep l KL) (index : Bool) :
    ∃ o, plan.typing.forms.Typer.unique_type self rp l index = .ok o ∧
      OptRep TyRep o (uniqueRes P D index KL) := by
  unfold plan.typing.forms.Typer.unique_type
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only [bind_ok]
  cases hL : Typing.listBase P D KL with
  | none =>
    rw [hL] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp, by simp [uniqueRes, hL, OptRep]⟩
  | some E0 =>
    rw [hL] at hor
    obtain ⟨e0, rfl, her⟩ := typ_optRep_some' hor
    simp only
    obtain ⟨o1, ho1, hor1⟩ := N.instDefs _ _ her
    rw [ho1]
    simp only [bind_ok]
    obtain ⟨o2, ho2, hor2⟩ := typ_keyed_parts_of N self hI her
    rw [ho2]
    simp only [bind_ok]
    cases o1 with
    | none =>
      exact ⟨none, by simp, by simp [uniqueRes, hL, hor1, OptRep]⟩
    | some sv =>
      obtain ⟨s, hs, hsv⟩ := hor1
      rw [hs] at hor2
      cases o2 with
      | none =>
        have hk := typ_optRep_none hor2
        exact ⟨none, by simp, by simp [uniqueRes, hL, hs, hk, OptRep]⟩
      | some psv =>
        obtain ⟨ps, hk, hpsr⟩ := typ_optRep_some hor2
        cases index with
        | false =>
          exact ⟨some (.Elem .Boolean), by simp, by simp [uniqueRes, hL, hs, hk, OptRep, TyRep, ElemRep]⟩
        | true =>
          simp only [↓reduceIte]
          have hr : TyRep (.Keyed sv psv) (.keyed s ps) := ⟨hsv, hpsr⟩
          obtain ⟨b, hb, hbi⟩ := typ_wf N self _ hI hD hr
          rw [hb]
          simp only [bind_ok]
          by_cases hbt : b = true
          · simp only [hbt, ↓reduceIte]
            exact ⟨some (.Keyed sv psv), rfl, by simp [uniqueRes, hL, hs, hk, hbi.mp hbt, OptRep]; exact hr⟩
          · have : ¬ Ty.WF P D (.keyed s ps) := fun h => hbt (hbi.mpr h)
            simp only [hbt, Bool.false_eq_true, ↓reduceIte]
            exact ⟨none, rfl, by simp [uniqueRes, hL, hs, hk, this, OptRep]⟩

end Lemma.Link
