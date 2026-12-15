module
public import Proofs.Plan.PremisesBasic

/-! The facts of the premises: `Program.OpenTo` as the fixed point that
`plan.premises.Facts.new` computes, at the level of the Rust data. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The matrix of flags: the member `i` of the definition `d` is open. -/
def PremOn (o : List (alloc.vec.Vec Bool)) (d i : Nat) : Prop :=
  ∃ v : alloc.vec.Vec Bool, o[d]? = some v ∧ v.val[i]? = some true

/-- The matrix has a flag for each member of each definition. -/
def PremShape (rp : ir.program.Program) (o : List (alloc.vec.Vec Bool)) : Prop :=
  o.length = rp.definitions.val.length ∧
    ∀ (d : Nat) (rd : ir.program.Definition), rp.definitions.val[d]? = some rd →
      ∃ (v : alloc.vec.Vec Bool), o[d]? = some v ∧ v.val.length = rd.members.val.length

/-- The member `i` of the definition `d` is a `given`. -/
def PremGv (rp : ir.program.Program) (d i : Nat) : Prop :=
  ∃ rd rm u f, rp.definitions.val[d]? = some rd ∧ rd.members.val[i]? = some rm ∧
    rp.exprs.nodes.val[rm.expr.val]? = some (.Given u f)

/-- The definition whose rows a type is a list of. -/
def PremRowsOf : ir.syntax.Ty → Option Usize
  | .List (.Inst s) => if s.val.length = 1 then s.val[0]? else none
  | .List (.Row d) => some d
  | _ => none

/-- The definition whose rows the member `i` of `d` is a list of. -/
def PremRowsAt (rp : ir.program.Program) (d i : Nat) : Option Nat :=
  ((rp.definitions.val[d]?).bind fun (rd : ir.program.Definition) => rd.members.val[i]?).bind fun m =>
    (PremRowsOf m.ty).map (·.val)

/-- Every member has a node as its expression. -/
def PremWf (rp : ir.program.Program) : Prop :=
  ∀ rd ∈ rp.definitions.val, ∀ rm ∈ rd.members.val, ∃ n, rp.exprs.nodes.val[rm.expr.val]? = some n

theorem PremRowsOf_spec (t : ir.syntax.Ty) : plan.premises.rows_of t ⦃ r => r = PremRowsOf t ⦄ := by
  unfold plan.premises.rows_of
  cases t with
  | Elem e => simp [PremRowsOf]
  | Keyed a b => simp [PremRowsOf]
  | List e =>
    cases e with
    | Inst s =>
      simp only [PremRowsOf]
      by_cases h : s.val.length = 1
      · have h1 : alloc.vec.Vec.len s = 1#usize := by
          apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using h
        simp only [h1, ↓reduceIte, h]
        step as ⟨x, hx⟩
        rw [hx, List.getElem?_eq_getElem (by omega)]
      · have h1 : ¬ alloc.vec.Vec.len s = 1#usize := by
          intro hh; apply h; have := congrArg UScalar.val hh; simpa [alloc.vec.Vec.len] using this
        simp [h1, h]
    | _ => simp [PremRowsOf]

theorem PremIndex_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    i < l.length ∧ l[i]'(by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h) = x := by
  have hi : i < l.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  rw [List.getElem?_eq_getElem hi] at h
  exact ⟨hi, Option.some.inj h⟩

theorem PremIsGivenMember_spec (rp : ir.program.Program) (hw : PremWf rp) (d m : Usize)
    (rd : ir.program.Definition) (rm : ir.program.Member)
    (hd : rp.definitions.val[d.val]? = some rd) (hm : rd.members.val[m.val]? = some rm) :
    plan.premises.is_given_member rp d m ⦃ r =>
      r = true ↔ ∃ u f, rp.exprs.nodes.val[rm.expr.val]? = some (.Given u f) ⦄ := by
  obtain ⟨hd1, hd2⟩ := PremIndex_of_getElem? hd
  obtain ⟨hm1, hm2⟩ := PremIndex_of_getElem? hm
  obtain ⟨n, hn⟩ := hw rd (List.mem_of_getElem? hd) rm (List.mem_of_getElem? hm)
  unfold plan.premises.is_given_member
  step as ⟨d1, hd'⟩
  step as ⟨m1, hm'⟩
  have e1 : d1 = rd := by rw [hd', ← hd2]
  subst e1
  have e2 : m1 = rm := by rw [hm', ← hm2]
  subst e2
  refine spec_mono (PremIsGiven_spec rp m1.expr n hn) ?_
  intro r hr
  rw [hr]
  simp [hn]

/-- The application `a` of the list does not bind the label, and applies `d`. -/
def PremDirectAt (apps : List plan.occurrences.Application) (labels : List (alloc.vec.Vec Usize))
    (d label : Usize) (k : Nat) : Prop :=
  ∃ a ls, apps[k]? = some a ∧ labels[k]? = some ls ∧ a.applied = d ∧
    ¬ ∃ j, j < ls.val.length ∧ ls.val[j]? = some label

theorem PremOpenDirectly_spec (rp : ir.program.Program) (apps : Slice plan.occurrences.Application)
    (labels : Slice (alloc.vec.Vec Usize)) (d label : Usize)
    (hl : labels.val.length = apps.val.length) :
    plan.premises.open_directly rp apps labels d label ⦃ r =>
      r = true ↔ d = rp.root ∨ ∃ k, PremDirectAt apps.val labels.val d label k ⦄ := by
  unfold plan.premises.open_directly plan.premises.open_directly_loop
    plan.premises.open_directly_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => apps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ apps.val.length ∧
      (q.1 = true ↔ d = rp.root ∨ ∃ k, k < q.2.val ∧ PremDirectAt apps.val labels.val d label k))
  · rintro ⟨op, k⟩ ⟨hk, h⟩
    simp only at hk h ⊢
    split_ifs with ho hlt
    · simp only [spec_ok]
      refine ⟨fun _ => ?_, fun _ => ho⟩
      rcases h.mp ho with h1 | ⟨j, _, hj⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, hj⟩
    · have hs : k.val < apps.val.length := hlt
      step as ⟨a, ha⟩
      have hs2 : k.val < labels.val.length := by omega
      by_cases hap : a.applied = d
      · simp only [hap, ↓reduceIte]
        step as ⟨ls, hls⟩
        step with PremContains_spec _ _ as ⟨b, hb⟩
        step as ⟨k', hk'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk']
        have hnb : ¬ b = true ↔ ¬ ∃ j, j < ls.val.length ∧ ls.val[j]? = some label := by
          rw [hb]; simp [alloc.vec.Vec.deref]
        have hda : PremDirectAt apps.val labels.val d label k.val ↔ ¬ b = true := by
          rw [hnb]
          constructor
          · rintro ⟨a', ls', h1, h2, _, h4⟩
            have : a' = a := by rw [ha]; rw [List.getElem?_eq_getElem hs] at h1; exact (Option.some.inj h1).symm
            have : ls' = ls := by rw [hls]; rw [List.getElem?_eq_getElem hs2] at h2; exact (Option.some.inj h2).symm
            subst this; exact h4
          · intro h4
            exact ⟨a, ls, by rw [ha, List.getElem?_eq_getElem hs],
              by rw [hls, List.getElem?_eq_getElem hs2], hap, h4⟩
        simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · intro hnb'
          exact Or.inr ⟨k.val, by omega, hda.mpr (by simpa using hnb')⟩
        · rintro (h1 | ⟨j, hj, hjd⟩)
          · exact absurd (h.mpr (Or.inl h1)) ho
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
            · exact absurd (h.mpr (Or.inr ⟨j, hlt', hjd⟩)) ho
            · subst heq; simpa using hda.mp hjd
      · simp only [hap, ↓reduceIte]
        step as ⟨k', hk'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk']
        simp only [Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
        refine ⟨fun h1 => ho (h.mpr (Or.inl h1)), fun j hj hjd => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
        · exact ho (h.mpr (Or.inr ⟨j, hlt', hjd⟩))
        · subst heq
          obtain ⟨a', ls', h1, _, h3, _⟩ := hjd
          rw [List.getElem?_eq_getElem hs] at h1
          have : a' = a := by rw [ha]; exact (Option.some.inj h1).symm
          subst this; exact hap h3
    · simp only [spec_ok]
      have : k.val = apps.val.length := by scalar_tac
      rw [this] at h
      constructor
      · intro hx; exact absurd hx ho
      · rintro (h1 | ⟨j, hj⟩)
        · exact absurd (h.mpr (Or.inl h1)) ho
        · obtain ⟨a', ls', h1, _⟩ := id hj
          have := (PremIndex_of_getElem? h1).1
          exact absurd (h.mpr (Or.inr ⟨j, by omega, hj⟩)) ho
  · refine ⟨by simp, ?_⟩
    simp
    
theorem PremOn_set (o : List (alloc.vec.Vec Bool)) (d0 t0 : Nat) (v v' : alloc.vec.Vec Bool)
    (hv : o[d0]? = some v) (ht : t0 < v.val.length) (hv' : v'.val = v.val.set t0 true)
    (o' : List (alloc.vec.Vec Bool)) (ho' : o' = o.set d0 v') :
    ∀ d i, PremOn o' d i ↔ PremOn o d i ∨ (d = d0 ∧ i = t0) := by
  intro d i
  subst ho'
  unfold PremOn
  by_cases hd : d = d0
  · subst hd
    rw [List.getElem?_set_self (by simpa using (PremIndex_of_getElem? hv).1), hv]
    simp only [Option.some.injEq, exists_eq_left', hv', List.getElem?_set]
    by_cases hi : i = t0
    · subst hi; simp [ht]
    · simp [hi, Ne.symm hi]
  · rw [List.getElem?_set_ne (Ne.symm hd)]
    simp [hd]

theorem PremShape_set {rp : ir.program.Program} (o : List (alloc.vec.Vec Bool)) (d0 : Nat)
    (v v' : alloc.vec.Vec Bool) (hS : PremShape rp o) (hv : o[d0]? = some v)
    (hl : v'.val.length = v.val.length) (o' : List (alloc.vec.Vec Bool)) (ho' : o' = o.set d0 v') :
    PremShape rp o' := by
  subst ho'
  refine ⟨by simp [hS.1], fun d rd hrd => ?_⟩
  obtain ⟨w, hw, hwl⟩ := hS.2 d rd hrd
  by_cases hd : d = d0
  · subst hd
    rw [hv] at hw
    have : w = v := (Option.some.inj hw).symm
    subst this
    exact ⟨v', by rw [List.getElem?_set_self (by simpa using (PremIndex_of_getElem? hv).1)], by omega⟩
  · exact ⟨w, by rw [List.getElem?_set_ne (Ne.symm hd)]; exact hw, hwl⟩

theorem PremOpenTargetLoop_spec (rp : ir.program.Program) (hw : PremWf rp)
    (op : Slice (alloc.vec.Vec Bool)) (target : Usize) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[target.val]? = some rd) (hS : PremShape rp op.val) :
    plan.premises.open_target_loop rp.exprs rp.definitions rp.measures rp.root op target false
      0#usize ⦃ r =>
      PremShape rp r.2.val ∧ (∀ d i, PremOn op.val d i → PremOn r.2.val d i) ∧
      (∀ d i, PremOn r.2.val d i → PremOn op.val d i ∨ (d = target.val ∧ PremGv rp d i)) ∧
      (∀ i, PremGv rp target.val i → PremOn r.2.val target.val i) ∧
      (r.1 = true ↔ ∃ d i, PremOn r.2.val d i ∧ ¬ PremOn op.val d i) ⦄ := by
  unfold plan.premises.open_target_loop plan.premises.open_target_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Slice (alloc.vec.Vec Bool) × Bool × Usize) =>
      rd.members.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rd.members.val.length ∧ PremShape rp q.1.val ∧
      (∀ d i, PremOn op.val d i → PremOn q.1.val d i) ∧
      (∀ d i, PremOn q.1.val d i → PremOn op.val d i ∨ (d = target.val ∧ PremGv rp d i)) ∧
      (∀ i, i < q.2.2.val → PremGv rp target.val i → PremOn q.1.val target.val i) ∧
      (q.2.1 = true ↔ ∃ d i, PremOn q.1.val d i ∧ ¬ PremOn op.val d i))
  · rintro ⟨cur, ch, t⟩ ⟨ht, hSh, hmo, hnew, hfull, hch⟩
    simp only at ht hSh hmo hnew hfull hch ⊢
    have hdb : target.val < rp.definitions.length := by
      simpa [alloc.vec.Vec.length] using (PremIndex_of_getElem? hrd).1
    step as ⟨d1, hd1⟩
    have e1 : d1 = rd := by
      rw [hd1]; exact (PremIndex_of_getElem? hrd).2
    subst e1
    obtain ⟨v, hv, hvl⟩ := hSh.2 target.val d1 hrd
    by_cases hlt : t < d1.members.len
    · have hts : t.val < d1.members.val.length := hlt
      obtain ⟨rm, hrm⟩ : ∃ rm, d1.members.val[t.val]? = some rm :=
        ⟨_, List.getElem?_eq_getElem hts⟩
      simp only [hlt, ↓reduceIte]
      step with PremIsGivenMember_spec rp hw target t d1 rm hrd hrm as ⟨b, hb⟩
      by_cases hgb : b = true
      · simp only [hgb, ↓reduceIte]
        have hcb : target.val < cur.val.length := (PremIndex_of_getElem? hv).1
        step as ⟨v2, hv2⟩
        have hv2' : v2 = v := by
          rw [hv2]; exact (PremIndex_of_getElem? hv).2
        subst hv2'
        step as ⟨b1, hb1⟩
        by_cases hb1t : b1 = true
        · simp only [hb1t, ↓reduceIte]
          step as ⟨t', ht'⟩
          refine ⟨by scalar_tac, hSh, hmo, hnew, ?_, hch, by scalar_tac⟩
          intro i hi hg
          rcases Nat.lt_succ_iff_lt_or_eq.mp (ht' ▸ hi) with hlt' | heq
          · exact hfull i hlt' hg
          · subst heq
            exact ⟨v2, hv, by rw [List.getElem?_eq_getElem (by omega), ← hb1]; exact congrArg some hb1t⟩
        · have hb1f : b1 = false := by simpa using hb1t
          simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
          step as ⟨v3, back, hv3, hback⟩
          step as ⟨x, back1, hx, hback1⟩
          step as ⟨t', ht'⟩
          have hv3' : v3 = v2 := by rw [hv3, hv2]
          subst hv3'
          have hset : (back (back1 true)).val = cur.val.set target.val (v3.set t true) := by
            subst hback hback1
            simp [Slice.set_val_eq]
          have hvs : (v3.set t true).val = v3.val.set t.val true := by
            simp [alloc.vec.Vec.set_val_eq]
          have hvsl : (v3.set t true).val.length = v3.val.length := by
            rw [hvs]; simp
          have hon := PremOn_set cur.val target.val t.val v3 (v3.set t true) hv (by omega) hvs
            _ hset
          refine ⟨by scalar_tac, PremShape_set cur.val target.val v3 _ hSh hv hvsl _ hset, ?_,
            ?_, ?_, ?_, by scalar_tac⟩
          · intro d i h
            exact (hon d i).mpr (Or.inl (hmo d i h))
          · intro d i h
            rcases (hon d i).mp h with h1 | ⟨rfl, rfl⟩
            · exact hnew d i h1
            · right
              refine ⟨rfl, ?_⟩
              obtain ⟨u, f, hn'⟩ := hb.mp hgb
              exact ⟨d1, rm, u, f, hrd, hrm, hn'⟩
          · intro i hi hg
            rcases Nat.lt_succ_iff_lt_or_eq.mp (ht' ▸ hi) with hlt' | heq
            · exact (hon _ _).mpr (Or.inl (hfull i hlt' hg))
            · exact (hon _ _).mpr (Or.inr ⟨rfl, heq⟩)
          · refine ⟨fun _ => ?_, fun _ => trivial⟩
            refine ⟨target.val, t.val, (hon _ _).mpr (Or.inr ⟨rfl, rfl⟩), fun hh => ?_⟩
            obtain ⟨vv, hvv, hvv2⟩ := hmo _ _ hh
            rw [hv] at hvv
            have : vv = v3 := (Option.some.inj hvv).symm
            subst this
            rw [List.getElem?_eq_getElem (by omega)] at hvv2
            exact hb1t (by rw [hb1]; exact Option.some.inj hvv2)
      · have hgf : ¬ ∃ u f, rp.exprs.nodes.val[rm.expr.val]? = some (.Given u f) :=
          fun h => hgb (hb.mpr h)
        have hbf : b = false := by simpa using hgb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        step as ⟨t', ht'⟩
        refine ⟨by scalar_tac, hSh, hmo, hnew, ?_, hch, by scalar_tac⟩
        intro i hi hg
        rcases Nat.lt_succ_iff_lt_or_eq.mp (ht' ▸ hi) with hlt' | heq
        · exact hfull i hlt' hg
        · subst heq
          obtain ⟨rd', rm', u, f, h1, h2, h3⟩ := hg
          rw [hrd] at h1
          have := Option.some.inj h1
          subst this
          rw [hrm] at h2
          have := Option.some.inj h2
          subst this
          exact absurd ⟨u, f, h3⟩ hgf
    · simp only [hlt, ↓reduceIte]
      simp only [spec_ok]
      have : t.val = d1.members.val.length := by
        have : ¬ t.val < d1.members.val.length := hlt
        omega
      refine ⟨hSh, hmo, hnew, ?_, hch⟩
      intro i hg
      obtain ⟨rd', rm', u, f, h1, h2, h3⟩ := hg
      rw [hrd] at h1
      have := Option.some.inj h1
      subst this
      exact hfull i (by have := (PremIndex_of_getElem? h2).1; omega) ⟨_, rm', u, f, hrd, h2, h3⟩
  · exact ⟨by simp, hS, fun _ _ h => h, fun _ _ h => Or.inl h, fun i hi => by simp at hi,
      by simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro d i h1 h2; exact h2 h1⟩

/-- What `open_target` does to the matrix. -/
def PremTargetPost (rp : ir.program.Program) (op : Slice (alloc.vec.Vec Bool)) (target : Usize)
    (r : Bool × Slice (alloc.vec.Vec Bool)) : Prop :=
  PremShape rp r.2.val ∧ (∀ d i, PremOn op.val d i → PremOn r.2.val d i) ∧
  (∀ d i, PremOn r.2.val d i → PremOn op.val d i ∨ (d = target.val ∧ PremGv rp d i)) ∧
  (∀ i, PremGv rp target.val i → PremOn r.2.val target.val i) ∧
  (r.1 = true ↔ ∃ d i, PremOn r.2.val d i ∧ ¬ PremOn op.val d i)

theorem PremOpenTarget_spec (rp : ir.program.Program) (hw : PremWf rp)
    (op : Slice (alloc.vec.Vec Bool)) (target : Usize) (hS : PremShape rp op.val) :
    plan.premises.open_target rp op target ⦃ r => PremTargetPost rp op target r ⦄ := by
  unfold plan.premises.open_target
  by_cases hlt : target < alloc.vec.Vec.len rp.definitions
  · have hts : target.val < rp.definitions.val.length := hlt
    obtain ⟨rd, hrd⟩ : ∃ rd, rp.definitions.val[target.val]? = some rd :=
      ⟨_, List.getElem?_eq_getElem hts⟩
    simp only [hlt, ↓reduceIte]
    exact PremOpenTargetLoop_spec rp hw op target rd hrd hS
  · simp only [hlt, ↓reduceIte, spec_ok]
    refine ⟨hS, fun _ _ h => h, fun _ _ h => Or.inl h, fun i hg => ?_, by simp⟩
    obtain ⟨rd, rm, u, f, h1, _⟩ := hg
    exact absurd (PremIndex_of_getElem? h1).1 (by simpa [alloc.vec.Vec.len] using hlt)

/-- The state of a pass: the matrix only grows, stays inside `Inv`, and `ch` says it grew. -/
def PremPass (rp : ir.program.Program) (Inv : Nat → Nat → Prop)
    (o0 cur : List (alloc.vec.Vec Bool)) (ch : Bool) : Prop :=
  PremShape rp cur ∧ (∀ d i, PremOn o0 d i → PremOn cur d i) ∧ (∀ d i, PremOn cur d i → Inv d i) ∧
    (ch = true ↔ ∃ d i, PremOn cur d i ∧ ¬ PremOn o0 d i)

/-- The rule `row` holds at the member `i` of `d` for the matrix `o`. -/
def PremCl (rp : ir.program.Program) (o : List (alloc.vec.Vec Bool)) (d i : Nat) : Prop :=
  PremOn o d i → ∀ target, PremRowsAt rp d i = some target → ∀ t, PremGv rp target t →
    PremOn o target t

theorem PremPass_nochange {rp : ir.program.Program} {Inv : Nat → Nat → Prop}
    {o0 cur : List (alloc.vec.Vec Bool)} (h : PremPass rp Inv o0 cur false) :
    ∀ d i, PremOn cur d i → PremOn o0 d i := by
  intro d i hc
  by_contra hn
  have := h.2.2.2.mpr ⟨d, i, hc, hn⟩
  simp at this

theorem PremPass_target {rp : ir.program.Program} {Inv : Nat → Nat → Prop}
    (hcl : ∀ d i target, Inv d i → PremRowsAt rp d i = some target → ∀ t, PremGv rp target t →
      Inv target t)
    {o0 : List (alloc.vec.Vec Bool)} {cur : Slice (alloc.vec.Vec Bool)} {ch : Bool}
    (h : PremPass rp Inv o0 cur.val ch) {d i : Nat} (hon : PremOn cur.val d i) {target : Usize}
    (hrows : PremRowsAt rp d i = some target.val) {b1 : Bool}
    {op2 : Slice (alloc.vec.Vec Bool)} (hp : PremTargetPost rp cur target (b1, op2)) :
    PremPass rp Inv o0 op2.val (b1 || ch) := by
  obtain ⟨hS, hmo, hnew, hfull, hb⟩ := hp
  simp only at hS hmo hnew hfull hb
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hS, fun d' i' hh => hmo d' i' (h2 d' i' hh), ?_, ?_⟩
  · intro d' i' hh
    rcases hnew d' i' hh with h5 | ⟨rfl, hg⟩
    · exact h3 d' i' h5
    · exact hcl d i target.val (h3 d i hon) hrows _ hg
  · simp only [Bool.or_eq_true]
    constructor
    · rintro (hb1 | hch)
      · obtain ⟨d', i', a, b⟩ := hb.mp hb1
        exact ⟨d', i', a, fun hh => b (h2 d' i' hh)⟩
      · obtain ⟨d', i', a, b⟩ := h4.mp hch
        exact ⟨d', i', hmo d' i' a, b⟩
    · rintro ⟨d', i', a, b⟩
      by_cases hc : PremOn cur.val d' i'
      · exact Or.inr (h4.mpr ⟨d', i', hc, b⟩)
      · exact Or.inl (hb.mpr ⟨d', i', a, hc⟩)

end Lemma.Link
