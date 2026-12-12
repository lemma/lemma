module

public import Proofs.Query.RustLists2Prefix
public import Proofs.Query.RustLists2Run

/-! Part C8 of goal 5, run 6: **the model of a `KeyRun`** (`KR`) against the rep forms of
`unique` and `index` (`keysEvery`, `keysAnyTop`, `keysAnyViolation`).

- `choiceE`: the entry `choice_of` adds to the pool for a value, if any.
- `addAll_eq`, `elem_eq`: what `choice_of` over values and `element_keys` add, field by field.
- `elems_every`, `elems_top`, `elems_viol`: the flags of `KR.elems` are the rep forms.
- `elems_reads`, `elems_pool`, `elems_starts`: the reads, the pool and the starts of `KR.elems`.
- `elems_reads_iff`: over the places looked up, a place is read exactly when it is `KeyReadAt` an
  element. -/

@[expose] public section

open Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.QueryAStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide

/-- The entry `choice_of` adds to the pool for the value `u`: an instance whose key places all have
an outcome, with its key places and whether every one may be a value. -/
def choiceE (P : Program) (R : Place → ARep) : Value → Option (Instance × List Place × Bool)
  | .inst j =>
    match keyPlaces P j with
    | some ps =>
      if ps.all (fun p => !(R p).isEmptyB) then some (j, ps, (ps.map R).all ARep.hasValues) else none
    | none => none
  | _ => none

/-- What a pool entry adds to the run. -/
def KR.addE (R : Place → ARep) (S : KR) : Option (Instance × List Place × Bool) → KR
  | some e => { S with reads := S.reads ++ e.2.1, top := S.top || (e.2.1.map R).any ARep.isTop,
                       viol := S.viol || (e.2.1.map R).any ARep.mayViolation,
                       pool := S.pool ++ [e] }
  | none => S

theorem add_eq (P : Program) (R : Place → ARep) (S : KR) (u : Value) :
    S.add P R u = S.addE R (choiceE P R u) := by
  cases u with
  | inst j =>
    simp only [KR.add, choiceE]
    cases keyPlaces P j with
    | none => rfl
    | some ps =>
      by_cases h : (ps.all fun p => !(R p).isEmptyB) = true
      · simp only [h, ↓reduceIte, KR.addE]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, KR.addE]
  | _ => rfl

/-- The flags an entry contributes. -/
def eTop (R : Place → ARep) (e : Instance × List Place × Bool) : Bool := (e.2.1.map R).any ARep.isTop

def eViol (R : Place → ARep) (e : Instance × List Place × Bool) : Bool :=
  (e.2.1.map R).any ARep.mayViolation

theorem addAll_eq (P : Program) (R : Place → ARep) :
    ∀ (us : List Value) (S : KR),
      S.addAll P R us = { S with
        reads := S.reads ++ (us.filterMap (choiceE P R)).flatMap (fun e => e.2.1),
        top := S.top || (us.filterMap (choiceE P R)).any (eTop R),
        viol := S.viol || (us.filterMap (choiceE P R)).any (eViol R),
        pool := S.pool ++ us.filterMap (choiceE P R) }
  | [], S => by simp [KR.addAll]
  | u :: us, S => by
    rw [addAll_cons, add_eq, addAll_eq P R us]
    cases hc : choiceE P R u with
    | none => simp [KR.addE, hc]
    | some e =>
      simp only [KR.addE, List.filterMap_cons, hc, List.flatMap_cons, List.any_cons,
        List.append_assoc, List.cons_append, List.nil_append, eTop, eViol, Bool.or_assoc]

/-- The values of an element whose entries `choice_of` adds: the instances it may be. -/
theorem choiceE_any (P : Program) (R : Place → ARep) (t : Thunk) (k : List ARep → Bool) :
    ((elemVals R t).filterMap (choiceE P R)).any (fun e => k (e.2.1.map R)) =
      (elemInsts R t).any (fun j => keyChoice P R j k) := by
  have hj : ∀ j, (choiceE P R (.inst j)).any (fun e => k (e.2.1.map R)) = keyChoice P R j k := by
    intro j
    simp only [choiceE, keyChoice]
    cases keyPlaces P j with
    | none => rfl
    | some ps =>
      by_cases h : (ps.all fun p => !(R p).isEmptyB) = true
      · simp only [h, ↓reduceIte, Option.any_some, Bool.true_and]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.any_none, Bool.false_and]
  have key : ∀ us : List Value, (us.filterMap (choiceE P R)).any (fun e => k (e.2.1.map R)) =
      us.any (fun u => (choiceE P R u).any (fun e => k (e.2.1.map R))) := by
    intro us
    induction us with
    | nil => rfl
    | cons u us ih =>
      cases hc : choiceE P R u <;> simp [hc, ih]
  rw [key]
  cases t with
  | ready u =>
    cases u with
    | inst j => simp [elemVals, elemInsts, hj]
    | _ => simp [elemVals, elemInsts, choiceE]
  | pending e Ψ =>
    simp only [elemVals, elemInsts, List.any_map, Function.comp_def, hj]

theorem mem_filterMap_choiceE {P : Program} {R : Place → ARep} {t : Thunk}
    {e : Instance × List Place × Bool} :
    e ∈ (elemVals R t).filterMap (choiceE P R) ↔ e.1 ∈ elemInsts R t ∧
      keyPlaces P e.1 = some e.2.1 ∧ (e.2.1.all fun p => !(R p).isEmptyB) = true ∧
      e.2.2 = (e.2.1.map R).all ARep.hasValues := by
  have hc : ∀ u, choiceE P R u = some e ↔ u = .inst e.1 ∧ keyPlaces P e.1 = some e.2.1 ∧
      (e.2.1.all fun p => !(R p).isEmptyB) = true ∧ e.2.2 = (e.2.1.map R).all ARep.hasValues := by
    intro u
    obtain ⟨j0, ps0, b0⟩ := e
    cases u with
    | inst j =>
      simp only [choiceE, Value.inst.injEq]
      cases hk : keyPlaces P j with
      | none => simp only [reduceCtorEq, false_iff, not_and]; intro h; subst h; simp [hk]
      | some ps =>
        simp only
        split
        · next hall =>
          simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, hk, hall, rfl⟩
          · rintro ⟨rfl, h2, h3, h4⟩
            rw [hk] at h2; cases h2
            exact ⟨rfl, rfl, h4.symm⟩
        · next hall =>
          simp only [reduceCtorEq, false_iff, not_and]
          rintro rfl h2 h3
          rw [hk] at h2; cases h2
          exact absurd h3 hall
    | _ => simp [choiceE]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨rfl, h2, h3, h4⟩ := (hc u).mp he
    refine ⟨?_, h2, h3, h4⟩
    cases t with
    | ready u' => simp only [elemVals, List.mem_singleton] at hu; subst hu; simp [elemInsts]
    | pending e' Ψ =>
      simp only [elemVals, List.mem_map, Value.inst.injEq] at hu
      obtain ⟨j, hj, rfl⟩ := hu
      exact hj
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨.inst e.1, ?_, (hc _).mpr ⟨rfl, h2, h3, h4⟩⟩
    cases t with
    | ready u' =>
      cases u' <;> simp_all [elemInsts, elemVals]
    | pending e' Ψ => exact List.mem_map_of_mem h1

/-- The entries of an element. -/
def elemEs (P : Program) (R : Place → ARep) (t : Thunk) : List (Instance × List Place × Bool) :=
  (elemVals R t).filterMap (choiceE P R)

/-- **What `element_keys` adds**, field by field. -/
theorem elem_reads (P : Program) (R : Place → ARep) (S : KR) (t : Thunk) :
    (S.elem P R t).reads = S.reads ++ t.reads ++ (elemEs P R t).flatMap (fun e => e.2.1) := by
  cases t with
  | ready u =>
    show (({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R [u]).reads = _
    rw [addAll_eq]
    simp [elemEs, elemVals, Thunk.reads]
  | pending e Ψ =>
    show (({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || ((R ⟨Ψ, e⟩).mayViolation &&
        (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] } : KR).addAll P R
      ((R ⟨Ψ, e⟩).parts.insts.map .inst)).reads = _
    rw [addAll_eq]
    simp [elemEs, elemVals, Thunk.reads]

theorem elem_pool (P : Program) (R : Place → ARep) (S : KR) (t : Thunk) :
    (S.elem P R t).pool = S.pool ++ elemEs P R t := by
  cases t with
  | ready u =>
    show (({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R [u]).pool = _
    rw [addAll_eq]
    simp [elemEs, elemVals]
  | pending e Ψ =>
    show (({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || ((R ⟨Ψ, e⟩).mayViolation &&
        (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] } : KR).addAll P R
      ((R ⟨Ψ, e⟩).parts.insts.map .inst)).pool = _
    rw [addAll_eq]
    simp [elemEs, elemVals]

theorem elem_starts (P : Program) (R : Place → ARep) (S : KR) (t : Thunk) :
    (S.elem P R t).starts = S.starts ++ [S.pool.length] := by
  cases t with
  | ready u =>
    show (({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R [u]).starts = _
    rw [addAll_eq]
  | pending e Ψ =>
    show (({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || ((R ⟨Ψ, e⟩).mayViolation &&
        (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] } : KR).addAll P R
      ((R ⟨Ψ, e⟩).parts.insts.map .inst)).starts = _
    rw [addAll_eq]

theorem elem_top (P : Program) (R : Place → ARep) (S : KR) (t : Thunk) :
    (S.elem P R t).top = (S.top || (elemTop R t ||
      (elemInsts R t).any fun j => keyChoice P R j fun xs => xs.any ARep.isTop)) := by
  have hT := choiceE_any P R t (fun xs => xs.any ARep.isTop)
  cases t with
  | ready u =>
    show (({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R [u]).top = _
    rw [addAll_eq]
    show (S.top || ((elemVals R (.ready u)).filterMap (choiceE P R)).any
      (fun e => (fun xs => xs.any ARep.isTop) (e.2.1.map R))) = _
    rw [hT]
    simp [elemTop]
  | pending e Ψ =>
    show (({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || ((R ⟨Ψ, e⟩).mayViolation &&
        (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] } : KR).addAll P R
      ((R ⟨Ψ, e⟩).parts.insts.map .inst)).top = _
    rw [addAll_eq]
    show ((S.top || ((R ⟨Ψ, e⟩).mayViolation && (R ⟨Ψ, e⟩).isTop)) ||
      ((elemVals R (.pending e Ψ)).filterMap (choiceE P R)).any
      (fun e => (fun xs => xs.any ARep.isTop) (e.2.1.map R))) = _
    rw [hT]
    simp only [elemTop]
    cases h : R ⟨Ψ, e⟩ <;> simp [ARep.mayViolation, ARep.isTop]

theorem elem_viol (P : Program) (R : Place → ARep) (S : KR) (t : Thunk) :
    (S.elem P R t).viol = (S.viol || (elemViolation R t ||
      (elemInsts R t).any fun j => keyChoice P R j fun xs => xs.any ARep.mayViolation)) := by
  have hV := choiceE_any P R t (fun xs => xs.any ARep.mayViolation)
  cases t with
  | ready u =>
    show (({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R [u]).viol = _
    rw [addAll_eq]
    show (S.viol || ((elemVals R (.ready u)).filterMap (choiceE P R)).any
      (fun e => (fun xs => xs.any ARep.mayViolation) (e.2.1.map R))) = _
    rw [hV]
    simp [elemViolation]
  | pending e Ψ =>
    show ((({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || ((R ⟨Ψ, e⟩).mayViolation &&
        (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] } : KR).addAll P R
      ((R ⟨Ψ, e⟩).parts.insts.map .inst)).viol || (R ⟨Ψ, e⟩).mayViolation) = _
    rw [addAll_eq]
    show ((S.viol || ((elemVals R (.pending e Ψ)).filterMap (choiceE P R)).any
      (fun e => (fun xs => xs.any ARep.mayViolation) (e.2.1.map R))) || (R ⟨Ψ, e⟩).mayViolation) = _
    rw [hV]
    simp only [elemViolation]
    cases (R ⟨Ψ, e⟩).mayViolation <;> simp [Bool.or_comm]

theorem elem_every (P : Program) (R : Place → ARep) (S : KR) (t : Thunk) :
    (S.elem P R t).every = (S.every && (elemViolation R t ||
      (elemInsts R t).any fun j => keyChoice P R j fun _ => true)) := by
  have hE := choiceE_any P R t (fun _ => true)
  have hgrow : ∀ es : List (Instance × List Place × Bool),
      decide (S.pool.length < (S.pool ++ es).length) = es.any (fun _ => true) := by
    intro es
    cases es <;> simp
  cases t with
  | ready u =>
    show ((({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R [u]).every &&
      decide (S.pool.length < (({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R
        [u]).pool.length)) = _
    rw [addAll_eq]
    show (S.every && decide (S.pool.length < (S.pool ++ (elemVals R (.ready u)).filterMap
      (choiceE P R)).length)) = _
    rw [hgrow]
    show (S.every && ((elemVals R (.ready u)).filterMap (choiceE P R)).any
      (fun e => (fun _ => true) (e.2.1.map R))) = _
    rw [hE]
    simp [elemViolation]
  | pending e Ψ =>
    show ((({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || ((R ⟨Ψ, e⟩).mayViolation &&
        (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] } : KR).addAll P R
      ((R ⟨Ψ, e⟩).parts.insts.map .inst)).every && ((R ⟨Ψ, e⟩).mayViolation || decide
        (S.pool.length < (({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top ||
          ((R ⟨Ψ, e⟩).mayViolation && (R ⟨Ψ, e⟩).isTop), starts := S.starts ++ [S.pool.length] } :
          KR).addAll P R ((R ⟨Ψ, e⟩).parts.insts.map .inst)).pool.length))) = _
    rw [addAll_eq]
    show (S.every && ((R ⟨Ψ, e⟩).mayViolation || decide (S.pool.length <
      (S.pool ++ (elemVals R (.pending e Ψ)).filterMap (choiceE P R)).length))) = _
    rw [hgrow]
    show (S.every && ((R ⟨Ψ, e⟩).mayViolation || ((elemVals R (.pending e Ψ)).filterMap
      (choiceE P R)).any (fun e => (fun _ => true) (e.2.1.map R)))) = _
    rw [hE]
    rfl

/-! ## Over the elements -/

theorem elems_fields (P : Program) (R : Place → ARep) (ts : List Thunk) :
    (KR.empty.elems P R ts).every = keysEvery P R ts ∧
    (KR.empty.elems P R ts).top = keysAnyTop P R ts ∧
    (KR.empty.elems P R ts).viol = keysAnyViolation P R ts ∧
    (KR.empty.elems P R ts).reads = ts.flatMap (fun t => t.reads ++ (elemEs P R t).flatMap (·.2.1)) ∧
    (KR.empty.elems P R ts).pool = ts.flatMap (elemEs P R) ∧
    (KR.empty.elems P R ts).starts = (List.range ts.length).map
      (fun k => ((ts.take k).flatMap (elemEs P R)).length) := by
  induction ts using List.reverseRecOn with
  | nil => simp [KR.elems, KR.empty, keysEvery, keysAnyTop, keysAnyViolation]
  | append_singleton ts t ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [elems_snoc, elem_every, elem_top, elem_viol, elem_reads, elem_pool, elem_starts,
      h1, h2, h3, h4, h5, h6]
    refine ⟨by simp [keysEvery, List.all_append], by simp [keysAnyTop, List.any_append],
      by simp [keysAnyViolation, List.any_append], by simp, by simp, ?_⟩
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton,
      List.take_left' rfl]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [List.take_append_of_le_length (by omega)]

/-- **The places read** over the elements: over the places looked up, those `KeyReadAt` an element. -/
theorem elems_reads_iff {w : World} {A : Place → ARec} {ts : List Thunk}
    (hR : ∀ t ∈ ts, ∀ r, KeyLookP w A t r → ARec.Rep w r (A r)) (r : Place) :
    r ∈ ts.flatMap (fun t => t.reads ++ (elemEs w.ctx.prog (repOf A) t).flatMap (fun e => e.2.1)) ↔
      ∃ t ∈ ts, KeyReadAt w t r := by
  rw [List.mem_flatMap]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have hRt := hR t ht
  rw [List.mem_append, List.mem_flatMap]
  unfold KeyReadAt
  apply or_congr_right
  constructor
  · rintro ⟨e, he, hr⟩
    obtain ⟨h1, h2, h3, -⟩ := mem_filterMap_choiceE.mp he
    have hf := (elemInsts_iff' hRt e.1).mp h1
    have hall := (keysUpto_all (fun p hp => hRt p (Or.inr ⟨e.1, e.2.1, hf, h2, hp⟩))).mp h3
    exact ⟨e.1, e.2.1, hf, h2, hall, hr⟩
  · rintro ⟨j, ps, hf, hp, hall, hr⟩
    have h3 := (keysUpto_all (fun p hq => hRt p (Or.inr ⟨j, ps, hf, hp, hq⟩))).mpr hall
    refine ⟨(j, ps, (ps.map (repOf A)).all ARep.hasValues), ?_, hr⟩
    exact mem_filterMap_choiceE.mpr ⟨(elemInsts_iff' hRt j).mpr hf, hp, h3, rfl⟩

end Lemma.Link.QueryLists
