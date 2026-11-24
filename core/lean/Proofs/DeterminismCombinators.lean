import Proofs.StabilityCombinators

/-! Determinism of analyses (`CORE.md` 12, theorem 3): every combinator gives the same analysis,
and the same reads, in two answers for one request. -/

open Aeneas Aeneas.Std

namespace Lemma.Determinism

open evaluation.values evaluation.answer ir.program evaluation.request planning.operators planning planning.rejections planning.layout Specification Proofs Stability

variable {F F' : List Frame}

/-! ## The same analyses -/

/-- The same analysis in two answers. -/
structure SameAnalysis (F F' : List Frame) (a a' : Reading) : Prop where
  outcome : SameOut F F' a.outcome a'.outcome
  openKeys : SameKeys F F' a.openKeys a'.openKeys
  askedKeys : SameKeys F F' a.askedKeys a'.askedKeys

/-- The same places read, with the same demand, in two answers. -/
def SameReads (F F' : List Frame) : List (Place × Bool) → List (Place × Bool) → Prop :=
  List.Forall₂ fun x x' => SamePlace F F' x.1 x'.1 ∧ x.2 = x'.2

/-- The same analysis and the same reads in two answers. -/
def SameRule (F F' : List Frame) (r r' : Reading × List (Place × Bool)) : Prop :=
  SameAnalysis F F' r.1 r'.1 ∧ SameReads F F' r.2 r'.2

theorem keys_empty {K K' : Set Place} (h : SameKeys F F' K K') : K = ∅ ↔ K' = ∅ := by
  constructor
  · rintro rfl
    refine Set.eq_empty_iff_forall_notMem.mpr fun k hk => ?_
    obtain ⟨_, hk', -⟩ := h.2 k hk
    exact hk'
  · rintro rfl
    refine Set.eq_empty_iff_forall_notMem.mpr fun k hk => ?_
    obtain ⟨_, hk', -⟩ := h.1 k hk
    exact hk'

theorem keys_union {K K' L L' : Set Place} (h : SameKeys F F' K K') (hl : SameKeys F F' L L') :
    SameKeys F F' (K ∪ L) (K' ∪ L') := by
  constructor
  · rintro k (hk | hk)
    · obtain ⟨k', hk', hs⟩ := h.1 k hk
      exact ⟨k', .inl hk', hs⟩
    · obtain ⟨k', hk', hs⟩ := hl.1 k hk
      exact ⟨k', .inr hk', hs⟩
  · rintro k (hk | hk)
    · obtain ⟨k', hk', hs⟩ := h.2 k hk
      exact ⟨k', .inl hk', hs⟩
    · obtain ⟨k', hk', hs⟩ := hl.2 k hk
      exact ⟨k', .inr hk', hs⟩

theorem keys_singleton {k k' : Place} (h : SamePlace F F' k k') : SameKeys F F' {k} {k'} :=
  ⟨by rintro _ rfl; exact ⟨k', rfl, h⟩, by rintro _ rfl; exact ⟨k, rfl, h⟩⟩

theorem keys_ite {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {K K' L L' : Set Place}
    (hp : P ↔ P') (h : SameKeys F F' K K') (hl : SameKeys F F' L L') :
    SameKeys F F' (if P then K else L) (if P' then K' else L') := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (hp.mp hP)]
    exact h
  · rw [ite_eq_right hP, ite_eq_right fun c => hP (hp.mpr c)]
    exact hl

theorem settled_agree {a a' : Reading} (h : SameAnalysis F F' a a') : a.Settled ↔ a'.Settled :=
  keys_empty h.openKeys

theorem analysis_agree {o o' : Out} {K K' A A' : Set Place} (ho : SameOut F F' o o')
    (hk : SameKeys F F' K K') (ha : SameKeys F F' A A') :
    SameAnalysis F F' (analysis o K A) (analysis o' K' A') := by
  cases ho with
  | value h => exact ⟨.value h, hk, sameKeys_empty⟩
  | veto h => exact ⟨.veto h, hk, ha⟩

theorem constant_agree {o o' : Out} (h : SameOut F F' o o') :
    SameAnalysis F F' (constant o) (constant o') := ⟨h, sameKeys_empty, sameKeys_empty⟩

theorem settledValue_agree {v v' : Val} (h : SameVal F F' v v') :
    SameAnalysis F F' (settledValue v) (settledValue v') :=
  ⟨.value h, sameKeys_empty, sameKeys_empty⟩

theorem fixed_agree {r r' : Why} (h : SameWhy F F' r r') :
    SameAnalysis F F' (fixed r) (fixed r') := ⟨.veto h, sameKeys_empty, sameKeys_empty⟩

theorem veto_agree (k : VetoKind) (m : Usize) : SameAnalysis F F' (veto k m) (veto k m) := by
  cases k
  · exact fixed_agree .user
  · exact fixed_agree .computation

theorem probe_agree {a a' : Reading} (h : SameAnalysis F F' a a') :
    SameAnalysis F F' (probe a) (probe a') := by
  refine ⟨?_, h.openKeys, sameKeys_empty⟩
  have ho := h.outcome
  unfold probe
  generalize a.outcome = o at ho
  generalize a'.outcome = o' at ho
  cases ho <;> exact .value .boolean

theorem dependent_agree {a a' b b' : Reading} (ha : SameAnalysis F F' a a')
    (hb : SameAnalysis F F' b b') : SameAnalysis F F' (dependent a b) (dependent a' b') :=
  analysis_agree hb.outcome (keys_union ha.openKeys hb.openKeys)
    (keys_union ha.openKeys hb.askedKeys)

theorem check_agree {r r' : Why} {a a' : Reading} (hr : SameWhy F F' r r')
    (h : SameAnalysis F F' a a') :
    SameAnalysis F F' (Specification.check r a) (Specification.check r' a') := by
  unfold Specification.check
  by_cases hf : a.outcome = .value (.boolean false)
  · rw [ite_eq_left hf, ite_eq_left ((SameOut.boolean_iff h.outcome false).mp hf)]
    exact ⟨.veto hr, h.openKeys, h.openKeys⟩
  · rw [ite_eq_right hf, ite_eq_right fun c => hf ((SameOut.boolean_iff h.outcome false).mpr c)]
    exact h

/-! ## Operands -/

/-- An analysis without its keys. -/
def bare (a : Reading) : Reading := ⟨a.outcome, ∅, ∅⟩

theorem bares_same {ops ops' : List Reading} (h : List.Forall₂ (SameAnalysis F F') ops ops') :
    List.Forall₂ (SameReading F F') (ops.map bare) (ops'.map bare) :=
  forall₂_map h fun _ _ h => ⟨h.outcome, rfl, rfl⟩

theorem strictOut_bare (ops : List Reading) (f : List Val → Out) :
    strictOut (ops.map bare) f = strictOut ops f := by
  have h1 : (ops.map bare).filterMap Reading.hard = ops.filterMap Reading.hard := by
    rw [List.filterMap_map]; rfl
  have h2 : (ops.map bare).filterMap Reading.value? = ops.filterMap Reading.value? := by
    rw [List.filterMap_map]; rfl
  have h3 : (ops.map bare).map Reading.missing = ops.map Reading.missing := by
    rw [List.map_map]; rfl
  have h4 : (∃ a ∈ ops.map bare, a.isMissing) ↔ ∃ a ∈ ops, a.isMissing := by
    simp [Reading.isMissing, bare]
  unfold strictOut
  rw [h1, h2, h3]
  cases (ops.filterMap Reading.hard).head? with
  | some r => rfl
  | none =>
    simp only
    by_cases hm : ∃ a ∈ ops, a.isMissing
    · rw [ite_eq_left (h4.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right fun c => hm (h4.mp c), ite_eq_right hm]

theorem junctionOut_bare (β : Bool) (ops : List Reading) :
    junctionOut β (ops.map bare) = junctionOut β ops := by
  have h1 : (ops.map bare).filterMap Reading.why? = ops.filterMap Reading.why? := by
    rw [List.filterMap_map]; rfl
  have h2 : (∃ a ∈ ops.map bare, a.Absorbs β) ↔ ∃ a ∈ ops, a.Absorbs β := by
    simp [Reading.Absorbs, bare]
  unfold junctionOut
  rw [h1]
  by_cases ha : ∃ a ∈ ops, a.Absorbs β
  · rw [ite_eq_left (h2.mpr ha), ite_eq_left ha]
  · rw [ite_eq_right fun c => ha (h2.mp c), ite_eq_right ha]

theorem strictOut_agree {ops ops' : List Reading} {f f' : List Val → Out}
    (h : List.Forall₂ (SameAnalysis F F') ops ops')
    (hf : ∀ vs vs', List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    SameOut F F' (strictOut ops f) (strictOut ops' f') := by
  rw [← strictOut_bare ops, ← strictOut_bare ops']
  exact strictOut_same (bares_same h) fun _ _ _ _ => hf _ _

theorem junctionOut_agree {β : Bool} {ops ops' : List Reading}
    (h : List.Forall₂ (SameAnalysis F F') ops ops') :
    SameOut F F' (junctionOut β ops) (junctionOut β ops') := by
  rw [← junctionOut_bare β ops, ← junctionOut_bare β ops']
  exact junctionOut_same (bares_same h)

theorem exists_agree {P : Reading → Prop} {ops ops' : List Reading}
    (hP : ∀ a a', SameAnalysis F F' a a' → (P a ↔ P a'))
    (h : List.Forall₂ (SameAnalysis F F') ops ops') : (∃ a ∈ ops, P a) ↔ ∃ a ∈ ops', P a := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.mem_cons, exists_eq_or_imp, ih, hP _ _ h]

theorem union_agree {f : Reading → Set Place} {ops ops' : List Reading}
    (hf : ∀ a a', SameAnalysis F F' a a' → SameKeys F F' (f a) (f a'))
    (h : List.Forall₂ (SameAnalysis F F') ops ops') :
    SameKeys F F' (Specification.union (ops.map f)) (Specification.union (ops'.map f)) :=
  sameKeys_union (forall₂_map h hf)

theorem hard_agree {a a' : Reading} (h : SameAnalysis F F' a a') : a.Hard ↔ a'.Hard := by
  unfold Reading.Hard
  rcases hard_same h.outcome with ⟨e, e'⟩ | ⟨r, r', e, e', -⟩ <;> simp [e, e']

theorem definitive_agree {a a' : Reading} (h : SameAnalysis F F' a a') :
    a.Definitive ↔ a'.Definitive := and_congr (settled_agree h) (hard_agree h)

theorem absorbs_agree {β : Bool} {a a' : Reading} (h : SameAnalysis F F' a a') :
    a.Absorbs β ↔ a'.Absorbs β := absorbs_same h.outcome

theorem decides_agree {β : Bool} {a a' : Reading} (h : SameAnalysis F F' a a') :
    a.Decides β ↔ a'.Decides β := and_congr (settled_agree h) (absorbs_agree h)

theorem askOrOpen_agree {a a' : Reading} (h : SameAnalysis F F' a a') :
    SameKeys F F' a.askOrOpen a'.askOrOpen := by
  have ho := h.outcome
  have hk := h.openKeys
  have ha := h.askedKeys
  unfold Reading.askOrOpen
  generalize a.outcome = o at ho
  generalize a'.outcome = o' at ho
  cases ho with
  | value => exact hk
  | veto => exact ha

theorem isValue_agree {a a' : Reading} (h : SameAnalysis F F' a a') :
    a.isValue ↔ a'.isValue := by
  have ho := h.outcome
  unfold Reading.isValue
  generalize a.outcome = o at ho
  generalize a'.outcome = o' at ho
  cases ho <;> simp

theorem canYield_agree {a a' : Reading} (h : SameAnalysis F F' a a') :
    a.CanYield ↔ a'.CanYield :=
  or_congr (isValue_agree h) (not_congr (keys_empty h.askedKeys))

/-- Walks that read the same operands. -/
theorem walk_agree {stops : Reading → Prop} {ops ops' : List Reading}
    (hstops : ∀ a a', SameAnalysis F F' a a' → (stops a ↔ stops a'))
    (hn : ops.length = ops'.length)
    (h : ∀ (i : Nat) a a', i < (readUntil stops ops).length → i < (readUntil stops ops').length →
      ops[i]? = some a → ops'[i]? = some a' → SameAnalysis F F' a a') :
    List.Forall₂ (SameAnalysis F F') (readUntil stops ops) (readUntil stops ops') := by
  induction ops generalizing ops' with
  | nil => cases ops' with
    | nil => exact .nil
    | cons => simp at hn
  | cons a ops ih => cases ops' with
    | nil => simp at hn
    | cons a' ops' =>
      have pos : ∀ (x : Reading) (l : List Reading), 0 < (readUntil stops (x :: l)).length := by
        intro x l
        unfold readUntil
        split <;> simp
      have ha := h 0 a a' (pos _ _) (pos _ _) rfl rfl
      by_cases hx : stops a
      · rw [readUntil, ite_eq_left hx, readUntil, ite_eq_left ((hstops a a' ha).mp hx)]
        exact .cons ha .nil
      · have hx' : ¬ stops a' := fun c => hx ((hstops a a' ha).mpr c)
        rw [readUntil, ite_eq_right hx, readUntil, ite_eq_right hx']
        refine .cons ha (ih (by simpa using hn) fun i b b' hi hi' hb hb' => ?_)
        refine h (i + 1) b b' ?_ ?_ (by simpa using hb) (by simpa using hb')
        · rw [readUntil, ite_eq_right hx]; simpa using hi
        · rw [readUntil, ite_eq_right hx']; simpa using hi'

theorem demand_agree {ends : Reading → Prop} {ops ops' : List Reading}
    (hends : ∀ a a', SameAnalysis F F' a a' → (ends a ↔ ends a'))
    (h : List.Forall₂ (SameAnalysis F F') ops ops') :
    demandUntil ends ops = demandUntil ends ops' := by
  induction h with
  | nil => rfl
  | @cons a a' l l' ha hl ih =>
    by_cases hx : ends a
    · rw [demandUntil, demandUntil, ite_eq_left hx, ite_eq_left ((hends _ _ ha).mp hx)]
      simp [hl.length_eq]
    · rw [demandUntil, demandUntil, ite_eq_right hx,
        ite_eq_right fun c => hx ((hends _ _ ha).mpr c), ih]

theorem zip_agree {ps ps' : List Place} (h : List.Forall₂ (SamePlace F F') ps ps')
    (bs : List Bool) : SameReads F F' (ps.zip bs) (ps'.zip bs) := by
  induction h generalizing bs with
  | nil => exact .nil
  | cons h _ ih => cases bs with
    | nil => exact .nil
    | cons b bs => exact .cons ⟨h, rfl⟩ (ih bs)

theorem strict_agree {ops ops' : List Reading} {f f' : List Val → Out}
    (h : List.Forall₂ (SameAnalysis F F') (readUntil Reading.Definitive ops)
      (readUntil Reading.Definitive ops'))
    (hf : ∀ vs vs', List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    SameAnalysis F F' (strict ops f) (strict ops' f') :=
  analysis_agree (strictOut_agree h hf) (union_agree (fun _ _ h => h.openKeys) h)
    (keys_ite (exists_agree (fun _ _ => definitive_agree) h) sameKeys_empty
      (union_agree (fun _ _ => askOrOpen_agree) h))

theorem junction_agree {β : Bool} {ops ops' : List Reading}
    (h : List.Forall₂ (SameAnalysis F F') (readUntil (Reading.Decides β) ops)
      (readUntil (Reading.Decides β) ops')) :
    SameAnalysis F F' (junction β ops) (junction β ops') := by
  have hd := exists_agree (P := Reading.Decides β) (fun _ _ => decides_agree) h
  have hk := union_agree (fun _ _ h => h.openKeys) h
  simp only [junction]
  by_cases hx : ∃ a ∈ readUntil (Reading.Decides β) ops, a.Decides β
  · rw [ite_eq_left hx, ite_eq_left (hd.mp hx)]
    exact ⟨.value .boolean, sameKeys_empty, sameKeys_empty⟩
  · rw [ite_eq_right hx, ite_eq_right fun c => hx (hd.mpr c)]
    exact analysis_agree (junctionOut_agree h) hk hk

/-! ## Choices -/

theorem readsBody_agree {c c' : Reading} (h : SameAnalysis F F' c c') :
    c.outcome = .value (.boolean true) ↔ c'.outcome = .value (.boolean true) :=
  SameOut.boolean_iff h.outcome true

theorem readsRest_agree {c c' : Reading} (h : SameAnalysis F F' c c') :
    (∃ v, c.outcome = .value v ∧ v ≠ .boolean true) ↔
      ∃ v, c'.outcome = .value v ∧ v ≠ .boolean true := by
  have ho := h.outcome
  generalize c.outcome = o at ho
  generalize c'.outcome = o' at ho
  cases ho with
  | value hv => simp only [Out.value.injEq, exists_eq_left', ne_eq, SameVal.boolean_iff hv true]
  | veto hr => simp

theorem open_true {c b d : Reading} (hk : ¬ c.Settled) (h : c.outcome = .value (.boolean true)) :
    (branch c b d).outcome = b.outcome := by
  unfold branch
  rw [ite_eq_right hk, outcome_analysis, h]

theorem open_rest {c b d : Reading} (hk : ¬ c.Settled) {v : Val} (h : c.outcome = .value v)
    (hv : v ≠ .boolean true) : (branch c b d).outcome = d.outcome := by
  unfold branch
  rw [ite_eq_right hk, outcome_analysis, h]
  split
  · simp_all
  · rfl
  · simp_all

theorem open_veto {c b d : Reading} (hk : ¬ c.Settled) {r : Why} (h : c.outcome = .veto r) :
    (branch c b d).outcome = .veto r := by
  unfold branch
  rw [ite_eq_right hk, outcome_analysis, h]

/-- `branch`: the body and the continuation are the same when they are read. -/
theorem branch_agree {c c' b b' d d' : Reading} (hc : SameAnalysis F F' c c')
    (hb : ReadsBody c → SameAnalysis F F' b b') (hd : ReadsRest c → SameAnalysis F F' d d') :
    SameAnalysis F F' (branch c b d) (branch c' b' d') := by
  by_cases hk : c.Settled
  · have hk' : c'.Settled := (settled_agree hc).mp hk
    rcases branch_cases c.outcome with h | ⟨v, h, hv⟩ | ⟨r, h⟩
    · rw [branch_true hk h, branch_true hk' ((readsBody_agree hc).mp h)]
      exact hb fun _ => h
    · obtain ⟨v', h', hv'⟩ := (readsRest_agree hc).mp ⟨v, h, hv⟩
      rw [branch_rest hk h hv, branch_rest hk' h' hv']
      exact hd fun _ => ⟨v, h, hv⟩
    · obtain ⟨r', h', hw⟩ := SameOut.hasWhy hc.outcome h
      rw [branch_veto hk h, branch_veto hk' h']
      exact fixed_agree hw
  · have hk' : ¬ c'.Settled := fun x => hk ((settled_agree hc).mpr x)
    have hb := hb fun x => absurd x hk
    have hd := hd fun x => absurd x hk
    have hout : SameOut F F' (branch c b d).outcome (branch c' b' d').outcome := by
      rcases branch_cases c.outcome with h | ⟨v, h, hv⟩ | ⟨r, h⟩
      · rw [open_true hk h, open_true hk' ((readsBody_agree hc).mp h)]
        exact hb.outcome
      · obtain ⟨v', h', hv'⟩ := (readsRest_agree hc).mp ⟨v, h, hv⟩
        rw [open_rest hk h hv, open_rest hk' h' hv']
        exact hd.outcome
      · obtain ⟨r', h', hw⟩ := SameOut.hasWhy hc.outcome h
        rw [open_veto hk h, open_veto hk' h']
        exact .veto hw
    unfold branch at hout ⊢
    rw [ite_eq_right hk, ite_eq_right hk'] at hout ⊢
    rw [outcome_analysis, outcome_analysis] at hout
    exact analysis_agree hout (keys_union (keys_union hc.openKeys hb.openKeys) hd.openKeys)
      (keys_ite (or_congr (canYield_agree hb) (canYield_agree hd))
        (keys_union (keys_union hc.openKeys
          (keys_ite (canYield_agree hb) hb.askedKeys sameKeys_empty))
          (keys_ite (canYield_agree hd) hd.askedKeys sameKeys_empty)) sameKeys_empty)

/-! ## Places -/

/-- The places that both answers read have the same analyses. -/
def Shared (F F' : List Frame) (α α' : Analyses) (reads reads' : List (Place × Bool)) : Prop :=
  ∀ x ∈ reads, ∀ x' ∈ reads', SamePlace F F' x.1 x'.1 → SameAnalysis F F' (α x.1) (α' x'.1)

variable {α α' : Analyses}

theorem Shared.mono {reads reads' more more' : List (Place × Bool)}
    (h : Shared F F' α α' more more') (h1 : reads ⊆ more) (h2 : reads' ⊆ more') :
    Shared F F' α α' reads reads' := fun x hx x' hx' => h x (h1 hx) x' (h2 hx')

theorem Shared.tail {x x' : Place × Bool} {reads reads' : List (Place × Bool)}
    (h : Shared F F' α α' (x :: reads) (x' :: reads')) : Shared F F' α α' reads reads' :=
  h.mono (List.subset_cons_self _ _) (List.subset_cons_self _ _)

theorem Shared.head {x x' : Place × Bool} {reads reads' : List (Place × Bool)}
    (h : Shared F F' α α' (x :: reads) (x' :: reads')) (hp : SamePlace F F' x.1 x'.1) :
    SameAnalysis F F' (α x.1) (α' x'.1) := h x (by simp) x' (by simp) hp

/-- A walk of which the operands that are read in both answers are the same. -/
theorem walk_items {ι ι' : Type} {R : ι → ι' → Prop} {pl : ι → Place} {pl' : ι' → Place}
    {op : ι → Reading} {op' : ι' → Reading} {stops ends : Reading → Prop} {items : List ι}
    {items' : List ι'} (hstops : ∀ a a', SameAnalysis F F' a a' → (stops a ↔ stops a'))
    (hR : List.Forall₂ R items items')
    (h : ∀ x x' b b', R x x' →
      (pl x, b) ∈ (items.map pl).zip (demandUntil ends (readUntil stops (items.map op))) →
      (pl' x', b') ∈ (items'.map pl').zip (demandUntil ends (readUntil stops (items'.map op'))) →
      SameAnalysis F F' (op x) (op' x')) :
    List.Forall₂ (SameAnalysis F F') (readUntil stops (items.map op))
      (readUntil stops (items'.map op')) := by
  refine walk_agree hstops (by simpa using hR.length_eq) fun i a a' hi hi' ha ha' => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha ha'
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨x', hx', rfl⟩ := ha'
  have hr := forall₂_getElem? hR i
  rw [hx, hx'] at hr
  obtain ⟨b, hb⟩ := read_of (pl := pl) (ends := ends) hi hx
  obtain ⟨b', hb'⟩ := read_of (pl := pl') (ends := ends) hi' hx'
  cases hr with
  | some hr => exact h x x' b b' hr hb hb'

theorem walk_places {stops ends : Reading → Prop} {ps ps' : List Place}
    (hstops : ∀ a a', SameAnalysis F F' a a' → (stops a ↔ stops a'))
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (walkReads α stops ends ps) (walkReads α' stops ends ps')) :
    List.Forall₂ (SameAnalysis F F') (readUntil stops (ps.map α))
      (readUntil stops (ps'.map α')) := by
  refine walk_items (pl := id) (pl' := id) (ends := ends) hstops hs fun x x' b b' hR hx hx' => ?_
  rw [List.map_id] at hx hx'
  exact h (x, b) hx (x', b') hx' hR

theorem walkReads_agree {stops ends : Reading → Prop} {ps ps' : List Place}
    (hends : ∀ a a', SameAnalysis F F' a a' → (ends a ↔ ends a'))
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : List.Forall₂ (SameAnalysis F F') (readUntil stops (ps.map α))
      (readUntil stops (ps'.map α'))) :
    SameReads F F' (walkReads α stops ends ps) (walkReads α' stops ends ps') := by
  unfold walkReads
  rw [demand_agree hends h]
  exact zip_agree hs _

theorem strict_places_agree {ps ps' : List Place} {f f' : List Val → Out}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (primitiveReads α ps) (primitiveReads α' ps'))
    (hf : ∀ vs vs', List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    SameRule F F' (strict (ps.map α) f, primitiveReads α ps)
      (strict (ps'.map α') f', primitiveReads α' ps') := by
  have hw := walk_places (fun _ _ => definitive_agree) hs h
  exact ⟨strict_agree hw hf, walkReads_agree (fun _ _ => hard_agree) hs hw⟩

theorem primitive_agree (op : Operator) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (primitiveReads α ps) (primitiveReads α' ps')) :
    SameRule F F' (primitive α op ps, primitiveReads α ps)
      (primitive α' op ps', primitiveReads α' ps') :=
  strict_places_agree hs h fun _ _ => applyBases_same op

theorem junctionOf_agree (β : Bool) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (junctionReads α β ps) (junctionReads α' β ps')) :
    SameRule F F' (junctionOf α β ps, junctionReads α β ps)
      (junctionOf α' β ps', junctionReads α' β ps') := by
  have hw := walk_places (fun _ _ => decides_agree) hs h
  exact ⟨junction_agree hw, walkReads_agree (fun _ _ => absorbs_agree) hs hw⟩

theorem choose_agree {cs cs' : List (Place × Place)} {d d' : Option Place} {w : Bool}
    (hs : List.Forall₂ (SameBranch F F') cs cs') (hd : Option.Rel (SamePlace F F') d d')
    (h : Shared F F' α α' (chooseReads α cs d w) (chooseReads α' cs' d' w)) :
    SameRule F F' (choose α cs d, chooseReads α cs d w)
      (choose α' cs' d', chooseReads α' cs' d' w) := by
  classical
  induction hs generalizing w with
  | nil =>
    cases hd with
    | none => exact ⟨fixed_agree .computation, .nil⟩
    | some hd => exact ⟨h.head hd, .cons ⟨hd, rfl⟩ .nil⟩
  | @cons x x' rest rest' hx _ ih =>
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := x'
    have hc : SameAnalysis F F' (α c) (α' c') := h.head hx.1
    have hy := readsBody_agree hc
    have hn := readsRest_agree hc
    have hreads : ∀ (α : Analyses) (c b : Place) (rest : List (Place × Place)) (d : Option Place),
        chooseReads α ((c, b) :: rest) d w = (c, w) ::
          if (α c).Settled then
            if (α c).outcome = .value (.boolean true) then [(b, w)]
            else if ∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true then chooseReads α rest d w
            else []
          else (b, w && decide ((α c).outcome = .value (.boolean true))) ::
            chooseReads α rest d
              (w && decide (∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true)) :=
      fun _ _ _ _ _ => rfl
    rw [hreads α, hreads α'] at h ⊢
    simp only [Specification.choose]
    by_cases hk : (α c).Settled
    · have hk' := (settled_agree hc).mp hk
      rw [ite_eq_left hk, ite_eq_left hk'] at h ⊢
      by_cases hy₁ : (α c).outcome = .value (.boolean true)
      · rw [ite_eq_left hy₁, ite_eq_left (hy.mp hy₁)] at h ⊢
        refine ⟨?_, .cons ⟨hx.1, rfl⟩ (.cons ⟨hx.2, rfl⟩ .nil)⟩
        show SameAnalysis F F' (branch _ _ _) (branch _ _ _)
        rw [branch_true hk hy₁, branch_true hk' (hy.mp hy₁)]
        exact h.tail.head hx.2
      · rw [ite_eq_right hy₁, ite_eq_right fun x => hy₁ (hy.mpr x)] at h ⊢
        by_cases hn₁ : ∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true
        · rw [ite_eq_left hn₁, ite_eq_left (hn.mp hn₁)] at h ⊢
          obtain ⟨h1, h2⟩ := ih h.tail
          exact ⟨branch_agree hc (fun x => absurd (x hk) hy₁) fun _ => h1, .cons ⟨hx.1, rfl⟩ h2⟩
        · rw [ite_eq_right hn₁, ite_eq_right fun x => hn₁ (hn.mpr x)] at h ⊢
          exact ⟨branch_agree hc (fun x => absurd (x hk) hy₁) fun x => absurd (x hk) hn₁,
            .cons ⟨hx.1, rfl⟩ .nil⟩
    · have hk' : ¬ (α' c').Settled := fun x => hk ((settled_agree hc).mpr x)
      rw [ite_eq_right hk, ite_eq_right hk'] at h ⊢
      have e1 : decide ((α c).outcome = .value (.boolean true)) =
          decide ((α' c').outcome = .value (.boolean true)) := decide_eq_decide.mpr hy
      have e2 : decide (∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true) =
          decide (∃ v, (α' c').outcome = .value v ∧ v ≠ .boolean true) := decide_eq_decide.mpr hn
      rw [← e1, ← e2] at h ⊢
      obtain ⟨h1, h2⟩ := ih h.tail.tail
      exact ⟨branch_agree hc (fun _ => h.tail.head hx.2) fun _ => h1,
        .cons ⟨hx.1, rfl⟩ (.cons ⟨hx.2, rfl⟩ h2)⟩

/-! ## Heads -/

/-- A head, and what is read and computed with what `get` finds in it, when it finds something. -/
def HeadRule {H : Type} (get : Reading → Option H) (α : Analyses) (head : Place)
    (D : H → Reading × List (Place × Bool) → Prop) (a : Reading) (reads : List (Place × Bool)) :
    Prop :=
  match get (α head) with
  | none => a = α head ∧ reads = [(head, true)]
  | some w => ∃ rest, D w rest ∧ a = dependent (α head) rest.1 ∧ reads = (head, true) :: rest.2

theorem HeadRule.reads {H : Type} {get : Reading → Option H} {head : Place}
    {D : H → Reading × List (Place × Bool) → Prop} {a : Reading} {reads : List (Place × Bool)}
    (h : HeadRule get α head D a reads) : (head, true) ∈ reads := by
  unfold HeadRule at h
  split at h
  · simp [h.2]
  · obtain ⟨_, -, -, rfl⟩ := h
    simp

theorem head_agree {H : Type} {I : H → H → Prop} {get : Reading → Option H} {head head' : Place}
    {D D' : H → Reading × List (Place × Bool) → Prop} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : SamePlace F F' head head')
    (hget : ∀ {x x' : Reading}, SameOut F F' x.outcome x'.outcome →
      Option.Rel I (get x) (get x'))
    (hr : HeadRule get α head D a reads) (hr' : HeadRule get α' head' D' a' reads')
    (h : Shared F F' α α' reads reads')
    (hrest : ∀ w w' rest rest', get (α head) = some w → I w w' → D w rest → D' w' rest' →
      Shared F F' α α' rest.2 rest'.2 → SameRule F F' rest rest') :
    SameRule F F' (a, reads) (a', reads') := by
  have ha : SameAnalysis F F' (α head) (α' head') := h _ hr.reads _ hr'.reads hp
  have hrel := hget ha.outcome
  unfold HeadRule at hr hr'
  cases hg : get (α head) with
  | none =>
    cases hg' : get (α' head') with
    | none =>
      rw [hg] at hr
      rw [hg'] at hr'
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨rfl, rfl⟩ := hr'
      exact ⟨ha, .cons ⟨hp, rfl⟩ .nil⟩
    | some w' => rw [hg, hg'] at hrel; cases hrel
  | some w =>
    cases hg' : get (α' head') with
    | none => rw [hg, hg'] at hrel; cases hrel
    | some w' =>
      rw [hg] at hr
      rw [hg'] at hr'
      rw [hg, hg'] at hrel
      obtain ⟨rest, hD, rfl, rfl⟩ := hr
      obtain ⟨rest', hD', rfl, rfl⟩ := hr'
      cases hrel with
      | some hI =>
        obtain ⟨h1, h2⟩ := hrest w w' rest rest' hg hI hD hD' h.tail
        exact ⟨dependent_agree ha h1, .cons ⟨hp, rfl⟩ h2⟩

theorem force_agree {t t' : Thunk} (ht : SameThunk F F' t t')
    (h : Shared F F' α α' (force α t).2 (force α' t').2) :
    SameRule F F' (force α t) (force α' t') := by
  cases ht with
  | ready hv => exact ⟨settledValue_agree hv, .nil⟩
  | @place pl pl' h1 h2 => exact ⟨h.head ⟨h1, h2⟩, .cons ⟨⟨h1, h2⟩, rfl⟩ .nil⟩

theorem follows_agree {pl pl' : Place} {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hp : SamePlace F F' pl pl') (hf : Follows α pl a reads) (hf' : Follows α' pl' a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hf'
  exact ⟨h.head hp, .cons ⟨hp, rfl⟩ .nil⟩

theorem scaled_agree {p : Program} {d family : Usize} {units : List Usize} {w w' : Usize}
    {f f' : (Usize → ℚ) → Out} (hw : Same F F' w.val w'.val)
    (h : Shared F F' α α' (scaled p α d family units w f).2 (scaled p α' d family units w' f').2)
    (hf : ∀ scale, SameOut F F' (f scale) (f' scale)) :
    SameRule F F' (scaled p α d family units w f) (scaled p α' d family units w' f') := by
  refine strict_places_agree (scalePlaces_same p d family _ hw) h fun vs vs' hvs => ?_
  rw [scaleOf_same p family _ hvs]
  exact hf _

/-! ## Specification -/

theorem headRule_headed {H : Type} {get : Reading → Option H} {head : Place}
    {D : H → Reading × List (Place × Bool) → Prop} {a : Reading} {reads : List (Place × Bool)}
    {w : H} {rest : Reading × List (Place × Bool)} (hg : get (α head) = some w) (hD : D w rest)
    (h : (a, reads) = headed α head rest) : HeadRule get α head D a reads := by
  obtain ⟨e1, e2⟩ := headed_fst h
  unfold HeadRule
  rw [hg]
  exact ⟨rest, hD, e1, e2⟩

theorem headRule_alone {H : Type} {get : Reading → Option H} {head : Place}
    {D : H → Reading × List (Place × Bool) → Prop} {a : Reading} {reads : List (Place × Bool)}
    (hg : get (α head) = none) (h : a = α head ∧ reads = [(head, true)]) :
    HeadRule get α head D a reads := by
  unfold HeadRule
  rw [hg]
  exact h

theorem quantity_headRule {p : Program} {place : Place} {q : Quantity} {a : Reading}
    {reads : List (Place × Bool)} {e : Usize} (ho : q.owner = some e)
    (hr : QuantityRule p F α place q a reads) :
    HeadRule instanceOf α ⟨place.frame, e⟩ (fun w rest => ∃ d, OwnedBy p F w d ∧
      rest = scaled p α d q.family [q.unit] w fun scale =>
        inUnit q.family (some w) (rational q.number) (scale q.unit)) a reads := by
  unfold QuantityRule at hr
  rw [ho] at hr
  simp only at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    obtain ⟨d, hd, he⟩ := hr
    exact headRule_headed hi ⟨d, hd, rfl⟩ he

theorem quantity_agree {p : Program} {place place' : Place} {q : Quantity} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : QuantityRule p F α place q a reads) (hr' : QuantityRule p F' α' place' q a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  cases ho : q.owner with
  | none =>
    unfold QuantityRule at hr hr'
    rw [ho] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨constant_agree (inUnit_same _ _ _ .none), .nil⟩
  | some e =>
    refine head_agree (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        ⟨rfl, hp⟩ instanceOf_same (quantity_headRule ho hr) (quantity_headRule ho hr') h ?_
    rintro w w' rest rest' - hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_agree hw hk fun _ => inUnit_same _ _ _ (.some hw)

theorem givenMeasure_headRule {p : Program} {place : Place} {offset : I64} {family e : Usize}
    {g : Given} {a : Reading} {reads : List (Place × Bool)}
    (hr : GivenMeasure p F α place offset family (some e) g a reads) :
    HeadRule instanceOf α ⟨place.frame, e⟩ (fun w rest => ∃ d, OwnedBy p F w d ∧
      rest = scaled p α d family (givenUnits g) w fun scale =>
        givenOut ⟨family, some w, scale, offset⟩ g) a reads := by
  unfold GivenMeasure at hr
  simp only at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    obtain ⟨d, hd, he⟩ := hr
    exact headRule_headed hi ⟨d, hd, rfl⟩ he

theorem givenMeasure_agree {p : Program} {place place' : Place} {offset : I64} {family : Usize}
    {owner : Option Usize} {g : Given} {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : GivenMeasure p F α place offset family owner g a reads)
    (hr' : GivenMeasure p F' α' place' offset family owner g a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  cases owner with
  | none =>
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨constant_agree (givenOut_same (reader_same .none) _), .nil⟩
  | some e =>
    refine head_agree (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        ⟨rfl, hp⟩ instanceOf_same (givenMeasure_headRule hr) (givenMeasure_headRule hr') h ?_
    rintro w w' rest rest' - hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_agree hw hk fun _ => givenOut_same (reader_same (.some hw)) _

theorem sized_headRule {place : Place} {op : Operator} {es : List Usize} {family e : Usize}
    {a : Reading} {reads : List (Place × Bool)}
    (hr : SizedRule α place op es (.Fresh family (some e)) a reads) :
    HeadRule instanceOf α ⟨place.frame, e⟩ (fun w rest =>
      rest = (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
          (applySized op (.Fresh family (some e)) (some w)),
        primitiveReads α (es.map (⟨place.frame, ·⟩ : Usize → Place)))) a reads := by
  unfold SizedRule at hr
  simp only at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    exact headRule_headed hi rfl hr

theorem sized_agree {place place' : Place} {op : Operator} {es : List Usize} {sizing : Sizing}
    {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : SizedRule α place op es sizing a reads)
    (hr' : SizedRule α' place' op es sizing a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  have plain : (a, reads) = (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
        (applySized op sizing none),
        primitiveReads α (es.map (⟨place.frame, ·⟩ : Usize → Place))) →
      (a', reads') = (strict ((es.map (⟨place'.frame, ·⟩ : Usize → Place)).map α')
        (applySized op sizing none),
        primitiveReads α' (es.map (⟨place'.frame, ·⟩ : Usize → Place))) →
      SameRule F F' (a, reads) (a', reads') := by
    intro e e'
    rw [e, e']
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact strict_places_agree (samePlaces hp es) h fun _ _ => applySized_same op sizing .none
  cases sizing with
  | Keep j => exact plain hr hr'
  | Fresh family o =>
    cases o with
    | none => exact plain hr hr'
    | some e =>
      refine head_agree (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        ⟨rfl, hp⟩ instanceOf_same (sized_headRule hr) (sized_headRule hr') h ?_
      rintro w w' rest rest' - hw rfl rfl hk
      exact strict_places_agree (samePlaces hp es) hk fun _ _ => applySized_same op _ (.some hw)

theorem sum_headRule {frame family e : Usize} {ps : List Place} :
    HeadRule instanceOf α ⟨frame, e⟩ (fun w rest =>
      rest = (strict (ps.map α) (sumOut (.Owned family e) (some w)), primitiveReads α ps))
      (sumRule α frame (.Owned family e) ps).1 (sumRule α frame (.Owned family e) ps).2 := by
  simp only [sumRule, HeadRule]
  cases instanceOf (α ⟨frame, e⟩) with
  | none => exact ⟨rfl, rfl⟩
  | some w => exact ⟨_, rfl, rfl, rfl⟩

theorem sumRule_agree {frame frame' : Usize} {total : Total} {ps ps' : List Place}
    (hp : Same F F' frame.val frame'.val) (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (sumRule α frame total ps).2 (sumRule α' frame' total ps').2) :
    SameRule F F' (sumRule α frame total ps) (sumRule α' frame' total ps') := by
  cases total with
  | Amount kind => exact strict_places_agree hs h fun _ _ => sumOut_same _ .none
  | Loose family => exact strict_places_agree hs h fun _ _ => sumOut_same _ .none
  | Owned family e =>
    refine head_agree (I := fun w w' : Usize => Same F F' w.val w'.val)
      (head := ⟨frame, e⟩) (head' := ⟨frame', e⟩) ⟨rfl, hp⟩ instanceOf_same
      sum_headRule sum_headRule h ?_
    rintro w w' rest rest' - hw rfl rfl hk
    exact strict_places_agree hs hk fun _ _ => sumOut_same _ (.some hw)

theorem eachOf_agree {frame frame' : Usize} {op : ListOperator} {es es' : List Thunk}
    {ks ks' : List Usize} {body : Usize} (hp : Same F F' frame.val frame'.val)
    (he : SameThunks F F' es es') (hk : SameFrames F F' ks ks')
    (h : Shared F F' α α' (eachOf α frame op es ks body).2 (eachOf α' frame' op es' ks' body).2) :
    SameRule F F' (eachOf α frame op es ks body) (eachOf α' frame' op es' ks' body) := by
  have hs : List.Forall₂ (SamePlace F F') (ks.map (⟨·, body⟩ : Usize → Place))
      (ks'.map (⟨·, body⟩ : Usize → Place)) := forall₂_map hk fun _ _ h => ⟨rfl, h⟩
  cases op with
  | Map => exact ⟨settledValue_agree (.list (sameThunks_iff.mpr
      (forall₂_map hs fun _ _ h => .place h.1 h.2))), .nil⟩
  | Filter => exact strict_places_agree hs h fun _ _ h => .value (.list (keepElements_same he h))
  | «Sort» descending => exact strict_places_agree hs h fun _ _ h => sortOut_same descending he h
  | Find y => exact choose_agree (forall₂_map hk fun _ _ h => ⟨⟨rfl, h⟩, ⟨rfl, h⟩⟩) .none h
  | Junction β => exact junctionOf_agree β hs h
  | Sum total => exact sumRule_agree hp hs h
  | Product kind => exact strict_places_agree hs h fun _ _ => productOut_same kind
  | Unique => exact strict_places_agree hs h fun _ _ => uniqueOut_same
  | Index => exact strict_places_agree hs h fun _ _ => indexOut_same

theorem listOf_some {x : Reading} {es : List Thunk} (hx : listOf x = some es) :
    x.outcome = .value (.list es) := by
  unfold listOf at hx
  split at hx
  · rename_i e; cases hx; exact e
  · cases hx

/-- A rule over the elements of a list is one with a head. -/
theorem list_headRule {head : Place} {a : Reading} {reads : List (Place × Bool)}
    {D : List Thunk → Reading × List (Place × Bool) → Prop}
    (hr : match (α head).outcome with
      | .value (.list es) => ∃ r, D es r ∧ a = dependent (α head) r.1 ∧
          reads = (head, true) :: r.2
      | _ => a = α head ∧ reads = [(head, true)]) : HeadRule listOf α head D a reads := by
  split at hr
  · rename_i es e
    unfold HeadRule
    rw [show listOf (α head) = some es by simp [listOf, e]]
    exact hr
  · rename_i hne
    refine headRule_alone ?_ hr
    unfold listOf
    split
    · rename_i es e
      exact absurd e (hne es)
    · rfl

theorem each_headRule {place : Place} {each : Each} {a : Reading} {reads : List (Place × Bool)}
    (hr : EachRule F α place each a reads) :
    HeadRule listOf α ⟨place.frame, each.list⟩ (fun es r => ∃ ks,
      AreElements F ks place each.scope es ∧
      r = eachOf α place.frame each.operator es ks each.body) a reads := by
  refine list_headRule ?_
  unfold EachRule at hr
  simp only at hr
  split at hr
  · rename_i es e
    rw [e]
    obtain ⟨ks, h1, h2, h3⟩ := hr
    exact ⟨_, ⟨ks, h1, rfl⟩, h2, h3⟩
  · rename_i hne
    split
    · rename_i es e
      exact absurd e (hne es)
    · exact hr

/-- A list operator. The frames of the elements are the same when the lists are. -/
theorem each_agree {place place' : Place} {each : Each} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : EachRule F α place each a reads) (hr' : EachRule F' α' place' each a' reads')
    (hk : ∀ es es' ks ks', (α ⟨place.frame, each.list⟩).outcome = .value (.list es) →
      SameThunks F F' es es' → AreElements F ks place each.scope es →
      AreElements F' ks' place' each.scope es' → SameFrames F F' ks ks')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree (head := ⟨place.frame, each.list⟩) (head' := ⟨place'.frame, each.list⟩)
        ⟨rfl, hp⟩ listOf_same (each_headRule hr) (each_headRule hr') h ?_
  rintro es es' r r' hlist hes ⟨ks, h1, rfl⟩ ⟨ks', h1', rfl⟩ hk'
  exact eachOf_agree hp hes (hk es es' ks ks' (listOf_some hlist) hes h1 h1') hk'

theorem end_headRule {list : Place} {last : Bool} {a : Reading} {reads : List (Place × Bool)}
    (hr : EndRule α list last a reads) :
    HeadRule listOf α list (fun es r => r = endOf α last es) a reads := by
  refine list_headRule ?_
  unfold EndRule at hr
  split at hr
  · rename_i es e
    rw [e]
    exact ⟨_, rfl, hr⟩
  · rename_i hne
    split
    · rename_i es e
      exact absurd e (hne es)
    · exact hr

theorem end_agree {list list' : Place} {last : Bool} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : SamePlace F F' list list')
    (hr : EndRule α list last a reads) (hr' : EndRule α' list' last a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree hp listOf_same (end_headRule hr) (end_headRule hr') h ?_
  rintro es es' r r' - hes rfl rfl hk
  have he := end_same last hes
  unfold endOf at hk ⊢
  generalize (if last then es.getLast? else es.head?) = x at he hk ⊢
  generalize (if last then es'.getLast? else es'.head?) = x' at he hk ⊢
  cases he with
  | none => exact ⟨fixed_agree .computation, .nil⟩
  | some he => exact force_agree he hk

theorem magnitude_headRule {p : Program} {place : Place} {m : Magnitude} {a : Reading}
    {reads : List (Place × Bool)} (hr : MagnitudeRule p F α place m a reads) :
    HeadRule magnitudeOf α ⟨place.frame, m.measure⟩ (fun x rest => match x.2 with
      | some w => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d m.family [m.unit] w fun scale =>
          magnitudeIn x.1 (scale m.unit)
      | none => rest = (constant (magnitudeIn x.1 (scaleOf p m.family [] [] m.unit)), []))
      a reads := by
  unfold MagnitudeRule at hr
  simp only at hr
  split at hr
  · rename_i q f w e
    obtain ⟨d, hd, he⟩ := hr
    exact headRule_headed (w := (q, some w)) (by simp [magnitudeOf, e]) ⟨d, hd, rfl⟩ he
  · rename_i q f e
    exact headRule_headed (w := (q, none)) (by simp [magnitudeOf, e]) rfl hr
  · rename_i h1 h2
    refine headRule_alone ?_ hr
    unfold magnitudeOf
    split
    · rename_i q f o e'
      cases o with
      | none => exact absurd e' (h2 q f)
      | some w => exact absurd e' (h1 q f w)
    · rfl

theorem magnitude_agree {p : Program} {place place' : Place} {m : Magnitude} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : MagnitudeRule p F α place m a reads) (hr' : MagnitudeRule p F' α' place' m a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree (head := ⟨place.frame, m.measure⟩) (head' := ⟨place'.frame, m.measure⟩)
        ⟨rfl, hp⟩ magnitudeOf_same (magnitude_headRule hr) (magnitude_headRule hr') h ?_
  rintro ⟨q, o⟩ ⟨q', o'⟩ rest rest' - ⟨hq, ho⟩ hb hb' hk
  obtain rfl : q = q' := hq
  simp only at ho
  cases ho with
  | none =>
    obtain rfl := hb
    obtain rfl := hb'
    exact ⟨constant_agree (magnitudeIn_same _ _), .nil⟩
  | some hw =>
    obtain ⟨d, hd, rfl⟩ := hb
    obtain ⟨d', hd', rfl⟩ := hb'
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_agree hw hk fun _ => magnitudeIn_same _ _

theorem project_headRule {p : Program} {operand : Place} {label : Usize} {a : Reading}
    {reads : List (Place × Bool)} (hr : ProjectRule p F α operand label a reads) :
    HeadRule instanceOf α operand (fun w rest => ∃ definition f,
      definitionAt p F w = some definition ∧ fieldOf definition label = some f ∧
      rest = (α ⟨w, f.2.2⟩, [(⟨w, f.2.2⟩, true)])) a reads := by
  unfold ProjectRule at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    obtain ⟨definition, f, h1, h2, rfl, rfl⟩ := hr
    exact headRule_headed hi ⟨definition, f, h1, h2, rfl⟩ rfl

theorem project_agree {p : Program} {operand operand' : Place} {label : Usize} {a a' : Reading}
    {reads reads' : List (Place × Bool)} (hp : SamePlace F F' operand operand')
    (hr : ProjectRule p F α operand label a reads)
    (hr' : ProjectRule p F' α' operand' label a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree (I := fun w w' : Usize => Same F F' w.val w'.val) hp instanceOf_same
    (project_headRule hr) (project_headRule hr') h ?_
  rintro w w' rest rest' - hw ⟨definition, f, h1, h2, rfl⟩ ⟨definition', f', h1', h2', rfl⟩ hk
  rw [← definitionAt_same hw, h1] at h1'
  cases h1'
  rw [h2] at h2'
  cases h2'
  exact ⟨hk.head ⟨rfl, hw⟩, .cons ⟨⟨rfl, hw⟩, rfl⟩ .nil⟩

/-- The refinement of a parameter. -/
def RefineRule (F : List Frame) (α : Analyses) (place : Place) (parameter : Parameter) (r : Raw)
    (a : Reading) (reads : List (Place × Bool)) : Prop :=
  (((∀ v, r.reading.outcome ≠ .value v) ∨ parameter.predicates.val = []) ∧
    a = r.reading ∧ reads = r.reads) ∨
  (∃ v k, r.reading.outcome = .value v ∧ parameter.predicates.val ≠ [] ∧
    IsPredicate F k place parameter.scope v ∧
    let cs : List Place := parameter.predicates.val.map fun c => ⟨k, c.condition⟩
    let checks := parameter.predicates.val.map fun c =>
      Specification.check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)
    a = dependent r.reading (strict checks fun _ => .value v) ∧
    reads = r.reads ++ cs.zip (demandUntil Reading.Hard (readUntil Reading.Definitive checks)))

theorem refusal_agree {place place' : Place} (hp : SamePlace F F' place place') (b : Bool)
    (m : Usize) : SameWhy F F' (refusal place b m) (refusal place' b m) := by
  unfold refusal
  split
  · exact .invalidData hp
  · exact .computation

/-- What a parameter is before its predicates is the same, and the frames of its predicates are the
same when its values are. -/
theorem refine_agree {place place' : Place} {parameter : Parameter} {r r' : Raw}
    {a a' : Reading} {reads reads' : List (Place × Bool)} (hp : SamePlace F F' place place')
    (hprov : r.provided = r'.provided) (hr : RefineRule F α place parameter r a reads)
    (hr' : RefineRule F' α' place' parameter r' a' reads')
    (hraw : SameRule F F' (r.reading, r.reads) (r'.reading, r'.reads))
    (hk : ∀ k k' v v', SameVal F F' v v' → IsPredicate F k place parameter.scope v →
      IsPredicate F' k' place' parameter.scope v' → Same F F' k.val k'.val)
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  have ho := hraw.1.outcome
  simp only at ho
  rcases hr with ⟨hn, rfl, rfl⟩ | ⟨v, k, hv, hne, hP, rfl, rfl⟩
  · rcases hr' with ⟨-, rfl, rfl⟩ | ⟨v', k', hv', hne', -⟩
    · exact hraw
    · rcases hn with hn | hn
      · rw [hv'] at ho
        generalize e : r.reading.outcome = o at ho
        cases ho
        exact absurd e (hn _)
      · exact absurd hn hne'
  · obtain ⟨v₁, hv₁, hsv⟩ := SameOut.hasValue ho hv
    rcases hr' with ⟨hn, -⟩ | ⟨v', k', hv', -, hP', rfl, rfl⟩
    · rcases hn with hn | hn
      · exact absurd hv₁ (hn _)
      · exact absurd hn hne
    · rw [hv₁] at hv'
      cases hv'
      have hframe := hk k k' _ _ hsv hP hP'
      have hw : List.Forall₂ (SameAnalysis F F')
          (readUntil Reading.Definitive (parameter.predicates.val.map fun c =>
            Specification.check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)))
          (readUntil Reading.Definitive (parameter.predicates.val.map fun c =>
            Specification.check (refusal place' r'.provided c.message) (α' ⟨k', c.condition⟩))) := by
        refine walk_items (R := Eq) (pl := fun c : Predicate => (⟨k, c.condition⟩ : Place))
          (pl' := fun c : Predicate => (⟨k', c.condition⟩ : Place)) (ends := Reading.Hard)
          (fun _ _ => definitive_agree) (forall₂_self fun _ _ => rfl) ?_
        rintro c _ b b' rfl hb hb'
        refine check_agree (hprov ▸ refusal_agree hp _ _) ?_
        exact h _ (List.mem_append_right _ hb) _ (List.mem_append_right _ hb') ⟨rfl, hframe⟩
      refine ⟨dependent_agree hraw.1 (strict_agree hw fun _ _ _ => .value hsv), ?_⟩
      refine List.rel_append hraw.2 ?_
      rw [demand_agree (fun _ _ => hard_agree) hw]
      exact zip_agree (forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl)
        fun c _ e => e ▸ ⟨rfl, hframe⟩) _

end Lemma.Determinism
