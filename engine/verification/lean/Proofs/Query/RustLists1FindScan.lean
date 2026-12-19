module

public import Proofs.Query.RustLists1Find

/-! Item 1: the places that `find` reads, by the
conditions that `find` of `astep/lists.rs` looks at (`fScan`).

`find_exact` gives the reads of `AStep` at `find` from exact records of all the
conditions; the Rust has records only of the conditions it looks at. Over them:

- `findCompletes_forced`, `findReads_forced`, `foundAt_forced`, `findForced_congr`: the decisions
  of `find` depend on whether an element may be forced only where its condition may be `true`.
- `finds_take`: a run of `find` over a valid memo whose condition at `s - 1` may not be `false` is a
  run over the first `s` elements.
- `forcesB_iff`: `forcesB` decides whether forcing an element looked at may give an outcome.
- `find_read_scan`: the places that the runs of `AStep` at `find` read are, when a run exists (not
  some condition and none read), the list, the conditions below `findReads`, and what forcing an
  element that may be found (`foundAt`) reads; every such element lies below `findReads`. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : Late.World}

/-! ## The flags of the elements matter only where the condition may be `true` -/

theorem findCompletes_forced : ∀ (P : List ARep) (G : List Bool),
    findCompletes P (findForced P G) = findCompletes P G
  | [], _ => by simp [findCompletes]
  | _ :: _, [] => by simp [findForced, findCompletes]
  | r :: rs, f :: fs => by
    simp only [findForced, findCompletes, findCompletes_forced rs fs]
    cases r.mayBool true <;> simp

theorem findReads_forced : ∀ (P : List ARep) (G : List Bool),
    findReads P (findForced P G) = findReads P G
  | [], _ => by simp [findReads]
  | _ :: _, [] => by simp [findForced, findReads]
  | r :: rs, f :: fs => by
    have hc := findCompletes_forced (r :: rs) (f :: fs)
    simp only [findForced] at hc
    simp only [findForced, findReads, hc, findReads_forced rs fs]

theorem foundAt_forced : ∀ (P : List ARep) (G : List Bool) (k : Nat),
    foundAt P (findForced P G) k = foundAt P G k
  | [], _, k => by simp [findForced, foundAt_nil]
  | r :: rs, [], k => by simp [findForced, foundAt]
  | r :: rs, f :: fs, 0 => by
    simp only [findForced, foundAt_zero]
    cases r.mayBool true <;> simp
  | r :: rs, f :: fs, k + 1 => by
    simp only [findForced, foundAt_succ, foundAt_forced rs fs k]

theorem findForced_congr : ∀ (P : List ARep) (G1 G2 : List Bool),
    P.length ≤ G1.length → P.length ≤ G2.length →
    (∀ (j : Nat) r, P[j]? = some r → r.mayBool true = true → G1[j]? = G2[j]?) →
    findForced P G1 = findForced P G2
  | [], _, _, _, _, _ => by simp [findForced]
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | r :: rs, f1 :: g1, f2 :: g2, h1, h2, h => by
    have ih := findForced_congr rs g1 g2 (by simpa using h1) (by simpa using h2)
      (fun j r' hr hb => by simpa using h (j + 1) r' (by simpa using hr) hb)
    simp only [findForced, ih, List.cons.injEq, and_true]
    cases hb : r.mayBool true
    · simp
    · have := h 0 r rfl hb
      simp only [List.getElem?_cons_zero, Option.some.injEq] at this
      rw [this]

theorem reads_pos_of_completes : ∀ (rs : List ARep) (fs : List Bool), rs ≠ [] → fs ≠ [] →
    findCompletes rs fs = true → 0 < findReads rs fs
  | [], _, h, _, _ => absurd rfl h
  | _ :: _, [], _, h, _ => absurd rfl h
  | r :: rs, f :: fs, _, _, hc => by
    simp only [findReads, hc, ↓reduceIte]
    omega

/-! ## Runs over the first elements -/

/-- **A run of `find` over the first `s` elements**: when the condition at `s - 1` may not be
`false`, a run over a valid memo is a run over the first `s` elements, and back. -/
theorem finds_take (c : Ctx) (M : Memo) (op : Expr) (Φ : Frame) (cond : Expr) (o : Outcome)
    (ts : List Thunk) : ∀ (k s : Nat) (rs : List Place), Valid w M rs →
    (s < ts.length → 0 < s ∧ ∀ t, ts[s - 1]? = some t →
      ¬ Late.MayOut w ⟨Φ.extend op t (k + (s - 1)), cond⟩ (.val (.bool false))) →
    (Finds c M op Φ cond k ts rs o ↔ Finds c M op Φ cond k (ts.take s) rs o) := by
  induction ts with
  | nil => intro k s rs _ _; simp
  | cons t ts' ih =>
    intro k s rs hV hs
    by_cases hle : (t :: ts').length ≤ s
    · rw [List.take_of_length_le hle]
    · obtain ⟨hpos, hlast⟩ := hs (by omega)
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hcF : ∀ rs', Valid w M (⟨Φ.extend op t k, cond⟩ :: rs') →
          M ⟨Φ.extend op t k, cond⟩ = some (.val (.bool false)) → s' ≠ 0 := by
        intro rs' hV' hc h0
        subst h0
        have := hV' _ List.mem_cons_self _ hc
        exact hlast t rfl (by simpa using this)
      have hIH : ∀ rs', Valid w M rs' → s' ≠ 0 →
          (Finds c M op Φ cond (k + 1) ts' rs' o ↔
            Finds c M op Φ cond (k + 1) (ts'.take s') rs' o) := by
        intro rs' hV' hs0
        refine ih (k + 1) s' rs' hV' (fun _ => ⟨by omega, ?_⟩)
        intro t' ht'
        have h := hlast t' (by
          rw [show s' + 1 - 1 = (s' - 1) + 1 by omega, List.getElem?_cons_succ]
          exact ht')
        rwa [show k + (s' + 1 - 1) = k + 1 + (s' - 1) by omega] at h
      rw [List.take_succ_cons]
      constructor
      · intro hF
        cases hF with
        | isTrue hc hf => exact .isTrue hc hf
        | other hc hn => exact .other hc hn
        | isFalse hc hr =>
          have hs0 := hcF _ hV hc
          exact .isFalse hc ((hIH _ (valid_tail hV) hs0).mp hr)
      · intro hF
        cases hF with
        | isTrue hc hf => exact .isTrue hc hf
        | other hc hn => exact .other hc hn
        | isFalse hc hr =>
          have hs0 := hcF _ hV hc
          exact .isFalse hc ((hIH _ (valid_tail hV) hs0).mpr hr)

/-! ## The places read, by the conditions looked at -/

/-- The scan stops before the end only at a condition that may not be `false`. -/
theorem fScan_stop {R : Place → ARec} : ∀ {ps : List Place}, (fScan R ps).length < ps.length →
    ∃ ρ, (fScan R ps)[(fScan R ps).length - 1]? = some ρ ∧ (R ρ).rep.mayBool false = false
  | [], h => by simp [fScan] at h
  | ρ :: ps, h => by
    cases hb : (R ρ).rep.mayBool false
    · refine ⟨ρ, ?_, hb⟩
      simp [fScan, hb]
    · simp only [fScan, hb, ↓reduceIte, List.length_cons] at h ⊢
      obtain ⟨ρ', hρ', hb'⟩ := fScan_stop (R := R) (ps := ps) (by omega)
      have hpos : 0 < (fScan R ps).length := by
        cases ps with
        | nil => simp [fScan] at h
        | cons _ _ => simp [fScan]
      refine ⟨ρ', ?_, hb'⟩
      rw [show (fScan R ps).length + 1 - 1 = ((fScan R ps).length - 1) + 1 by omega,
        List.getElem?_cons_succ]
      exact hρ'

theorem fScan_pos {R : Place → ARec} {ps : List Place} (h : ps ≠ []) : 0 < (fScan R ps).length := by
  cases ps with
  | nil => exact absurd rfl h
  | cons _ _ => simp [fScan]

theorem take_get_some {α : Type} {l : List α} {n i : Nat} {x : α} (h : (l.take n)[i]? = some x) :
    l[i]? = some x := by
  have hi : i < (l.take n).length := (List.getElem?_eq_some_iff.mp h).1
  have hin : i < n := by simp at hi; omega
  rwa [List.getElem?_take_of_lt hin] at h

section Find

variable {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk}

/-- **`forcesB`** decides whether forcing an element that `find` looks at, whose condition may be
`true`, may give an outcome. -/
theorem forcesB_iff {R : Place → ARec}
    (hF : ∀ j t e Ψ, j < (fScan R (elementPlaces (.find l cond) Φ ts cond)).length →
      ts[j]? = some t → t = .pending e Ψ →
      (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true →
      Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
    {j : Nat} {t : Thunk} (hl : j < (fScan R (elementPlaces (.find l cond) Φ ts cond)).length)
    (ht : ts[j]? = some t)
    (hb : (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true) :
    forcesB R t = true ↔ ∃ o, Late.ForceOut w t o := by
  cases t with
  | ready u => exact ⟨fun _ => ⟨_, .ready⟩, fun _ => rfl⟩
  | pending e Ψ =>
    have hr := hF j _ e Ψ hl ht rfl hb
    simp only [forcesB, Bool.not_eq_true']
    rw [← Bool.not_eq_true, rep_isEmpty hr, not_not]
    exact ⟨fun ⟨o, ho⟩ => ⟨o, .pending ho⟩, fun ⟨o, ho⟩ => ⟨o, forceOut_pending_iff.mp ho⟩⟩

/-- **The places read by `find`** over the one list `v` of its list place, by the conditions that
it looks at: a run exists unless there is a condition and none is read (`findReads` is `0`); the
places read are then the list, the conditions below `findReads`, and what forcing an element that
may be found reads. The records of the conditions looked at are exact, and so are those of the
places of the elements looked at whose condition may be `true` (`hF`). -/
theorem find_read_scan {R : Place → ARec} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hA : ∀ ρ ∈ fScan R (elementPlaces (.find l cond) Φ ts cond), Late.ARec.Rep w ρ (R ρ))
    (hF : ∀ j t e Ψ, j < (fScan R (elementPlaces (.find l cond) Φ ts cond)).length →
      ts[j]? = some t → t = .pending e Ψ →
      (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true →
      Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) (ρ : Place) :
    (∃ M rs o, Late.AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ¬ (0 < ts.length ∧ findReads ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep)
          (ts.map (forcesB R)) = 0) ∧
      (ρ = ⟨Φ, l⟩ ∨
        (∃ i, i < findReads ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep)
            (ts.map (forcesB R)) ∧ (elementPlaces (.find l cond) Φ ts cond)[i]? = some ρ) ∨
        ∃ i t, foundAt ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep)
            (ts.map (forcesB R)) i = true ∧ ts[i]? = some t ∧ ρ ∈ t.reads) := by
  set ps := elementPlaces (.find l cond) Φ ts cond with hps
  set A := ps.map fun ρ => (R ρ).rep with hAdef
  set F := ts.map (forcesB R) with hFdef
  set sc := fScan R ps with hscdef
  set s := sc.length with hsdef
  have hget := elementPlaces_get (Φ := Φ) (cond := cond) (.find l cond) ts
  have hpl : ps.length = ts.length := by rw [hps, elementPlaces_length]
  have hlen : A.length = F.length := by simp [hAdef, hFdef, hpl]
  have hsle : s ≤ ts.length := by
    rw [← hpl]; exact (fScan_prefix R ps).length_le
  have hsc : sc = ps.take s := by
    obtain ⟨t, ht⟩ := fScan_prefix R ps
    have h2 : (fScan R ps ++ t).take s = fScan R ps := List.take_left' rfl
    rw [ht] at h2
    exact h2.symm
  have hsc' : sc = condPlaces (.find l cond) Φ cond 1 (ts.take s) := by
    rw [hsc, hps, elementPlaces_eq, condPlaces_take]
  have hP : (sc.map R).map (·.rep) = findPrefix A := by
    rw [map_rep, hscdef, fScan_map]
  have hPl : (findPrefix A).length = s := by rw [← hP]; simp [hsdef]
  set fsT := (ts.take s).map fun t => decide (∃ o, Late.ForceOut w t o) with hfsT
  have hfsTl : fsT.length = s := by simp [hfsT]; omega
  have hr : List.Forall₂ (Late.ARec.Rep w) (condPlaces (.find l cond) Φ cond 1 (ts.take s)) (sc.map R) := by
    rw [← hsc']; exact f2_of_mem hA
  have hf : List.Forall₂ (fun t f => f = true ↔ ∃ o, Late.ForceOut w t o) (ts.take s) fsT := by
    rw [hfsT, List.forall₂_map_right_iff, List.forall₂_same]
    intro t _
    simp
  -- the place of the condition at `j`
  have hpsj : ∀ j t, ts[j]? = some t →
      ps[j]? = some (⟨Φ.extend (.find l cond) t (j + 1), cond⟩ : Place) := by
    intro j t ht; rw [hps, hget, ht]; rfl
  -- the flags agree where the condition may be `true`
  have hforced : findForced (findPrefix A) F = findForced (findPrefix A) fsT := by
    refine findForced_congr _ _ _ (by rw [hPl, hFdef, List.length_map]; exact hsle)
      (by rw [hPl, hfsTl]) (fun j r hr hb => ?_)
    have hjs : j < s := by rw [← hPl]; exact (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨t, ht⟩ : ∃ t, ts[j]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hr' : r = (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep := by
      rw [← hP, List.getElem?_map, List.getElem?_map, hsc, List.getElem?_take_of_lt hjs,
        hpsj j t ht] at hr
      simpa using hr.symm
    subst hr'
    rw [hFdef, hfsT, List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hjs, ht]
    simp only [Option.map_some, Option.some.injEq]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact forcesB_iff hF hjs ht hb
  have hReq : findReads (findPrefix A) fsT = findReads A F := by
    rw [← findReads_prefix A F hlen, hforced, findReads_forced]
  have hFAeq : ∀ i, foundAt (findPrefix A) fsT i = foundAt A F i := by
    intro i
    rw [← foundAt_prefix A F hlen i, hforced, foundAt_forced]
  have hspos' : 0 < ts.length → 0 < s := fun h =>
    fScan_pos (by intro h'; rw [h', List.length_nil] at hpl; omega)
  have hCeq : findCompletes (findPrefix A) fsT = true ↔ ¬ (0 < ts.length ∧ findReads A F = 0) := by
    rcases Nat.eq_zero_or_pos ts.length with h0 | hpos
    · have : findPrefix A = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [hPl]; omega
      rw [this]
      simp [findCompletes, h0]
    · have hne : findPrefix A ≠ [] := by
        intro h; have h1 := congrArg List.length h; rw [hPl, List.length_nil] at h1
        have := hspos' hpos; omega
      have hne2 : fsT ≠ [] := by
        intro h; have h1 := congrArg List.length h; rw [hfsTl, List.length_nil] at h1
        have := hspos' hpos; omega
      rw [← hReq]
      constructor
      · intro hc ⟨_, h0⟩
        have := reads_pos_of_completes _ _ hne hne2 hc
        omega
      · intro h
        exact completes_of_reads_pos _ _ (by omega)
  have hc := findCompletes_iff (w := w) w.ctx (.find l cond) Φ cond (ts.take s) 1 hr hf
  have hR := findReads_iff (w := w) w.ctx (.find l cond) Φ cond (ts.take s) 1 hr hf ρ
  have hfa := foundAt_iff (w := w) (.find l cond) Φ cond (ts.take s) 1 hr hf
  rw [hP] at hc hR hfa
  -- the runs over all the elements are the runs over the first `s`
  have htr : ∀ M rs o, Valid w M rs →
      (Finds w.ctx M (.find l cond) Φ cond 1 ts rs o ↔
        Finds w.ctx M (.find l cond) Φ cond 1 (ts.take s) rs o) := by
    intro M rs o hV
    refine finds_take w.ctx M (.find l cond) Φ cond o ts 1 s rs hV (fun hlt => ?_)
    have hlt' : sc.length < ps.length := by omega
    have hspos : 0 < s := hspos' (by omega)
    refine ⟨hspos, fun t ht hm => ?_⟩
    obtain ⟨ρ', hρ0, hb'⟩ := fScan_stop hlt'
    have hρ' : sc[s - 1]? = some ρ' := hρ0
    have hρ'' : ρ' = ⟨Φ.extend (.find l cond) t (s - 1 + 1), cond⟩ := by
      rw [hsc, List.getElem?_take_of_lt (by omega), hpsj _ t ht] at hρ'
      exact (Option.some.inj hρ').symm
    have hex := hA ρ' (List.mem_of_getElem? hρ')
    have := (rep_mayBool hex false).mpr (by
      rw [hρ'', show s - 1 + 1 = 1 + (s - 1) by omega]; exact hm)
    rw [hb'] at this
    cases this
  -- `Earlier` by the places, as in `frust_iff`
  have hE := earlier_scan (w := w) hA
  have hEar : ∀ j, (∀ j' t', j' < j → ts[j']? = some t' →
      Late.MayOut w ⟨Φ.extend (.find l cond) t' (j' + 1), cond⟩ (.val (.bool false))) ↔
      ∀ (i : Nat) ρ, i < j → ps[i]? = some ρ → Late.MayOut w ρ (.val (.bool false)) := by
    intro j
    constructor
    · intro h i ρ hi hρ
      rw [hps, hget] at hρ
      cases ht : ts[i]? with
      | none => rw [ht] at hρ; cases hρ
      | some t => rw [ht] at hρ; cases hρ; exact h i t hi ht
    · intro h i t hi ht
      exact h i _ hi (hpsj i t ht)
  have hjs : ∀ j t, ts[j]? = some t → (∀ j' t', j' < j → ts[j']? = some t' →
      Late.MayOut w ⟨Φ.extend (.find l cond) t' (j' + 1), cond⟩ (.val (.bool false))) → j < s := by
    intro j t ht h
    have hall := (hE j).mp ((hEar j).mp h)
    exact fScan_lt (by rw [hpl]; exact (List.getElem?_eq_some_iff.mp ht).1) hall
  have hlenP : (findPrefix A).length = fsT.length := by rw [hPl, hfsTl]
  constructor
  · rintro ⟨M, rs, o, hAS, hV, hm⟩
    rcases find_inv hpin hv hAS hV with ⟨rs', o', hF', rfl⟩ | ⟨j, t, rt, o', ht, hfs, htr', hft, hrs⟩
    · have hV' := valid_tail hV
      have hFt := (htr M rs' o' hV').mp hF'
      refine ⟨hCeq.mp (hc.mpr ⟨M, rs', o', hFt, hV'⟩), ?_⟩
      rcases List.mem_cons.mp hm with h | h
      · exact Or.inl h
      · rcases hR.mp ⟨M, rs', o', hFt, hV', h⟩ with ⟨i, hi, hρ⟩ | ⟨i, t, hfa', ht, hρ⟩
        · refine Or.inr (Or.inl ⟨i, by rw [← hReq]; exact hi, ?_⟩)
          rw [← elementPlaces_eq, elementPlaces_take] at hρ
          exact take_get_some hρ
        · exact Or.inr (Or.inr ⟨i, t, by rw [← hFAeq]; exact hfa', take_get_some ht, hρ⟩)
    · have hjs' := hjs j t ht hfs
      have hfo : Late.ForceOut w t o' := by
        refine forceOut_of_forces hft (Decide.valid_sub hV fun x hx => ?_)
        rw [hrs]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
      have hfaj : foundAt (findPrefix A) fsT j = true := by
        refine (hfa j).mpr ⟨t, by rw [List.getElem?_take_of_lt hjs']; exact ht, ?_, ?_, o', hfo⟩
        · intro i' t' hi' ht'
          rw [Nat.add_comm 1 i']
          exact hfs i' t' hi' (take_get_some ht')
        · rw [Nat.add_comm 1 j]; exact htr'
      have hjm := foundAt_lt _ _ j hlenP hfaj
      refine ⟨fun ⟨_, h0⟩ => by rw [← hReq] at h0; omega, ?_⟩
      rw [hrs] at hm
      rcases List.mem_cons.mp hm with h | h
      · exact Or.inl h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
        have hij : i < j + 1 := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp at this; omega
        refine Or.inr (Or.inl ⟨i, by rw [← hReq]; omega, take_get_some hi⟩)
      · rw [forces_reads hft] at h
        exact Or.inr (Or.inr ⟨j, t, by rw [← hFAeq]; exact hfaj, ht, h⟩)
  · rintro ⟨hC, h⟩
    have hC' := hCeq.mpr hC
    have hlift : ∀ M rs o, Finds w.ctx M (.find l cond) Φ cond 1 (ts.take s) rs o → Valid w M rs →
        ∃ M' o', Late.AStep w M' ⟨Φ, .find l cond⟩ (⟨Φ, l⟩ :: rs) o' ∧ Valid w M' (⟨Φ, l⟩ :: rs) := by
      intro M rs o hF' hV
      exact find_run hpin hv hch ((htr M rs o hV).mpr hF') hV
    have hRs : findReads A F ≤ s := by
      rw [← hReq, ← hPl]; exact findReads_le _ _
    rcases h with h | ⟨i, hi, hρ⟩ | ⟨i, t, hfa', ht, hρ⟩
    · obtain ⟨M, rs, o, hF', hV⟩ := hc.mp hC'
      obtain ⟨M', o', hAS, hV'⟩ := hlift M rs o hF' hV
      exact ⟨M', _, o', hAS, hV', h ▸ List.mem_cons_self⟩
    · have his : i < s := by omega
      obtain ⟨M, rs, o, hF', hV, hm⟩ := hR.mpr (Or.inl ⟨i, by rw [hReq]; exact hi, by
        rw [← elementPlaces_eq, elementPlaces_take, List.getElem?_take_of_lt his]; exact hρ⟩)
      obtain ⟨M', o', hAS, hV'⟩ := hlift M rs o hF' hV
      exact ⟨M', _, o', hAS, hV', List.mem_cons_of_mem _ hm⟩
    · have him := foundAt_lt _ _ i hlen hfa'
      have his : i < s := by omega
      obtain ⟨M, rs, o, hF', hV, hm⟩ := hR.mpr (Or.inr ⟨i, t, by rw [hFAeq]; exact hfa', by
        rw [List.getElem?_take_of_lt his]; exact ht, hρ⟩)
      obtain ⟨M', o', hAS, hV'⟩ := hlift M rs o hF' hV
      exact ⟨M', _, o', hAS, hV', List.mem_cons_of_mem _ hm⟩

end Find

end AbsStep

end Lemma.Ir
