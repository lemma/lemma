module
public import Proofs.Query.RustWorldRulesDem

/-! Part C9b of goal 5, run 15: **the error of `elements` at `find` is demanded** (`findFin`).

`find_elements` (world.rs) stops on the list place of `find l c`, or, over a list the step may read
(`listsOf` of its record), on a place `conditions` finishes (`condFin`): the condition place of an
element up to the first that may not be `false`, or the place of a pending element whose condition
may be `true` (C9b run 15, the Rust recalls it only there). Each is a read of `Step.find`
(`Finds`) after the list and the conditions before it, which may be `false`, and for the element,
its own condition, which may be `true`: so each is demanded (`readIf_demands`). A list that may
change has a `present` source (`qWorld_fix`), so its record is `Top` and has no lists. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
  Lemma.Ir.Record Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QuerySearch

variable {w : World} {A : Annotations}

/-! ## The reads of `Step.find` -/

/-- The condition places of `find` (`elementPlaces`) are the `condPlace`s. -/
theorem elementPlaces_find_get {Φ : Ir.Frame} {l e : Expr} {ts : List Thunk} {j : Nat}
    (hj : j < ts.length) :
    (elementPlaces (.find l e) Φ ts e)[j]? = some (condPlace ⟨Φ, .find l e⟩ e ts[j] j) := by
  rw [Decide.elementPlaces_eq, Decide.condPlaces_get, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, condPlace, Option.some.injEq]
  rw [Nat.add_comm]

/-- **A condition place of `find` is a read of its step** after the list (an outcome `v` of the
world) and the conditions before it, which may be `false`. -/
theorem findCond_readIf {Φ : Ir.Frame} {l e : Expr} {v : Value} {ts : List Thunk}
    (hv : v.asList? = some ts) (hmv : MayOut w ⟨Φ, l⟩ (.val v)) {k : Nat} (hk : k < ts.length)
    (hpre : ∀ j (hj : j < k), MayOut w (condPlace ⟨Φ, .find l e⟩ e (ts[j]'(by omega)) j)
      (.val (.bool false))) :
    AStepReadIf w ⟨Φ, .find l e⟩ (condPlace ⟨Φ, .find l e⟩ e ts[k] k) := by
  intro _
  set πs := elementPlaces (.find l e) Φ ts e with hπs
  set π := condPlace ⟨Φ, .find l e⟩ e ts[k] k with hπdef
  have hnd : πs.Nodup := Decide.elementPlaces_nodup _ Φ ts e
  have hkπ : πs[k]? = some π := elementPlaces_find_get hk
  have hπl : π ≠ ⟨Φ, l⟩ := fun h =>
    Decide.not_mem_elementPlaces _ Φ ts e l (h ▸ List.mem_of_getElem? hkπ)
  have hπp : π ∉ πs.take k := not_mem_take_of_nodup hnd hkπ
  set M := findM Φ l v (πs.take k) (fun _ => none) (fun ρ => finalWitness w.ctx ρ) with hMdef
  have hMπ : M π = some (finalWitness w.ctx π) := by simp [M, findM, hπl, hπp]
  have htail : Finds w.ctx M (.find l e) Φ e (1 + k) (ts.drop k) [π] (finalWitness w.ctx π) := by
    rw [List.drop_eq_getElem_cons hk]
    have hπe : π = ⟨Φ.extend (.find l e) ts[k] (1 + k), e⟩ := by
      simp only [hπdef, condPlace, Nat.add_comm k 1]
    rw [hπe] at hMπ ⊢
    exact .other hMπ (finalWitness_noValue _ _)
  have hF := finds_false_prefix (c := w.ctx) (M := M) k ts 1 (fun j hj ρ hρ => by
      rw [← Decide.elementPlaces_eq] at hρ
      have hρl : ρ ≠ ⟨Φ, l⟩ := fun h => Decide.not_mem_elementPlaces _ Φ ts e l
        (h ▸ List.mem_of_getElem? hρ)
      have hm : ρ ∈ πs.take k := getElem?_mem_take hj hρ
      simp [M, findM, hρl, hm]) htail
  rw [← Decide.elementPlaces_eq] at hF
  have hs : Step w.ctx M ⟨Φ, .find l e⟩ (⟨Φ, l⟩ :: (πs.take k ++ [π])) (finalWitness w.ctx π) :=
    Step.find (by simp [M, findM]) hv hF
  have hlen : (πs.take k).length = k := by
    simp only [List.length_take]
    have := (List.getElem?_eq_some_iff.mp hkπ).1
    omega
  refine ⟨M, _, _, k + 1, hs, by simp [hlen], ?_⟩
  intro j hj r o' hr hM
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    simp only [M, findM, ↓reduceIte, Option.some.injEq] at hM
    exact hM ▸ hmv
  · simp only [List.getElem?_cons_succ] at hr
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)] at hr
    have hjt : j < ts.length := by omega
    rw [elementPlaces_find_get hjt, Option.some.injEq] at hr
    have hrl : r ≠ ⟨Φ, l⟩ := hr ▸ fun h => Decide.not_mem_elementPlaces _ Φ ts e l
      (h ▸ List.mem_of_getElem? (elementPlaces_find_get hjt))
    have hrp : r ∈ πs.take k := getElem?_mem_take (by omega) (hr ▸ elementPlaces_find_get hjt)
    simp only [M, findM, hrl, hrp, ↓reduceIte, Option.some.injEq] at hM
    rw [← hM, ← hr]
    exact hpre j (by omega)

/-- **The place of a pending element of `find` is a read of its step** after the list, the
conditions before it, which may be `false`, and its own, which may be `true`. -/
theorem findPend_readIf {Φ : Ir.Frame} {l e : Expr} {v : Value} {ts : List Thunk}
    (hv : v.asList? = some ts) (hmv : MayOut w ⟨Φ, l⟩ (.val v)) {k : Nat} (hk : k < ts.length)
    (hpre : ∀ j (hj : j < k), MayOut w (condPlace ⟨Φ, .find l e⟩ e (ts[j]'(by omega)) j)
      (.val (.bool false)))
    (hT : MayOut w (condPlace ⟨Φ, .find l e⟩ e ts[k] k) (.val (.bool true)))
    {e' : Expr} {Ψ : Ir.Frame} (htk : ts[k] = .pending e' Ψ) :
    AStepReadIf w ⟨Φ, .find l e⟩ ⟨Ψ, e'⟩ := by
  intro _
  set πs := elementPlaces (.find l e) Φ ts e with hπs
  set c := condPlace ⟨Φ, .find l e⟩ e ts[k] k with hcdef
  have hnd : πs.Nodup := Decide.elementPlaces_nodup _ Φ ts e
  have hkc : πs[k]? = some c := elementPlaces_find_get hk
  have hcl : c ≠ ⟨Φ, l⟩ := fun h =>
    Decide.not_mem_elementPlaces _ Φ ts e l (h ▸ List.mem_of_getElem? hkc)
  have hcp : c ∉ πs.take k := not_mem_take_of_nodup hnd hkc
  set M := findM Φ l v (πs.take k) (fun ρ => if ρ = c then some (.val (.bool true)) else none)
    (fun ρ => finalWitness w.ctx ρ) with hMdef
  have hMc : M c = some (.val (.bool true)) := by simp [M, findM, hcl, hcp]
  obtain ⟨oπ, hMπ⟩ := findM_some Φ l v (πs.take k)
    (fun ρ => if ρ = c then some (.val (.bool true)) else none) (fun ρ => finalWitness w.ctx ρ)
    ⟨Ψ, e'⟩
  have htail : Finds w.ctx M (.find l e) Φ e (1 + k) (ts.drop k) [c, ⟨Ψ, e'⟩] oπ := by
    rw [List.drop_eq_getElem_cons hk]
    have hce : c = ⟨Φ.extend (.find l e) ts[k] (1 + k), e⟩ := by
      simp only [hcdef, condPlace, Nat.add_comm k 1]
    rw [hce] at hMc ⊢
    rw [htk] at hMc ⊢
    exact .isTrue hMc (.pending hMπ)
  have hF := finds_false_prefix (c := w.ctx) (M := M) k ts 1 (fun j hj ρ hρ => by
      rw [← Decide.elementPlaces_eq] at hρ
      have hρl : ρ ≠ ⟨Φ, l⟩ := fun h => Decide.not_mem_elementPlaces _ Φ ts e l
        (h ▸ List.mem_of_getElem? hρ)
      have hm : ρ ∈ πs.take k := getElem?_mem_take hj hρ
      simp [M, findM, hρl, hm]) htail
  rw [← Decide.elementPlaces_eq] at hF
  have hs : Step w.ctx M ⟨Φ, .find l e⟩ (⟨Φ, l⟩ :: (πs.take k ++ [c, ⟨Ψ, e'⟩])) oπ :=
    Step.find (by simp [M, findM]) hv hF
  have hlen : (πs.take k).length = k := by
    simp only [List.length_take]
    have := (List.getElem?_eq_some_iff.mp hkc).1
    omega
  refine ⟨M, _, _, k + 2, hs, by simp [hlen], ?_⟩
  intro j hj r o' hr hM
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    simp only [M, findM, ↓reduceIte, Option.some.injEq] at hM
    exact hM ▸ hmv
  · simp only [List.getElem?_cons_succ] at hr
    by_cases hjk : j < k
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hjk] at hr
      have hjt : j < ts.length := by omega
      rw [elementPlaces_find_get hjt, Option.some.injEq] at hr
      have hrl : r ≠ ⟨Φ, l⟩ := hr ▸ fun h => Decide.not_mem_elementPlaces _ Φ ts e l
        (h ▸ List.mem_of_getElem? (elementPlaces_find_get hjt))
      have hrp : r ∈ πs.take k := getElem?_mem_take hjk (hr ▸ elementPlaces_find_get hjt)
      simp only [M, findM, hrl, hrp, ↓reduceIte, Option.some.injEq] at hM
      rw [← hM, ← hr]
      exact hpre j hjk
    · have hjk' : j = k := by omega
      subst hjk'
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self] at hr
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      rw [hMc, Option.some.injEq] at hM
      exact hM ▸ hT

/-! ## The conditions of the stopped prefix -/

/-- Every condition of the stopped prefix but its last may be `false`. -/
theorem findPrefix_mayFalse (rs : List ARep) {j : Nat} (hj : j + 1 < (findPrefix rs).length) :
    ∃ h : j < rs.length, rs[j].mayBool false = true := by
  have hl := AbsStep.findPrefix_length_le rs
  refine ⟨by omega, ?_⟩
  have hd := findPrefix_dropLast rs
  rw [List.all_eq_true] at hd
  have hmem : (findPrefix rs).dropLast[j]'(by simp; omega) ∈ (findPrefix rs).dropLast :=
    List.getElem_mem _
  have := hd _ hmem
  rw [List.getElem_dropLast] at this
  have hpf : findPrefix rs <+: rs := by
    rw [findPrefix_eq_take rs]; exact List.take_prefix _ _
  rw [hpf.getElem] at this
  exact this

variable {nodes : List ir.program.Node} {wid : Bool} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place} {T : List Key}

/-- A rep of the world that may be `b` gives the outcome `b`. -/
theorem recOf_mayBool (h : WorldRep nodes heap W w wid ps T) {ρ : Place} {b : Bool}
    (hb : (recOf nodes W heap ps ρ).rep.mayBool b = true) : MayOut w ρ (.val (.bool b)) := by
  rcases recOf_cases h ρ with h0 | hA
  · rw [h0] at hb
    cases b <;> simp [noRec, ARep.empty, ARep.mayBool] at hb
  · exact (Decide.rep_mayBool hA b).mp hb

/-- **A place `conditions` finishes over a list `find` may read is demanded.** -/
theorem condFin_demands (h : WorldRep nodes heap W w wid ps T)
    {Φ : Ir.Frame} {l e : Expr} (hπ : Reached w A ⟨Φ, .find l e⟩) (hch : ¬ w.Changes ⟨Φ, l⟩)
    {v : Value} (hmv : MayOut w ⟨Φ, l⟩ (.val v)) {σ : Place}
    (hσ : σ ∈ condFin (recOf nodes W heap ps) ⟨Φ, .find l e⟩ e (valEls v)) :
    Demands w ⟨Φ, .find l e⟩ σ := by
  set R := recOf nodes W heap ps
  set π : Place := ⟨Φ, .find l e⟩
  cases hvl : v.asList? with
  | none =>
    simp only [valEls, hvl, Option.getD_none] at hσ
    simp [condFin, condFinL, condFinP] at hσ
  | some ts =>
  have hts : valEls v = ts := by simp [valEls, hvl]
  rw [hts] at hσ
  unfold condFin at hσ
  obtain ⟨i, hi, him, hor⟩ := mem_condFinL_take.mp hσ
  have hpre : ∀ j (hj : j < i), MayOut w (condPlace π e (ts[j]'(by omega)) j)
      (.val (.bool false)) := by
    intro j hj
    obtain ⟨hjl, hjf⟩ := findPrefix_mayFalse (condReps R π e ts) (j := j) (by omega)
    apply recOf_mayBool h
    simpa [condReps] using hjf
  have hrd : ∀ σ', AStepReadIf w π σ' → Demands w π σ' := fun σ' hr =>
    readIf_demands hπ (listOp_notElement rfl) (body_hc rfl hch) hr
  rcases hor with rfl | ⟨hb, hp⟩
  · exact hrd _ (findCond_readIf hvl hmv hi hpre)
  · cases htk : ts[i] with
    | ready x => rw [htk] at hp; simp [pendingPlace] at hp
    | pending e' Ψ =>
      rw [htk] at hp
      simp only [pendingPlace, Option.some.injEq] at hp
      subst hp
      exact hrd _ (findPend_readIf hvl hmv hi hpre (recOf_mayBool h hb) htk)

/-- **The error of `find_elements` is demanded** (`findFin`): the list place, or a place of
`condFin` over a list of its record. -/
theorem findFin_demands (hW : QueryAStep.QWorld w A)
    (h : WorldRep nodes heap W w wid ps T) {π σ : Place} (hπ : Reached w A π)
    (hσ : σ ∈ findFin (recOf nodes W heap ps) π) : Demands w π σ := by
  obtain ⟨Φ, x⟩ := π
  unfold findFin at hσ
  split at hσ
  · next l c hk =>
    have hx : x = .find l c := by
      cases x <;> simp only [findKind, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rfl
    subst hx
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact listOf_demands hπ rfl
    · obtain ⟨v, hv, hσv⟩ := List.mem_flatMap.mp hσ
      rcases recOf_cases h ⟨Φ, l⟩ with h0 | hA
      · rw [h0] at hv; simp [noRec, ARep.empty, listsOf, AParts.empty] at hv
      have hnt : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => by
        rw [listsOf_eq_repLists, QueryLists.repLists_top hA hm] at hv
        cases hv
      have hch : ¬ w.Changes ⟨Φ, l⟩ := fun hc => hnt (QueryAStep.qWorld_fix hW _ hc)
      rw [listsOf_eq_repLists] at hv
      have hmv : MayOut w ⟨Φ, l⟩ (.val v) := ((QueryLists.mem_repLists hA hnt v).mp hv).2
      exact condFin_demands h hπ hch hmv hσv
  · simp at hσ

/-- **The error of `elements` is demanded** (`elements_R`, `elemsFin`): with the reads `rd`
demanded, every place of `elemsFin` is. -/
theorem elemsFin_demands (hW : QueryAStep.QWorld w A)
    (h : WorldRep nodes heap W w wid ps T)
    {π σ : Place} (hπ : Reached w A π) {rd : List Place} (hrd : ∀ ρ ∈ rd, Demands w π ρ)
    (hσ : σ ∈ elemsFin w (recOf nodes W heap ps) π rd) : Demands w π σ := by
  unfold elemsFin at hσ
  rcases List.mem_append.mp hσ with hσ | hσ
  · exact elementsErr_demands h hπ hrd hσ
  · exact findFin_demands hW h hπ hσ

end Lemma.Link.QueryWorld
