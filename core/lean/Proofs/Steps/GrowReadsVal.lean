module
public import Proofs.Steps.GrowSite
public import Proofs.Steps.GivenReadsRatio
public import Proofs.QuerySimStepStrict1
public import Proofs.ReadsSupExists
public import Proofs.Query.RoomCountReqObjs

/-! sl-run-16: the value a reading of a supplied value gives is the one `supVal` names
(`amountVal` for an amount), when the instances that its paths find are those of `instPath`
(`InstOk`, from `iOk_of_site`). -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Classical
open Lemma.Link.RoomCount (instPath amountVal suppliedVal supVal supVals)

/-- The instances `InstanceAt` finds at the paths of sites that the request makes are those of
`instPath`. -/
def InstOk (c : Ctx) (M : Memo) : Prop :=
  ∀ q j rs, InstanceAt c M q j rs → c.PathMade q → (∃ d, c.evidence.site q = some d) →
    instPath c q = some j

theorem instOk_of {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {es : List Entry}
    (hA : MemoOk c es) : InstOk c (Memo.ofEntries es) := by
  rintro q j rs hi hm ⟨d, hd⟩
  exact iOk_of_site hS hA ((Ctx.sitesRight c q d).mp hd) hm q [] j rs (by simp) hi

/-- The outcomes of the paths of an amount that are all values are the instances `instPath`
gives. -/
theorem pathsReadW_insts {c : Ctx} {M : Memo} (hI : InstOk c M) {w : Outcome}
    (hw : w.IsVal = false) {ks : List Key} {os : List Outcome} {rj : List Place}
    (h : PathsReadW c M w ks os rj) :
    (∀ k ∈ ks, ∃ d, c.evidence.site k = some d) → (∀ o ∈ os, o.IsVal = true) →
      List.Forall₂ (fun k o => ∃ j, o = .val (.inst j) ∧ instPath c k = some j) ks os := by
  induction h with
  | nil => intro _ _; exact .nil
  | @read q rest o os r rr hok hp hr ih =>
    intro hks hv
    refine .cons ?_ (ih (fun k hk => hks k (List.mem_cons_of_mem _ hk))
      (fun o ho => hv o (List.mem_cons_of_mem _ ho)))
    cases hp with
    | inst hi hm => exact ⟨_, rfl, hI _ _ _ hi hm (hks q List.mem_cons_self)⟩
    | missing =>
      have := hv _ List.mem_cons_self
      simp [Ctx.raise, Outcome.IsVal] at this
  | @wrong q rest os rr hw' hr ih =>
    intro _ hv
    have := hv _ List.mem_cons_self
    rw [hw] at this
    exact absurd this (by simp)

theorem insts_of_forall₂ {c : Ctx} :
    ∀ {fs : List (Key × Nat × Nat × Int)} {os : List Outcome},
      List.Forall₂ (fun k o => ∃ j, o = .val (.inst j) ∧ instPath c k = some j)
        (fs.map (·.1)) os →
      ∃ js : List Instance, os = js.map (fun j => .val (.inst j)) ∧
        List.Forall₂ (fun f j => instPath c f.1 = some j) fs js := by
  intro fs
  induction fs with
  | nil =>
    intro os h
    cases h
    exact ⟨[], rfl, .nil⟩
  | cons f fs ih =>
    intro os h
    cases h with
    | cons hj h =>
      obtain ⟨j, rfl, hj⟩ := hj
      obtain ⟨js, rfl, h2⟩ := ih h
      exact ⟨j :: js, rfl, .cons hj h2⟩

/-- The size places of instances that are all values. -/
theorem sizePlaces_insts {c : Ctx} :
    ∀ {fs : List (Key × Nat × Nat × Int)} {js : List Instance},
      List.Forall₂ (fun f j => instPath c f.1 = some j) fs js →
      sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) (js.map fun j => .val (.inst j)) =
        (js.zip fs).map fun p => ⟨p.1.sizeFrame, .sizeOf p.2.2.1 p.2.2.2.1⟩ := by
  intro fs js h
  induction h with
  | nil => simp [sizePlaces]
  | cons _ _ ih =>
    simp only [sizePlaces, List.map_cons, List.zip_cons_cons, List.filterMap_cons] at ih ⊢
    rw [ih]

/-- The values the memo gives at places. -/
theorem gets_vals_mapM {M : Memo} {α : Type} (P : α → Place) :
    ∀ (l : List α) (ws : List Value), Gets M (l.map P) (ws.map .val) →
      l.mapM (fun p => match M (P p) with
        | some (.val v) => some v
        | _ => none) = some ws := by
  intro l
  induction l with
  | nil =>
    intro ws h
    cases ws with
    | nil => rfl
    | cons _ _ => cases h
  | cons p l ih =>
    intro ws h
    cases ws with
    | nil => cases h
    | cons w ws =>
      cases h with
      | cons hm hr =>
        simp only [List.mapM_cons, hm, ih ws hr]
        rfl

/-- **The value of an amount whose reading is a value is `amountVal`.** -/
theorem amountVal_of_reads {c : Ctx} {M : Memo} (hI : InstOk c M) {Φ : Frame} {i : Instance}
    {l : Nat} {Tm : Ty} {M' : Meas} {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
    {os osS : List Outcome} {rj : List Place} {v : Value}
    (hs : Shape c i.definition l (.elem (.measure M')) (.amount n fs))
    (hj : PathsReadW c M (c.raise Φ (.shape Tm)) (fs.map (·.1)) os rj)
    (h : Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS)
    (ho : strict (os ++ osS) (fun vs => suppliedOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) n
        (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs) (vs.drop fs.length)) = some (.val v)) :
    amountVal c M n fs = some v := by
  obtain ⟨ws, hws, hf⟩ := QuerySimStepStrict.strict_val ho
  obtain ⟨ws1, ws2, rfl, hos, hosS⟩ := List.map_eq_append_iff.mp hws.symm
  have hks : ∀ k ∈ fs.map (·.1), ∃ d, c.evidence.site k = some d := by
    intro k hk
    obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hk
    cases hs with
    | amount _ _ hu _ =>
      obtain ⟨dd, -, hd, -⟩ := hu f hf'
      exact ⟨dd, hd⟩
  have hall : ∀ o ∈ os, o.IsVal = true := by
    intro o ho'
    rw [← hos] at ho'
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp ho'
    rfl
  obtain ⟨js, hjs, hF⟩ := insts_of_forall₂
    (pathsReadW_insts hI (by simp [Ctx.raise, Outcome.IsVal]) hj hks hall)
  have hlen1 : ws1.length = fs.length := by
    have h1 := congrArg List.length hos
    have h2 := pathsReadW_length hj
    simp only [List.length_map] at h1 h2
    omega
  have hsp := sizePlaces_insts hF
  rw [← hjs] at hsp
  rw [hsp, ← hosS] at h
  have hsz := gets_vals_mapM (fun p : Instance × (Key × Nat × Nat × Int) =>
    (⟨p.1.sizeFrame, .sizeOf p.2.2.1 p.2.2.2.1⟩ : Place)) (js.zip fs) ws2 (by simpa using h)
  have hjsm : (fs.mapM fun f => instPath c f.1) = some js :=
    List.mapM_eq_some_iff_forall₂.mpr hF
  have hd : (ws1 ++ ws2).drop fs.length = ws2 := by rw [← hlen1, List.drop_left]
  rw [hd] at hf
  have hsv := RoomCount.suppliedOut_val hf
  unfold amountVal
  rw [hjsm]
  simp only [Option.bind_some]
  erw [hsz]
  simpa only [Option.bind_some] using hsv

/-- A reading at an element type that gives a value reads no rows. -/
theorem reads_elem_not_rows {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm (.elem e) rv rs o) (hv : o.IsVal = true) : ∀ k, rv ≠ .rows k := by
  rintro k rfl
  cases h with
  | wrong _ => simp [Ctx.raise, Outcome.IsVal] at hv

mutual

/-- **The value of a reading that gives one is `supVal`.** -/
theorem supVal_of_reads {c : Ctx} {M : Memo} (hI : InstOk c M) {Φ : Frame} {i : Instance}
    {l : Nat} {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hr : ∀ k, rv ≠ .rows k) {v : Value}
    (ho : o = .val v) : supVal c M rv = some v := by
  cases h with
  | wrong _ => simp [Ctx.raise] at ho
  | bool => cases ho; rfl
  | num _ => cases ho; rfl
  | text _ => cases ho; rfl
  | amount hs hj hg hst =>
    subst ho
    exact amountVal_of_reads hI hs hj hg hst
  | @ratio n u o' hs hst =>
    subst ho
    rw [gvr_mul_nums] at hst
    by_cases hfit : Fits (n * u.size)
    · simp only [hfit, ↓reduceIte, Option.map_some, Option.some.injEq] at hst
      have hop : Op.apply c.δ .mul [.num n, .num u.size] = some (.ok (.num (n * u.size))) := by
        unfold Op.apply
        simp [view, exact, make, hfit]
      simp only [supVal, hop]
      cases hst
      rfl
    · simp [hfit, Ctx.raise] at hst
  | @range r a b ra rb oa ob o' hs ha hb hst =>
    subst ho
    obtain ⟨vs, hvs, hro⟩ := QuerySimStepStrict.strict_val hst
    obtain ⟨va, vb, rfl⟩ : ∃ va vb, vs = [va, vb] := by
      have := congrArg List.length hvs
      simp only [List.length_cons, List.length_nil, List.length_map] at this
      match vs, this with
      | [va, vb], _ => exact ⟨va, vb, rfl⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
    obtain ⟨rfl, rfl⟩ := hvs
    have h1 := supVal_of_reads hI ha (reads_elem_not_rows ha rfl) rfl
    have h2 := supVal_of_reads hI hb (reads_elem_not_rows hb rfl) rfl
    simp only [rangeOut, Option.some.injEq, Outcome.val.injEq] at hro
    subst hro
    simp [supVal, h1, h2]
  | @list e items rs' os o' hs hi hst =>
    subst ho
    obtain ⟨vs, hvs, hl⟩ := QuerySimStepStrict.strict_val hst
    simp only [Option.some.injEq, Outcome.val.injEq] at hl
    subst hl
    have := supVals_of_items hI hi hvs
    simp [supVal, this]
  | rowsInst _ => exact absurd rfl (hr _)
  | rowsRow => exact absurd rfl (hr _)

/-- The values of the items of a list that all give one are `supVals`. -/
theorem supVals_of_items {c : Ctx} {M : Memo} (hI : InstOk c M) {Φ : Frame} {i : Instance}
    {l : Nat} {Tm : Ty} {e : Elem} {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e items rs os) {vs : List Value}
    (hv : os = vs.map .val) : supVals c M items = some vs := by
  cases h with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hv
  | cons h1 hr =>
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have e1 := supVal_of_reads hI h1 (reads_elem_not_rows h1 rfl) rfl
      have e2 := supVals_of_items hI hr rfl
      simp [supVals, e1, e2]

end

end Lemma.Link
