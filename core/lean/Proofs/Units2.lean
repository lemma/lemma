module

public import Proofs.Units

/-! Theorem 6, units (`CORE.md` 12): the amounts that evaluation combines are of one measure, and the
sizes of supplied amounts are read. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem amountsOfTheirMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    AmountsOfTheirMeasure c A L es := by
  intro hS hL e he
  obtain ⟨d, Γ, a, ns, hocc, hF, hT⟩ := typeSoundness c A L es hS hL e he
  refine ⟨d, Γ, a, ns, hocc, hF, fun M ht v hv => ?_⟩
  have h := hT _ ht
  rw [hv] at h
  cases h with
  | scalar h =>
    cases v <;> simp only [Value.OfElem] at h
    case amt q m => exact ⟨q, by rw [h.1]⟩


theorem suppliedOut_val {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value}
    (h : suppliedOut c Φ names n exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM numOf = some qs ∧ qs.length = names.length ∧ (∀ q ∈ qs, 0 < q) ∧
      ∃ p, suppliedProduct n (qs.zip exps) = .ok p ∧
        v = .amt p (if exps = [] then .ratio else .dimension dim) := by
  unfold suppliedOut at h
  obtain ⟨qs, hq, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    refine ⟨qs, hq, hc.1, hc.2, ?_⟩
    cases hp : suppliedProduct n (qs.zip exps) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq, Outcome.val.injEq] at h
      exact ⟨p, rfl, h.symm⟩
    | error e => simp [hp, Ctx.raise] at h
  · simp [hc] at h

theorem Forces.lift {M M' : Memo} (hs : ∀ π o, M π = some o → M' π = some o) {t : Thunk}
    {rs : List Place} {o : Outcome} (h : Forces M t rs o) : Forces M' t rs o := by
  cases h with
  | ready => exact Forces.ready
  | pending h => exact Forces.pending (hs _ _ h)

theorem InstanceAt.lift {c : Ctx} {M M' : Memo} (hs : ∀ π o, M π = some o → M' π = some o)
    {q : Key} {i : Instance} {rs : List Place} (h : InstanceAt c M q i rs) :
    InstanceAt c M' q i rs := by
  induction h with
  | root hq => exact InstanceAt.root hq
  | app hi he hm hp hq ih => exact InstanceAt.app ih he (hs _ _ hm) hp hq
  | row hi hD hmm hm ht hf hp hq ih =>
    exact InstanceAt.row ih hD hmm (hs _ _ hm) ht (hf.lift hs) hp hq

theorem pathsReadW_length {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c M w ks os rs) : os.length = ks.length := by
  induction h with
  | nil => rfl
  | read _ _ _ ih => simp [ih]
  | wrong _ _ ih => simp [ih]

/-- The sizes that a supplied amount reads: the units are in the instances that its paths name. -/
theorem supplied_sizes_aux (c : Ctx) (M : Memo) (w : Outcome) (hw : ∀ v, w ≠ .val v) :
    ∀ (fs : List (Key × Nat × Nat × Int)) (os osS : List Outcome) (rj : List Place)
      (vo vS : List Value) (qs : List ℚ),
    PathsReadW c M w (fs.map (·.1)) os rj →
    Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS →
    os = vo.map Outcome.val → osS = vS.map Outcome.val → vS.mapM numOf = some qs →
    qs.length = fs.length →
    ∀ p ∈ fs.zip qs, ∃ (j : Instance) (rs : List Place) (x : Value),
      InstanceAt c M p.1.1 j rs ∧ M ⟨j.sizeFrame, .sizeOf p.1.2.1 p.1.2.2.1⟩ = some (.val x) ∧
        numOf x = some p.2 := by
  intro fs
  induction fs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ p hp; simp at hp
  | cons f fs' ih =>
    intro os osS rj vo vS qs hj hs ho hos hq hl p hp
    simp only [List.map_cons] at hj
    cases hj with
    | wrong hw' hr =>
      cases vo with
      | nil => simp at ho
      | cons x vo' =>
        simp only [List.map_cons, List.cons.injEq] at ho
        exact absurd ho.1 (hw x)
    | @read q rest o os' r rr hok h1 hr =>
    cases vo with
    | nil => simp at ho
    | cons x vo' =>
    simp only [List.map_cons, List.cons.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    cases h1 with
    | inst hi hm =>
      simp only [List.map_cons, sizePlaces, List.zip_cons_cons, List.filterMap_cons] at hs
      cases hs with
      | @cons π2 ps2 o1 osS' h2 hr2 =>
      cases vS with
      | nil => simp at hos
      | cons w' vS' =>
      simp only [List.map_cons, List.cons.injEq] at hos
      obtain ⟨rfl, rfl⟩ := hos
      simp only [List.mapM_cons, Option.bind_eq_bind] at hq
      obtain ⟨q0, hq0, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨qs', hqs', hq⟩ := Option.bind_eq_some_iff.mp hq
      simp only [Option.pure_def, Option.some.injEq] at hq
      subst hq
      simp only [List.length_cons, add_left_inj] at hl
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨_, _, w', hi, h2, hq0⟩
      · exact ih _ _ _ vo' vS' qs' hr hr2 rfl rfl hqs' hl p hp


theorem amount_sizes {c : Ctx} {es : List Entry} (hA : IsAnswer c es) {M : Memo}
    (hs : ∀ π o, M π = some o → Memo.ofEntries es π = some o) {Φ : Frame} {Tm : Ty} {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)} {os osS : List Outcome} {rj : List Place} {v : Value}
    (hj : PathsReadW c M (c.raise Φ (.shape Tm)) (fs.map (·.1)) os rj)
    (hg : Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS)
    (ho : strict (os ++ osS) (fun vs => suppliedOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) n
        (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs) (vs.drop fs.length)) = some (.val v)) :
    ∃ qs, SuppliedSizesRead c es fs qs ∧
      ∃ p, suppliedProduct n (qs.zip (fs.map fun f => f.2.2.2)) = .ok p ∧
        v = .amt p (if fs = [] then .ratio else .dimension (c.prog.factorsDim fs)) := by
  rcases FPrim.strict_cases ho with ⟨S, hS, h⟩ | ⟨vs, hvs, hf⟩
  · cases h
  · obtain ⟨vo, vS, hvo, hvS, rfl⟩ := mapM_value_append hvs
    have hlen : vo.length = fs.length := by
      have h1 := ListKeysProof.mapM_length_some hvo
      have h2 := pathsReadW_length hj
      simp only [List.length_map] at h2
      omega
    rw [List.drop_left' hlen] at hf
    obtain ⟨qs, hq, hql, hpos, p, hp, hv⟩ := suppliedOut_val hf
    have hos := ListKeysProof.mapM_value_eq hvo
    have hosS := ListKeysProof.mapM_value_eq hvS
    simp only [List.length_map] at hql
    have hw : ∀ x, c.raise Φ (.shape Tm) ≠ .val x := by
      intro x h
      simp [Ctx.raise] at h
    refine ⟨qs, ⟨hql, hpos, ?_⟩, p, hp, ?_⟩
    · intro pr hpr
      obtain ⟨j, rs, w, h1, h2, h3⟩ :=
        supplied_sizes_aux c M _ hw fs os osS rj vo vS qs hj hg hos hosS hq hql pr hpr
      obtain ⟨D, sz, hD, hsz, hm⟩ := sizeOf_val hA (hs _ _ h2)
      exact ⟨j, rs, D, sz, w, h1.lift hs, hD, hsz, hm, h3⟩
    · simpa using hv

/-- A supplied amount that is a value reads the sizes of its units. -/
theorem suppliedAmounts (c : Ctx) (es : List Entry) (hA : IsAnswer c es) : SuppliedAmounts c es := by
  intro e he Φ l fb n fs q m hpl hb hr hout
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hst := hA.2 i e hi
  generalize e.reads = rd at hst
  rw [hpl, hout] at hst
  have hsub : ∀ π o, Memo.ofEntries (es.take i) π = some o → Memo.ofEntries es π = some o :=
    fun _ _ h => Memo.ofEntries_prefix h
  cases hst with
  | givenBound hb' _ => rw [hb] at hb'; cases hb'
  | @givenSupplied _ _ _ D mem rv' rr o' hb' hD hm hr' h =>
    rw [hr] at hr'
    cases hr'
    generalize mem.ty = T at h
    cases h with
    | amount hs hj hg ho =>
      obtain ⟨qs, hsr, p, hp, hv⟩ := amount_sizes hA hsub hj hg ho
      simp only [Value.amt.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨qs, hsr, hp, rfl⟩
  | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'


mutual

/-- Every amount that a supplied value holds, when it is read as a value, reads the sizes of its
units. -/
theorem ReadsSup.sizes {c : Ctx} {es : List Entry} (hA : IsAnswer c es) {M : Memo}
    (hs : ∀ π o, M π = some o → Memo.ofEntries es π = some o) {Φ : Frame} {i : Instance}
    {l : Nat} {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome} {v : Value}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hv : o = .val v) :
    ∀ n fs, rv.HasAmount n fs → ∃ qs, SuppliedSizesRead c es fs qs ∧
      ∃ p, suppliedProduct n (qs.zip (fs.map fun f => f.2.2.2)) = .ok p := by
  intro n fs hh
  cases h with
  | wrong hn => simp [Ctx.raise] at hv
  | bool => cases hh
  | num hf => cases hh
  | text hs' => cases hh
  | amount hs' hj hg ho =>
    cases hh
    subst hv
    obtain ⟨qs, hsr, p, hp, -⟩ := amount_sizes hA hs hj hg ho
    exact ⟨qs, hsr, p, hp⟩
  | ratio hs' ho => cases hh
  | range hs' ha hb ho =>
    subst hv
    rcases FPrim.strict_cases ho with ⟨S, hS, h⟩ | ⟨vs, hvs, hf⟩
    · cases h
    · obtain ⟨va, vb, rfl, rfl, -⟩ := mapM_value_two hvs
      cases hh with
      | low h1 => exact ha.sizes hA hs rfl n fs h1
      | high h1 => exact hb.sizes hA hs rfl n fs h1
  | list hs' hi ho =>
    subst hv
    rcases FPrim.strict_cases ho with ⟨S, hS, h⟩ | ⟨vs, hvs, hf⟩
    · cases h
    · have hos := ListKeysProof.mapM_value_eq hvs
      cases hh with
      | item hx h1 => exact hi.sizes hA hs (fun o' ho' => by
          rw [hos] at ho'
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp ho'
          exact ⟨x, rfl⟩) _ hx n fs h1
  | rowsInst hS => cases hh
  | rowsRow => cases hh

theorem ReadsItems.sizes {c : Ctx} {es : List Entry} (hA : IsAnswer c es) {M : Memo}
    (hs : ∀ π o, M π = some o → Memo.ofEntries es π = some o) {Φ : Frame} {i : Instance}
    {l : Nat} {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) (hv : ∀ o ∈ os, ∃ v, o = .val v) :
    ∀ x ∈ xs, ∀ n fs, x.HasAmount n fs → ∃ qs, SuppliedSizesRead c es fs qs ∧
      ∃ p, suppliedProduct n (qs.zip (fs.map fun f => f.2.2.2)) = .ok p := by
  intro x hx n fs hh
  cases h with
  | nil => simp at hx
  | cons h1 hr =>
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨v, hv1⟩ := hv _ (List.mem_cons_self ..)
      exact h1.sizes hA hs hv1 n fs hh
    · exact hr.sizes hA hs (fun o ho => hv o (List.mem_cons_of_mem _ ho)) x hx n fs hh

end

/-- Every amount that a supplied value holds, when the value is read, reads the sizes of its units. -/
theorem suppliedSizes (c : Ctx) (es : List Entry) (hA : IsAnswer c es) : SuppliedSizes c es := by
  intro e he Φ l fb rv v hpl hb hr hout n fs hh
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hst := hA.2 i e hi
  generalize e.reads = rd at hst
  rw [hpl, hout] at hst
  have hsub : ∀ π o, Memo.ofEntries (es.take i) π = some o → Memo.ofEntries es π = some o :=
    fun _ _ h => Memo.ofEntries_prefix h
  cases hst with
  | givenBound hb' _ => rw [hb] at hb'; cases hb'
  | @givenSupplied _ _ _ D mem rv' rr o' hb' hD hm hr' h =>
    rw [hr] at hr'
    cases hr'
    exact h.sizes hA hsub rfl n fs hh
  | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'


/-! ## The measures of the amounts of a typed outcome -/

/-- The measure that the values of an element type can be amounts of, if there is one. -/
def RangeOf.meas? : RangeOf → Option Meas
  | .number => none
  | .measure m => some m

def Elem.meas? : Elem → Option Meas
  | .measure m => some m
  | .range r => r.meas?
  | _ => none

theorem RangeOf.elem_meas? (r : RangeOf) : r.elem.meas? = r.meas? := by
  cases r <;> rfl

/-- The amounts that a value of an element type holds are of its measure. -/
theorem Value.OfElem.measures {v : Value} {E : Elem} (h : v.OfElem E) :
    ∀ m ∈ v.measures, E.meas? = some m := by
  intro m hm
  cases v with
  | amt q m0 =>
    cases E <;> simp only [Value.OfElem] at h
    case measure m' =>
      simp only [Value.measures, List.mem_singleton] at hm
      subst hm
      rw [h.1]
      rfl
  | range lo hi =>
    cases E <;> simp only [Value.OfElem] at h
    case range r =>
      cases lo <;> cases hi <;> simp only [Value.measures, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      case amt.amt q0 m0 q1 m1 =>
        obtain ⟨h1, h2, -⟩ := h
        show r.meas? = some m
        rw [← r.elem_meas?]
        cases r with
        | number => exact h1.elim
        | measure mm =>
          simp only [RangeOf.elem, Value.OfElem] at h1 h2
          rcases hm with rfl | rfl
          · rw [h1.1]; rfl
          · rw [h2.1]; rfl
  | _ => simp [Value.measures] at hm

theorem OutcomeTy.measures {P : Program} {A : Annotations} {Φ : Frame} {E : Elem} {n : Nat}
    {o : Outcome} (h : OutcomeTy P A Φ (.elem E) n o) : ∀ m ∈ o.measures, E.meas? = some m := by
  intro m hm
  cases o with
  | violation S hS => simp [Outcome.measures] at hm
  | val v =>
    simp only [OutcomeTy] at h
    cases h with
    | scalar h => exact h.measures m hm
    | inst => simp [Outcome.measures, Value.measures] at hm
    | row => simp [Outcome.measures, Value.measures] at hm

theorem OutcomeTy.list_measures {P : Program} {A : Annotations} {Φ : Frame} {E : Elem} {n : Nat}
    {o : Outcome} (h : OutcomeTy P A Φ (.list E) n o) : o.measures = [] := by
  cases o with
  | violation S hS => rfl
  | val v =>
    simp only [OutcomeTy] at h
    cases h <;> rfl

theorem KeyPartOk.measures {v : Value} {kp : KeyPart} (h : KeyPartOk v kp) :
    ∀ m ∈ v.measures, kp.elem.meas? = some m := by
  intro m hm
  cases kp with
  | plain h' => exact Value.OfElem.measures h m hm
  | range h' =>
    cases h' with
    | boolean => exact h.elim
    | text => exact h.elim
    | number =>
      have := Value.OfElem.measures h m hm
      simp [Elem.meas?, RangeOf.meas?] at this
    | measure m' =>
      have := Value.OfElem.measures h m hm
      simpa [Elem.meas?, RangeOf.meas?, KeyPart.elem, Part.elem] using this

theorem ReadsOfOneMeasure.of_meas {es : List Entry} {ps : List Place} (k : Option Meas)
    (h : ∀ p ∈ ps, ∀ o, Memo.ofEntries es p = some o → ∀ m ∈ o.measures, k = some m) :
    ReadsOfOneMeasure es ps := by
  intro p hp q hq o o' ho ho' m hm m' hm'
  have h1 := h p hp o ho m hm
  have h2 := h q hq o' ho' m' hm'
  rw [h1] at h2
  exact Option.some.inj h2


/-! ## The amounts that the operators of one measure combine -/

theorem soundIn_answer {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hL : SweepLaw c (c.prog.bound A L.rows) es) :
    SoundIn c A (Memo.ofEntries es) := by
  have := soundIn_take infra families hS hL.1 es.length
  rwa [List.take_length] at this

/-- The parts of an occurrence that holds no binder are occurrences in its scope. -/
theorem occ_parts {c : Ctx} {A : Annotations} {L : Limits} {d : Nat} {Γ : Scope} {ns : List Nat}
    {x : Expr} {a : Ann} (hS : Setup c A L) (hocc : Occ c.prog A d Γ ns x a)
    (hn : x.bodyOp? = none) (hg : ¬ x.IsGiven) :
    ∀ p ∈ x.parts, ∃ pa, Occ c.prog A d Γ ns p pa := by
  intro p hp
  obtain ⟨F, b, hlong⟩ := infra.occLong c A L d Γ ns x a hS hocc
  cases hlong with
  | node hl _ _ =>
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    have hk' : k < a.parts.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨a.parts[k], Occ.part hocc ?_ hn hg⟩
    exact List.mem_iff_getElem?.mpr ⟨k, by simp [List.getElem?_zip_eq_some, hk, hk']⟩

/-- The rule of an entry whose place has the expression `x`. -/
theorem entry_step {c : Ctx} {es : List Entry} (hA : IsAnswer c es) {e : Entry} (he : e ∈ es)
    {x : Expr} (hx : e.place.expr = x) :
    ∃ i, Step c (Memo.ofEntries (es.take i)) ⟨e.place.frame, x⟩ e.reads e.outcome ∧
      ∀ π o, Memo.ofEntries (es.take i) π = some o → Memo.ofEntries es π = some o := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  refine ⟨i, ?_, fun _ _ h => Memo.ofEntries_prefix h⟩
  have hst := hA.2 i e hi
  have hpl : e.place = ⟨e.place.frame, x⟩ := by rw [← hx]
  rw [hpl] at hst
  exact hst

theorem rangesOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    RangesOfOneMeasure c A L es := by
  intro hS hL e he lo hi hex
  have hsnd := soundIn_answer hS hL
  obtain ⟨d, Γ, a, ns, hocc, hF, -⟩ := typeSoundness c A L es hS hL e he
  obtain ⟨T, hT⟩ := infra.occTyped c A L d Γ ns _ a hS hocc (by rw [hex]; simp [Expr.IsSizeOf])
  obtain ⟨T', -, hP⟩ := hT.principal
  rw [hex] at hP
  obtain ⟨r, hlo, hhi⟩ : ∃ r : RangeOf, Typed c.prog Γ lo (.elem r.elem) ∧
      Typed c.prog Γ hi (.elem r.elem) := by
    cases hP; exact ⟨_, by assumption, by assumption⟩
  obtain ⟨i, hst, -⟩ := entry_step hL.1 he hex
  generalize e.reads = rd at hst ⊢
  generalize e.outcome = oc at hst
  cases hst with
  | range h ho =>
  have hoccs := occ_parts hS hocc (by rw [hex]; rfl) (by rw [hex]; simp [Expr.IsGiven])
  refine ReadsOfOneMeasure.of_meas r.meas? ?_
  intro p hp o hpo
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨pa, hpa⟩ := hoccs lo (by rw [hex]; simp [Expr.parts])
    have := hsnd _ o hpo d Γ pa ns _ hF hpa hlo
    intro m hm
    rw [← r.elem_meas?]
    exact this.measures m hm
  · obtain rfl : p = ⟨e.place.frame, hi⟩ := List.mem_singleton.mp hp
    obtain ⟨pa, hpa⟩ := hoccs hi (by rw [hex]; simp [Expr.parts])
    have := hsnd _ o hpo d Γ pa ns _ hF hpa hhi
    intro m hm
    rw [← r.elem_meas?]
    exact this.measures m hm

theorem membersOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    MembersOfOneMeasure c A L es := by
  intro hS hL e he x r hex
  have hsnd := soundIn_answer hS hL
  obtain ⟨d, Γ, a, ns, hocc, hF, -⟩ := typeSoundness c A L es hS hL e he
  obtain ⟨T, hT⟩ := infra.occTyped c A L d Γ ns _ a hS hocc (by rw [hex]; simp [Expr.IsSizeOf])
  obtain ⟨T', -, hP⟩ := hT.principal
  rw [hex] at hP
  obtain ⟨rr, hx, hr⟩ : ∃ rr : RangeOf, Typed c.prog Γ x (.elem rr.elem) ∧
      Typed c.prog Γ r (.elem (.range rr)) := by
    cases hP; exact ⟨_, by assumption, by assumption⟩
  obtain ⟨i, hst, -⟩ := entry_step hL.1 he hex
  generalize e.reads = rd at hst ⊢
  generalize e.outcome = oc at hst
  cases hst with
  | member h ho =>
  have hoccs := occ_parts hS hocc (by rw [hex]; rfl) (by rw [hex]; simp [Expr.IsGiven])
  refine ReadsOfOneMeasure.of_meas rr.meas? ?_
  intro p hp o hpo
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨pa, hpa⟩ := hoccs x (by rw [hex]; simp [Expr.parts])
    have := hsnd _ o hpo d Γ pa ns _ hF hpa hx
    intro m hm
    rw [← rr.elem_meas?]
    exact this.measures m hm
  · obtain rfl : p = ⟨e.place.frame, r⟩ := List.mem_singleton.mp hp
    obtain ⟨pa, hpa⟩ := hoccs r (by rw [hex]; simp [Expr.parts])
    have := hsnd _ o hpo d Γ pa ns _ hF hpa hr
    intro m hm
    exact this.measures m hm


theorem bodyOp_parts {x l b : Expr} (h : x.bodyOp? = some (l, b)) : x.parts = [l, b] := by
  cases x <;> simp_all [Expr.bodyOp?, Expr.parts]

/-- The amounts that the body of an operator holds, for each element of its operand, are of the
measure of the type of the body. -/
theorem iter_meas {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hL : SweepLaw c (c.prog.bound A L.rows) es) {e : Entry} (he : e ∈ es) {l b : Expr}
    (hbo : e.place.expr.bodyOp? = some (l, b)) (Q : Elem → Prop)
    (hty : ∀ (Γ : Scope) (T : Ty), Typed c.prog Γ e.place.expr T →
      ∃ E K, Q K ∧ Typed c.prog Γ l (.list E) ∧ Typed c.prog (Γ.push (.elem E)) b (.elem K))
    (hshape : ∀ p ∈ e.reads, p = ⟨e.place.frame, l⟩ ∨
      ∃ (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
        Memo.ofEntries es ⟨e.place.frame, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ t ∈ ts ∧
        p = ⟨e.place.frame.extend e.place.expr t j, b⟩) :
    ∃ K, Q K ∧ ∀ p ∈ e.reads, ∀ o, Memo.ofEntries es p = some o → ∀ m ∈ o.measures,
      K.meas? = some m := by
  have hsnd := soundIn_answer hS hL
  obtain ⟨d, Γ, a, ns, hocc, hF, -⟩ := typeSoundness c A L es hS hL e he
  obtain ⟨T, hT⟩ := infra.occTyped c A L d Γ ns _ a hS hocc (by
    cases hx : e.place.expr <;> simp_all [Expr.IsSizeOf, Expr.bodyOp?])
  obtain ⟨E, K, hQ, hl, hb⟩ := hty Γ T hT
  refine ⟨K, hQ, ?_⟩
  obtain ⟨F, bb, hlong⟩ := infra.occLong c A L d Γ ns _ a hS hocc
  have hp2 : a.parts.length = 2 := by
    cases hlong with
    | node hl' _ _ => rw [hl', bodyOp_parts hbo]; rfl
  obtain ⟨al, ab, hp⟩ := List.length_eq_two.mp hp2
  have occL := Occ.operand hocc hbo hp
  have occB := Occ.body hocc hbo hp hl hb
  intro p hp' o hpo m hm
  rcases hshape p hp' with rfl | ⟨v, ts, t, j, hv, hva, ht, rfl⟩
  · have := (hsnd _ o hpo d Γ al ns _ hF occL hl).list_measures
    rw [this] at hm
    cases hm
  · have hvTy := hsnd _ _ hv d Γ al ns _ hF occL hl
    simp only [OutcomeTy] at hvTy
    obtain ⟨u, hu, -, h⟩ := hvTy.asList
    rw [hva] at hu
    cases hu
    have hw : Ty.WF c.prog Γ.definition (.list E) := by
      refine infra.typedWF c A L Γ l _ hS ?_ hl
      cases hF with
      | mk hw _ _ _ _ _ => exact hw
    have hF' := infra.frameExtend c.prog A e.place.frame Γ ns e.place.expr t (.elem E) 0 j hF
      (h t ht) hw
    exact (hsnd _ o hpo d _ ab _ _ hF' occB hb).measures m hm

theorem sumsOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    SumsOfOneMeasure c A L es := by
  intro hS hL e he l b ty hex
  obtain ⟨i, hst, hsub⟩ := entry_step hL.1 he hex
  have hbo : e.place.expr.bodyOp? = some (l, b) := by rw [hex]; rfl
  have hty : ∀ (Γ : Scope) (T : Ty), Typed c.prog Γ e.place.expr T →
      ∃ E K, K = ty ∧ Typed c.prog Γ l (.list E) ∧ Typed c.prog (Γ.push (.elem E)) b (.elem K) := by
    intro Γ T hT
    obtain ⟨T', -, hP⟩ := hT.principal
    rw [hex] at hP
    cases hP
    exact ⟨_, _, rfl, by assumption, by assumption⟩
  have hshape : ∀ p ∈ e.reads, p = ⟨e.place.frame, l⟩ ∨
      ∃ (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
        Memo.ofEntries es ⟨e.place.frame, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ t ∈ ts ∧
        p = ⟨e.place.frame.extend e.place.expr t j, b⟩ := by
    generalize e.reads = rd at hst ⊢
    generalize e.outcome = oc at hst
    cases hst with
    | sum hl hv h ho =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl rfl
      · right
        unfold elementPlaces at hp
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
        exact ⟨_, _, _, j + 1, hsub _ _ hl, hv, List.getElem_mem hj, by rw [hex]⟩
    | sumNone hl hn =>
      intro p hp
      exact Or.inl (List.mem_singleton.mp hp)
  obtain ⟨K, rfl, hm⟩ := iter_meas hS hL he hbo (fun K => K = ty) hty hshape
  refine ⟨ReadsOfOneMeasure.of_meas K.meas? hm, ?_⟩
  intro m hty' p hp o hpo m' hm'
  have := hm p hp o hpo m' hm'
  rw [hty'] at this
  exact (Option.some.inj this).symm

theorem sortsOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    SortsOfOneMeasure c A L es := by
  intro hS hL e he l k dir hex
  obtain ⟨i, hst, hsub⟩ := entry_step hL.1 he hex
  have hbo : e.place.expr.bodyOp? = some (l, k) := by rw [hex]; rfl
  have hty : ∀ (Γ : Scope) (T : Ty), Typed c.prog Γ e.place.expr T →
      ∃ E K, True ∧ Typed c.prog Γ l (.list E) ∧ Typed c.prog (Γ.push (.elem E)) k (.elem K) := by
    intro Γ T hT
    obtain ⟨T', -, hP⟩ := hT.principal
    rw [hex] at hP
    cases hP
    exact ⟨_, _, trivial, by assumption, by assumption⟩
  have hshape : ∀ p ∈ e.reads, p = ⟨e.place.frame, l⟩ ∨
      ∃ (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
        Memo.ofEntries es ⟨e.place.frame, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ t ∈ ts ∧
        p = ⟨e.place.frame.extend e.place.expr t j, k⟩ := by
    generalize e.reads = rd at hst ⊢
    generalize e.outcome = oc at hst
    cases hst with
    | sort hl hv h ho =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl rfl
      · right
        unfold elementPlaces at hp
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
        exact ⟨_, _, _, j + 1, hsub _ _ hl, hv, List.getElem_mem hj, by rw [hex]⟩
    | sortNone hl hn =>
      intro p hp
      exact Or.inl (List.mem_singleton.mp hp)
  obtain ⟨K, -, hm⟩ := iter_meas hS hL he hbo (fun _ => True) hty hshape
  exact ReadsOfOneMeasure.of_meas K.meas? hm


theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {i : Nat} {a : α} (ha : as[i]? = some a) :
    ∃ b, bs[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, hr⟩
    | succ i => exact ih ha

theorem lookupsOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    LookupsOfOneMeasure c A L es := by
  intro hS hL e he t ks hex rows hrows r hr i part k hpart hk o ho m hm m' hm'
  have hsnd := soundIn_answer hS hL
  obtain ⟨d, Γ, a, ns, hocc, hF, -⟩ := typeSoundness c A L es hS hL e he
  obtain ⟨T, hT⟩ := infra.occTyped c A L d Γ ns _ a hS hocc (by rw [hex]; simp [Expr.IsSizeOf])
  obtain ⟨T', -, hP⟩ := hT.principal
  rw [hex] at hP
  obtain ⟨s, ps, ht, hlen, hks⟩ : ∃ (s : Finset Nat) (ps : List KeyPart),
      Typed c.prog Γ t (.keyed s ps) ∧ ks.length = ps.length ∧
      ∀ p ∈ ks.zip ps, Typed c.prog Γ p.1 (.elem p.2.elem) := by
    cases hP; exact ⟨_, _, by assumption, by assumption, by assumption⟩
  have hoccs := occ_parts hS hocc (by rw [hex]; rfl) (by rw [hex]; simp [Expr.IsGiven])
  obtain ⟨ta, hta⟩ := hoccs t (by rw [hex]; simp [Expr.parts])
  obtain ⟨ka, hka⟩ := hoccs k (by rw [hex]; simp [Expr.parts]; exact Or.inr (List.mem_of_getElem? hk))
  have hvt := hsnd _ _ hrows d Γ ta ns _ hF hta ht
  simp only [OutcomeTy] at hvt
  cases hvt with
  | keyed hl hd ho' hi hs hkk =>
    obtain ⟨kp, hkp, hok⟩ := forall₂_getElem? (hkk r hr) hpart
    have hkt := hks (k, kp) (List.mem_iff_getElem?.mpr ⟨i, by
      simp [List.getElem?_zip_eq_some, hk, hkp]⟩)
    have h1 := hsnd _ o ho d Γ ka ns _ hF hka hkt
    have h2 := hok.measures m hm
    have h3 := h1.measures m' hm'
    rw [h2] at h3
    exact Option.some.inj h3

theorem keyedOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    KeyedOfOneMeasure c A L es := by
  intro hS hL e he l hex v ts hv hva t ht t' ht' rt rt' j j' ps ps' hf hf' hp hp' i p q hpi hqi
  have hsnd := soundIn_answer hS hL
  obtain ⟨d, Γ, a, ns, hocc, hF, -⟩ := typeSoundness c A L es hS hL e he
  obtain ⟨T, hT⟩ := infra.occTyped c A L d Γ ns _ a hS hocc (by
    rcases hex with hex | hex <;> rw [hex] <;> simp [Expr.IsSizeOf])
  obtain ⟨T', -, hP⟩ := hT.principal
  obtain ⟨E, s, ks, hl, hs, hk⟩ : ∃ (E : Elem) (s : Finset Nat) (ks : List KeyPart),
      Typed c.prog Γ l (.list E) ∧ E.instDefs = some s ∧ KeyParts c.prog s ks := by
    rcases hex with hex | hex <;> rw [hex] at hP <;> cases hP <;>
      exact ⟨_, _, _, by assumption, by assumption, by assumption⟩
  have hoccs := occ_parts hS hocc (by rcases hex with hex | hex <;> rw [hex] <;> rfl)
    (by rcases hex with hex | hex <;> rw [hex] <;> simp [Expr.IsGiven])
  obtain ⟨la, hla⟩ := hoccs l (by rcases hex with hex | hex <;> rw [hex] <;> simp [Expr.parts])
  have hvTy := hsnd _ _ hv d Γ la ns _ hF hla hl
  simp only [OutcomeTy] at hvTy
  obtain ⟨u, hu, -, h⟩ := hvTy.asList
  rw [hva] at hu
  cases hu
  have hj := infra.forcesTyped c A (Memo.ofEntries es) _ t (.elem E) 0 rt _ hsnd hf (h t ht)
  have hj' := infra.forcesTyped c A (Memo.ofEntries es) _ t' (.elem E) 0 rt' _ hsnd hf' (h t' ht')
  simp only [OutcomeTy] at hj hj'
  obtain ⟨hIj, hjs⟩ := FKeyed.valty_inst hj hs
  obtain ⟨hIj', hjs'⟩ := FKeyed.valty_inst hj' hs
  obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ hjs
  obtain ⟨D', hD', -, hkpD'⟩ := hk.2 _ hjs'
  have hK := FKeyed.keyPlaces_KP infra hS hsnd hIj hD hkpD hp
  have hK' := FKeyed.keyPlaces_KP infra hS hsnd hIj' hD' hkpD' hp'
  obtain ⟨kp, hkp, hq1⟩ := forall₂_getElem? hK hpi
  obtain ⟨kp', hkp', hq2⟩ := forall₂_getElem? hK' hqi
  rw [hkp] at hkp'
  cases hkp'
  refine ReadsOfOneMeasure.of_meas kp.elem.meas? ?_
  intro x hx o hxo m hm
  have hKP : FKeyed.KP o kp := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hq1 o hxo
    · obtain rfl := List.mem_singleton.mp hx
      exact hq2 o hxo
  cases o with
  | violation S hS' => simp [Outcome.measures] at hm
  | val w => exact KeyPartOk.measures hKP m hm

end Lemma.Ir
