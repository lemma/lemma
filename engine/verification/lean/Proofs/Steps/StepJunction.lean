module
public import Proofs.Steps.StepStrict
public import Proofs.Steps.CursorBase

/-! The rule of `and` and `or` (`StepRefines.junction`): the places are read in order up
to and including the first that is the absorbing boolean (`GetJunction`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A `GetJunction` that reads past places that are no absorbing boolean and are in a smaller memo,
reads the place that the smaller memo lacks. -/
theorem s1_gj_prefix {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) {b : Bool} :
    ∀ {pre : List Place} {os : List Outcome}, Gets M pre os → (∀ o ∈ os, o.IsBool b = false) →
    ∀ {q : Place} {rest rs' : List Place} {os' : List Outcome},
    M q = none → GetJunction M' b (pre ++ q :: rest) rs' os' →
    ∃ post, rs' = pre ++ q :: post := by
  intro pre os hg
  induction hg with
  | nil =>
    intro _ q rest rs' os' _ h
    cases h with
    | hit hm hd => exact ⟨[], rfl⟩
    | next hm hd hr => exact ⟨_, rfl⟩
  | @cons p ps o os'' hm hr ih =>
    intro hn q rest rs' os' hq h
    simp only [List.cons_append] at h
    cases h with
    | hit hm' hd =>
      have := hext _ _ hm
      rw [hm'] at this
      cases Option.some.inj this
      have h0 := hn o (by simp)
      rw [hd] at h0
      cases h0
    | next hm' hd hr' =>
      obtain ⟨post, hpost⟩ := ih (fun o' ho' => hn o' (by simp [ho'])) hq hr'
      exact ⟨post, by simp [hpost]⟩

/-- The places that a rule reads, from a list of places, to the first absorbing boolean; the places
read, their outcomes, and the first place without one. -/
def JS (M : Memo) (b : Bool) : List Place → List Place × List Outcome × Option Place
  | [] => ([], [], none)
  | π :: ps =>
    match M π with
    | none => ([], [], some π)
    | some o =>
      if o.IsBool b then ([π], [o], none)
      else
        let t := JS M b ps
        (π :: t.1, o :: t.2.1, t.2.2)

theorem s1_js_ok (M : Memo) (b : Bool) : ∀ (ps rs : List Place) (os : List Outcome),
    JS M b ps = (rs, os, none) → GetJunction M b ps rs os
  | [], rs, os, h => by
    simp only [JS, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact .nil
  | π :: ps, rs, os, h => by
    cases hm : M π with
    | none => simp [JS, hm] at h
    | some o =>
      by_cases hb : o.IsBool b = true
      · simp only [JS, hm, hb, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact .hit hm hb
      · have hb' : o.IsBool b = false := by simpa using hb
        simp only [JS, hm, hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, he⟩ := h
        exact .next hm hb' (s1_js_ok M b ps _ _ (Prod.ext rfl (Prod.ext rfl he)))

theorem s1_js_complete {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : JS M b ps = (rs, os, none) := by
  induction h with
  | nil => rfl
  | hit hm hd => simp [JS, hm, hd]
  | next hm hd hr ih => simp [JS, hm, hd, ih]

theorem s1_js_err (M : Memo) (b : Bool) : ∀ (ps : List Place) (π : Place) (rs : List Place)
    (os : List Outcome), JS M b ps = (rs, os, some π) →
    ∃ pre post, ps = pre ++ π :: post ∧ M π = none ∧
      ∃ os_pre, Gets M pre os_pre ∧ ∀ o ∈ os_pre, o.IsBool b = false
  | [], π, rs, os, h => by simp [JS] at h
  | q :: ps, π, rs, os, h => by
    cases hm : M q with
    | none =>
      simp only [JS, hm, Prod.mk.injEq] at h
      obtain ⟨-, -, hq⟩ := h
      cases Option.some.inj hq
      exact ⟨[], ps, rfl, hm, [], .nil, by simp⟩
    | some o =>
      by_cases hb : o.IsBool b = true
      · simp [JS, hm, hb] at h
      · have hb' : o.IsBool b = false := by simpa using hb
        simp only [JS, hm, hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨-, -, he⟩ := h
        obtain ⟨pre, post, hps, hM, os_pre, hg, hn⟩ := s1_js_err M b ps π _ _
          (Prod.ext rfl (Prod.ext rfl he))
        exact ⟨q :: pre, post, by simp [hps], hM, o :: os_pre, .cons hm hg, by
          intro o' ho'
          simp only [List.mem_cons] at ho'
          rcases ho' with rfl | ho'
          · exact hb'
          · exact hn o' ho'⟩

/-- What the places read by `and` and `or` are, as the Lean computes them. -/
inductive JOut where
  | ok (rs : List Place) (os : List Outcome)
  | err (π : Place)

def JFl (M : Memo) (b : Bool) (ps : List Place) (rs : List Place) (os : List Outcome)
    (decided : Bool) (i : Nat) : JOut :=
  if decided then .ok rs os else
    match JS M b (ps.drop i) with
    | (r, o, none) => .ok (rs ++ r) (os ++ o)
    | (_, _, some π) => .err π

def JRel (nodes : List ir.program.Node) (cells : eval.heap.Heap) :
    core.result.Result (alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec eval.outcome.Outcome)
      eval.outcome.Place → JOut → Prop
  | .Ok (reads, os), .ok rs os' =>
    List.Forall₂ (PlaceRep nodes cells) reads.val rs ∧ List.Forall₂ (OutcomeRep nodes cells) os.val os'
  | .Err p, .err π => PlaceRep nodes cells p π
  | _, _ => False

theorem s1_junction_read_prefix {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : Lists.MemoReads nodes heap memo es)
    (frame : Usize) (v : Slice Usize) {ps' : List Place}
    (hps : List.Forall₂ (PlaceRep nodes heap)
      (v.val.map fun e => ({frame, expr := e} : eval.outcome.Place)) ps') (b : Bool) :
    eval.steps.try_junction_reads
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Outcome)
      heap memo frame v b () ⦃ out => ∃ r, out = (.Ok r,()) ∧
      JRel nodes heap r (JFl (Memo.ofEntries es) b ps' [] [] false 0) ⦄ := by
  unfold eval.steps.try_junction_reads eval.steps.try_junction_reads_loop
  have hlen' : ps'.length = v.val.length := by simpa using hps.length_eq.symm
  apply loop.spec_decr_nat
    (measure := fun (q : plan.occurrences.Direct × alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec eval.outcome.Outcome ×
        Bool × Usize) => v.val.length - q.2.2.2.2.val + (if q.2.2.2.1 then 0 else 1))
    (inv := fun q => q.2.2.2.2.val ≤ v.val.length ∧ q.2.1.val.length ≤ q.2.2.2.2.val ∧
      q.2.2.1.val.length ≤ q.2.2.2.2.val ∧
      ∃ rs os', List.Forall₂ (PlaceRep nodes heap) q.2.1.val rs ∧
        List.Forall₂ (OutcomeRep nodes heap) q.2.2.1.val os' ∧
        JFl (Memo.ofEntries es) b ps' rs os' q.2.2.2.1 q.2.2.2.2.val =
          JFl (Memo.ofEntries es) b ps' [] [] false 0)
  · rintro ⟨token, reads, os, decided, i⟩ ⟨hi, hl1, hl2, rs, os', hr1, hr2, hJ⟩
    cases token
    simp only at hi hl1 hl2 hJ ⊢
    unfold eval.steps.try_junction_reads_loop.body
    cases decided
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : ¬ i ≥ Slice.len v
      · have hlt' : i.val < v.val.length := by have := Slice.len_val v; scalar_tac
        simp only [hlt, ↓reduceIte]
        step as ⟨p, hp⟩
        obtain ⟨πi, hπi, hrep⟩ := s1_forall₂_getElem hps (i := i.val) (by simpa using hlt')
        have hrep' : PlaceRep nodes heap ⟨frame,p⟩ πi := by
          rw [hp]; simpa only [List.getElem_map] using hrep
        step with s1_get_spec hwf hwe hm hrep' as ⟨o, ho⟩
        cases o with
        | none =>
          simp only [spec_ok]
          refine ⟨_,rfl,?_⟩
          have hM : Memo.ofEntries es πi = none := by
            cases hh : Memo.ofEntries es πi <;> simp_all [OptOutcomeRep]
          have hd : ps'.drop i.val = πi :: ps'.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons (by omega)]
            have : ps'[i.val] = πi := by simpa [List.getElem?_eq_getElem (by omega : i.val < ps'.length)] using hπi
            rw [this]
          rw [← hJ]
          simp only [JFl, hd, JS, hM]
          simpa [JRel] using hrep'
        | some o1 =>
          obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es πi = some o' ∧
              OutcomeRep nodes heap o1 o' := by
            cases hh : Memo.ofEntries es πi <;> simp_all [OptOutcomeRep]
          have hplen : v.val.length ≤ Usize.max := v.property
          have hlenv : reads.val.length < Usize.max := by omega
          have hlenv2 : os.val.length < Usize.max := by omega
          simp only [
            plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store]
          step as ⟨reads1, hreads1⟩
          simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          rw [s1_is_bool heap hor b]
          simp only [bind_ok]
          step as ⟨os1, hos1⟩
          step as ⟨i2, hi2⟩
          have hd : ps'.drop i.val = πi :: ps'.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons (by omega)]
            have : ps'[i.val] = πi := by
              simpa [List.getElem?_eq_getElem (by omega : i.val < ps'.length)] using hπi
            rw [this]
          refine ⟨by scalar_tac, by rw [hreads1]; simp; omega, by rw [hos1]; simp; omega,
            ⟨rs ++ [πi], os' ++ [o'], ?_, ?_, ?_⟩, ?_⟩
          · rw [hreads1]; exact List.rel_append hr1 (.cons hrep' .nil)
          · rw [hos1]; exact List.rel_append hr2 (.cons hor .nil)
          · rw [← hJ, hi2]
            cases hb : o'.IsBool b
            · simp only [JFl, Bool.false_eq_true, ↓reduceIte, hd, JS, hM, hb, Bool.false_eq_true]
              rcases hjs : JS (Memo.ofEntries es) b (ps'.drop (i.val + 1)) with ⟨r1, o1', e1⟩
              cases e1 <;> simp
            · simp only [JFl, ↓reduceIte, Bool.false_eq_true, hd, JS, hM, hb]
          · cases hb : o'.IsBool b <;> simp [hi2] <;> omega
      · have hi_eq : i.val = v.val.length := by
          have := Slice.len_val v; scalar_tac
        rw [not_not] at hlt
        simp only [hlt, ↓reduceIte, spec_ok]
        refine ⟨_,rfl,?_⟩
        rw [← hJ]
        simp only [JFl, Bool.false_eq_true, ↓reduceIte, hi_eq, ← hlen', List.drop_length, JS]
        simpa [JRel] using ⟨hr1, hr2⟩
    · simp only [↓reduceIte, spec_ok]
      refine ⟨_,rfl,?_⟩
      rw [← hJ]
      simp only [JFl, ↓reduceIte]
      exact ⟨hr1, hr2⟩
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], [], [], .nil, .nil, rfl⟩

theorem s1_junction_loop_reads {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : Lists.MemoReads nodes heap memo es)
    (frame : Usize) (v : Slice Usize) {ps' : List Place}
    (hps : List.Forall₂ (PlaceRep nodes heap)
      (v.val.map fun e => ({frame, expr := e} : eval.outcome.Place)) ps') (b : Bool) :
    eval.steps.junction_reads heap memo frame v b ⦃ r =>
      JRel nodes heap r (JFl (Memo.ofEntries es) b ps' [] [] false 0) ⦄ := by
  obtain ⟨_,run,result,rfl,post⟩ := spec_imp_exists
    (s1_junction_read_prefix hwf hwe hm frame v hps b)
  simp only [eval.steps.junction_reads,run,bind_ok,uncurry,spec_ok]
  exact post

theorem s1_gj_fun {M : Memo} {b : Bool} {ps rs rs' : List Place} {os os' : List Outcome}
    (h : GetJunction M b ps rs os) (h' : GetJunction M b ps rs' os') : rs = rs' ∧ os = os' := by
  have := s1_js_complete h
  have := s1_js_complete h'
  simp_all

theorem s1_gj_restrict {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) {b : Bool}
    {ps rs : List Place} {os : List Outcome} (h : GetJunction M' b ps rs os)
    (hall : ∀ r ∈ rs, M r ≠ none) : GetJunction M b ps rs os := by
  induction h with
  | nil => exact .nil
  | @hit π ps o hm hd =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall π (by simp))
    have := hext _ _ hv
    rw [hm] at this
    cases Option.some.inj this
    exact .hit hv hd
  | @next π ps rs o os hm hd hr ih =>
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall π (by simp))
    have := hext _ _ hv
    rw [hm] at this
    cases Option.some.inj this
    exact .next hv hd (ih (fun r hr' => hall r (by simp [hr'])))

theorem s1_gj_ext {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) {b : Bool}
    {ps rs : List Place} {os : List Outcome} (h : GetJunction M b ps rs os) :
    GetJunction M' b ps rs os := by
  induction h with
  | nil => exact .nil
  | hit hm hd => exact .hit (hext _ _ hm) hd
  | next hm hd hr ih => exact .next (hext _ _ hm) hd ih

theorem s1_gj_mem {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, M r ≠ none := by
  induction h with
  | nil => simp
  | hit hm hd => intro r hr; simp at hr; subst hr; simp [hm]
  | next hm hd hr ih =>
    intro r hr'
    simp only [List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · simp [hm]
    · exact ih r hr'

theorem s1_jfl_ok {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : JFl M b ps [] [] false 0 = .ok rs os) : JS M b ps = (rs, os, none) := by
  unfold JFl at h
  simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero] at h
  rcases hjs : JS M b ps with ⟨r, o, e⟩
  rw [hjs] at h
  cases e <;> simp_all

theorem s1_jfl_err {M : Memo} {b : Bool} {ps : List Place} {π : Place}
    (h : JFl M b ps [] [] false 0 = .err π) : ∃ rs os, JS M b ps = (rs, os, some π) := by
  unfold JFl at h
  simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero] at h
  rcases hjs : JS M b ps with ⟨r, o, e⟩
  rw [hjs] at h
  cases e with
  | none => simp at h
  | some q => simp at h; subst h; exact ⟨r, o, rfl⟩

/-- A resumed scan skips only memo hits that were nonabsorbing. Every extension
of the memo and heap observes those same outcomes. -/
def JunctionSkip (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (frame : Usize) (b : Bool) (v : Slice Usize) (i k : Usize) : Prop :=
  ∀ (h : eval.heap.Heap) (m : eval.outcome.Memo) (es : List Entry),
    WfHeap nodes h → Lists.MemoReads nodes h m es → HeapExtends heap h →
    memo.entries.val <+: m.entries.val →
    eval.steps.junction_missing h m frame b v i = eval.steps.junction_missing h m frame b v k

def JunctionScan (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (frame : Usize) (b : Bool) (v : Slice Usize) (i : Usize) :
    Option Place → Prop
  | none => eval.steps.junction_missing heap memo frame b v i = ok none
  | some π => ∃ p k, eval.steps.junction_missing heap memo frame b v i = ok (some (p,k)) ∧
      PlaceRep nodes heap p π ∧ JunctionSkip nodes heap memo frame b v i k

theorem junction_scan {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) (hm : Lists.MemoReads nodes heap memo es)
    (frame : Usize) (b : Bool) (v : Slice Usize) {ps : List Place}
    (hps : List.Forall₂ (PlaceRep nodes heap)
      (v.val.map fun e => ({frame, expr := e} : eval.outcome.Place)) ps)
    (i : Usize) (hi : i.val ≤ v.val.length) :
    JunctionScan nodes heap memo frame b v i (JS (Memo.ofEntries es) b (ps.drop i.val)).2.2 := by
  have hlen : v.val.length = ps.length := by simpa using hps.length_eq
  by_cases hlt : i < Slice.len v
  · have hl : i.val < v.val.length := by have := Slice.len_val v; scalar_tac
    obtain ⟨π, hπ, hp⟩ := s1_forall₂_getElem hps (i := i.val) (by simpa using hl)
    simp only [List.getElem_map] at hp
    have hd : ps.drop i.val = π :: ps.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      have : ps[i.val] = π := by
        simpa [List.getElem?_eq_getElem (by omega : i.val < ps.length)] using hπ
      rw [this]
    have hx := HeapSpec.slice_index_ok (v := v) (u := i) (List.getElem?_eq_getElem hl)
    obtain ⟨r, hr, ho⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hp)
    rw [hd, JS]
    cases r with
    | none =>
      have hM : Memo.ofEntries es π = none := by
        cases hh : Memo.ofEntries es π <;> simp_all [OptOutcomeRep]
      rw [hM]
      refine ⟨_, i, ?_, hp, fun _ _ _ _ _ _ _ => rfl⟩
      unfold eval.steps.junction_missing eval.steps.junction_missing_loop
      rw [Cursor.cursor_loop_eq]
      simp only [eval.steps.junction_missing_loop.body, hlt, ↓reduceIte, hx, hr, bind_ok]
    | some o =>
      obtain ⟨x, hM, hor⟩ : ∃ x, Memo.ofEntries es π = some x ∧ OutcomeRep nodes heap o x := by
        cases hh : Memo.ofEntries es π <;> simp_all [OptOutcomeRep]
      rw [hM]
      by_cases hb : x.IsBool b = true
      · simp only [hb, ↓reduceIte, JunctionScan]
        unfold eval.steps.junction_missing eval.steps.junction_missing_loop
        rw [Cursor.cursor_loop_eq]
        simp only [eval.steps.junction_missing_loop.body, hlt, ↓reduceIte, hx, hr, bind_ok,
          s1_is_bool heap hor b, hb]
      simp only [hb]
      have hbound : v.val.length ≤ Usize.max := v.property
      obtain ⟨j, hj, hjv⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      change j.val = i.val + 1 at hjv
      have advance : ∀ (h : eval.heap.Heap) (m : eval.outcome.Memo) (es' : List Entry),
          WfHeap nodes h → Lists.MemoReads nodes h m es' → HeapExtends heap h →
          memo.entries.val <+: m.entries.val →
          eval.steps.junction_missing h m frame b v i = eval.steps.junction_missing h m frame b v j := by
        intro h m es' hw hm' he hpre
        have hM' := Cursor.cursor_memo_ext hm.1 hm'.1 he hpre _ _ hM
        obtain ⟨y, hy, hyrep⟩ := s1_spec_exists (s1_get_spec hw hwe hm' (Lemma.Link.HeapSpec.heapExtends_place he hp))
        rw [hM'] at hyrep
        cases y with
        | none => cases hyrep
        | some y =>
          unfold eval.steps.junction_missing eval.steps.junction_missing_loop
          rw [Cursor.cursor_loop_eq]
          simp only [eval.steps.junction_missing_loop.body, hlt, ↓reduceIte, hx, hy, bind_ok,
            s1_is_bool h (show OutcomeRep nodes h y x from hyrep) b, hb, Bool.false_eq_true, hj]
      have here := advance heap memo es hwf hm (HeapSpec.heapExtends_refl _) (by simp)
      have tail := junction_scan hwf hwe hm frame b v hps j (by omega)
      rw [hjv] at tail
      cases htail : (JS (Memo.ofEntries es) b (ps.drop (i.val + 1))).2.2 <;> rw [htail] at tail
      · exact here.trans tail
      · obtain ⟨p, k, hk, hrp, skip⟩ := tail
        exact ⟨p, k, here.trans hk, hrp, fun h m es' hw hm' he hp' =>
          (advance h m es' hw hm' he hp').trans (skip h m es' hw hm' he hp')⟩
  · have hi' : i.val = ps.length := by have := Slice.len_val v; scalar_tac
    rw [hi', List.drop_length]
    simp only [JS, JunctionScan]
    unfold eval.steps.junction_missing eval.steps.junction_missing_loop
    rw [Cursor.cursor_loop_eq]
    simp only [eval.steps.junction_missing_loop.body, hlt, ↓reduceIte, bind_ok]
termination_by v.val.length - i.val
decreasing_by omega

/-- The rule of `and` and `or`. -/
theorem s1_junction_rule {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    (henv : StepEnv ctx heap c memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (b : Bool) (v : alloc.vec.Vec Usize) (xs : List Expr)
    (hexp : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep ctx.program.exprs.nodes.val x.val e)
      v.val xs)
    {π : Place}
    (hnode : eval.steps.step ctx heap memo place 0#usize =
      eval.steps.junction_at heap memo place b (alloc.vec.Vec.deref v) 0#usize)
    (hrule : ∀ M rs os o, GetJunction M b (xs.map fun e => (⟨Φ, e⟩ : Place)) rs os →
      junction b os = some o → Step c M π rs o)
    (hinv : ∀ M rs' o', Step c M π rs' o' →
      ∃ os, GetJunction M b (xs.map fun e => (⟨Φ, e⟩ : Place)) rs' os ∧ junction b os = some o') :
    S1Body ctx heap c memo es place π := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have penv := Lemma.Link.Lists.pureEnv_self' henv
  set ps' := xs.map fun e => (⟨Φ, e⟩ : Place) with hps'
  obtain ⟨r, hr, hrel⟩ := s1_spec_exists (s1_junction_loop_reads hwf hwe hm
    place.frame v.deref (ps' := ps') (by rw [Lemma.Proofs.deref_val]; exact s1_places_rep hfr hexp) b)
  have scan := junction_scan hwf hwe hm place.frame b v.deref (ps := ps')
    (by rw [Lemma.Proofs.deref_val]; exact s1_places_rep hfr hexp) 0#usize (by simp)
  change JunctionScan _ _ _ _ _ _ _ (JS (Memo.ofEntries es) b ps').2.2 at scan
  have hexec : ∀ r0, eval.steps.junction_reads heap memo place.frame v.deref b = ok r0 →
      eval.steps.step_junction heap memo place b v.deref = (do
        match r0 with
        | .Ok p =>
          let (reads, os) := p
          let (o, heap1) ← eval.outcomes.junction heap b (alloc.vec.Vec.deref os)
          ok (.Done reads o, heap1)
        | .Err p => ok (.Need p 0#usize, heap)) := by
    intro r0 h0
    unfold eval.steps.step_junction
    rw [h0]
    simp only [bind_ok]
    cases r0 with
    | Ok p => obtain ⟨reads, os⟩ := p; simp
    | Err p => rfl
  unfold S1Body
  have hcond_of_ok : ∀ {rs'' : List Place}, (∀ r ∈ rs'', Memo.ofEntries es r ≠ none) → True :=
    fun _ => trivial
  cases r with
  | Ok p =>
    obtain ⟨reads, os⟩ := p
    obtain ⟨rs, os', hJ0⟩ : ∃ rs os', JFl (Memo.ofEntries es) b ps' [] [] false 0 = .ok rs os' := by
      cases hh : JFl (Memo.ofEntries es) b ps' [] [] false 0 <;> simp_all [JRel]
    rw [hJ0] at hrel
    obtain ⟨hr1, hr2⟩ := hrel
    have hjs := s1_jfl_ok hJ0
    have hgj := s1_js_ok _ b ps' rs os' hjs
    obtain ⟨o, heap1, hj, hext1, hwf1, hgrow, hsm1, hor⟩ := pure_junction_room ctx heap c b
      (alloc.vec.Vec.deref os) os' penv penv.2.2.2.2.1 (by rw [Lemma.Proofs.deref_val]; exact hr2)
    obtain ⟨o', hjo, hor'⟩ : ∃ o', junction b os' = some o' ∧
        OutcomeRep ctx.program.exprs.nodes.val heap1 o o' := by
      cases hh : junction b os' <;> simp_all [OptOutcomeRep]
    have hex : eval.steps.step ctx heap memo place 0#usize = ok (.Done reads o, heap1) := by
      rw [s1_jfl_ok hJ0] at scan
      change eval.steps.junction_missing heap memo place.frame b v.deref 0#usize = ok none at scan
      rw [hnode]
      simp only [eval.steps.junction_at, scan, bind_ok, hexec _ hr, hj, uncurry_apply_pair]
    have hdone : DoneRep ctx.program.exprs.nodes.val heap1 reads o rs o' :=
      ⟨Lists.placesMono hext1 hr1, hor'⟩
    simp only [hex]
    refine ⟨?_, ?_⟩
    · intro s' heap' h
      have h' := s1_ok_inj h
      injection h' with h1 h2
      subst h1 h2
      refine ⟨hext1, hwf1, hsm1, ⟨_, _, hdone⟩, ?_⟩
      intro rs'' o'' hd
      have e1 := Lists.placesFun hd.1 hdone.1
      have e2 := Lists.outcomeFun hd.2 hdone.2
      subst e1 e2
      exact ⟨hrule _ _ os' _ hgj hjo, by omega⟩
    · intro M' rs'' o'' hext hs _
      obtain ⟨os'', hgj'', hjo''⟩ := hinv M' rs'' o'' hs
      have hext' : ∀ x v, Memo.ofEntries es x = some v → M' x = some v := hext
      have hmem := s1_gj_mem hgj
      have hgj' := s1_gj_fun (s1_gj_ext hext' hgj) hgj''
      obtain ⟨hrs, hos⟩ := hgj'
      subst hrs hos
      rw [hjo] at hjo''
      cases Option.some.inj hjo''
      exact ⟨fun _ => ⟨reads, o, heap1, rfl, hdone⟩, fun hn => absurd hmem hn⟩
  | Err p =>
    obtain ⟨π, hJ0⟩ : ∃ π, JFl (Memo.ofEntries es) b ps' [] [] false 0 = .err π := by
      cases hh : JFl (Memo.ofEntries es) b ps' [] [] false 0 <;> simp_all [JRel]
    rw [hJ0] at hrel
    obtain ⟨rs0, os0, hjs⟩ := s1_jfl_err hJ0
    obtain ⟨pre, post, hps_eq, hM, os_pre, hgp, hnon⟩ := s1_js_err _ b ps' π rs0 os0 hjs
    rw [hjs] at scan
    obtain ⟨pending, k, hscan, hpending, _⟩ := scan
    have hex : eval.steps.step ctx heap memo place 0#usize = ok (.Need pending k, heap) := by
      simp only [hnode, eval.steps.junction_at, hscan, bind_ok, uncurry_apply_pair]
    simp only [hex]
    refine ⟨?_, ?_⟩
    · intro s' heap' h
      have h' := s1_ok_inj h
      injection h' with h1 h2
      subst h1 h2
      exact ⟨HeapSpec.heapExtends_refl _, hwf, Lemma.Link.StepEnv.cellsSmall henv, ⟨_, hpending⟩, by omega⟩
    · intro M' rs'' o'' hext hs _
      obtain ⟨os'', hgj'', hjo''⟩ := hinv M' rs'' o'' hs
      have hext' : ∀ x v, Memo.ofEntries es x = some v → M' x = some v := hext
      refine ⟨fun hc => ?_, fun _ => ?_⟩
      · have hgj0 := s1_gj_restrict hext' hgj'' hc
        have := s1_js_complete hgj0
        rw [this] at hjs
        simp at hjs
      · obtain ⟨post', hpost'⟩ := s1_gj_prefix hext' hgp hnon hM (by rw [← hps_eq]; exact hgj'')
        exact ⟨pending, k, heap, π, rfl, hpending, pre, post', hpost', hM, fun r hr => s1_gets_mem hgp hr⟩

theorem StepRefines.junction_proof : StepRefines.junction :=
  fun ctx heap c memo es place π henv hπ hfam _ _ _ => by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | and xs =>
    cases hex with
    | @and _ v _ hn he =>
      refine s1_junction_rule henv hfr false v xs (by simpa [ids, s1_forall₂_map_left] using he)
        ?_ (fun M rs os o hg ho => Step.and hg ho) (by
          intro M rs' o' hs
          cases hs with
          | and h ho => exact ⟨_, h, ho⟩)
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
  | or xs =>
    cases hex with
    | @or _ v _ hn he =>
      refine s1_junction_rule henv hfr true v xs (by simpa [ids, s1_forall₂_map_left] using he)
        ?_ (fun M rs os o hg ho => Step.or hg ho) (by
          intro M rs' o' hs
          cases hs with
          | or h ho => exact ⟨_, h, ho⟩)
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
  | _ => exact absurd hfam (by simp [Fam.junction])

end Lemma.Link
