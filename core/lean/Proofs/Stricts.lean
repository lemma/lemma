import Proofs.Steps

/-! Strict operators (`CORE.md` 7.4 and 10.2): what they are for the operands a walk has read. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-- The operands that a walk has read are entries of their places. -/
theorem WalkAt.entry {mode : Mode} {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) {i : Nat} (hi : i < w.reads.val.length) :
    ∃ e ∈ es, ps[i]? = some e.place ∧ (outcomesOf es w.reads.val)[i]? = some e.outcome := by
  have hle := h.le
  have hr := h.reads
  unfold Reads readPlaces at hr
  have hp := congrArg (fun l => l[i]?) hr
  simp only [List.getElem?_map] at hp
  rw [List.getElem?_eq_getElem hi] at hp
  have hz : i < (ps.take w.reads.val.length).length := by rw [List.length_take]; omega
  rw [List.getElem?_eq_getElem hz] at hp
  simp only [Option.map_some, Option.some.injEq] at hp
  obtain ⟨e, he, hep⟩ := Option.map_eq_some_iff.mp hp
  refine ⟨e, List.mem_of_getElem? he, ?_, ?_⟩
  · rw [hep, List.getElem_take, List.getElem?_eq_getElem (by omega)]
  · rw [outcomesOf, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      outcomeAt_eq he]

/-- The operands read are the entries of their places, in order. -/
theorem WalkAt.entries {mode : Mode} {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) (hlen : w.reads.val.length = ps.length) :
    List.Forall₂ (fun pl (a : Outcome) => ∃ e ∈ es, e.place = pl ∧ e.outcome = a) ps
      (outcomesOf es w.reads.val) := by
  rw [List.forall₂_iff_get]
  refine ⟨by rw [outcomesOf, List.length_map, hlen], fun i h1 h2 => ?_⟩
  obtain ⟨e, he, hp, ha⟩ := h.entry (i := i) (by omega)
  rw [List.getElem?_eq_getElem h1] at hp
  rw [List.getElem?_eq_getElem h2] at ha
  exact ⟨e, he, (Option.some.inj hp).symm, (Option.some.inj ha).symm⟩

/-- The operands read have the kinds of their terms. -/
theorem WalkAt.kinds {plan : Plan} {request : Request} {pending : List Place} {t : evaluation.table.Table}
    {mode : Mode} {ps : List Place} {w : Walk} (hok : TableIs plan request pending t)
    (h : WalkAt mode t.entries.val ps w) {ks : List Specification.Kind}
    (hks : List.Forall₂ (fun pl k => HasKind plan.program pl.term k) ps ks)
    (hlen : w.reads.val.length = ps.length) :
    List.Forall₂ (fun (a : Outcome) k => OfKind a k)
      (outcomesOf t.entries.val w.reads.val) ks := by
  have he := h.entries hlen
  rw [List.forall₂_iff_get] at hks he ⊢
  refine ⟨he.1.symm.trans hks.1, fun i h1 h2 => ?_⟩
  obtain ⟨e, hm, hp, ha⟩ := he.2 i (he.1 ▸ h1) h1
  rw [← ha]
  exact entry_kind hok hm (hp ▸ hks.2 i (he.1 ▸ h1) h2)

/-- A strict walk that has stopped has read a veto. -/
theorem WalkAt.stopped_veto {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt .Strict es ps w) (hs : w.stopped = true) :
    ∃ a ∈ outcomesOf es w.reads.val, ∃ r, a = .Veto r := by
  obtain ⟨a, ha, hd⟩ := h.stopped.mp hs
  rw [← outcomesOf_out h.inRange] at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  refine ⟨x, hx, ?_⟩
  obtain ⟨m, hm⟩ := hd
  cases x with
  | Veto r => exact ⟨r, rfl⟩
  | Value v => simp [out] at hm
  | Waits ns => simp [out] at hm

/-- A strict walk that has ended, and has read values only, has read every operand. -/
theorem WalkAt.complete {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt .Strict es ps w) (hend : w.reads.val.length = ps.length ∨ w.stopped = true)
    (hv : ∀ a ∈ outcomesOf es w.reads.val, ∃ v, a = .Value v) :
    w.reads.val.length = ps.length := by
  rcases hend with hl | hs
  · exact hl
  · obtain ⟨a, ha, r, hr⟩ := h.stopped_veto hs
    obtain ⟨v, hv⟩ := hv a ha
    rw [hr] at hv
    simp at hv

/-- Operands that neither veto nor wait are values. -/
theorem raw_values {xs : List Outcome} (hh : ∀ o ∈ xs.map out, ¬ o.IsVeto)
    (hm : ∀ o ∈ xs.map out, ¬ o.IsWaiting) : ∀ a ∈ xs, ∃ v, a = .Value v := by
  intro a ha
  have hmem : out a ∈ xs.map out := List.mem_map_of_mem ha
  cases a with
  | Value v => exact ⟨v, rfl⟩
  | Veto m => exact absurd ⟨m, rfl⟩ (hh _ hmem)
  | Waits ns => exact absurd ⟨_, rfl⟩ (hm _ hmem)

/-- The values of a strict operator whose operands are values, in order. -/
theorem Stricts.values {U : Universe} {xs : List Outcome} {s : evaluation.analyses.Strict}
    (h : Stricts U xs s) (hv : ∀ a ∈ xs, ∃ v, a = .Value v) :
    List.Forall₂ (fun (a : Outcome) v => a = .Value v) xs s.values.val := by
  rw [h.raws]
  clear h
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨v, ha⟩ := hv a List.mem_cons_self
    rw [List.filterMap_cons_some (b := v) (by rw [ha]; rfl)]
    exact .cons ha (ih fun b hb => hv b (List.mem_cons_of_mem _ hb))

theorem Stricts.length {U : Universe} {xs : List Outcome} {s : evaluation.analyses.Strict}
    (h : Stricts U xs s) (hv : ∀ a ∈ xs, ∃ v, a = .Value v) :
    s.values.val.length = xs.length := (h.values hv).length_eq.symm

/-- The values of a strict operator are those of the entries of its operands, in order. -/
theorem Stricts.entries {U : Universe} {es : List Entry} {ps : List Place} {w : Walk}
    {s : evaluation.analyses.Strict} (h : Stricts U (outcomesOf es w.reads.val) s)
    (hw : WalkAt .Strict es ps w) (hend : w.reads.val.length = ps.length ∨ w.stopped = true)
    (hv : ∀ a ∈ outcomesOf es w.reads.val, ∃ v, a = .Value v) :
    List.Forall₂ (fun pl v => ∃ e ∈ es, e.place = pl ∧ e.outcome = .Value v) ps
      s.values.val := by
  have h1 := hw.entries (hw.complete hend hv)
  have h2 := h.values hv
  rw [List.forall₂_iff_get] at h1 h2 ⊢
  refine ⟨h1.1.trans h2.1, fun i hi hj => ?_⟩
  obtain ⟨e, he, hp, ha⟩ := h1.2 i hi (h1.1 ▸ hi)
  exact ⟨e, he, hp, ha ▸ h2.2 i (h1.1 ▸ hi) hj⟩

/-- 10.2: the outcome of a strict operator, for what it gives of the values of its operands. -/
theorem strict_outcome_spec {U : Universe} (hU : U.card ≤ Usize.max) {xs : List Outcome}
    {s : evaluation.analyses.Strict} (strictly : evaluation.steps.Strictly) (hxs : Stricts U xs s)
    (hwf : ∀ a ∈ xs, Wf U a) {f : List Val → Out} {Q : Outcome → Prop}
    (hveto : ∀ m, Q (.Veto m)) (hwaits : ∀ ns, Q (.Waits ns))
    (hvalue : (∀ a ∈ xs, ∃ v, a = .Value v) →
      evaluation.steps.strict_value strictly (alloc.vec.Vec.deref s.values)
        ⦃ o => Wf U o ∧ Q o ∧ out o = f (s.values.val.map val) ⦄) :
    evaluation.steps.strict_outcome s strictly
      ⦃ o => Wf U o ∧ Q o ∧ out o = strict (xs.map out) f ⦄ := by
  classical
  unfold evaluation.steps.strict_outcome
  have h := hxs.state
  have hv := h.veto
  cases hs : s.veto with
  | some m =>
    simp only [spec_ok]
    refine ⟨wf_veto _ _, hveto m, ?_⟩
    rw [hs] at hv
    unfold strict
    rw [← hv]
    rfl
  | none =>
    rw [hs] at hv
    have hno : ∀ o ∈ xs.map out, ¬ o.IsVeto := by
      rintro o ho ⟨m, rfl⟩
      have hnil := List.head?_eq_none_iff.mp hv.symm
      rw [List.filterMap_eq_nil_iff] at hnil
      exact absurd (hnil _ ho) (by simp [Out.veto?])
    simp only
    unfold evaluation.steps.strict_unvetoed
    step as ⟨b, hb⟩
    have hbe : b = true ↔ s.runs.val = [] := by rw [hb]; simp
    unfold strict
    rw [← hv]
    simp only
    by_cases hr : b = true
    · have hw := h.runs.empty.mp (hbe.mp hr)
      rw [ite_eq_left hr, ite_eq_right hw, ← h.values]
      exact hvalue (raw_values hno fun o ho hx => hw ⟨o, ho, hx⟩)
    · have hne : s.runs.val ≠ [] := fun hx => hr (hbe.mpr hx)
      have hw : ∃ o ∈ xs.map out, o.IsWaiting := by
        by_contra hc
        exact hne (h.runs.empty.mpr hc)
      rw [ite_eq_right hr, ite_eq_left hw]
      have hset := set_of_out hU h.runs hne fun N hN => by
        obtain ⟨a, ha, hao⟩ := List.mem_map.mp hN
        exact wf_waits (hwf a ha) hao
      step with hset as ⟨v, hvw, hvn⟩
      exact ⟨hvw, hwaits _, by rw [out, hvn]⟩

/-- What entries that are read wait for is from the set of the table. -/
theorem outcomes_wf (hok : TableIs plan request pending t) {rs : List Usize}
    (hin : InRange t.entries.val rs) :
    ∀ a ∈ outcomesOf t.entries.val rs, Wf (needsOf plan.program t.frames.val) a := by
  intro a ha
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  have hl := hin u hu
  rw [outcomeAt_eq (List.getElem?_eq_getElem hl)]
  exact hok.wf _ (List.getElem_mem hl)

theorem append_reads_spec (rs : alloc.vec.Vec Usize) (more : Slice Usize)
    (h : rs.val.length + more.val.length ≤ Usize.max) :
    evaluation.steps.append_reads rs more ⦃ r => r.val = rs.val ++ more.val ⦄ := by
  unfold evaluation.steps.append_reads evaluation.steps.append_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => more.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ more.val.length ∧ q.1.val = rs.val ++ more.val.take q.2.val)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold evaluation.steps.append_reads_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hi' : i.val < more.val.length := by scalar_tac
      have hlen : v.val.length = rs.val.length + i.val := by
        rw [hv, List.length_append, List.length_take]; omega
      unfold math.vectors.pushed
      step as ⟨c, hce⟩
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi'', List.take_succ_eq_append_getElem hi', hce, List.append_assoc]
    · have : i.val = more.val.length := by scalar_tac
      simpa [this] using hv
  · simp

/-! ## The values of operands -/

theorem measureFits_self (m : MeasureType) : MeasureFits m m := by
  refine ⟨⟨rfl, fun _ hu => hu⟩, ?_⟩
  cases m.owned with
  | None => exact .none
  | By path => exact .by' ⟨rfl, rfl, fun _ hd => hd⟩
  | Several => exact .several

theorem subtype_self (T : Ty) : Specification.Subtype T T := by
  refine ⟨?_, ?_⟩
  · cases hl : T.list <;> simp [ListFits]
  · cases T.base with
    | Instance ds => exact .instance' fun _ hd => hd
    | Measure m => exact .measure (measureFits_self m)
    | Range x =>
      cases x with
      | Measure m => exact .range (.measure (measureFits_self m))
      | _ => exact .range (by constructor)
    | Index x => exact .index ⟨le_refl _, fun _ hd => hd, rfl⟩
    | _ => constructor

/-- Only the last part of the keys of an index type is of ranges. -/
theorem rangeLast_of {p : Program} (h : Premises p) {e : Usize} {n : Node}
    {x : IndexType} (hn : p.terms.val[e.val]? = some n) (hx : IsIndex n.ty x) :
    RangeLast x.key.val := by
  obtain ⟨-, -, hformed, -⟩ := premises_term h hn
  unfold WellFormedType at hformed
  rw [hx.2] at hformed
  exact keyIn_rangeLast hformed.2

/-- The type of a part of a term has no lists that are too long. -/
theorem At.lengths (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) :
    ∃ n, plan.program.terms.val[a.val]? = some n ∧ lengthOf n.ty ≤ 1048576 := by
  obtain ⟨-, -, hparts, -⟩ := h.inScope
  obtain ⟨n, hn, -⟩ := hparts a ha
  exact ⟨n, hn, (h.setting.size.widths n (List.mem_of_getElem? hn)).2.1⟩

/-- The value of an operand that is read has the type of its term. -/
theorem At.operand (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) {e : Entry} (he : e ∈ t.entries.val)
    (hp : e.place = ⟨place.frame, a⟩) {v : Value} (hv : e.outcome = .Value v) :
    ∃ n, plan.program.terms.val[a.val]? = some n ∧ ValueIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) v n.ty := by
  obtain ⟨-, hbelow, hinst⟩ := h.part ha
  obtain ⟨n, hn, -⟩ := h.lengths ha
  rw [← hp] at hbelow hinst
  exact ⟨n, hn, (h.ok.typed e he n (by rw [hp]; exact hn) v hv).lift
    (fun _ hx => hx.trans hbelow) (subtype_self n.ty) (.inr hinst)⟩

/-- The values of operands that are read have the types of their terms. -/
theorem At.operands (h : At plan request owners pending t place frame node scope)
    {es : List Usize} (hes : ∀ a ∈ es, a ∈ parts node.term) {vs : List Value}
    (hv : List.Forall₂ (fun pl v => ∃ e ∈ t.entries.val, e.place = pl ∧
      e.outcome = .Value v) (es.map (⟨place.frame, ·⟩ : Usize → Place)) vs) :
    List.Forall₂ (fun e v => ∃ n, plan.program.terms.val[e.val]? = some n ∧
      ValueIs plan.program t.frames.val (keyAt plan.program t.frames.val place) v n.ty) es vs := by
  rw [List.forall₂_map_left_iff] at hv
  rw [List.forall₂_iff_get] at hv ⊢
  refine ⟨hv.1, fun i h1 h2 => ?_⟩
  obtain ⟨e, he, hep, hev⟩ := hv.2 i h1 h2
  exact h.operand (hes _ (List.get_mem _ _)) he hep hev

/-- The values of operands of a kind are of the kind. -/
theorem entries_kind (hok : TableIs plan request pending t) {k : Specification.Kind} {ps : List Place}
    (hk : ∀ pl ∈ ps, HasKind plan.program pl.term k) {vs : List Value}
    (hv : List.Forall₂ (fun pl v => ∃ e ∈ t.entries.val, e.place = pl ∧
      e.outcome = .Value v) ps vs) : ∀ v ∈ vs, ValueOfKind v k := by
  induction hv with
  | nil => simp
  | cons h _ ih =>
    intro v hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨e, he, hp, hev⟩ := h
      exact entry_kind hok he (hp ▸ hk _ List.mem_cons_self) v hev
    · exact ih (fun pl hp => hk pl (List.mem_cons_of_mem _ hp)) v hm

/-! ## The instance that is read first (7.11) -/

theorem instance_of_spec (a : Outcome) :
    evaluation.steps.instance_of a ⦃ r => r = instanceOf (out a) ⦄ := by
  unfold evaluation.steps.instance_of
  cases a with
  | Value v =>
    cases v with
    | Item i => cases i <;> simp [instanceOf, out, val, item, measureVal]
    | List es => simp [instanceOf, out, val]
  | Veto r => simp [instanceOf, out]
  | Waits ns => simp [instanceOf, out]

/-- A value that is of an instance type is an instance of one of its definitions. A row is one of a
parameter of the instance it is read in. -/
theorem instance_value {p : Program} {frames : List Frame} {key : Key} {v : Value} {T : Ty}
    {ds : alloc.vec.Vec Usize} (h : ValueIs p frames key v T) (hl : T.list = none)
    (hb : BaseFits T.base (.Instance ds)) : ∃ i inst d, v = .Item (.Instance i) ∧
      frames[i.val]? = some inst ∧ scopeAt p inst = some (.Definition d) ∧ d ∈ ds.val ∧
      (¬ Rowless T → ∃ pl j, inst.origin = .Row pl j ∧ pl.frame.val = key.inst) := by
  cases h with
  | list hn => exact absurd hl hn
  | item hl' hi =>
    unfold Rowless
    generalize T.base = b at hb hi ⊢
    cases hb with
    | instance' hsub =>
      cases hi with
      | boolean hk => simp [baseKind] at hk
      | number hk => simp [baseKind] at hk
      | ratio hk => simp [baseKind] at hk
      | text hk => simp [baseKind] at hk
      | date hk => simp [baseKind] at hk
      | time hk => simp [baseKind] at hk
      | instance' hf hs hd =>
        exact ⟨_, _, _, rfl, hf, hs, hsub _ hd, fun hn => absurd (by simp) hn⟩
    | rowInstance hm =>
      cases hi with
      | boolean hk => simp [baseKind] at hk
      | number hk => simp [baseKind] at hk
      | ratio hk => simp [baseKind] at hk
      | text hk => simp [baseKind] at hk
      | date hk => simp [baseKind] at hk
      | time hk => simp [baseKind] at hk
      | row hf hs ho hp => exact ⟨_, _, _, rfl, hf, hs, hm, fun _ => ⟨_, _, ho, hp⟩⟩

/-- The owner that is read is an instance of one of the definitions of its path, or has no value. -/
theorem owner_head {p : Program} {frames : List Frame} {key : Key} {o : Outcome} {e : Usize}
    {n : Node} (hn : p.terms.val[e.val]? = some n) (ho : OutcomeIs p frames key o n.ty)
    {path : Path} (hs : OwnerSpells p e path) :
    (instanceOf (out o) = none → ∀ v, o ≠ .Value v) ∧
    ∀ w, instanceOf (out o) = some w → ∃ inst d, frames[w.val]? = some inst ∧
      scopeAt p inst = some (.Definition d) ∧ d ∈ path.definitions.val ∧
      OwnedBy p frames w d ∧
      ∀ m : MeasureType, m.owned = .By path → Declares p m d → OwnerIs p frames m (some w) := by
  obtain ⟨⟨n', hn', hl, hb⟩, -⟩ := hs
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  cases hx : o with
  | Veto r => simp [instanceOf, out]
  | Waits ns => simp [instanceOf, out]
  | Value v =>
    obtain ⟨i, inst, d, rfl, hf, hsc, hd, -⟩ := instance_value (ho v hx) hl hb
    have hi : instanceOf (out (.Value (.Item (.Instance i)))) = some i := by
      simp [instanceOf, out, val, item]
    rw [hi]
    refine ⟨by simp, fun w hw => ?_⟩
    obtain rfl := Option.some.inj hw
    exact ⟨inst, d, hf, hsc, hd, ⟨inst, .Definition d, hf, hsc, rfl⟩,
      fun m hm ho => by
      unfold OwnerIs
      rw [hm]
      exact ⟨i, inst, d, rfl, hf, hsc, ho, hd⟩⟩

/-- The rule of a place ends in what it reads first has, when that is no value. -/
theorem copied_head_spec (h : At plan request owners pending t place frame node scope) {u : Usize}
    {x : Entry} (hx : t.entries.val[u.val]? = some x)
    (hv : ∀ v, x.outcome ≠ .Value v)
    (hrule : ∀ α, Agree t.entries.val α → Rule plan.program request t.frames.val α place
      (out x.outcome) [x.place] node.term) :
    evaluation.steps.copied_head t u ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.steps.copied_head
  have hix := index_entry hx
  step with hix as ⟨x', hx'⟩
  subst hx'
  step as ⟨a, ha⟩
  subst ha
  unfold math.vectors.pushed
  have hroom : (alloc.vec.Vec.new Usize).length < Usize.max := by simp; scalar_tac
  step as ⟨v, hv'⟩
  have hr := (Reads.nil t.entries.val).push hx
  exact ⟨h.ok.wf _ (List.mem_of_getElem? hx), fun w hw => absurd hw (hv w), [x'.place],
    by simpa [hv'] using hr, hrule⟩

theorem ownedBy_unique {p : Program} {frames : List Frame} {w d d' : Usize}
    (h : OwnedBy p frames w d) (h' : OwnedBy p frames w d') : d = d' := by
  obtain ⟨f, s, hf, hs, hd⟩ := h
  obtain ⟨f', s', hf', hs', hd'⟩ := h'
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  rw [hd] at hd'
  exact Option.some.inj hd'

/-- A term that reads a place first reads what the walk over the rest does. -/
theorem headed_needs {ps : List Place}
    (h : HeadedAt plan.program request t.frames.val t.entries.val place ps node.term) {pl : Place}
    (hn : WalkNeeds .Strict t.entries.val ps pl) : TermNeeds plan request t place node.term pl := by
  intro more α a reads _ hα hrule
  have hb := hn α hα
  cases hterm : node.term with
  | Quantity q =>
    rw [hterm] at h hrule
    obtain ⟨e, w, d, h1, h2, h3, rfl⟩ := h
    simp only [Rule, QuantityRule, h1, h2 α hα] at hrule
    obtain ⟨d', hd', hr⟩ := hrule
    obtain rfl := ownedBy_unique hd' (ownedBy_extend more h3)
    simp only [headed, scaled, Prod.mk.injEq] at hr
    rw [hr.2]
    exact List.mem_cons_of_mem _ hb
  | Magnitude m =>
    rw [hterm] at h hrule
    obtain ⟨q, family, owner, h1, h2⟩ := h
    rcases h2 with ⟨rfl, rfl⟩ | ⟨w, d, rfl, h3, rfl⟩
    · simp [walkReads, Specification.readUntil] at hb
    · simp only [Rule, MagnitudeRule, h1 α hα] at hrule
      obtain ⟨d', hd', hr⟩ := hrule
      obtain rfl := ownedBy_unique hd' (ownedBy_extend more h3)
      simp only [headed, scaled, Prod.mk.injEq] at hr
      rw [hr.2]
      exact List.mem_cons_of_mem _ hb
  | Given x =>
    rw [hterm] at h hrule
    obtain ⟨f, definition, parameter, g, m, e, w, d, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩ := h
    obtain ⟨f', definition', parameter', r1, r2, r3, hr⟩ := hrule
    obtain rfl := Option.some.inj (r1.symm.trans (get_extend more h1))
    obtain rfl := Option.some.inj (r2.symm.trans (definitionAt_extend more h2))
    obtain rfl := Option.some.inj (r3.symm.trans h3)
    rw [h4] at hr
    cases g with
    | Rows rows => simp [givenUnits, dynamicUnits, scalePlaces, walkReads, Specification.readUntil] at hb
    | Invalid n => simp [givenUnits, dynamicUnits, scalePlaces, walkReads, Specification.readUntil] at hb
    | _ =>
      simp only [h5, GivenMeasure, h6, h7 α hα] at hr
      obtain ⟨d', hd', hr⟩ := hr
      obtain rfl := ownedBy_unique hd' (ownedBy_extend more h8)
      simp only [headed, scaled, Prod.mk.injEq] at hr
      rw [hr.2]
      exact List.mem_cons_of_mem _ hb
  | Sized op terms sizing =>
    rw [hterm] at h hrule
    cases sizing with
    | Keep j => exact h.elim
    | Fresh family owner =>
      cases owner with
      | none => exact h.elim
      | some e =>
        obtain ⟨rfl, w, h1⟩ := h
        simp only [Rule, SizedRule, h1 α hα, headed, Prod.mk.injEq] at hrule
        rw [hrule.2]
        exact List.mem_cons_of_mem _ hb
  | _ => rw [hterm] at h; exact h.elim

/-- 7.11, 10.3: a strict operator whose operands depend on a place that is read first. -/
theorem walk_headed_spec (h : At plan request owners pending t place frame node scope) {u : Usize}
    {x : Entry} (hx : t.entries.val[u.val]? = some x) {operands : Operands} {ps : List Place}
    (hops : AreOperands operands ps) (hroom : ps.length < Usize.max)
    (hvalid : ∀ pl ∈ ps, Valid plan.program t.frames.val pl ∧
      (keyAt plan.program t.frames.val pl).Below (keyAt plan.program t.frames.val place))
    (hheaded : HeadedAt plan.program request t.frames.val t.entries.val place ps node.term)
    {w : Walk} (hw : WalkAt .Strict t.entries.val ps w) (hst : hasFrames state = false)
    (strictly : evaluation.steps.Strictly) {f : List Val → Out}
    (hvalue : ∀ vs : Slice Value, List.Forall₂ (fun pl v => ∃ e ∈ t.entries.val, e.place = pl ∧
        e.outcome = .Value v) ps vs.val →
      evaluation.steps.strict_value strictly vs ⦃ o => Wf (needsOf plan.program t.frames.val) o ∧
        OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) o node.ty ∧
        out o = f (vs.val.map val) ⦄)
    (hrule : ∀ α, Agree t.entries.val α → ∀ a reads,
      (a, reads) = headed x.place (strict (ps.map α) f, strictReads α ps) →
      Rule plan.program request t.frames.val α place a reads node.term) :
    evaluation.steps.walk_headed plan.layout t u operands strictly w ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.steps.walk_headed
  have hro := walk_operands_spec h.setting h.ok hops (fun pl hm => (hvalid pl hm).1) hw
  step with hro as ⟨r, hwk⟩
  obtain ⟨hr, hn⟩ := hwk
  cases hneed : r.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hm, hsl, hnd⟩ := hn
    simp only [spec_ok]
    exact ⟨(hvalid pl hm).1, (hvalid pl hm).2, hsl, ⟨ps, hheaded, hr⟩, hst.symm,
      headed_needs hheaded hnd⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hin := hr.inRange
    obtain ⟨places, hplaces, hended⟩ := hr.ended hn
    have hall := strict_all_spec _ (TableOk.card h.setting h.ok) (alloc.vec.Vec.deref t.entries)
      (alloc.vec.Vec.deref r.walk.reads) (by simpa using hin) (by simpa using h.ok.wf)
    step with hall as ⟨s, hs⟩
    rw [deref_val, deref_val] at hs
    have hsa := strict_outcome_spec (TableOk.card h.setting h.ok) strictly hs (f := f)
      (outcomes_wf h.ok hin)
      (Q := fun o => OutcomeIs plan.program t.frames.val
        (keyAt plan.program t.frames.val place) o node.ty) (fun _ => OutcomeIs.veto)
      (fun _ => OutcomeIs.waits)
      (fun hvs => by
        have hv := hvalue (alloc.vec.Vec.deref s.values)
          (by rw [deref_val]; exact hs.entries hr hn hvs)
        rwa [deref_val] at hv)
    step with hsa as ⟨a, haw, haT, har⟩
    unfold evaluation.steps.conclude_headed math.vectors.pushed
    have hnew : (alloc.vec.Vec.new Usize).length < Usize.max := by simp; scalar_tac
    step as ⟨v, hv⟩
    have hle := hr.le
    have happ := append_reads_spec v (alloc.vec.Vec.deref r.walk.reads)
      (by rw [deref_val]; simp [hv]; omega)
    step with happ as ⟨v', hv'⟩
    refine ⟨haw, haT, x.place :: places, ?_, fun α hα => ?_⟩
    · have hone := (Reads.nil t.entries.val).push hx
      simp only [hv', hv, deref_val]
      simpa using hone.append hplaces
    · obtain ⟨-, h2⟩ := hended α hα
      refine hrule α hα _ _ ?_
      unfold headed strictReads
      rw [show walkReads α Out.IsVeto ps = places from h2, har, outcomesOf_out hin,
        ← hr.outs hn hα]
      dsimp only
      rw [show StopsAt .Strict = Out.IsVeto from rfl, strict_readUntil]

end Lemma.Proofs
