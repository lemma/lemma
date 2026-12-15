module
public import Proofs.QueryRankStepBasic
public import Proofs.QueryRankStepRead
public import Proofs.QueryRankStepIter
public import Proofs.QueryRankStepGiven
public import Proofs.QueryRankWorldAnswer

/-! Part R of the finite world (`sim_plan.md` section F): the rank of world places. In the world of
every `Ch`, for `Ctx.wideningCh` and for `Ctx.acceptingCh`, a good place reads good places below it
in `μ`, the elements of its lists are below it, and its values are below it (`RankedWorld`,
`ranked_widening`, `ranked_accepting`); the places of an answer are good in both worlds
(`answer_good_widening`, `answer_good_accepting`).

The proof is one induction over the derivations of the world (`MayOut`, `ElemFrom`, `MayRead'`,
`AStep`, `KeysW`, `AInstanceAt`, `UnitReads`, `ForceOut`), for any world with `TS.Hyp w A L`.
The rule of a place (`Step`) is in the files by group: `QueryRankStepBasic` (`RKB`),
`QueryRankStepRead` (`RKR`, with the keys of `unique` and `index`), `QueryRankStepIter` (`RKI`),
`QueryRankStepGiven` (`RKP`, with the paths of units); the answer in `QueryRankWorldAnswer`
(`RKA`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The rule of a place -/

theorem stepR (H : TS.Hyp w A L) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M π rs o) : RKStep w A M π rs o := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | boolean => exact RKB.stepR_boolean h
  | number => exact RKB.stepR_number h
  | text => exact RKB.stepR_text h
  | given => exact RKP.stepR_given H h
  | self => exact RKB.stepR_self h
  | «name» => exact RKR.stepR_name H h
  | binder => exact RKR.stepR_binder H h
  | project => exact RKR.stepR_project H h
  | apply => exact RKB.stepR_apply H h
  | unit => exact RKB.stepR_unit H h
  | prim => exact RKB.stepR_prim H h
  | range => exact RKB.stepR_range H h
  | lower => exact RKB.stepR_lower H h
  | upper => exact RKB.stepR_upper H h
  | member => exact RKB.stepR_member H h
  | and => exact RKB.stepR_and H h
  | or => exact RKB.stepR_or H h
  | choose => exact RKB.stepR_choose H h
  | violate => exact RKB.stepR_violate H h
  | list => exact RKB.stepR_list H h
  | append => exact RKB.stepR_append H h
  | map => exact RKI.stepR_map H h
  | filter => exact RKI.stepR_filter H h
  | sort => exact RKI.stepR_sort H h
  | find => exact RKI.stepR_find H h
  | any => exact RKI.stepR_any H h
  | all => exact RKI.stepR_all H h
  | sum => exact RKI.stepR_sum H h
  | product => exact RKI.stepR_product H h
  | top => exact RKB.stepR_top H h
  | first => exact RKR.stepR_first H h
  | last => exact RKR.stepR_last H h
  | unique => exact RKR.stepR_unique H h
  | index => exact RKR.stepR_index H h
  | lookup => exact RKB.stepR_lookup H h
  | sizeOf => exact RKB.stepR_sizeOf H h

/-! ## The other rules of the world -/

theorem forceR_ready {v : Value} : RKForce w A (.ready v) (.val v) := by
  intro κ ht v' hv
  cases hv
  cases ht with
  | ready h => exact h

theorem forceR_pending {e : Expr} {Ψ : Frame} {o : Outcome} (h : RKOut w A ⟨Ψ, e⟩ o) :
    RKForce w A (.pending e Ψ) o := by
  intro κ ht
  cases ht with
  | pending hg hle => exact (h hg).mono hle

/-- What an element below a place lower than `π` forces is below `π`. -/
theorem out_below {κ π : Place} {t : Thunk} {o : Outcome} (hg : GoodP w A κ)
    (hlt : μ w A κ < μ w A π) (ht : RKEl w A κ t) (ho : RKForce w A t o) : OutRk w A π o :=
  (ho κ (ht hg)).mono (le_of_lt hlt)

/-- The place of a pending element below a place lower than `π` is good and below `π`. -/
theorem read_below {κ π : Place} {e : Expr} {Ψ : Frame} (hg : GoodP w A κ)
    (hlt : μ w A κ < μ w A π) (ht : RKEl w A κ (.pending e Ψ)) :
    GoodP w A ⟨Ψ, e⟩ ∧ μ w A ⟨Ψ, e⟩ < μ w A π := by
  cases ht hg with
  | pending hg' hle => exact ⟨hg', lt_of_le_of_lt hle hlt⟩

theorem elemR_list {π : Place} {v : Value} {ts : List Thunk} {t : Thunk}
    (hm : RKOut w A π (.val v)) (hv : v.asList? = some ts) (ht : t ∈ ts) : RKEl w A π t :=
  fun hg => RKI.goodV_elems (hm hg v rfl) hv t ht

theorem elemR_map (H : TS.Hyp w A L) {Φ : Frame} {l b : Expr} :
    RKEl w A ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) (.pending l Φ) 0)) := by
  intro hg
  obtain ⟨hg', hlt⟩ := ranked_body H hg (rfl : (Expr.map l b).bodyOp? = some (l, b))
  exact .pending hg' (le_of_lt hlt)

theorem elemR_pass {π ρ : Place} {t : Thunk} (hr : RKRead w A π ρ) (ht : RKEl w A ρ t) :
    RKEl w A π t := by
  intro hg
  obtain ⟨hg', hlt⟩ := hr hg
  exact (ht hg').mono (le_of_lt hlt)

/-- An element of an element that a pick takes from its list is below the pick. -/
theorem elemR_picked (H : TS.Hyp w A L) {Φ : Frame} {x l e : Expr} {Ψ : Frame} {t : Thunk}
    (hx : x.picksFrom? = some l) (hl : RKEl w A ⟨Φ, l⟩ (.pending e Ψ)) (ht : RKEl w A ⟨Ψ, e⟩ t) :
    RKEl w A ⟨Φ, x⟩ t := by
  intro hg
  have hl' := ranked_operand H hg (Or.inr (Or.inl hx))
  obtain ⟨hg', hlt⟩ := read_below hl'.1 hl'.2 hl
  exact (ht hg').mono (le_of_lt hlt)

/-- An element of the fallback of a `given` whose key the request does not supply is below the
`given`. -/
theorem elemR_fallback (H : TS.Hyp w A L) {Φ : Frame} {l : Nat} {e : Expr} {t : Thunk}
    (hreq : w.ctx.req (Φ.keyOf l) = none) (ht : RKEl w A ⟨Φ, e⟩ t) :
    RKEl w A ⟨Φ, .given l (some e)⟩ t := by
  intro hg
  have hnl : ¬ LeafW w ⟨Φ, .given l (some e)⟩ := fun hL => by
    obtain ⟨-, -, -, -, -, -, -, hrq⟩ := RKP.leaf_given hL
    rcases hrq with ⟨n, hn⟩ | h0
    · rw [hn] at hreq
      cases hreq
    · cases h0
  obtain ⟨hgf, hlt⟩ := RKP.fallback_lt H hg hnl
  exact (ht hgf).mono (le_of_lt hlt)

/-! ## The induction -/

mutual

theorem aStepR (H : TS.Hyp w A L) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep w M π rs o) : RKStep w A M π rs o :=
  match h with
  | .step hs _ _ _ => stepR H hs
  | .supplied _ _ _ _ ho => RKP.aStep_supplied ho
  | .openReads _ hD hm _ hsh hf hu => RKP.aStep_openReads H hD hm hsh hf (unitR H hu)
  | .member hj hD hm hM => RKR.aStep_member H hj (mayOutR H hj) hD hm hM
  | .head hl hv hF => RKR.aStep_head H (mayOutR H hl) hv hF
  | .tail hl hv ht hF => RKR.aStep_tail H (mayOutR H hl) hv ht hF
  | .found hl hv ht _ _ hF _ => RKI.aStep_found H hl (mayOutR H hl) hv ht hF
  | .keys hx hl hv hK ho => RKR.aStep_keys H hx hl (mayOutR H hl) hv (keysR H hK) ho
termination_by structural h

theorem keysR (H : TS.Hyp w A L) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : KeysW w ts rs os) : RKR.Keys w A ts rs os :=
  match h with
  | .nil => RKR.keys_nil
  | .cons hf hp hl hk hr =>
    RKR.keys_cons hf (forceR H hf) hp hl (fun n p x hp' hx => mayOutR H (hk n p x hp' hx))
      (keysR H hr)
  | .none _ hn hr => RKR.keys_none hn (keysR H hr)
termination_by structural h

theorem aInstR (H : TS.Hyp w A L) {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) : RKP.Inst w A p i rs :=
  match h with
  | .root => RKP.aInst_root
  | .app hi he hm _ => RKP.aInst_app H hi (aInstR H hi) he hm (mayOutR H hm)
  | .row hi hD hmm hr ht hf _ => RKP.aInst_row H hi (aInstR H hi) hD hmm hr ht (elemR H ht) hf
termination_by structural h

theorem unitR (H : TS.Hyp w A L) {f : Key × Nat × Nat × Int} {rs : List Place}
    (h : UnitReads w f rs) : RKP.Unit w A f rs :=
  match h with
  | .size hκ hi => RKP.unit_size H hκ hi (aInstR H hi)
  | .list hq hκ hi hD hm hr => RKP.unit_list H hq hκ hi (aInstR H hi) hD hm hr
termination_by structural h

theorem mayOutR (H : TS.Hyp w A L) {π : Place} {o : Outcome} (h : MayOut w π o) :
    RKOut w A π o :=
  match h with
  | .step hA hr => fun hg =>
    (aStepR H hA hg (fun r hr' o' hM => ⟨hr r hr' o' hM, mayOutR H (hr r hr' o' hM)⟩)).2
  | .free _ _ hv => fun _ => outRk_rigid hv
  | .split _ _ _ hv => fun _ => outRk_rigid hv
  | .opened _ _ _ _ hv => fun _ => outRk_rigid hv
  | .unknown _ hv => fun _ => outRk_rigid hv
  | .element hk ht ho => fun hg =>
    have hl := ranked_element H hg hk
    out_below hl.1 hl.2 (elemR H ht) (forceR H ho)
  | .pick hx _ _ ht ho => fun hg =>
    have hl := ranked_operand H hg (Or.inr (Or.inl hx))
    out_below hl.1 hl.2 (elemR H ht) (forceR H ho)
  | .pickFree _ _ _ hv => fun _ => outRk_rigid hv
  | .product _ _ ho => fun hg =>
    have hb := ranked_body H hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))
    ((mayOutR H ho) hb.1).mono (le_of_lt hb.2)
  | .changing _ _ hv => fun _ => outRk_rigid hv
termination_by structural h

theorem forceR (H : TS.Hyp w A L) {t : Thunk} {o : Outcome} (h : ForceOut w t o) :
    RKForce w A t o :=
  match h with
  | .ready => forceR_ready
  | .pending hm => forceR_pending (mayOutR H hm)
termination_by structural h

theorem elemR (H : TS.Hyp w A L) {π : Place} {t : Thunk} (h : ElemFrom w π t) : RKEl w A π t :=
  match h with
  | .list hm hv ht => elemR_list (mayOutR H hm) hv ht
  | .map _ _ => elemR_map H
  | .pass hr _ ht => elemR_pass (mayReadR H hr) (elemR H ht)
  | .member _ _ _ hr ht => elemR_pass (mayReadR H hr) (elemR H ht)
  | .picked hx _ _ hl ht => elemR_picked H hx (elemR H hl) (elemR H ht)
  | .head hl hv _ ht =>
    elemR_picked H rfl (elemR_list (mayOutR H hl) hv List.mem_cons_self) (elemR H ht)
  | .tail hl hv hlt _ ht =>
    elemR_picked H rfl (elemR_list (mayOutR H hl) hv (List.mem_of_getLast? hlt)) (elemR H ht)
  | .found hl hv hk _ _ _ _ ht =>
    elemR_picked H rfl (elemR_list (mayOutR H hl) hv (List.mem_of_getElem? hk)) (elemR H ht)
  | .fallback _ hr _ ht => elemR_fallback H hr (elemR H ht)
termination_by structural h

theorem mayReadR (H : TS.Hyp w A L) {π ρ : Place} (h : MayRead' w π ρ) : RKRead w A π ρ :=
  match h with
  | .step hA hr hρ => fun hg =>
    (aStepR H hA hg (fun r hr' o' hM => ⟨hr r hr' o' hM, mayOutR H (hr r hr' o' hM)⟩)).1 _ hρ
  | .listOf hb _ => fun hg => ranked_operand H hg (Or.inl (by simp [hb]))
  | .body hb _ _ => fun hg => ranked_body H hg hb
  | .element hk ht => fun hg =>
    have hl := ranked_element H hg hk
    read_below hl.1 hl.2 (elemR H ht)
  | .pick hx _ _ ht => fun hg =>
    have hl := ranked_operand H hg (Or.inr (Or.inl hx))
    read_below hl.1 hl.2 (elemR H ht)
  | .keyElem hx _ _ ht => fun hg =>
    have hl := ranked_operand H hg (Or.inr (Or.inr hx))
    read_below hl.1 hl.2 (elemR H ht)
  | .keyPlace hx _ _ ht hj hk hρ =>
    RKR.mayRead_keyPlace H hx ht (elemR H ht) hj (forceR H hj) hk hρ
  | .supplied _ hD hm _ hsh hf hu hρ => RKP.mayRead_supplied H hD hm hsh hf (unitR H hu) hρ
termination_by structural h

end

/-! ## The ranked world -/

/-- Every world with `TS.Hyp` is ranked by `μ`. -/
theorem ranked_world (H : TS.Hyp w A L) : RankedWorld w A where
  read hg h := mayReadR H h hg
  step hg h hr := (aStepR H h hg (fun r hr' o' hM => ⟨hr r hr' o' hM, mayOutR H (hr r hr' o' hM)⟩)).1
  operand hg he := ranked_operand H hg he
  project hg := RKR.project_operand H hg
  body hg hb := ranked_body H hg hb
  element hg hk := ranked_element H hg hk
  elem hg h := by
    cases elemR H h hg with
    | pending hg' hle => exact ⟨hg', hle⟩
  out hg h := mayOutR H h hg

/-- **The widening world is ranked**, for every `Ch`. -/
theorem ranked_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (Ch : Place → Prop) : RankedWorld (Ctx.wideningCh c A L Ch) A :=
  ranked_world (TS.hyp_widening hS Ch)

/-- **The accepting world is ranked**, for every `Ch`. -/
theorem ranked_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (Ch : Place → Prop) : RankedWorld (Ctx.acceptingCh c A L Ch) A :=
  ranked_world (TS.hyp_accepting hS Ch)

/-! ## The places of an answer -/

theorem stepHyp {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    RKA.StepHyp c A L :=
  fun h _ => stepR (TS.hyp_widening hS (fun _ => False)) h

/-- **The places of an answer are good in the widening world**, for every `Ch`. -/
theorem answer_good_widening {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (Ch : Place → Prop) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ e ∈ es, GoodP (Ctx.wideningCh c A L Ch) A e.place :=
  RKA.answer_good_widening hS Ch hT (stepHyp hS)

/-- **The places of an answer are good in the accepting world**, for every `Ch`. -/
theorem answer_good_accepting {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (Ch : Place → Prop) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ e ∈ es, GoodP (Ctx.acceptingCh c A L Ch) A e.place :=
  RKA.answer_good_accepting hS Ch hT (stepHyp hS)

end Rank

end QueryDepthW

end Lemma.Ir
