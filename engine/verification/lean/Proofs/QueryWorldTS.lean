module
public import Proofs.QueryWorldTSWorld
public import Proofs.QueryWorldTSStepGiven
public import Proofs.QueryWorldTSStepKeyed
public import Proofs.QueryWorldTSPos

/-! Part TS of the finite world (`sim_plan.md` section F): world type soundness. In the world of every
`Ch`, for `Ctx.wideningCh` and for `Ctx.acceptingCh`, a value that is not rigid of a well-typed place
has every type of its expression (`tsOut`), an element of the lists of a well-typed place has the
type of their elements, and a place of a type of an element has none (`tsElem`, `tsElem_none`), and a
place that a well-typed place may read is well typed (`tsRead`).

The proof is one induction over the derivations of the world (`MayOut`, `ElemFrom`, `MayRead'`,
`AStep`, `KeysW`, `AInstanceAt`, `UnitReads`, `ForceOut`), for any world whose request is one
of a plan and whose paths pass through at most the rows of the plan (`TS.Hyp`); the rule of a place
(`Step`) is in the files `QueryWorldTSStep*`, the other rules of the world in
`QueryWorldTSWorld`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The rule of a place -/

theorem step_ok (H : Hyp w A L) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M π rs o) (he : ¬ π.IsElement) : StepOK w A M π rs o := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | boolean => exact stepOK_leaf H h trivial
  | number => exact stepOK_leaf H h trivial
  | text => exact stepOK_leaf H h trivial
  | given => exact stepOK_given H h trivial
  | self => exact stepOK_leaf H h trivial
  | name => exact stepOK_read H h trivial he
  | binder => exact stepOK_read H h trivial he
  | project => exact stepOK_read H h trivial he
  | apply => exact stepOK_apply H h trivial
  | unit => exact stepOK_unit H h trivial
  | prim => exact stepOK_prim H h trivial
  | range => exact stepOK_prim H h trivial
  | lower => exact stepOK_prim H h trivial
  | upper => exact stepOK_prim H h trivial
  | member => exact stepOK_prim H h trivial
  | and => exact stepOK_logic H h trivial
  | or => exact stepOK_logic H h trivial
  | choose => exact stepOK_logic H h trivial
  | violate => exact stepOK_leaf H h trivial
  | list => exact stepOK_leaf H h trivial
  | append => exact stepOK_logic H h trivial
  | map => exact stepOK_iter H h trivial
  | filter => exact stepOK_iter H h trivial
  | sort => exact stepOK_iter H h trivial
  | find => exact stepOK_seek H h trivial
  | any => exact stepOK_seek H h trivial
  | all => exact stepOK_seek H h trivial
  | sum => exact stepOK_fold H h trivial
  | product => exact stepOK_fold H h trivial
  | top => exact stepOK_seek H h trivial
  | first => exact stepOK_seek H h trivial
  | last => exact stepOK_seek H h trivial
  | unique => exact stepOK_keyed H h trivial
  | index => exact stepOK_keyed H h trivial
  | lookup => exact stepOK_keyed H h trivial
  | sizeOf => exact stepOK_sizeOf h ⟨_, _, rfl⟩

/-! ## The keys of `unique` and `index`, read on their own -/

/-- What `KeysW` reads is well typed for elements of a type, and its outcomes are rows. -/
def KeysWOK (w : World) (A : Annotations) (ts : List Thunk) (rs : List Place)
    (os : List Outcome) : Prop :=
  ∀ Φ : Frame, RowsOK w A Φ ts os ∧ ∀ E : Elem,
    (∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0) → ∀ r ∈ rs, Placed w A r

/-- The places that forcing a thunk of a type reads are well typed. -/
theorem thunk_reads_placed {Φ : Frame} {t : Thunk} {T : Ty} {n : Nat}
    (ht : ThunkTyW w.ctx.prog A Φ t T n) : ∀ r ∈ t.reads, Placed w A r := by
  intro r hr
  cases t with
  | ready v => simp [Thunk.reads] at hr
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    obtain ⟨d', Γ', ns', a', -, hP', -⟩ := pending_read ht
    exact fun _ => ⟨d', Γ', ns', a', hP'⟩

theorem keysW_cons_ok (H : Hyp w A L) {t : Thunk} {rest : List Thunk} {j : Instance}
    {ps rr : List Place} {oks os : List Outcome} (h : ForceOK w A t (.val (.inst j)))
    (hp : keyPlaces w.ctx.prog j = some ps) (hl : oks.length = ps.length)
    (hr : KeysWOK w A rest rr os) :
    KeysWOK w A (t :: rest) (t.reads ++ ps ++ rr) (.val (.inst j) :: (oks ++ os)) := by
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => rigid_not_inst h0 j rfl
  intro Φ
  refine ⟨rowsOK_cons (fun E hth => inst_fact (h _ rfl hrig Φ _ 0 hth))
    (by rw [keyPlaces_len hp, hl]) (hr Φ).1, fun E hts r hr' => ?_⟩
  have hth := hts t (List.mem_cons_self)
  rcases List.mem_append.mp hr' with hr' | hr'
  · rcases List.mem_append.mp hr' with hr' | hr'
    · exact thunk_reads_placed hth r hr'
    · have hi := (inst_fact (h _ rfl hrig Φ _ 0 hth)).1
      exact fun _ => keyPlaces_placed H hi hp hr'
  · exact (hr Φ).2 E (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) r hr'

theorem keysW_none_ok {t : Thunk} {rest : List Thunk} {o : Outcome} {rr : List Place}
    {os : List Outcome} (hn : o.NoValue) (hr : KeysWOK w A rest rr os) :
    KeysWOK w A (t :: rest) (t.reads ++ rr) (o :: os) := by
  intro Φ
  refine ⟨rowsOK_none hn, fun E hts r hr' => ?_⟩
  rcases List.mem_append.mp hr' with hr' | hr'
  · exact thunk_reads_placed (hts t List.mem_cons_self) r hr'
  · exact (hr Φ).2 E (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) r hr'

theorem aStep_keys_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool} {v : Value}
    {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hl : OutOK w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (hK : KeysWOK w A ts rs os)
    (ho : strict os (keyedOut w.ctx Φ b) = some o) : StepOK w A M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rs) o := by
  intro _
  have hx' : x = .unique l ∨ x = .index l := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨fun d Γ ns a hP r hr' => ?_, keyedOut_ok H hx hl hv (hK Φ).1 ho⟩
  obtain ⟨pa, E, hPl, hlT, -⟩ := keyed_operand H hx' hP
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact readConcl_keyed H hx' hP (fun _ => ⟨_, _, _, _, hPl⟩)
  · have hts := (valTyW_elems (hl v rfl (not_rigid_of_asList hv) d Γ ns pa hPl _ hlT) hv).2
    exact readConcl_keyed H hx' hP ((hK Φ).2 E hts r hr')

/-! ## The induction -/

mutual

theorem aStep_ok (H : Hyp w A L) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep w M π rs o) : StepOK w A M π rs o :=
  match h with
  | .step hs he _ _ => step_ok H hs he
  | .supplied _ hD hm _ ho => aStep_supplied_ok H hD hm ho
  | .openReads hb _ _ _ _ _ hu => aStep_openReads_ok hb (unitReads_ok H hu)
  | .member hj hD hm hM => aStep_member_ok H (mayOut_ok H hj) hD hm hM
  | .head hl hv hF =>
    aStep_pick_ok H (Or.inl rfl) (mayOut_ok H hl) hv List.mem_cons_self hF
  | .tail hl hv ht hF =>
    aStep_pick_ok H (Or.inr rfl) (mayOut_ok H hl) hv (List.mem_of_getLast? ht) hF
  | .found hl hv ht _ _ hF _ => aStep_found_ok H (mayOut_ok H hl) hv ht hF
  | .keys hx hl hv hK ho => aStep_keys_ok H hx (mayOut_ok H hl) hv (keysW_ok H hK) ho
termination_by structural h

theorem keysW_ok (H : Hyp w A L) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : KeysW w ts rs os) : KeysWOK w A ts rs os :=
  match h with
  | .nil => fun _ => ⟨rowsOK_nil, fun _ _ r hr => by simp at hr⟩
  | .cons hf hp hl _ hr => keysW_cons_ok H (forceOut_ok H hf) hp hl (keysW_ok H hr)
  | .none _ hn hr => keysW_none_ok hn (keysW_ok H hr)
termination_by structural h

theorem aInst_ok (H : Hyp w A L) {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) : InstOK w A i rs :=
  match h with
  | .root => aInst_root_ok
  | .app hi he hm _ => aInst_app_ok H (aInst_ok H hi) he (mayOut_ok H hm)
  | .row hi hD hmm _ ht hf _ => aInst_row_ok H (aInst_ok H hi) hD hmm (elemFrom_ok H ht)
      (forceOut_ok H hf)
termination_by structural h

theorem unitReads_ok (H : Hyp w A L) {f : Key × Nat × Nat × Int} {rs : List Place}
    (h : UnitReads w f rs) : UnitOK w A rs :=
  match h with
  | .size _ hi => unitReads_size_ok (aInst_ok H hi)
  | .list _ _ hi hD hm _ => unitReads_list_ok H (aInst_ok H hi) hD hm
termination_by structural h

theorem mayOut_ok (H : Hyp w A L) {π : Place} {o : Outcome} (h : MayOut w π o) : OutOK w A π o :=
  match h with
  | .step hA hr => (aStep_ok H hA (fun r hr' o' hM => mayOut_ok H (hr r hr' o' hM))).2
  | .free _ _ hv => outOK_rigid hv
  | .split _ _ _ hv => outOK_rigid hv
  | .opened _ _ _ _ hv => outOK_rigid hv
  | .unknown _ hv => outOK_rigid hv
  | .element hk ht ho => mayOut_element_ok hk (elemFrom_ok H ht) (forceOut_ok H ho)
  | .pick hx _ _ ht ho => mayOut_pick_ok H hx (elemFrom_ok H ht) (forceOut_ok H ho)
  | .pickFree _ _ _ hv => outOK_rigid hv
  | .product _ _ ho => mayOut_product_ok H (mayOut_ok H ho)
  | .changing _ _ hv => outOK_rigid hv
termination_by structural h

theorem forceOut_ok (H : Hyp w A L) {t : Thunk} {o : Outcome} (h : ForceOut w t o) :
    ForceOK w A t o :=
  match h with
  | .ready => forceOut_ready_ok
  | .pending hm => forceOut_pending_ok (mayOut_ok H hm)
termination_by structural h

theorem elemFrom_ok (H : Hyp w A L) {π : Place} {t : Thunk} (h : ElemFrom w π t) :
    ElOK w A π t :=
  match h with
  | .list hm hv ht => elemFrom_list_ok (mayOut_ok H hm) hv ht
  | .map _ _ => elemFrom_map_ok H
  | .pass hr hf ht => elemFrom_pass_ok (mayRead_ok H hr) hf (elemFrom_ok H ht)
  | .member hj hD hm _ ht => elemFrom_member_ok H (mayOut_ok H hj) hD hm (elemFrom_ok H ht)
  | .picked hx _ _ hl ht => elemFrom_picked_ok H hx (elemFrom_ok H hl) (elemFrom_ok H ht)
  | .head hl hv _ ht => elemFrom_picked_ok H rfl
      (elemFrom_list_ok (mayOut_ok H hl) hv List.mem_cons_self) (elemFrom_ok H ht)
  | .tail hl hv hlt _ ht => elemFrom_picked_ok H rfl
      (elemFrom_list_ok (mayOut_ok H hl) hv (List.mem_of_getLast? hlt)) (elemFrom_ok H ht)
  | .found hl hv hk _ _ _ _ ht => elemFrom_picked_ok H rfl
      (elemFrom_list_ok (mayOut_ok H hl) hv (List.mem_of_getElem? hk)) (elemFrom_ok H ht)
  | .fallback _ _ _ ht => elemFrom_fallback_ok H (elemFrom_ok H ht)
termination_by structural h

theorem mayRead_ok (H : Hyp w A L) {π ρ : Place} (h : MayRead' w π ρ) : ReadOK w A π ρ :=
  match h with
  | .step hA hr hρ => fun d Γ ns a hP =>
    (aStep_ok H hA (fun r hr' o' hM => mayOut_ok H (hr r hr' o' hM))).1 d Γ ns a hP _ hρ
  | .listOf hb _ => mayRead_listOf_ok H hb
  | .body hb _ _ => mayRead_body_ok H hb
  | .element hk ht => mayRead_element_ok H hk (elemFrom_ok H ht)
  | .pick hx _ _ ht => mayRead_pick_ok H hx (elemFrom_ok H ht)
  | .keyElem hx _ _ ht => mayRead_keyElem_ok H hx (elemFrom_ok H ht)
  | .keyPlace hx _ _ ht hj hk hρ =>
    mayRead_keyPlace_ok H hx (elemFrom_ok H ht) (forceOut_ok H hj) hk hρ
  | .supplied hb _ _ _ _ _ hu hρ => mayRead_supplied_ok hb (unitReads_ok H hu) hρ
termination_by structural h

end

/-! ## Both worlds -/

theorem hyp_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (Ch : Place → Prop) : Hyp (Ctx.wideningCh c A L Ch) A L := ⟨hS, rfl⟩

theorem hyp_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (Ch : Place → Prop) : Hyp (Ctx.acceptingCh c A L Ch) A L := ⟨setup_none hS, rfl⟩

/-- The elements of a type of a list, or of a table with keys, are of the type of its elements. -/
theorem elemTy_elem {P : Program} {Φ : Frame} {t : Thunk} {T : Ty} {E : Elem}
    (hT : T = .list E ∨ ∃ S ps, T = .keyed S ps ∧ E = .inst S) (h : ElemTy P A Φ t T) :
    ThunkTyW P A Φ t (.elem E) 0 := by
  rcases hT with rfl | ⟨S, ps, rfl, rfl⟩
  · exact h
  · exact h

end TS

/-! ## The statements of TS -/

theorem tsOut (c : Ctx) (A : Annotations) (L : Limits) : TsOut c A L := by
  intro hS Ch π v d Γ ns a h hr hP T hT
  exact TS.mayOut_ok (TS.hyp_widening hS Ch) h v rfl hr d Γ ns a hP T hT

theorem tsElem (c : Ctx) (A : Annotations) (L : Limits) : TsElem c A L := by
  intro hS Ch π t d Γ ns a h hP E hT
  have hE := TS.elemFrom_ok (TS.hyp_widening hS Ch) h d Γ ns a hP
  rcases hT with hT | ⟨S, ps, hT, rfl⟩
  · exact TS.elemTy_elem (Or.inl rfl) (hE _ hT)
  · exact TS.elemTy_elem (Or.inr ⟨S, ps, rfl, rfl⟩) (hE _ hT)

/-- TS, elements, the stronger form: a well-typed place of a type of an element has no element. -/
theorem tsElem_none {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {Ch : Place → Prop} {π : Place} {t : Thunk} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (h : ElemFrom (Ctx.wideningCh c A L Ch) π t) (hP : PlaceTyW c.prog A π d Γ ns a) {E : Elem}
    (hT : Typed c.prog Γ π.expr (.elem E)) : False :=
  TS.elemTy_of_elem (TS.elemFrom_ok (TS.hyp_widening hS Ch) h d Γ ns a hP _ hT)

theorem tsRead (c : Ctx) (A : Annotations) (L : Limits) : TsRead c A L := by
  intro hS Ch π ρ d Γ ns a h hP hn
  exact (TS.mayRead_ok (TS.hyp_widening hS Ch) h d Γ ns a hP).1 hn

theorem tsOutA (c : Ctx) (A : Annotations) (L : Limits) : TsOutA c A L := by
  intro hS Ch π v d Γ ns a h hr hP T hT
  exact TS.mayOut_ok (TS.hyp_accepting hS Ch) h v rfl hr d Γ ns a hP T hT

theorem tsElemA (c : Ctx) (A : Annotations) (L : Limits) : TsElemA c A L := by
  intro hS Ch π t d Γ ns a h hP E hT
  have hE := TS.elemFrom_ok (TS.hyp_accepting hS Ch) h d Γ ns a hP
  rcases hT with hT | ⟨S, ps, hT, rfl⟩
  · exact TS.elemTy_elem (Or.inl rfl) (hE _ hT)
  · exact TS.elemTy_elem (Or.inr ⟨S, ps, rfl, rfl⟩) (hE _ hT)

/-- `tsElem_none` for the world of the requests that a plan may accept. -/
theorem tsElemA_none {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {Ch : Place → Prop} {π : Place} {t : Thunk} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (h : ElemFrom (Ctx.acceptingCh c A L Ch) π t) (hP : PlaceTyW c.prog A π d Γ ns a) {E : Elem}
    (hT : Typed c.prog Γ π.expr (.elem E)) : False :=
  TS.elemTy_of_elem (TS.elemFrom_ok (TS.hyp_accepting hS Ch) h d Γ ns a hP _ hT)

theorem tsReadA (c : Ctx) (A : Annotations) (L : Limits) : TsReadA c A L := by
  intro hS Ch π ρ d Γ ns a h hP hn
  exact (TS.mayRead_ok (TS.hyp_accepting hS Ch) h d Γ ns a hP).1 hn

end QueryDepthW

end Lemma.Ir
