module
public import Proofs.QueryWorldTSStepList
public import Proofs.QueryWorldTSStepRead

/-! Part TS of the finite world (`sim_plan.md` section F): the rules of the world that are not those of
`Step` keep the types, each given what the induction proves of its premises: the supplied rows at the
position `0`, the members, elements and keys read on their own, the unknown element, the picks and the
product of a list that may change, forcing, the elements of lists, the reads at the unknown element,
and the instances at paths. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Helpers -/

/-- An element of a type is of the type of an element. -/
theorem elemTy_thunk {P : Program} {Φ : Frame} {t : Thunk} {T : Ty} (h : ElemTy P A Φ t T) :
    ∃ E, ThunkTyW P A Φ t (.elem E) 0 := by
  cases T with
  | elem => exact h.elim
  | list E => exact ⟨E, h⟩
  | keyed S ps => exact ⟨_, h⟩

/-- A read of a `given` that no argument binds: it passes no elements on by the read itself. -/
theorem readConcl_given_none {Φ : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    {Γ : Scope} (hb : Φ.instance.argument l = none) (hp : Placed w A ρ) :
    ReadConcl w A ⟨Φ, .given l fb⟩ ρ Γ := by
  refine ⟨hp, fun hfl => ?_⟩
  simp only [Place.Flows] at hfl
  obtain ⟨e, Ψ, hΨ, -⟩ := hfl
  rw [hb] at hΨ
  cases hΨ

/-- A frame differs from every extension of it. -/
theorem extend_ne {Φ : Frame} {op : Expr} {t : Thunk} {j : Nat} : Φ.extend op t j ≠ Φ := by
  intro h
  have := congrArg (fun f : Frame => f.bound.length) h
  simp [Frame.extend, Frame.bound] at this

/-- The list that a pick picks from, read in the frame of the pick, and the type of what it picks. -/
theorem picks_operand (H : Hyp w A L) {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l)
    {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a) :
    ∃ pa, PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns pa ∧ ∀ T0, TypedP w.ctx.prog Γ x T0 →
      ∃ T', Typed w.ctx.prog Γ l T' ∧ ∃ E, T0 = .elem E ∧
        ∀ t, ElemTy w.ctx.prog A Φ t T' → ThunkTyW w.ctx.prog A Φ t (.elem E) 0 := by
  cases x with
  | first l' =>
    have hl : l' = l := by simpa [Expr.picksFrom?] using hx
    subst hl
    obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
      (show l' ∈ (Expr.first l').parts by simp [Expr.parts])
    refine ⟨pa, ⟨hpa, hP.2⟩, fun T0 hT0 => ?_⟩
    cases hT0 with
    | first hl => exact ⟨_, hl, _, rfl, fun _ h => h⟩
  | last l' =>
    have hl : l' = l := by simpa [Expr.picksFrom?] using hx
    subst hl
    obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
      (show l' ∈ (Expr.last l').parts by simp [Expr.parts])
    refine ⟨pa, ⟨hpa, hP.2⟩, fun T0 hT0 => ?_⟩
    cases hT0 with
    | last hl => exact ⟨_, hl, _, rfl, fun _ h => h⟩
  | find l' c =>
    have hl : l' = l := by simpa [Expr.picksFrom?] using hx
    subst hl
    obtain ⟨al, ab, -, hal⟩ := occ_operand H hP.1 (show (Expr.find l' c).bodyOp? = some (l', c) from rfl)
    refine ⟨al, ⟨hal, hP.2⟩, fun T0 hT0 => ?_⟩
    cases hT0 with
    | find hl hc => exact ⟨_, hl, _, rfl, fun _ h => h⟩
  | lookup t ks =>
    have hl : t = l := by simpa [Expr.picksFrom?] using hx
    subst hl
    obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
      (show t ∈ (Expr.lookup t ks).parts by simp [Expr.parts])
    refine ⟨pa, ⟨hpa, hP.2⟩, fun T0 hT0 => ?_⟩
    cases hT0 with
    | lookup ht hl hk hw => exact ⟨_, ht, _, rfl, fun _ h => h⟩
  | _ => simp [Expr.picksFrom?] at hx

/-- The element that a pick may be is of the type of the pick. -/
theorem picks_elem (H : Hyp w A L) {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l)
    {t : Thunk} (ht : ElOK w A ⟨Φ, l⟩ t) {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a) {T0 : Ty} (hT0 : TypedP w.ctx.prog Γ x T0) :
    ∃ E, T0 = .elem E ∧ ThunkTyW w.ctx.prog A Φ t (.elem E) 0 := by
  obtain ⟨pa, hPl, hk⟩ := picks_operand H hx hP
  obtain ⟨T', hT', E, rfl, he⟩ := hk T0 hT0
  exact ⟨E, rfl, he t (ht d Γ ns pa hPl T' hT')⟩

/-- What the binder at the position `0` may be bound to: an element of its list, of the type of the
binder. -/
theorem element_elem {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) {t : Thunk} (ht : ElOK w A ⟨Ψ, l⟩ t)
    {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .binder k⟩ d Γ ns a) {T0 : Ty}
    (hT0 : TypedP w.ctx.prog Γ (.binder k) T0) :
    ∃ E, T0 = .elem E ∧ ThunkTyW w.ctx.prog A Φ t (.elem E) 0 := by
  cases hT0 with
  | binder hkT =>
    obtain ⟨E, rfl⟩ := occ_binders hP.1 _ (List.mem_of_getElem? hkT)
    have hth := (frameW_binder hP.2 hk hkT).2 rfl E rfl
    obtain ⟨d', Γ', ns', a', T', hP', hT', -, htr⟩ := pending_inv hth
    exact ⟨E, rfl, elemTy_transport (ht d' Γ' ns' a' hP' T' hT') htr⟩

/-! ## Rules of `AStep` -/

theorem keyOf_rows {Φ : Frame} {l : Nat} : 1 ≤ Key.rows (Φ.keyOf l ++ [.position 0]) := by
  simp [Key.rows, Frame.keyOf, Segment.kind, Key.rowsRev]

theorem aStep_supplied_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl} {o : Outcome}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (ho : Supplied w.ctx w.rowLimit Φ l m.ty o) : StepOK w A M ⟨Φ, .given l fb⟩ [] o := by
  intro _
  refine ⟨fun _ _ _ _ _ r hr => by simp at hr, ?_⟩
  cases ho with
  | shape => exact outOK_violation
  | rows hT hN =>
    rename_i dd
    refine outOK_of ?_
    intro v hv _ d Γ ns a hP T0 hT0
    cases hv
    have hdef := place_def hP
    have hty : m.ty = T0 := by
      cases hT0 with
      | given hT hf =>
        rw [← hdef.2] at hT
        simpa [Program.memberTy, hD, hm] using hT
    have hsup : m.ty.IsSeq ∧ m.ty.Suppliable := by
      rcases hT with h | h <;> rw [h] <;> exact ⟨trivial, Or.inr (by simp)⟩
    have hself : ∀ T, w.ctx.prog.memberTy d l = some T → T.IsSeq →
        (∀ x ∈ fb.toList.zip a.parts, x.2.length ≤ a.length) ∧ (T.Suppliable → L.rows ≤ a.length) :=
      occ_self H hP.1
    have hmT : w.ctx.prog.memberTy d l = some m.ty := by
      rw [← hdef.1, ← hdef.2]
      simp [Program.memberTy, hD, hm]
    have hlen : L.rows ≤ a.length := (hself _ hmT hsup.1).2 hsup.2
    have h1 : 1 ≤ L.rows := by
      have := keyOf_rows (Φ := Φ) (l := l)
      rw [H.rows] at hN
      omega
    rw [← hty]
    rcases hT with hT | hT
    · rw [hT]
      refine ValTyW.list (by simp; omega) ?_
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact ThunkTyW.ready (ValTyW.inst (InstTyW.mk (by simp) (by simp))
        (by simp [Instance.definition]))
    · rw [hT]
      obtain ⟨hdd, hmem, hl⟩ := member_row H.setup hD hm hT
      refine ValTyW.list (by simp; omega) ?_
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      refine ThunkTyW.ready (ValTyW.row (InstTyW.mk (by simp) (by simp)) rfl ?_)
      refine ⟨D, m, 0, hD, hmem, by rw [hT, hdd], ?_⟩
      rw [hl, hdd]
      simp [Frame.keyOf]

theorem aStep_openReads_ok {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {rs : List Place} {T : Ty} (hb : Φ.instance.argument l = none) (hu : UnitOK w A rs) :
    StepOK w A M ⟨Φ, .given l fb⟩ rs (w.ctx.raise Φ (.shape T)) := by
  intro _
  refine ⟨fun d Γ ns a hP r hr => readConcl_given_none hb (hu r hr), ?_⟩
  simp only [Ctx.raise]
  exact outOK_violation

/-- A projection through an instance that its operand may be: what it reads and gives. -/
theorem aStep_member_ok (H : Hyp w A L) {R : Value → Prop} {M : Memo} {Φ : Frame} {e1 : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hOe : OutOK w A ⟨Φ, e1⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hM : M ⟨j.frame l, m.expr⟩ = some o) :
    StepOKP R w A M ⟨Φ, .project e1 l ds ty⟩ [⟨Φ, e1⟩, ⟨j.frame l, m.expr⟩] o := by
  intro hr
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => rigid_not_inst h0 j rfl
  have hMr := hr _ (by simp) _ hM
  have key : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .project e1 l ds ty⟩ d Γ ns a →
      (∃ pa, PlaceTyW w.ctx.prog A ⟨Φ, e1⟩ d Γ ns pa) ∧
      ∀ T0, TypedP w.ctx.prog Γ (.project e1 l ds ty) T0 →
        InstTyW w.ctx.prog A j ∧ j.definition ∈ ds ∧ Ty.Sub m.ty.callee T0 := by
    intro d Γ ns a hP
    obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
      (show e1 ∈ (Expr.project e1 l ds ty).parts by simp [Expr.parts])
    refine ⟨⟨pa, hpa, hP.2⟩, fun T0 hT0 => ?_⟩
    cases hT0 with
    | project hT1 hmT hw =>
      obtain ⟨j', hj', hi, S, hS, hjS⟩ := outOK_elem_val hOe hrig ⟨hpa, hP.2⟩ hT1
      cases hj'
      simp only [Elem.instDefs, Option.some.injEq] at hS
      subst hS
      obtain ⟨T', hT', hsub⟩ := hmT _ hjS
      have hty : m.ty = T' := by simpa [Program.memberTy, hD, hm] using hT'
      exact ⟨hi, hjS, hty ▸ hsub⟩
  refine ⟨fun d Γ ns a hP r hr' => ?_, outOKP_of ?_⟩
  · obtain ⟨⟨pa, hpa⟩, hk⟩ := key d Γ ns a hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact readConcl_noflow hpa (by simp [Place.Flows])
    · obtain ⟨T0, hP0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
      obtain ⟨hi, -, -⟩ := hk T0 hP0
      obtain ⟨hP', hT'⟩ := placed_member H hi hD hm
      refine readConcl_typed hP' hT' (fun _ T hT t ht => ?_)
      obtain ⟨T1, hs, hP1⟩ := Typed.principal hT
      obtain ⟨-, -, hsub⟩ := hk T1 hP1
      exact elemTy_transport ht (transports_callee (hsub.trans hs))
  · intro v hv hrig' d Γ ns a hP T0 hT0
    subst hv
    obtain ⟨-, hk⟩ := key d Γ ns a hP
    obtain ⟨hi, hjS, hsub⟩ := hk T0 hT0
    obtain ⟨hP', hT'⟩ := placed_member H hi hD hm
    have hv := hMr v rfl hrig' _ _ _ _ hP' _ hT'
    have hlen : (A.member j.definition l).length ≤ a.length := occ_self H hP.1 _ hjS
    exact valTyW_mono (valTyW_transport hv (transports_callee hsub)) hlen

/-- A pick (`first`, `last`) of an element of a list that its operand may be. -/
theorem aStep_pick_ok (H : Hyp w A L) {R : Value → Prop} {M : Memo} {Φ : Frame} {x l : Expr}
    (hx : x = .first l ∨ x = .last l) {v : Value} {ts : List Thunk} {t : Thunk} {rt : List Place}
    {o : Outcome} (hl : OutOK w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : t ∈ ts)
    (h : Forces M t rt o) : StepOKP R w A M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rt) o := by
  intro hr
  have hpx : x.picksFrom? = some l := by rcases hx with rfl | rfl <;> rfl
  have key : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∀ T0,
      TypedP w.ctx.prog Γ x T0 → ∃ E, T0 = .elem E ∧ ThunkTyW w.ctx.prog A Φ t (.elem E) 0 := by
    intro d Γ ns a hP T0 hT0
    obtain ⟨pa, hPl, hk⟩ := picks_operand H hpx hP
    obtain ⟨T', hT', E, rfl, he⟩ := hk T0 hT0
    obtain ⟨-, hts⟩ := valTyW_elems (hl v rfl (not_rigid_of_asList hv) d Γ ns pa hPl T' hT') hv
    exact ⟨E, rfl, he t (hts t ht)⟩
  have hrt : ∀ r ∈ rt, ∀ o', M r = some o' → OutOKP R w A r o' :=
    fun r hr' => hr r (List.mem_cons_of_mem _ hr')
  refine ⟨fun d Γ ns a hP r hr' => ?_, outOKP_of ?_⟩
  · rcases List.mem_cons.mp hr' with rfl | hr'
    · obtain ⟨pa, hPl, -⟩ := picks_operand H hpx hP
      refine readConcl_noflow hPl ?_
      rcases hx with rfl | rfl <;> simp [Place.Flows]
    · obtain ⟨T0, hP0⟩ := typedP_of H hP (by rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
      obtain ⟨E, rfl, hth⟩ := key d Γ ns a hP T0 hP0
      exact readConcl_thunk ((forces_ok h hrt hth).1 r hr') (fun _ h0 => (elemTy_of_elem h0).elim)
  · intro v' hv' hrig d Γ ns a hP T0 hT0
    obtain ⟨E, rfl, hth⟩ := key d Γ ns a hP T0 hT0
    exact valTyW_len _ ((forces_ok h hrt hth).2 v' hv' hrig) (fun h0 => h0)

/-- `find`, read on its own: the list, the conditions up to the element and the element. -/
theorem aStep_found_ok (H : Hyp w A L) {R : Value → Prop} {M : Memo} {Φ : Frame} {l cond : Expr} {v : Value}
    {ts : List Thunk} {k : Nat} {t : Thunk} {rt : List Place} {o : Outcome}
    (hl : OutOK w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts[k]? = some t)
    (h : Forces M t rt o) :
    StepOKP R w A M ⟨Φ, .find l cond⟩
      ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt) o := by
  intro hr
  have hbo : (Expr.find l cond).bodyOp? = some (l, cond) := rfl
  have key : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .find l cond⟩ d Γ ns a → ∀ T0,
      TypedP w.ctx.prog Γ (.find l cond) T0 → ∃ E, T0 = .elem E ∧
        Typed w.ctx.prog Γ l (.list E) ∧
        Typed w.ctx.prog (Γ.push (.elem E)) cond (.elem .boolean) ∧
        ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0 := by
    intro d Γ ns a hP T0 hT0
    cases hT0 with
    | find hl' hc =>
      obtain ⟨al, ab, -, hal⟩ := occ_operand H hP.1 hbo
      exact ⟨_, rfl, hl', hc, (operand_elems hl hv ⟨hal, hP.2⟩ hl').2⟩
  have hrt : ∀ r ∈ rt, ∀ o', M r = some o' → OutOKP R w A r o' :=
    fun r hr' => hr r (List.mem_append_right _ hr')
  have htm : t ∈ ts := List.mem_of_getElem? ht
  refine ⟨fun d Γ ns a hP r hr' => ?_, outOKP_of ?_⟩
  · obtain ⟨T0, hP0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    obtain ⟨E, rfl, hl', hc, hts⟩ := key d Γ ns a hP _ hP0
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · obtain ⟨al, ab, -, hal⟩ := occ_operand H hP.1 hbo
        exact readConcl_noflow ⟨hal, hP.2⟩ (by simp [Place.Flows])
      · exact readConcl_element H hP hbo hl' hc
          (fun t' ht' => hts t' (List.mem_of_mem_take ht')) hr'
    · exact readConcl_thunk ((forces_ok h hrt (hts t htm)).1 r hr')
        (fun _ h0 => (elemTy_of_elem h0).elim)
  · intro v' hv' hrig d Γ ns a hP T0 hT0
    obtain ⟨E, rfl, -, -, hts⟩ := key d Γ ns a hP T0 hT0
    exact valTyW_len _ ((forces_ok h hrt (hts t htm)).2 v' hv' hrig) (fun h0 => h0)

/-! ## Rules of `MayOut` -/

theorem mayOut_element_ok {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    {t : Thunk} {o : Outcome} (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op))
    (ht : ElOK w A ⟨Ψ, l⟩ t) (ho : ForceOK w A t o) : OutOK w A ⟨Φ, .binder k⟩ o := by
  refine outOK_of ?_
  intro v hv hrig d Γ ns a hP T0 hT0
  obtain ⟨E, rfl, hth⟩ := element_elem hk ht hP hT0
  exact valTyW_len _ (ho v hv hrig Φ _ 0 hth) (fun h0 => h0)

theorem mayOut_pick_ok (H : Hyp w A L) {Φ : Frame} {x l : Expr} {t : Thunk} {o : Outcome}
    (hx : x.picksFrom? = some l) (ht : ElOK w A ⟨Φ, l⟩ t) (ho : ForceOK w A t o) :
    OutOK w A ⟨Φ, x⟩ o := by
  refine outOK_of ?_
  intro v hv hrig d Γ ns a hP T0 hT0
  obtain ⟨E, rfl, hth⟩ := picks_elem H hx ht hP hT0
  exact valTyW_len _ (ho v hv hrig Φ _ 0 hth) (fun h0 => h0)

theorem mayOut_product_ok (H : Hyp w A L) {Φ : Frame} {l b : Expr} {o : Outcome}
    (ho : OutOK w A ⟨Φ.extend (.product l b) (.pending l Φ) 0, b⟩ o) :
    OutOK w A ⟨Φ, .product l b⟩ o := by
  refine outOK_of ?_
  intro v hv hrig d Γ ns a hP T0 hT0
  cases hT0 with
  | product hl hb hT =>
    obtain ⟨ab, hPb⟩ := placed_body_zero H hP rfl hl hb (.product l b)
    subst hv
    obtain ⟨j, -, -, S, hS, -⟩ := outOK_elem_val ho hrig hPb hb
    rcases hT with rfl | rfl <;> simp [Elem.instDefs] at hS

/-! ## Forcing -/

theorem forceOut_ready_ok {v : Value} : ForceOK w A (.ready v) (.val v) := by
  intro v' hv' _ Φ T n ht
  cases hv'
  cases ht with
  | ready h => exact h

theorem forceOut_pending_ok {e : Expr} {Ψ : Frame} {o : Outcome} (h : OutOK w A ⟨Ψ, e⟩ o) :
    ForceOK w A (.pending e Ψ) o := by
  intro v hv hrig Φ T n ht
  subst hv
  exact pending_val ht h hrig

/-! ## Elements of lists -/

theorem elemFrom_list_ok {π : Place} {v : Value} {ts : List Thunk} {t : Thunk}
    (h : OutOK w A π (.val v)) (hv : v.asList? = some ts) (ht : t ∈ ts) : ElOK w A π t := by
  intro d Γ ns a hP T hT
  exact (valTyW_elems (h v rfl (not_rigid_of_asList hv) d Γ ns a hP T hT) hv).2 t ht

theorem elemFrom_map_ok (H : Hyp w A L) {Φ : Frame} {l b : Expr} :
    ElOK w A ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) (.pending l Φ) 0)) := by
  intro d Γ ns a hP T hT
  obtain ⟨T0, hs, hP0⟩ := Typed.principal hT
  refine elemTy_sub ?_ hs
  cases hP0 with
  | map hl hb =>
    obtain ⟨ab, hPb⟩ := placed_body_zero H hP rfl hl hb (.map l b)
    exact ThunkTyW.pending hPb.2 hPb.1 hb (fun h0 => h0.elim)
      (transports_same (Ty.Sub.refl _) rfl)

theorem elemFrom_pass_ok {π ρ : Place} {t : Thunk} (hr : ReadOK w A π ρ) (hf : Place.Flows π ρ)
    (ht : ElOK w A ρ t) : ElOK w A π t := by
  intro d Γ ns a hP T hT
  obtain ⟨d', Γ', ns', a', T', hP', hT', he⟩ := (hr d Γ ns a hP).2 hf T hT
  exact he t (ht d' Γ' ns' a' hP' T' hT')

/-- An element of the member of an instance that the operand of a projection may be is of the type
of the elements of the projection. -/
theorem elemFrom_member_ok (H : Hyp w A L) {Φ : Frame} {e1 : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} {j : Instance} {D : Definition} {m : MemberDecl} {t : Thunk}
    (hOe : OutOK w A ⟨Φ, e1⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (ht : ElOK w A ⟨j.frame l, m.expr⟩ t) : ElOK w A ⟨Φ, .project e1 l ds ty⟩ t := by
  intro d Γ ns a hP T hT
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => rigid_not_inst h0 j rfl
  obtain ⟨T1, hs, hP1⟩ := Typed.principal hT
  obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
    (show e1 ∈ (Expr.project e1 l ds ty).parts by simp [Expr.parts])
  cases hP1 with
  | project hT1 hmT hw =>
    obtain ⟨j', hj', hi, S, hS, hjS⟩ := outOK_elem_val hOe hrig ⟨hpa, hP.2⟩ hT1
    cases hj'
    simp only [Elem.instDefs, Option.some.injEq] at hS
    subst hS
    obtain ⟨T', hT', hsub⟩ := hmT _ hjS
    have hty : m.ty = T' := by simpa [Program.memberTy, hD, hm] using hT'
    obtain ⟨hP', hT''⟩ := placed_member H hi hD hm
    exact elemTy_transport (ht _ _ _ _ hP' _ hT'')
      (transports_callee ((hty ▸ hsub).trans hs))

/-- What a pick may pick is of a type of an element, so its lists, and those of the pick, have no
elements: an element passed on through it is of every type. -/
theorem elemFrom_picked_ok (H : Hyp w A L) {Φ : Frame} {x l e : Expr} {Ψ : Frame} {t : Thunk}
    (hx : x.picksFrom? = some l) (hl : ElOK w A ⟨Φ, l⟩ (.pending e Ψ)) (ht : ElOK w A ⟨Ψ, e⟩ t) :
    ElOK w A ⟨Φ, x⟩ t := by
  intro d Γ ns a hP T hT
  obtain ⟨T0, -, hP0⟩ := Typed.principal hT
  obtain ⟨E, rfl, hth⟩ := picks_elem H hx hl hP hP0
  obtain ⟨d', Γ', ns', a', T', hP', hT', -, htr⟩ := pending_inv hth
  exact (elemTy_of_elem (elemTy_transport (ht d' Γ' ns' a' hP' T' hT') htr)).elim

/-- An element of the fallback of a `given` is of the type of the elements of the `given`. -/
theorem elemFrom_fallback_ok (H : Hyp w A L) {Φ : Frame} {l : Nat} {e : Expr} {t : Thunk}
    (ht : ElOK w A ⟨Φ, e⟩ t) : ElOK w A ⟨Φ, .given l (some e)⟩ t := by
  intro d Γ ns a hP T hT
  obtain ⟨d', Γ', ns', a', T', hP', hT', he⟩ := fallback_ty H hP T hT
  exact he t (ht d' Γ' ns' a' hP' T' hT')

/-! ## Reads of the world -/

theorem mayRead_listOf_ok (H : Hyp w A L) {Φ : Frame} {e l b : Expr}
    (hb : e.bodyOp? = some (l, b)) : ReadOK w A ⟨Φ, e⟩ ⟨Φ, l⟩ := by
  intro d Γ ns a hP
  refine readConcl_operand H hP hb (fun hfl T0 hT0 => ?_)
  cases e with
  | filter l' c =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases hT0 with
    | filter hl hc => exact ⟨_, hl, fun _ h => h⟩
  | sort l' k dir =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases hT0 with
    | sort hl hk ho => exact ⟨_, hl, fun _ h => h⟩
  | find l' c =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp [Place.Flows] at hfl
  | product l' c =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨-, t, j, hj⟩ := hfl
    exact (extend_ne hj.symm).elim
  | map => simp [Place.Flows] at hfl
  | any => simp [Place.Flows] at hfl
  | all => simp [Place.Flows] at hfl
  | sum => simp [Place.Flows] at hfl
  | _ => simp [Expr.bodyOp?] at hb

theorem mayRead_body_ok (H : Hyp w A L) {Φ : Frame} {e l b : Expr}
    (hb : e.bodyOp? = some (l, b)) : ReadOK w A ⟨Φ, e⟩ ⟨Φ.extend e (.pending l Φ) 0, b⟩ := by
  intro d Γ ns a hP
  obtain ⟨T0, hP0⟩ := typedP_of H hP (by cases e <;> simp_all [Expr.bodyOp?, Expr.IsSizeOf])
  obtain ⟨E0, Tb, hl, hbT⟩ := bodyOp_typed hP0 hb
  obtain ⟨ab, hPb⟩ := placed_body_zero H hP hb hl hbT e
  by_cases hpr : ∃ l' b', e = .product l' b'
  · obtain ⟨l', b', rfl⟩ := hpr
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases hP0 with
    | product hl' hb' hT =>
      obtain ⟨ab', hPb'⟩ := placed_body_zero H hP rfl hl' hb' (.product _ _)
      exact readConcl_elem hPb' hb'
  · refine readConcl_noflow hPb ?_
    intro hfl
    cases e with
    | filter => simp only [Place.Flows, Place.mk.injEq] at hfl; exact extend_ne hfl.1
    | sort => simp only [Place.Flows, Place.mk.injEq] at hfl; exact extend_ne hfl.1
    | find => exact hfl
    | product => exact hpr ⟨_, _, rfl⟩
    | map => exact hfl
    | any => exact hfl
    | all => exact hfl
    | sum => exact hfl
    | _ => simp [Expr.bodyOp?] at hb

theorem mayRead_element_ok (H : Hyp w A L) {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame}
    {op e : Expr} {Ψ' : Frame} (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op))
    (ht : ElOK w A ⟨Ψ, l⟩ (.pending e Ψ')) : ReadOK w A ⟨Φ, .binder k⟩ ⟨Ψ', e⟩ := by
  intro d Γ ns a hP
  obtain ⟨T0, hP0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  obtain ⟨E, rfl, hth⟩ := element_elem hk ht hP hP0
  exact readConcl_thunk (pending_read hth) (fun _ h0 => (elemTy_of_elem h0).elim)

theorem mayRead_pick_ok (H : Hyp w A L) {Φ : Frame} {x l e : Expr} {Ψ' : Frame}
    (hx : x.picksFrom? = some l) (ht : ElOK w A ⟨Φ, l⟩ (.pending e Ψ')) :
    ReadOK w A ⟨Φ, x⟩ ⟨Ψ', e⟩ := by
  intro d Γ ns a hP
  obtain ⟨T0, hP0⟩ := typedP_of H hP (by cases x <;> simp_all [Expr.picksFrom?, Expr.IsSizeOf])
  obtain ⟨E, rfl, hth⟩ := picks_elem H hx ht hP hP0
  exact readConcl_thunk (pending_read hth) (fun _ h0 => (elemTy_of_elem h0).elim)

/-- A read of `unique` or `index`: only the list of `index` passes its elements on. -/
theorem readConcl_keyed (H : Hyp w A L) {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a)
    {ρ : Place} (hp : Placed w A ρ) : ReadConcl w A ⟨Φ, x⟩ ρ Γ := by
  refine ⟨hp, fun hfl => ?_⟩
  rcases hx with rfl | rfl
  · exact hfl.elim
  · simp only [Place.Flows] at hfl
    subst hfl
    refine (readConcl_part H hP rfl (by simp [Expr.IsGiven]) (by simp [Expr.parts])
      (fun _ T0 hT0 => ?_)).2 rfl
    cases hT0 with
    | index hl hs hk hw =>
      rename_i E s ps
      refine ⟨_, hl, fun t ht => thunkTyW_sub ht (Ty.Sub.elem ?_)⟩
      cases E with
      | inst s' =>
        simp only [Elem.instDefs, Option.some.injEq] at hs
        subst hs
        exact Elem.Sub.refl _
      | row d' =>
        simp only [Elem.instDefs, Option.some.injEq] at hs
        subst hs
        exact Elem.Sub.row (Finset.mem_singleton_self _)
      | _ => simp [Elem.instDefs] at hs

/-- The list operand of `unique` and `index`, in the frame of the place, with the type of its
elements. -/
theorem keyed_operand (H : Hyp w A L) {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a) :
    ∃ pa E, PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns pa ∧ Typed w.ctx.prog Γ l (.list E) ∧
      ∃ S, E.instDefs = some S := by
  have hpart : l ∈ x.parts := by rcases hx with rfl | rfl <;> simp [Expr.parts]
  obtain ⟨pa, hpa⟩ := occ_part H hP.1 (by rcases hx with rfl | rfl <;> rfl)
    (by rcases hx with rfl | rfl <;> simp [Expr.IsGiven]) hpart
  obtain ⟨T0, hP0⟩ := typedP_of H hP (by rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
  rcases hx with rfl | rfl
  · cases hP0 with
    | unique hl hs hk => exact ⟨pa, _, ⟨hpa, hP.2⟩, hl, _, hs⟩
  · cases hP0 with
    | index hl hs hk hw => exact ⟨pa, _, ⟨hpa, hP.2⟩, hl, _, hs⟩

theorem mayRead_keyElem_ok (H : Hyp w A L) {Φ : Frame} {x l e : Expr} {Ψ' : Frame}
    (hx : x = .unique l ∨ x = .index l) (ht : ElOK w A ⟨Φ, l⟩ (.pending e Ψ')) :
    ReadOK w A ⟨Φ, x⟩ ⟨Ψ', e⟩ := by
  intro d Γ ns a hP
  obtain ⟨pa, E, hPl, hl, -⟩ := keyed_operand H hx hP
  have hth : ThunkTyW w.ctx.prog A Φ (.pending e Ψ') (.elem E) 0 := ht d Γ ns pa hPl _ hl
  obtain ⟨d', Γ', ns', a', -, hP', -, -⟩ := pending_read hth
  exact readConcl_keyed H hx hP (fun _ => ⟨d', Γ', ns', a', hP'⟩)

theorem mayRead_keyPlace_ok (H : Hyp w A L) {Φ : Frame} {x l : Expr} {t : Thunk} {j : Instance}
    {ps : List Place} {ρ : Place} (hx : x = .unique l ∨ x = .index l) (ht : ElOK w A ⟨Φ, l⟩ t)
    (hj : ForceOK w A t (.val (.inst j))) (hk : keyPlaces w.ctx.prog j = some ps) (hρ : ρ ∈ ps) :
    ReadOK w A ⟨Φ, x⟩ ρ := by
  intro d Γ ns a hP
  obtain ⟨pa, E, hPl, hl, -⟩ := keyed_operand H hx hP
  have hth : ThunkTyW w.ctx.prog A Φ t (.elem E) 0 := ht d Γ ns pa hPl _ hl
  have hi : InstTyW w.ctx.prog A j :=
    valTyW_inst (hj _ rfl (fun h0 => rigid_not_inst h0 j rfl) Φ _ 0 hth)
  obtain ⟨D, hD, hps⟩ := BoundProof.keyPlaces_mem hk
  obtain ⟨l', m, hm, rfl⟩ := hps ρ hρ
  obtain ⟨hP', -⟩ := placed_member H hi hD hm
  exact readConcl_keyed H hx hP (fun _ => ⟨_, _, _, _, hP'⟩)

theorem mayRead_supplied_ok {Φ : Frame} {l : Nat} {fb : Option Expr}
    {rs : List Place} {ρ : Place} (hb : Φ.instance.argument l = none) (hu : UnitOK w A rs)
    (hρ : ρ ∈ rs) : ReadOK w A ⟨Φ, .given l fb⟩ ρ :=
  fun _ _ _ _ _ => readConcl_given_none hb (hu ρ hρ)

/-! ## Instances at paths, and units -/

theorem aInst_root_ok : InstOK w A (.mk w.ctx.prog.root [] []) [] :=
  ⟨InstTyW.mk (by simp) (by simp), fun r hr => by simp at hr⟩

theorem aInst_app_ok (H : Hyp w A L) {i j : Instance} {n : Nat} {l : Option Nat} {e : Expr}
    {rs : List Place} (hi : InstOK w A i rs)
    (he : w.ctx.evidence.application i.definition n = some (l, e))
    (h : OutOK w A ⟨i.frameOf l, e⟩ (.val (.inst j))) : InstOK w A j (rs ++ [⟨i.frameOf l, e⟩]) := by
  have hS := H.setup
  obtain ⟨D, hD', r, hr, rfl, o, ho, hflag, rfl, f', args', hfa⟩ :=
    (hS.agrees.2.2 _ _ _ _).1 he
  have hoccs : o ∈ D.occs A i.definition 0 := by
    unfold Definition.occs Definition.roots
    exact List.mem_flatMap.mpr ⟨r.2, List.mem_map.mpr ⟨r, hr, rfl⟩, ho⟩
  have hocc := infra.occOfOccs w.ctx A L i.definition D o hS hD' hoccs hflag
  obtain ⟨T, hTy⟩ := infra.occTyped w.ctx A L i.definition _ [] _ _ hS hocc
    (by rw [hfa]; simp [Expr.IsSizeOf])
  have hP : PlaceTyW w.ctx.prog A ⟨i.frameOf r.1, o.1⟩ i.definition ⟨i.definition, []⟩ []
      o.2.2.2 := ⟨hocc, frameW_of hi.1 r.1⟩
  refine ⟨valTyW_inst (h _ rfl (fun h0 => rigid_not_inst h0 j rfl) _ _ _ _ hP T hTy), ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hi.2 p hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact fun _ => ⟨_, _, _, _, hP⟩

theorem aInst_row_ok (H : Hyp w A L) {i r : Instance} {l : Nat} {D : Definition}
    {m : MemberDecl} {t : Thunk} {rs : List Place} (hi : InstOK w A i rs)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
    (ht : ElOK w A ⟨i.frame l, m.expr⟩ t) (h : ForceOK w A t (.val (.inst r))) :
    InstOK w A r (rs ++ [⟨i.frame l, m.expr⟩] ++ t.reads) := by
  obtain ⟨hP, hT⟩ := placed_member H hi.1 hD hmm
  obtain ⟨E, hth⟩ := elemTy_thunk (ht _ _ _ _ hP _ hT)
  refine ⟨valTyW_inst (h _ rfl (fun h0 => rigid_not_inst h0 r rfl) _ _ 0 hth), ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact hi.2 p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact fun _ => ⟨_, _, _, _, hP⟩
  · cases t with
    | ready v => simp [Thunk.reads] at hp
    | pending e Ψ =>
      simp only [Thunk.reads, List.mem_singleton] at hp
      subst hp
      obtain ⟨d', Γ', ns', a', -, hP', -⟩ := pending_read hth
      exact fun _ => ⟨d', Γ', ns', a', hP'⟩

theorem unitReads_size_ok {i : Instance} {rs : List Place} {m u : Nat} (hi : InstOK w A i rs) :
    UnitOK w A (rs ++ [⟨i.sizeFrame, .sizeOf m u⟩]) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hi.2 p hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact fun h0 => (h0 m u rfl).elim

theorem unitReads_list_ok (H : Hyp w A L) {i : Instance} {rs : List Place} {l : Nat}
    {D : Definition} {m : MemberDecl} (hi : InstOK w A i rs)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m) :
    UnitOK w A (rs ++ [⟨i.frame l, m.expr⟩]) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hi.2 p hp
  · simp only [List.mem_singleton] at hp
    subst hp
    obtain ⟨hP, -⟩ := placed_member H hi.1 hD hm
    exact fun _ => ⟨_, _, _, _, hP⟩

end TS

end QueryDepthW

end Lemma.Ir
