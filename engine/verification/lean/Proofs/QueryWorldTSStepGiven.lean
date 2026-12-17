module
public import Proofs.QueryWorldTSParts

/-! The rules of `given`, of a unit and of the
primitives (`prim`, `range`, `lower`, `upper`, `member`) read well-typed places, and a value they give
that is not rigid has every type of the place: a `given` gives what its argument, the request or its
fallback gives; the others give only rigid values. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

namespace GivenP

/-! ## Values -/

theorem rigid_range_inv {a b : Value} (h : (Value.range a b).Rigid) : a.Rigid ∧ b.Rigid := by
  cases h with
  | scalar hv => simp [view] at hv
  | range ha hb => exact ⟨ha, hb⟩

theorem orderedRange_rigid {a b : Value} (ha : a.Rigid) (hb : b.Rigid) :
    (orderedRange a b).Rigid := by
  unfold orderedRange
  split
  · exact .range hb ha
  · exact .range ha hb

theorem rangeOf_instDefs (r : RangeOf) : r.elem.instDefs = none := by
  cases r <;> rfl

/-- A value of a type of a scalar is rigid. -/
theorem rigid_of_scalar {P : Program} {Φ : Frame} {v : Value} {E : Elem} {n : Nat}
    (h : ValTyW P A Φ v (.elem E) n) (hE : E.instDefs = none) : v.Rigid := by
  by_contra hr
  obtain ⟨j, -, -, S, hS, -⟩ := valTyW_elem_inst h hr
  rw [hE] at hS
  cases hS

theorem elemTy_thunk {P : Program} {Φ : Frame} {t : Thunk} {T : Ty}
    (h : ElemTy P A Φ t T) : ∃ E, ThunkTyW P A Φ t (.elem E) 0 := by
  cases T with
  | elem => exact h.elim
  | list E => exact ⟨E, h⟩
  | keyed S ps => exact ⟨_, h⟩

theorem rangeOut_inv {vs : List Value} {v : Value} (h : rangeOut vs = some (.val v)) :
    ∃ a b, vs = [a, b] ∧ v = orderedRange a b := by
  unfold rangeOut at h
  split at h
  · rename_i a b
    simp only [Option.some.injEq, Outcome.val.injEq] at h
    exact ⟨a, b, rfl, h.symm⟩
  · cases h

theorem endOut_inv {b : Bool} {vs : List Value} {v : Value} (h : endOut b vs = some (.val v)) :
    ∃ lo hi, vs = [.range lo hi] ∧ (v = lo ∨ v = hi) := by
  unfold endOut at h
  split at h
  · rename_i lo hi
    simp only [Option.some.injEq, Outcome.val.injEq] at h
    refine ⟨lo, hi, rfl, ?_⟩
    cases b
    · exact Or.inl (by simpa using h.symm)
    · exact Or.inr (by simpa using h.symm)
  · cases h

theorem primOut_rigid {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {v : Value}
    (h : primOut c Φ op vs = some (.val v)) : v.Rigid := by
  unfold primOut at h
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v' =>
    simp only [Outcome.val.injEq] at hro
    subst hro
    exact QuerySimStepList.flat_rigid (primitiveFlat_flat _ _ _ _ hr)
  | error cause => simp [Ctx.raise] at hro

/-- A value of a supplied scalar is rigid. -/
theorem readsSup_elem_rigid (H : Hyp w A L) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup w.ctx M Φ i l Tm (.elem e) rv rs o) (hi : Φ.instance = i) :
    ∀ v, o = .val v → v.Rigid := by
  intro v hv
  subst hv
  have hT : ValTy w.ctx.prog A Φ v (.elem e) 0 :=
    readsSup_ty (mode := .bounded) H.setup.planned.haccepted.htyped hi h (fun _ h => by cases h) (fun _ h => by cases h)
  cases hT with
  | scalar ho => exact ofElem_rigid _ _ ho
  | inst => cases h
  | row => cases h

theorem readsItems_rigid (H : Hyp w A L) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} (hi : Φ.instance = i) : ∀ {xs : List ReqVal} {rs : List Place}
    {os : List Outcome}, ReadsItems w.ctx M Φ i l Tm e xs rs os →
    ∀ o' ∈ os, ∀ v, o' = .val v → v.Rigid
  | _, _, _, .nil => by simp
  | _, _, _, .cons hx hr => by
    intro o' ho' v hv
    rcases List.mem_cons.mp ho' with rfl | ho'
    · exact readsSup_elem_rigid H hx hi v hv
    · exact readsItems_rigid H hi hr o' ho' v hv

/-- A supplied value that is not rigid has the type of its member. -/
theorem readsSupW (H : Hyp w A L) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} {n : Nat}
    (h : ReadsSup w.ctx M Φ i l Tm T rv rs o) (hi : Φ.instance = i)
    (hw : ∀ E, T = .list E → T.Suppliable → rv.weight ≤ n)
    (hrow : ∀ dd, T = .list (.row dd) → ∃ (D : Definition) (m : MemberDecl),
      w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧ m.ty = T) :
    ∀ v, o = .val v → ¬ v.Rigid → ValTyW w.ctx.prog A Φ v T n := by
  intro v hv hr
  by_cases hT : ∃ e, T = .elem e
  · obtain ⟨e, rfl⟩ := hT
    exact (hr (readsSup_elem_rigid H h hi v hv)).elim
  cases h with
  | wrong _ => simp [Ctx.raise] at hv
  | bool => exact (hT ⟨_, rfl⟩).elim
  | num _ => exact (hT ⟨_, rfl⟩).elim
  | text _ => exact (hT ⟨_, rfl⟩).elim
  | amount => exact (hT ⟨_, rfl⟩).elim
  | ratio => exact (hT ⟨_, rfl⟩).elim
  | range => exact (hT ⟨_, rfl⟩).elim
  | list hs hrd ho =>
    rename_i e items os
    have hsup : (Ty.list e).Suppliable := by
      cases hs with
      | list he _ => exact Or.inl he
    obtain ⟨hty, hlen⟩ := readsItems_ty (mode := .bounded) H.setup.planned.haccepted.htyped hi rfl hrd
    have hrig := readsItems_rigid H hi hrd
    have hn := hw e rfl hsup
    rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hf⟩
    · cases hv
    · obtain ⟨hl, hmem⟩ := mapM_value hm
      cases hf
      cases hv
      refine ValTyW.list ?_ ?_
      · simp only [List.length_map]
        have : items.length ≤ n := hn
        omega
      · intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨x, hx, rfl⟩ := ht
        have hxT : ValTy w.ctx.prog A Φ x (.elem e) 0 := hty _ (hmem x hx)
        have hxr := hrig _ (hmem x hx) x rfl
        cases hxT with
        | scalar ho => exact ThunkTyW.ready (ValTyW.scalar ho)
        | inst => exact (rigid_not_inst hxr _ rfl).elim
        | row => exact (rigid_not_inst hxr _ rfl).elim
  | rowsInst hS =>
    rename_i S dd r
    subst hS
    cases hv
    have hn := hw _ rfl (Or.inr (Or.inl ⟨dd, rfl⟩))
    refine ValTyW.list (by simpa [ReqVal.weight] using hn) ?_
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨j, _, rfl⟩ := ht
    exact ThunkTyW.ready (ValTyW.inst (InstTyW.mk (by simp) (by simp))
      (by simp [Instance.definition]))
  | rowsRow =>
    rename_i dd r
    subst hi
    cases hv
    have hn := hw _ rfl (Or.inr (Or.inr ⟨dd, rfl⟩))
    obtain ⟨D, m, hD, hm, hty⟩ := hrow dd rfl
    obtain ⟨hdd, hmem, hl⟩ := member_row H.setup.planned.haccepted.htyped hD hm hty
    refine ValTyW.list (by simpa [ReqVal.weight] using hn) ?_
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨j, _, rfl⟩ := ht
    refine ThunkTyW.ready (ValTyW.row (InstTyW.mk (by simp) (by simp)) rfl ?_)
    exact ⟨D, m, j + 1, hD, hmem, by rw [hty, hdd], by rw [hl, hdd]⟩

/-! ## Instances at paths -/

theorem instanceAt_ok (H : Hyp w A L) {M : Memo} {p : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt w.ctx M p i rs) (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    InstTyW w.ctx.prog A i ∧ ∀ r ∈ rs, Placed w A r := by
  induction h with
  | root hq => exact ⟨InstTyW.mk (by simp) (by simp), fun r hr' => by simp at hr'⟩
  | @app q p' i j n l e rs hi he hm hp hq ih =>
    obtain ⟨hiT, hrs⟩ := ih (fun r hr' o' hM => hr r (List.mem_append_left _ hr') o' hM)
    obtain ⟨D, hD', rr, hrr, rfl, o, ho, hflag, rfl, f', args', hfa⟩ :=
      (H.setup.agrees.2.2 _ _ _ _).1 he
    have hoccs : o ∈ D.occs A i.definition 0 := by
      unfold Definition.occs Definition.roots
      exact List.mem_flatMap.mpr ⟨rr.2, List.mem_map.mpr ⟨rr, hrr, rfl⟩, ho⟩
    have hA : w.ctx.ann = A := H.setup.ann
    have hocc := infra.occOfOccs w.ctx A L i.definition D o H.setup hD' hoccs hflag
    obtain ⟨T, hTy⟩ := infra.occTyped w.ctx A L i.definition _ [] _ _ H.setup hocc
      (by rw [hfa]; simp [Expr.IsSizeOf])
    have hP : PlaceTyW w.ctx.prog A ⟨i.frameOf rr.1, o.1⟩ i.definition ⟨i.definition, []⟩ []
        o.2.2.2 := ⟨hocc, frameW_of hiT rr.1⟩
    have hout := hr _ (List.mem_append_right _ (List.mem_singleton_self _)) _ hm
    refine ⟨valTyW_inst (hout _ rfl (fun hrig => rigid_not_inst hrig j rfl) _ _ _ _ hP T hTy),
      fun r hr' => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact hrs r hr'
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact fun _ => ⟨_, _, _, _, hP⟩
  | @row q p' i r l k D m ts t rs rt hi hD' hmm hm ht hf hp hq ih =>
    obtain ⟨hiT, hrs⟩ := ih (fun r hr' o' hM =>
      hr r (List.mem_append_left _ (List.mem_append_left _ hr')) o' hM)
    obtain ⟨hPm, hTm⟩ := placed_member H hiT hD' hmm
    have hout := hr _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))) _ hm
    have hV := hout _ rfl (fun hrig => by
      have := Value.Rigid.asList_none hrig
      simp [Value.asList?] at this) _ _ _ _ hPm _ hTm
    obtain ⟨-, hel⟩ := valTyW_elems hV (rfl : (Value.list ts).asList? = some ts)
    obtain ⟨E, hth⟩ := elemTy_thunk (hel t (List.mem_of_getElem? ht))
    obtain ⟨hfr, hfo⟩ := forces_ok hf (fun r hr' o' hM =>
      hr r (List.mem_append_right _ hr') o' hM) hth
    refine ⟨valTyW_inst (hfo _ rfl (fun hrig => rigid_not_inst hrig r rfl)), fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hrs x hx
      · simp only [List.mem_singleton] at hx
        subst hx
        exact fun _ => ⟨_, _, _, _, hPm⟩
    · obtain ⟨d', Γ', ns', a', T', hP, -⟩ := hfr x hx
      exact fun _ => ⟨d', Γ', ns', a', hP⟩

theorem pathRead_placed (H : Hyp w A L) {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead w.ctx M q o rs) (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    ∀ r ∈ rs, Placed w A r := by
  cases h with
  | inst hi _ => exact (instanceAt_ok H hi hr).2
  | missing hi hmp hD hmm hg hb hreq hq hM =>
    obtain ⟨hiT, hrs⟩ := instanceAt_ok H hi (fun r hr' o' hM' =>
      hr r (List.mem_append_left _ hr') o' hM')
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hrs x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact fun _ => ⟨_, _, _, _, (placed_member H hiT hD hmm).1⟩

theorem pathsReadW_placed (H : Hyp w A L) {M : Memo} {wo : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW w.ctx M wo ks os rs)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') : ∀ r ∈ rs, Placed w A r := by
  induction h with
  | nil => intro r hr'; simp at hr'
  | read hok hp _ ih =>
    intro r hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact pathRead_placed H hp (fun x hx o' hM => hr x (List.mem_append_left _ hx) o' hM) r hr'
    · exact ih (fun x hx o' hM => hr x (List.mem_append_right _ hx) o' hM) r hr'
  | wrong hw _ ih => exact ih hr

theorem sizePlace_placed {names : List (Nat × Nat)} {os : List Outcome} {r : Place}
    (h : r ∈ sizePlaces names os) : Placed w A r := by
  obtain ⟨m, u, j, -, rfl⟩ := sizePlaces_mem h
  exact fun hne => absurd rfl (hne m u)

mutual

theorem readsSup_placed (H : Hyp w A L) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup w.ctx M Φ i l Tm T rv rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') : ∀ r ∈ rs, Placed w A r := by
  cases h with
  | wrong _ => intro r hr'; simp at hr'
  | bool => intro r hr'; simp at hr'
  | num _ => intro r hr'; simp at hr'
  | text _ => intro r hr'; simp at hr'
  | amount hs hj hg ho =>
    intro r hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact pathsReadW_placed H hj (fun x hx o' hM => hr x (List.mem_append_left _ hx) o' hM) r hr'
    · exact sizePlace_placed hr'
  | ratio _ _ => intro r hr'; simp at hr'
  | range hs ha hb ho =>
    intro r hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact readsSup_placed H ha (fun x hx o' hM => hr x (List.mem_append_left _ hx) o' hM) r hr'
    · exact readsSup_placed H hb (fun x hx o' hM => hr x (List.mem_append_right _ hx) o' hM) r hr'
  | list hs hrd ho => exact readsItems_placed H hrd hr
  | rowsInst _ => intro r hr'; simp at hr'
  | rowsRow => intro r hr'; simp at hr'

theorem readsItems_placed (H : Hyp w A L) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems w.ctx M Φ i l Tm e xs rs os)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') : ∀ r ∈ rs, Placed w A r := by
  cases h with
  | nil => intro r hr'; simp at hr'
  | cons hx hrd =>
    intro r hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact readsSup_placed H hx (fun x hx' o' hM => hr x (List.mem_append_left _ hx') o' hM) r hr'
    · exact readsItems_placed H hrd (fun x hx' o' hM => hr x (List.mem_append_right _ hx') o' hM)
        r hr'

end

/-! ## `given` -/

/-- The thunk of the argument that binds a member of a well-typed instance has the type of the
member. -/
theorem arg_thunk {P : Program} {i : Instance} {l : Nat} {t : Thunk} {D : Definition}
    {m : MemberDecl} (hb : i.argument l = some t) (hi : InstTyW P A i)
    (hD : P.definitions[i.definition]? = some D) (hm : D.member l = some m) :
    ThunkTyW P A (i.frame l) t m.ty (A.member i.definition l).length := by
  obtain ⟨d', p, args⟩ := i
  unfold Instance.argument Instance.arguments at hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hxm := List.mem_of_find?_eq_some hx
  have hxl : x.1 = l := by simpa using List.find?_some hx
  cases hi with
  | mk hb' hs =>
    have := hs x hxm D m hD (by rw [hxl]; exact hm)
    rw [hxl] at this
    exact this

/-- What a well-typed `given` is: the expression of a member, at the root of its definition. -/
theorem given_ctx (H : Hyp w A L) {Φ : Frame} {l : Nat} {fb : Option Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, .given l fb⟩ d Γ ns a) :
    Γ = ⟨d, []⟩ ∧ ns = [] ∧ a = A.member d l ∧ d = Φ.instance.definition ∧
      ∃ (D : Definition) (m : MemberDecl), w.ctx.prog.definitions[d]? = some D ∧
        D.member l = some m ∧ m.expr = .given l fb ∧
        ∀ T0, TypedP w.ctx.prog Γ (.given l fb) T0 → T0 = m.ty := by
  obtain ⟨hΓ, hns, ha, D, m, hD, hm, hmexpr, hml⟩ :=
    infra.occGivenRoot w.ctx A L d Γ ns l fb a H.setup hP.1
  obtain ⟨hd1, hd2⟩ := place_def hP
  subst hΓ hns
  have hnd := (H.setup.planned.haccepted.htyped.2.2 d D hD).1.1
  have hmem : D.member l = some m := FGiven.member_eq hnd hm hml
  refine ⟨rfl, rfl, ha, by simpa using hd2.symm, D, m, hD, hmem, hmexpr, fun T0 hT0 => ?_⟩
  cases hT0 with
  | given hT hf =>
    simp only [Program.memberTy, hD] at hT
    obtain ⟨a', ha', h⟩ := by simpa using hT
    rw [hmem] at ha'
    cases ha'
    exact h.symm

/-- The elements that a `given` passes on by a read: from the argument that binds it. -/
theorem given_flows (H : Hyp w A L) {Φ : Frame} {l : Nat} {fb : Option Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .given l fb⟩ d Γ ns a) {r : Place}
    (hfl : Place.Flows ⟨Φ, .given l fb⟩ r) (T : Ty) (hT : Typed w.ctx.prog Γ (.given l fb) T) :
    ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A r d' Γ' ns' a' ∧ Typed w.ctx.prog Γ' r.expr T' ∧
      ∀ t, ElemTy w.ctx.prog A r.frame t T' → ElemTy w.ctx.prog A Φ t T := by
  simp only [Place.Flows] at hfl
  obtain ⟨e, Ψ, hb, rfl⟩ := hfl
  · obtain ⟨-, -, -, hd, D, m, hD, hm, -, hT0⟩ := given_ctx H hP
    subst hd
    have hiT := (frameW_inv hP.2).2.1
    have hth := arg_thunk hb hiT hD hm
    obtain ⟨d', Γ', ns', a', T', hP', hT', he⟩ := pending_read hth
    obtain ⟨T0, hs, hTP⟩ := Typed.principal hT
    have h0 := hT0 T0 hTP
    subst h0
    exact ⟨d', Γ', ns', a', T', hP', hT', fun t ht =>
      elemTy_transport (he t ht) (transports_same hs rfl)⟩

end GivenP

/-- A rigid value of a type has it in the world, within every length. -/
theorem valTyW_of_valTy_rigid {P : Program} {Φ : Frame} {v : Value} {T : Ty} {n n' : Nat}
    (h : ValTy P A Φ v T n) (hr : v.Rigid) : ValTyW P A Φ v T n' := by
  cases h with
  | scalar ho => exact .scalar ho
  | _ => exfalso; cases hr with | scalar h => simp [view] at h

open GivenP in
/-- The rules of `given`, for any predicate `R` that holds of every value that is not rigid. -/
theorem stepOKP_given (H : Hyp w A L) {R : Value → Prop} (hR : ∀ v, ¬ v.Rigid → R v) {M : Memo}
    {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.given e) :
    StepOKP R w A M ⟨Φ, e⟩ rs o := by
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact hf.elim
  intro hr
  cases h with
  | givenBound hb hf' =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, outOKP_of fun v hv hrig d Γ ns a hP T0 hT0 => ?_⟩
    · obtain ⟨-, -, -, hd, D, m, hD, hm, -, hT0⟩ := given_ctx H hP
      subst hd
      have hth := arg_thunk hb (frameW_inv hP.2).2.1 hD hm
      refine readConcl_thunk ((forces_ok hf' hr hth).1 r hrm) (fun t' ht' T' hT' => ?_)
      obtain ⟨T0, hs, hTP⟩ := Typed.principal hT'
      have h0 := hT0 T0 hTP
      subst h0
      exact elemTy_transport ht' (transports_same hs rfl)
    · obtain ⟨-, -, ha, hd, D, m, hD, hm, -, hTm⟩ := given_ctx H hP
      subst hd
      have hth := arg_thunk hb (frameW_inv hP.2).2.1 hD hm
      have hv := (forces_ok hf' hr hth).2 v hv hrig
      rw [hTm T0 hT0, ha]
      exact valTyW_frame (Φ := Φ.instance.frame l) (Or.inl rfl) hv
  | @givenSupplied _ _ _ _ _ rv _ _ hb hD' hm' hreq hs =>
    refine ⟨fun d Γ ns a hP r hrm =>
      ⟨readsSup_placed H hs (fun x hx o' hM => (hr x hx o' hM).mono hR) r hrm,
      fun hfl T hT => given_flows H hP hfl T hT⟩,
      outOKP_of fun v hv hrig d Γ ns a hP T0 hT0 => ?_⟩
    obtain ⟨-, -, -, hd, D, m, hD, hm, -, hTm⟩ := given_ctx H hP
    subst hd
    have hDD := Option.some.inj (hD.symm.trans hD')
    subst hDD
    have hmm := Option.some.inj (hm.symm.trans hm')
    subst hmm
    rw [hTm T0 hT0]
    have hself := occ_self H hP.1
    have hw : ∀ E, m.ty = .list E → m.ty.Suppliable → rv.weight ≤ a.length := by
      intro E hE hsup
      have hmT : w.ctx.prog.memberTy Φ.instance.definition l = some m.ty := by
        simp [Program.memberTy, hD, hm]
      exact le_trans (weight_le_rows H.setup hreq) ((hself m.ty hmT (by rw [hE]; trivial)).2 hsup)
    by_cases hrv : v.Rigid
    · subst hv
      exact valTyW_of_valTy_rigid
        (readsSup_ty (mode := .bounded) H.setup.planned.haccepted.htyped rfl hs hw (fun dd _ => ⟨D, m, hD, hm, rfl⟩)) hrv
    · exact readsSupW H hs rfl hw (fun dd _ => ⟨D, m, hD, hm, rfl⟩) v hv hrv
  | @givenFallback _ _ e' _ hb hreq hM =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, outOKP_of fun v hv hrig d Γ ns a hP T0 hT0 => ?_⟩
    · simp only [List.mem_singleton] at hrm
      subst hrm
      exact readConcl_fallback H hP
    · obtain ⟨pa, hpa⟩ := FLogic.exists_mem_zip (hP.1.arity H.setup.planned.haccepted.hshaped)
        (show e' ∈ (Expr.given l (some e')).parts by simp [Expr.parts])
      have hocc := Occ.fallback hP.1 hpa
      cases hT0 with
      | given hT hf0 =>
        have hval := hr _ (List.mem_singleton_self _) _ hM v hv hrig _ _ _ _ ⟨hocc, hP.2⟩ _
          (hf0 e' rfl)
        have hdef := (place_def hP).1
        rw [hdef] at hT
        by_cases hseq : T0.IsSeq
        · exact valTyW_mono hval ((occ_self H hP.1 _ hT hseq).1 _ hpa)
        · exact valTyW_len _ hval hseq
  | givenPresent hb hreq =>
    refine ⟨fun d Γ ns a hP r hrm => by simp at hrm, ?_⟩
    intro v hv
    simp [Ctx.raise] at hv

open GivenP in
theorem stepOK_given (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.given e) : StepOK w A M ⟨Φ, e⟩ rs o :=
  stepOKP_given H (fun _ h => h) h hf

theorem stepOK_unit (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.unit e) : StepOK w A M ⟨Φ, e⟩ rs o := by
  obtain ⟨fs, rfl⟩ : ∃ fs, e = .unit fs := by
    cases e <;> first | exact ⟨_, rfl⟩ | exact hf.elim
  intro hr
  cases h with
  | unit hg hs ho =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, ?_⟩
    · rcases List.mem_append.mp hrm with hrm | hrm
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hrm
        exact readConcl_part H hP (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
          (by simp only [Expr.parts]; exact List.mem_map_of_mem hf)
          (fun hfl => by simp [Place.Flows] at hfl)
      · exact ⟨GivenP.sizePlace_placed hrm, fun hfl => by simp [Place.Flows] at hfl⟩
    · rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, -, hu⟩
      · exact outOK_violation
      · exact outOK_rigid fun v hv => by
          subst hv
          exact QuerySimStepStrict.unitOut_scalar hu

open GivenP in
theorem stepOK_prim (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.prim e) : StepOK w A M ⟨Φ, e⟩ rs o := by
  intro hr
  have hb : ∀ {x : Expr}, Fam.prim x → x.bodyOp? = none := by
    intro x hx; cases x <;> first | rfl | exact hx.elim
  have hg : ∀ {x : Expr}, Fam.prim x → ¬ x.IsGiven := by
    intro x hx; cases x <;> first | exact hx.elim | simp [Expr.IsGiven]
  cases h with
  | prim hgs ho =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrm
      exact readConcl_part H hP (hb hf) (hg hf) hp (fun hfl => by simp [Place.Flows] at hfl)
    · rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, -, hu⟩
      · exact outOK_violation
      · exact outOK_rigid fun v hv => by
          subst hv
          exact primOut_rigid hu
  | @range _ lo hi os o hgs ho =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, ?_⟩
    · have hp : r.expr ∈ (Expr.range lo hi).parts ∧ r.frame = Φ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl <;> simp [Expr.parts]
      obtain ⟨hp, hfr⟩ := hp
      obtain ⟨rf, rx⟩ := r
      simp only at hfr hp
      subst hfr
      exact readConcl_part H hP (hb hf) (hg hf) hp (fun _ T0 hT0 => by
        cases hT0 with
        | range hlo hhi =>
          simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨_, hlo, fun _ h => h.elim⟩
          · exact ⟨_, hhi, fun _ h => h.elim⟩)
    · cases hgs with
      | cons h1 hg2 =>
        cases hg2 with
        | cons h2 hg3 =>
          cases hg3
          rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hu⟩
          · exact outOK_violation
          · intro v hv hrig d Γ ns a hP T hT
            exfalso
            subst hv
            obtain ⟨va, vb, rfl, rfl, rfl⟩ := mapM_value_two hm
            obtain ⟨a', b', hab, rfl⟩ := rangeOut_inv hu
            simp only [List.cons.injEq, and_true] at hab
            obtain ⟨rfl, rfl⟩ := hab
            obtain ⟨T0, -, hP0⟩ := Typed.principal hT
            cases hP0 with
            | range hlo hhi =>
              have hrg : ∀ (x : Expr) (vx : Value) (E : Elem), E.instDefs = none →
                  x ∈ (Expr.range lo hi).parts →
                  Typed w.ctx.prog Γ x (.elem E) → M ⟨Φ, x⟩ = some (.val vx) →
                  (⟨Φ, x⟩ : Place) ∈ [⟨Φ, lo⟩, ⟨Φ, hi⟩] → vx.Rigid := by
                intro x vx E hE hx hxT hxM hxm
                by_contra hnr
                obtain ⟨pa, hpa⟩ := occ_part H hP.1 (hb hf) (hg hf) hx
                exact hnr (rigid_of_scalar (hr _ hxm _ hxM vx rfl hnr _ _ _ _ ⟨hpa, hP.2⟩ _ hxT) hE)
              exact hrig (orderedRange_rigid
                (hrg lo _ _ (rangeOf_instDefs _) (by simp [Expr.parts]) hlo h1 (by simp))
                (hrg hi _ _ (rangeOf_instDefs _) (by simp [Expr.parts]) hhi h2 (by simp)))
  | @lower _ x os o hgs ho =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, ?_⟩
    · simp only [List.mem_singleton] at hrm
      subst hrm
      exact readConcl_part H hP (hb hf) (hg hf) (by simp [Expr.parts]) (fun _ T0 hT0 => by
        cases hT0 with
        | lower hx => exact ⟨_, hx, fun _ h => h.elim⟩)
    · cases hgs with
      | cons h1 hg2 =>
        cases hg2
        rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hu⟩
        · exact outOK_violation
        · intro v hv hrig d Γ ns a hP T hT
          exfalso
          subst hv
          obtain ⟨hl, hmem⟩ := mapM_value hm
          obtain ⟨lo, hi, rfl, hlh⟩ := endOut_inv hu
          have hox : (Outcome.val (.range lo hi)) ∈ [_] := hmem _ (by simp)
          simp only [List.mem_singleton] at hox
          subst hox
          obtain ⟨T0, -, hP0⟩ := Typed.principal hT
          cases hP0 with
          | lower hxT =>
            have hnr : ¬ (Value.range lo hi).Rigid := fun hR => by
              obtain ⟨h1', h2'⟩ := rigid_range_inv hR
              rcases hlh with rfl | rfl
              · exact hrig h1'
              · exact hrig h2'
            obtain ⟨pa, hpa⟩ := occ_part H hP.1 (hb hf) (hg hf) (by simp [Expr.parts] : x ∈ _)
            exact hnr (rigid_of_scalar (hr _ (by simp) _ h1 _ rfl hnr _ _ _ _ ⟨hpa, hP.2⟩ _ hxT)
              rfl)
  | @upper _ x os o hgs ho =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, ?_⟩
    · simp only [List.mem_singleton] at hrm
      subst hrm
      exact readConcl_part H hP (hb hf) (hg hf) (by simp [Expr.parts]) (fun _ T0 hT0 => by
        cases hT0 with
        | upper hx => exact ⟨_, hx, fun _ h => h.elim⟩)
    · cases hgs with
      | cons h1 hg2 =>
        cases hg2
        rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hu⟩
        · exact outOK_violation
        · intro v hv hrig d Γ ns a hP T hT
          exfalso
          subst hv
          obtain ⟨hl, hmem⟩ := mapM_value hm
          obtain ⟨lo, hi, rfl, hlh⟩ := endOut_inv hu
          have hox : (Outcome.val (.range lo hi)) ∈ [_] := hmem _ (by simp)
          simp only [List.mem_singleton] at hox
          subst hox
          obtain ⟨T0, -, hP0⟩ := Typed.principal hT
          cases hP0 with
          | upper hxT =>
            have hnr : ¬ (Value.range lo hi).Rigid := fun hR => by
              obtain ⟨h1', h2'⟩ := rigid_range_inv hR
              rcases hlh with rfl | rfl
              · exact hrig h1'
              · exact hrig h2'
            obtain ⟨pa, hpa⟩ := occ_part H hP.1 (hb hf) (hg hf) (by simp [Expr.parts] : x ∈ _)
            exact hnr (rigid_of_scalar (hr _ (by simp) _ h1 _ rfl hnr _ _ _ _ ⟨hpa, hP.2⟩ _ hxT)
              rfl)
  | @member _ x r' os o hgs ho =>
    refine ⟨fun d Γ ns a hP r hrm => ?_, ?_⟩
    · have hp : r.expr ∈ (Expr.member x r').parts ∧ r.frame = Φ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl <;> simp [Expr.parts]
      obtain ⟨hp, hfr⟩ := hp
      obtain ⟨rf, rx⟩ := r
      simp only at hfr hp
      subst hfr
      exact readConcl_part H hP (hb hf) (hg hf) hp (fun hfl => by simp [Place.Flows] at hfl)
    · rcases strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, -, hu⟩
      · exact outOK_violation
      · exact outOK_rigid fun v hv => by
          subst hv
          exact QuerySimStepStrict.memberOut_scalar hu
  | _ => exact hf.elim

end TS

end QueryDepthW

end Lemma.Ir
