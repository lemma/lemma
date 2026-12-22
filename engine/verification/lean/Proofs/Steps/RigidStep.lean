module
public import Proofs.Steps.PinnedTyped
public import Proofs.QueryFamilyLists

/-! Rigid step type soundness. A rigid value that a rule
gives is typed at its place: for the rules that `Step.keep` leaves out (`Special`) from any memo
(`rigidSpecialTS`): a junction gives a boolean, and a supplied value has the type of its member
(`readsSup_ty`). -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical QueryTwo GivenP

variable {w : Late.World} {A : Annotations}

/-! ## Typed values -/

/-- `OutAll` from the principal typings. -/
theorem outAll_of {π : Place} {v : Value}
    (h : ∀ d Γ a, PlaceTyW w.ctx.prog A π d Γ a → ∀ T, TypedP w.ctx.prog Γ π.expr T →
      ValTyW w.ctx.prog A π.frame v T) : OutAll w A π v := by
  intro d Γ a hP T hT
  obtain ⟨T', hs, hP'⟩ := Typed.principal hT
  exact valTyW_sub (h d Γ a hP T' hP') hs

/-- A boolean is typed at a place whose principal typings are booleans. -/
theorem outAll_bool {π : Place} {x : Bool}
    (hb : ∀ Γ T, TypedP w.ctx.prog Γ π.expr T → T = .elem .boolean) :
    OutAll w A π (.bool x) :=
  outAll_of fun _ Γ _ _ T hT => by
    rw [hb Γ T hT]
    exact ValTyW.scalar (E := .boolean) trivial

/-- A junction gives a boolean. -/
theorem junction_val {b : Bool} {os : List Outcome} {v : Value} (h : junction b os = some (.val v)) :
    ∃ x, v = .bool x := by
  unfold junction at h
  split_ifs at h
  · cases h; exact ⟨_, rfl⟩
  · cases h; exact ⟨_, rfl⟩
  · exact absurd rfl (combined_noValue h v)

/-- A rigid supplied value is typed at its `given`. -/
theorem supplied_rigid (H : Hyp w A) {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl} {rv : ReqVal} {rr : List Place} {v : Value}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (h : ReadsSup w.ctx M Φ Φ.instance l m.ty m.ty rv rr (.val v)) (hrig : v.Rigid) :
    OutAll w A ⟨Φ, .given l fb⟩ v := by
  have hty : ValTy w.ctx.prog A Φ v m.ty :=
    readsSup_ty H.setup.planned.htyped rfl h (fun _ _ => ⟨D, m, hD, hm, rfl⟩)
  refine outAll_of fun d Γ a hP T hT => ?_
  obtain ⟨-, -, hd, D', m', hD', hm', -, hTm⟩ := GivenP.given_ctx H hP
  subst hd
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rw [hTm T hT]
  exact valTyW_of_valTy_rigid hty hrig

/-! ## The rules that `Step.keep` leaves out -/

/-- **Rigid step type soundness of `Special` rules**, for any memo. -/
theorem rigidSpecialTS (H : Hyp w A) : RigidSpecialTS w A := by
  intro M π rs v h hsp hrig
  obtain ⟨Φ, e⟩ := π
  rcases hsp with ⟨es, he | he⟩ | ⟨l, cond, x, he | he, -⟩ | ⟨l, fb, rv, he, hb, hr⟩ <;>
    simp only at he <;> subst he
  · cases h with
    | and _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
  · cases h with
    | or _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
  · cases h with
    | any _ _ _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
    | anyNone _ hn => exact absurd rfl (hn v)
  · cases h with
    | all _ _ _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
    | allNone _ hn => exact absurd rfl (hn v)
  · simp only at hb hr
    cases h with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied _ hD hm _ hs => exact supplied_rigid H hD hm hs hrig
    | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'

/-- **G2a, from rigid step type soundness for memos of typed values**: in a world of a plan, a good
place that may have no `present` source has only typed values. -/
theorem pinned_typed_of_step (F : Family.FamWorld w A) (hst : RigidStepTS w A) :
    ∀ π, Late.GoodP w A π → ∀ v, Late.MayOut w π (.val v) → ¬ Late.MayBePresent w π → OutAll w A π v :=
  pinned_typed_of F hst (rigidSpecialTS F.hyp)

/-! ## Every rule, for a memo of typed values -/

/-- The value that a typed memo holds for a part of a well-typed place that holds no binder, of a
type of an element that holds no instance, is of that element. -/
theorem part_ofElem (H : Hyp w A) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {e p : Expr} {d : Nat} {Γ : Scope} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ a) (hb : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hp : p ∈ e.parts) {v : Value} (hv : M ⟨Φ, p⟩ = some (.val v)) {E : Elem}
    (hT : Typed w.ctx.prog Γ p (.elem E)) (hE : E.NoInstance) : v.OfElem E := by
  have h := part_valTyW H hM hP hb hg hp hv hT
  exact valTyW_ofElem h hE

theorem rangeOf_noInstance (r : RangeOf) : r.elem.NoInstance := by
  cases r <;> simp [RangeOf.elem, Elem.NoInstance]

/-- **Rigid step type soundness**: a rigid value that a rule gives from a memo of typed values, in
which the place of a literal number has that number, is typed. -/
theorem rigidStepTS (H : Hyp w A) : RigidStepTS w A := by
  intro M π rs v h he hrig hM hlit
  have hT : ∀ r ∈ rs, ∀ o', M r = some o' → OutOKP (fun _ => True) w A r o' := by
    intro r _ o' hMr x hx _
    subst hx
    exact hM r x hMr
  have hR : ∀ x : Value, ¬ x.Rigid → (fun _ => True) x := fun _ _ => trivial
  obtain ⟨Φ, e⟩ := π
  cases e with
  | isVeto x =>
    generalize hv : Outcome.val v = o at h
    cases h with
    | isVeto =>
      obtain ⟨b,rfl⟩ := Outcome.inspectVeto_result hv.symm
      exact outAll_bool fun _ _ hT => by cases hT; rfl
  | boolean b =>
    cases h
    exact outAll_bool fun _ _ hT => by cases hT; rfl
  | number q =>
    cases h
    exact outAll_number
  | text s =>
    cases h
    refine outAll_of fun _ _ _ _ T hT => ?_
    cases hT with
    | text h1 h2 => exact ValTyW.scalar (E := .text) ⟨h1, h2⟩
  | given l fb => exact (stepOKP_given H hR h trivial hT).2 v rfl trivial
  | self =>
    cases h
    exact absurd rfl (Lemma.Ir.Value.Rigid.ne_inst hrig _)
  | «name» l => exact (stepOKP_read H hR h trivial he hT).2 v rfl trivial
  | binder k => exact (stepOKP_read H hR h trivial he hT).2 v rfl trivial
  | project e1 l ds ty => exact (stepOKP_read H hR h trivial he hT).2 v rfl trivial
  | apply f n args =>
    cases h
    exact absurd rfl (Lemma.Ir.Value.Rigid.ne_inst hrig _)
  | unit fs =>
    cases h with
    | @unit _ _ os osS _ hg hs ho =>
      obtain ⟨vs, -, hvs⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      rcases FUnit.unitOut_cases hvs with ⟨S, h', hS⟩ | ⟨p, hp', hfit⟩
      · cases hS
      · cases hp'
        refine outAll_of fun _ _ _ _ T hT => ?_
        cases hT with
        | unit hne hf hss hi ht hone hd hw =>
          have hdim : w.ctx.prog.factorsDim (fs.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)) =
              w.ctx.prog.combDim (fs.map fun f => (f.2.1, f.2.2.2)) := by
            simp [Program.factorsDim, Program.combDim, Function.comp_def]
          rw [hdim]
          exact ValTyW.scalar ⟨rfl, hfit⟩
  | prim op es =>
    cases h with
    | prim hG ho =>
      obtain ⟨vals, hvals, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      refine outAll_of fun d Γ a hP T hT => ?_
      cases hT with
      | @prim _ _ ts E hlen hts hop hw =>
      have hF := FPrim.Gets.values hG hvals
      have hlv : vals.length = ts.length := by have := hF.length_eq; simp at this; omega
      have hpz : ∀ i (hi : i < es.length) (hit : i < ts.length), (es[i], ts[i]) ∈ es.zip ts := by
        intro i hi hit
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp; omega, by simp⟩
      have hv : ∀ i (hi : i < vals.length) (hit : i < ts.length), vals[i].OfElem ts[i] := by
        intro i hi hit
        have hix : i < es.length := by omega
        have hmi : M ⟨Φ, es[i]⟩ = some (.val vals[i]) := by
          simpa using (List.forall₂_iff_get.mp hF).2 i (by simp; omega) hi
        have hni : ts[i].NoInstance := by
          refine FPrim.opType_noinst hop (ts[i], (es.map Expr.lit?)[i]'(by simp; omega)) ?_
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp; omega, by simp⟩
        exact part_ofElem H hM hP rfl (by simp [Expr.IsGiven])
          (by simp only [Expr.parts]; exact List.getElem_mem hix) hmi (hts _ (hpz i hix hit)) hni
      have hops := FPrim.operands_of hlit hlen hF hlv hv
      obtain ⟨r, hr, hok⟩ := primitiveSound w.ctx.δ op vals ts (es.map Expr.lit?) E hops hop
      unfold primOut at hf
      rw [hr] at hf
      cases r with
      | ok x =>
        simp at hf
        subst hf
        exact ValTyW.scalar (hok x rfl)
      | error cause =>
        simp at hf
        simp [Ctx.raise] at hf
  | range lo hi =>
    cases h with
    | range hG ho =>
      obtain ⟨vs, hvs, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      obtain ⟨va, vb, rfl, rfl⟩ := GivenP.rangeOut_inv hf
      have hF := FPrim.Gets.values hG hvs
      cases hF with
      | cons h1 t =>
      cases t with
      | cons h2 _ =>
      refine outAll_of fun d Γ a hP T hT => ?_
      cases hT with
      | range hlo hhi =>
        exact ValTyW.scalar (Lemma.Ir.orderedRange_ofElem
          (part_ofElem H hM hP rfl (by simp [Expr.IsGiven]) (by simp [Expr.parts]) h1 hlo
            (rangeOf_noInstance _))
          (part_ofElem H hM hP rfl (by simp [Expr.IsGiven]) (by simp [Expr.parts]) h2 hhi
            (rangeOf_noInstance _)))
  | lower x =>
    cases h with
    | lower hG ho =>
      obtain ⟨vs, hvs, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      obtain ⟨lo, hi, rfl, hlh⟩ := GivenP.endOut_inv hf
      have hF := FPrim.Gets.values hG hvs
      cases hF with
      | cons h1 _ =>
      refine outAll_of fun d Γ a hP T hT => ?_
      cases hT with
      | lower hx =>
        obtain ⟨lo', hi', he', hlo, hhi⟩ := FPrim.ofElem_range (part_ofElem H hM hP rfl
          (by simp [Expr.IsGiven]) (by simp [Expr.parts]) h1 hx (by simp [Elem.NoInstance]))
        cases he'
        rcases hlh with rfl | rfl
        · exact ValTyW.scalar hlo
        · exact ValTyW.scalar hhi
  | upper x =>
    cases h with
    | upper hG ho =>
      obtain ⟨vs, hvs, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      obtain ⟨lo, hi, rfl, hlh⟩ := GivenP.endOut_inv hf
      have hF := FPrim.Gets.values hG hvs
      cases hF with
      | cons h1 _ =>
      refine outAll_of fun d Γ a hP T hT => ?_
      cases hT with
      | upper hx =>
        obtain ⟨lo', hi', he', hlo, hhi⟩ := FPrim.ofElem_range (part_ofElem H hM hP rfl
          (by simp [Expr.IsGiven]) (by simp [Expr.parts]) h1 hx (by simp [Elem.NoInstance]))
        cases he'
        rcases hlh with rfl | rfl
        · exact ValTyW.scalar hlo
        · exact ValTyW.scalar hhi
  | member x r =>
    cases h with
    | member hG ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      have hb : ∃ y, v = .bool y := by
        match vs, hf with
        | [_, .range lo hi], hf =>
          simp only [memberOut] at hf
          split at hf
          · simp only [Option.some.injEq, Outcome.val.injEq] at hf
            exact ⟨_, hf.symm⟩
          · cases hf
      obtain ⟨y, rfl⟩ := hb
      exact outAll_bool fun _ _ hT => by cases hT; rfl
  | and es =>
    cases h with
    | and _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
  | or es =>
    cases h with
    | or _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
  | choose dd bs ty => exact (stepOKP_choose H h hT).2 v rfl trivial
  | violate g es ty =>
    cases h with
    | violate _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      simp [Ctx.raise] at hf
  | list es ty =>
    cases h
    exact absurd hrig (not_rigid_of_asList rfl)
  | append x y =>
    cases h with
    | append _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      obtain ⟨-, -, t1, t2, -, -, -, hv⟩ := FLogic.appendOut_cases hf
      cases hv
      exact absurd hrig (not_rigid_of_asList rfl)
  | map l b =>
    cases h with
    | map => exact absurd hrig (not_rigid_of_asList rfl)
    | mapNone _ hn => exact absurd rfl (hn v)
  | filter l cond =>
    cases h with
    | filter _ _ _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      cases hf
      exact absurd hrig (not_rigid_of_asList rfl)
    | filterNone _ hn => exact absurd rfl (hn v)
  | sort l k dir =>
    cases h with
    | sort _ _ _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      cases hf
      exact absurd hrig (not_rigid_of_asList rfl)
    | sortNone _ hn => exact absurd rfl (hn v)
  | find l cond => exact (findP_ok H hR h hT).2 v rfl trivial
  | any l cond =>
    cases h with
    | any _ _ _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
    | anyNone _ hn => exact absurd rfl (hn v)
  | all l cond =>
    cases h with
    | all _ _ _ ho =>
      obtain ⟨x, rfl⟩ := junction_val ho
      exact outAll_bool fun _ _ hT => by cases hT; rfl
    | allNone _ hn => exact absurd rfl (hn v)
  | sum l b ty =>
    cases h with
    | sum hl hva hG ho =>
      obtain ⟨xs, hxs, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      refine outAll_of fun d Γ a hP T hT => ?_
      cases hT with
      | @sum _ _ E _ hlT hbT hT hw =>
      have hwf : ty = .number ∨ ∃ m, ty = .measure m ∧ m.WF w.ctx.prog := by
        rcases hT with rfl | ⟨m, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, rfl, by simpa [Ty.WF, Elem.WF] using hw⟩
      rcases FFold.sumOut_sound w.ctx Φ ty hwf xs
          (body_elems_ofElem H hM hP rfl hlT hbT hT hl hva hG hxs) _ hf with
        ⟨r, hr, hof⟩ | ⟨S, h', hS⟩
      · cases hr
        exact ValTyW.scalar hof
      · cases hS
    | sumNone _ hn => exact absurd rfl (hn v)
  | product l b =>
    cases h with
    | product hl hva hG ho =>
      obtain ⟨xs, hxs, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      refine outAll_of fun d Γ a hP T hT => ?_
      cases hT with
      | @product _ _ E T hlT hbT hT =>
      have hT' : T = .number ∨ ∃ m, T = .measure m := by
        rcases hT with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      rcases FFold.productOut_sound w.ctx Φ T hT xs
          (body_elems_ofElem H hM hP rfl hlT hbT hT' hl hva hG hxs) _ hf with
        ⟨r, hr, hof⟩ | ⟨S, h', hS⟩
      · cases hr
        exact ValTyW.scalar hof
      · cases hS
    | productNone _ hn => exact absurd rfl (hn v)
  | top l n =>
    cases h with
    | top _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      obtain ⟨l', q, ts, k, -, -, hv⟩ := QuerySimStepStrict.topOut_inv hf
      subst hv
      exact absurd hrig (not_rigid_of_asList (ts := ts.take k) rfl)
  | first l => exact (firstP_ok H hR h hT).2 v rfl trivial
  | last l => exact (lastP_ok H hR h hT).2 v rfl trivial
  | unique l =>
    cases h with
    | unique _ _ _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      rcases keyedOut_val hf with ⟨-, x, rfl⟩ | ⟨-, rows, rfl⟩
      · exact outAll_bool fun _ _ hT => by cases hT; rfl
      · exact absurd hrig (keyed_not_rigid rows)
    | uniqueNone _ hn => exact absurd rfl (hn v)
  | index l =>
    cases h with
    | index _ _ _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      rcases keyedOut_val hf with ⟨hb, x, rfl⟩ | ⟨-, rows, rfl⟩
      · cases hb
      · exact absurd hrig (keyed_not_rigid rows)
    | indexNone _ hn => exact absurd rfl (hn v)
  | lookup t ks =>
    cases h with
    | lookup _ ho =>
      obtain ⟨vs, -, hf⟩ := Lemma.Ir.QueryDepthW.Family.strict_val_of ho
      obtain ⟨rows, vs', -, ⟨S, hS, hv⟩ | ⟨r, key, -, hv⟩⟩ := FKeyed.lookupOut_cases hf
      · cases hv
      · cases hv
        exact absurd rfl (Lemma.Ir.Value.Rigid.ne_inst hrig _)
  | sizeOf m u => exact outAll_of fun _ _ _ _ T hT => by cases hT

/-- **G2a** (`pinned_typed`): in a world of a plan (`Hyp`: the widening world, `hyp_widening`,
and the accepting world), a good place that may have no `present` source has only
typed values. -/
theorem pinned_typed (F : Family.FamWorld w A) :
    ∀ π, Late.GoodP w A π → ∀ v, Late.MayOut w π (.val v) → ¬ Late.MayBePresent w π → OutAll w A π v :=
  pinned_typed_of_step F (rigidStepTS F.hyp)

end Lemma.Ir.QueryDepthW.TS
