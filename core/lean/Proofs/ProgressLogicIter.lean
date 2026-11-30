module
public import Proofs.ProgressBase

/-! Progress (theorem 2): the step of `and`, `or`, `choose`, `append`, `map`, `filter` and `sort`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Junctions -/

theorem Sources.mayYet_ne_nil {ss : List Source} (h : ss ≠ []) : Sources.mayYet ss ≠ [] := by
  unfold Sources.mayYet
  split_ifs with hany
  · obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, hxf⟩)
  · exact h

/-- Some operand has no value: there is a violation of them, by "any may settle". -/
theorem mayYet_isSome {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    ∃ o, Outcome.mayYet os = some o := by
  have hne : os.flatMap Outcome.sources ≠ [] := by
    simp only [List.all_eq_true, not_forall] at h
    obtain ⟨o, ho, hv⟩ := h
    cases o with
    | val v => simp [Outcome.IsVal] at hv
    | violation S hS =>
      intro hnil
      have := List.flatMap_eq_nil_iff.mp hnil _ ho
      simp [Outcome.sources] at this
      exact hS this
  unfold Outcome.mayYet violationOf
  have h1 := Sources.mayYet_ne_nil (dedup_ne_nil hne)
  split
  · next h2 => exact absurd h2 h1
  · exact ⟨_, rfl⟩

theorem junction_isSome (b : Bool) (os : List Outcome) : ∃ o, junction b os = some o := by
  unfold junction
  split_ifs with h1 h2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact mayYet_isSome h2

theorem getJunction_exists {M : Memo} {Φ : Frame} {b : Bool} {out : Expr → Outcome} :
    ∀ es : List Expr, (∀ p ∈ es, M ⟨Φ, p⟩ = some (out p)) →
      ∃ rs os, GetJunction M b (es.map fun e => (⟨Φ, e⟩ : Place)) rs os := by
  intro es
  induction es with
  | nil => intro _; exact ⟨[], [], GetJunction.nil⟩
  | cons p es ih =>
    intro h
    have hp := h p (by simp)
    cases hb : (out p).IsBool b with
    | true => exact ⟨_, _, GetJunction.hit hp hb⟩
    | false =>
      obtain ⟨rs, os, hr⟩ := ih fun q hq => h q (by simp [hq])
      exact ⟨_, _, GetJunction.next hp hb hr⟩

/-! ## Choose -/

theorem chooses_exists {M : Memo} {Φ : Frame} {dd : Expr} {out : Expr → Outcome}
    (hd : M ⟨Φ, dd⟩ = some (out dd)) :
    ∀ bs : List (Expr × Expr),
      (∀ b ∈ bs, M ⟨Φ, b.1⟩ = some (out b.1) ∧ M ⟨Φ, b.2⟩ = some (out b.2) ∧
        ∀ v, out b.1 = .val v → ∃ x : Bool, v = .bool x) →
      ∃ rs o, Chooses M Φ bs dd rs o := by
  intro bs
  induction bs with
  | nil => intro _; exact ⟨_, _, Chooses.default hd⟩
  | cons b bs ih =>
    intro h
    obtain ⟨hc, hbd, hbool⟩ := h b (by simp)
    cases ho : out b.1 with
    | val v =>
      obtain ⟨x, rfl⟩ := hbool v ho
      rw [ho] at hc
      cases x with
      | true => exact ⟨_, _, Chooses.isTrue hc hbd⟩
      | false =>
        obtain ⟨rs, o, hr⟩ := ih fun b' hb' => h b' (by simp [hb'])
        exact ⟨_, _, Chooses.isFalse hc hr⟩
    | violation S hS =>
      rw [ho] at hc
      exact ⟨_, _, Chooses.other hc (fun v h' => by cases h')⟩

/-! ## Types of outcomes -/

theorem OutTy.bool {c : Ctx} {A : Annotations} {Φ : Frame} {d : Nat} {Γ : Scope} {ns : List Nat}
    {p : Expr} {o : Outcome} {pa : Ann} (h : OutTy c A Φ d Γ ns p o)
    (hocc : Occ c.prog A d Γ ns p pa) (ht : Typed c.prog Γ p (.elem .boolean)) :
    ∀ v, o = .val v → ∃ x : Bool, v = .bool x := by
  intro v hv
  subst hv
  have := (h pa _ hocc ht : ValTy c.prog A Φ v (.elem .boolean) pa.length)
  have h2 := this.ofElem ⟨fun s => by simp, fun d => by simp⟩
  cases v <;> simp [Value.OfElem] at h2
  exact ⟨_, rfl⟩

theorem OutTy.list {c : Ctx} {A : Annotations} {Φ : Frame} {d : Nat} {Γ : Scope} {ns : List Nat}
    {p : Expr} {o : Outcome} {pa : Ann} {E : Elem} (h : OutTy c A Φ d Γ ns p o)
    (hocc : Occ c.prog A d Γ ns p pa) (ht : Typed c.prog Γ p (.list E)) :
    ∀ v, o = .val v → ∃ ts, v.asList? = some ts := by
  intro v hv
  subst hv
  obtain ⟨ts, hts, -⟩ := (h pa _ hocc ht : ValTy c.prog A Φ v (.list E) pa.length).asList
  exact ⟨ts, hts⟩

/-! ## The step of the logic -/

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

theorem mem_places {Φ : Frame} {es : List Expr} {r : Place}
    (h : r ∈ es.map fun e => (⟨Φ, e⟩ : Place)) : ∃ p ∈ es, r = ⟨Φ, p⟩ := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

theorem stepEx_logic (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.logic e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  obtain ⟨T', -, hP⟩ := Typed.principal h.2.2
  cases e with
  | and es =>
    have hn : (Expr.and es).bodyOp? = none := rfl
    have hg : ¬ (Expr.and es).IsGiven := fun h => h
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    obtain ⟨rs, os, hG⟩ := getJunction_exists (b := false) (out := out) es
      (fun p hp => (hout p hp).1)
    obtain ⟨o, ho⟩ := junction_isSome false os
    refine ⟨rs, o, Step.and hG ho, fun r hr => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_places (FRLogic.GetJunction.sub hG r hr)
    exact E.spec.part Φ _ p d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hp
  | or es =>
    have hn : (Expr.or es).bodyOp? = none := rfl
    have hg : ¬ (Expr.or es).IsGiven := fun h => h
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    obtain ⟨rs, os, hG⟩ := getJunction_exists (b := true) (out := out) es
      (fun p hp => (hout p hp).1)
    obtain ⟨o, ho⟩ := junction_isSome true os
    refine ⟨rs, o, Step.or hG ho, fun r hr => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_places (FRLogic.GetJunction.sub hG r hr)
    exact E.spec.part Φ _ p d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hp
  | choose dd bs ty =>
    have hn : (Expr.choose dd bs ty).bodyOp? = none := rfl
    have hg : ¬ (Expr.choose dd bs ty).IsGiven := fun h => h
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    have hpd : dd ∈ (Expr.choose dd bs ty).parts := by simp [Expr.parts]
    have hpb : ∀ b ∈ bs, b.1 ∈ (Expr.choose dd bs ty).parts ∧
        b.2 ∈ (Expr.choose dd bs ty).parts := by
      intro b hb'
      simp only [Expr.parts, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
      exact ⟨Or.inr ⟨b, hb', Or.inl rfl⟩, Or.inr ⟨b, hb', Or.inr rfl⟩⟩
    have hcond : ∀ b ∈ bs, Typed c.prog Γ b.1 (.elem .boolean) := by
      clear hpb hout hpd hg hn
      cases hP with
      | choose hd hc hb hw => exact hc
    obtain ⟨rs, o, hC⟩ := chooses_exists (out := out) (hout dd hpd).1 bs.reverse (by
      intro b hb'
      have hb'' := List.mem_reverse.mp hb'
      refine ⟨(hout _ (hpb b hb'').1).1, (hout _ (hpb b hb'').2).1, ?_⟩
      obtain ⟨pa, Tp, hat⟩ := part_at E.setup h hn hg (hpb b hb'').1
      exact OutTy.bool (hout _ (hpb b hb'').1).2 hat.2.1 (hcond b hb''))
    refine ⟨rs, o, Step.choose hC, fun r hr => ?_⟩
    obtain ⟨hfr, hx⟩ := FRLogic.Chooses.sub hC r hr
    have hr' : r = ⟨Φ, r.expr⟩ := by
      cases r
      simp_all
    rw [hr']
    refine E.spec.part Φ _ r.expr d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) ?_
    rcases hx with hx | ⟨c', b', hm, hx⟩
    · rw [hx]; exact hpd
    · have hm' := List.mem_reverse.mp hm
      rcases hx with hx | hx
      · rw [hx]; exact (hpb _ hm').1
      · rw [hx]; exact (hpb _ hm').2
  | append x y =>
    cases hP with
    | append ha hb hw =>
      have hn : (Expr.append x y).bodyOp? = none := rfl
      have hg : ¬ (Expr.append x y).IsGiven := fun h => h
      obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
      have hpx : x ∈ (Expr.append x y).parts := by simp [Expr.parts]
      have hpy : y ∈ (Expr.append x y).parts := by simp [Expr.parts]
      obtain ⟨pax, _, hatx⟩ := part_at E.setup h hn hg hpx
      obtain ⟨pay, _, haty⟩ := part_at E.setup h hn hg hpy
      have hlx := OutTy.list (hout x hpx).2 hatx.2.1 ha
      have hly := OutTy.list (hout y hpy).2 haty.2.1 hb
      have hG : Gets M [⟨Φ, x⟩, ⟨Φ, y⟩] [out x, out y] :=
        Gets.cons (hout x hpx).1 (Gets.cons (hout y hpy).1 Gets.nil)
      obtain ⟨o, ho⟩ := strict_exists (os := [out x, out y]) (f := appendOut) (by
        intro vs hvs
        obtain ⟨va, vb, h1, h2, rfl⟩ := mapM_value_two hvs
        obtain ⟨tx, htx⟩ := hlx va h1
        obtain ⟨ty, hty⟩ := hly vb h2
        exact ⟨.val (.list (tx ++ ty)), by simp [appendOut, htx, hty]⟩)
      refine ⟨_, o, Step.append hG ho, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.spec.part Φ _ x d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hpx
      · exact E.spec.part Φ _ y d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hpy
  | _ => exact hf.elim

/-! ## The step of the list operators -/

/-- An operator with a body: its operand, its body and their typing. -/
theorem iter_info {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    {T : Ty} (hS : Setup c A L) (h : At c A Φ e d Γ ns a T) (hb : e.bodyOp? = some (l, b)) :
    ∃ (al ab : Ann) (Ee : Elem) (T0 : Ty), a.parts = [al, ab] ∧
      At c A Φ l d Γ ns al (.list Ee) ∧ Typed c.prog (Γ.push (.elem Ee)) b T0 := by
  obtain ⟨hF, hocc, ht⟩ := h
  obtain ⟨F, b', hLg⟩ := infra.occLong c A L d Γ ns e a hS hocc
  cases hLg with
  | node hlen _ _ =>
    have hparts := Expr.parts_of_bodyOp hb
    rw [hparts] at hlen
    obtain ⟨al, ab, hpa⟩ : ∃ al ab, a.parts = [al, ab] := by
      match hh : a.parts, hlen with
      | [al, ab], _ => exact ⟨al, ab, rfl⟩
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    obtain ⟨E0, T0, hl, hbt⟩ := bodyOp_typed hP hb
    exact ⟨al, ab, E0, T0, hpa, ⟨hF, Occ.operand hocc hb hpa, hl⟩, hbt⟩

/-- The outcome of the operand of an operator with a body. -/
theorem iter_operand (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hb : e.bodyOp? = some (l, b)) :
    ∃ (al ab : Ann) (Ee : Elem) (T0 : Ty) (o : Outcome), a.parts = [al, ab] ∧
      At c A Φ l d Γ ns al (.list Ee) ∧ Typed c.prog (Γ.push (.elem Ee)) b T0 ∧
      M ⟨Φ, l⟩ = some o ∧ OutTy c A Φ d Γ ns l o ∧ (Lower ⟨Φ, l⟩ π ∧ Fr ⟨Φ, l⟩) := by
  obtain ⟨al, ab, Ee, T0, hpa, hat, hbt⟩ := iter_info E.setup h hb
  have hl : Lower ⟨Φ, l⟩ π ∧ Fr ⟨Φ, l⟩ := by subst hπ; exact E.spec.operand Φ e l b d Γ ns a T M E.inv E.minv h hb
  obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨d, Γ, al, ns, hat.1, hat.2.1, _, hat.2.2⟩) hl.2 hl.1
  exact ⟨al, ab, Ee, T0, o, hpa, hat, hbt, ho,
    fun pa' T' hocc' ht' => hok.1 d Γ pa' ns T' hat.1 hocc' ht', hl⟩

/-- The body places at the elements of the operand are read. -/
theorem iter_elems (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hb : e.bodyOp? = some (l, b)) {al ab : Ann} {Ee : Elem} {T0 : Ty}
    (hpa : a.parts = [al, ab]) (hat : At c A Φ l d Γ ns al (.list Ee))
    (hbt : Typed c.prog (Γ.push (.elem Ee)) b T0) {v : Value} {ts : List Thunk}
    (hm : M ⟨Φ, l⟩ = some (.val v)) (hOut : OutTy c A Φ d Γ ns l (.val v))
    (hva : v.asList? = some ts) :
    (∃ os, Gets M (elementPlaces e Φ ts b) os) ∧ ∀ r ∈ elementPlaces e Φ ts b, Lower r π ∧ Fr r := by
  subst hπ
  have hO : ValTy c.prog A Φ v (.list Ee) al.length := hOut al _ hat.2.1 hat.2.2
  have hH : LocalHyp c A L M Φ Γ ns :=
    ⟨E.setup, h.1, OkO.sound fun π o ho => (E.memo.2 π o ho).2,
      OkO.lit fun π o ho => (E.memo.2 π o ho).2⟩
  have hValOk : ValOk c A Φ d Γ ns l v := hOut
  have hlow : ∀ r ∈ elementPlaces e Φ ts b, Lower r ⟨Φ, e⟩ ∧ Fr r := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
    exact E.spec.body Φ e l b d Γ ns a T M E.inv E.minv v ts ts[i] i h hb E.memo hm hValOk hva
      (List.getElem?_eq_getElem hi)
  refine ⟨?_, hlow⟩
  apply gets_exists
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
  have hfr : FrameTy c.prog A (Φ.extend e ts[i] (i + 1)) (Γ.push (.elem Ee)) (0 :: ns) :=
    FIter.body_frame infra hH hat.2.2 hO hva ts[i] (List.getElem_mem hi) (i + 1)
  have hfg : FramedG c A ⟨Φ.extend e ts[i] (i + 1), b⟩ :=
    FramedG.of_typed ⟨d, Γ.push (.elem Ee), ab, 0 :: ns, hfr,
      Occ.body h.2.1 hb hpa hat.2.2 hbt, _, hbt⟩
  obtain ⟨o, ho, -⟩ := E.get hfg (hlow _ hr).2 (hlow _ hr).1
  exact ⟨o, ho⟩

theorem stepEx_iter (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.iter e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  cases e with
  | map l bd =>
    have hb : (Expr.map l bd).bodyOp? = some (l, bd) := rfl
    obtain ⟨al, ab, Ee, T0, o, hpa, hat, hbt, hm, hOut, hl⟩ := iter_operand E hπ h hb
    subst hπ
    cases o with
    | val v =>
      obtain ⟨ts, hts⟩ := OutTy.list hOut hat.2.1 hat.2.2 v rfl
      exact ⟨_, _, Step.map hm hts, by simpa using hl⟩
    | violation S hS =>
      exact ⟨_, _, Step.mapNone hm (fun v h' => by cases h'), by simpa using hl⟩
  | filter l cd =>
    have hb : (Expr.filter l cd).bodyOp? = some (l, cd) := rfl
    obtain ⟨al, ab, Ee, T0, o, hpa, hat, hbt, hm, hOut, hl⟩ := iter_operand E hπ h hb
    cases o with
    | val v =>
      obtain ⟨ts, hts⟩ := OutTy.list hOut hat.2.1 hat.2.2 v rfl
      obtain ⟨⟨os, hG⟩, hlow⟩ := iter_elems E hπ h hb hpa hat hbt hm hOut hts
      obtain ⟨o, ho⟩ := strict_exists (os := os)
        (f := fun vs => some (.val (.list (keep ts vs)))) (fun vs _ => ⟨_, rfl⟩)
      subst hπ
      refine ⟨_, o, Step.filter hm hts hG ho, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hl
      · exact hlow r hr
    | violation S hS =>
      subst hπ
      exact ⟨_, _, Step.filterNone hm (fun v h' => by cases h'), by simpa using hl⟩
  | sort l ky dir =>
    have hb : (Expr.sort l ky dir).bodyOp? = some (l, ky) := rfl
    obtain ⟨al, ab, Ee, T0, o, hpa, hat, hbt, hm, hOut, hl⟩ := iter_operand E hπ h hb
    cases o with
    | val v =>
      obtain ⟨ts, hts⟩ := OutTy.list hOut hat.2.1 hat.2.2 v rfl
      obtain ⟨⟨os, hG⟩, hlow⟩ := iter_elems E hπ h hb hpa hat hbt hm hOut hts
      obtain ⟨o, ho⟩ := strict_exists (os := os)
        (f := fun vs => some (.val (.list (sortThunks (dir == .desc) ts vs)))) (fun vs _ => ⟨_, rfl⟩)
      subst hπ
      refine ⟨_, o, Step.sort hm hts hG ho, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hl
      · exact hlow r hr
    | violation S hS =>
      subst hπ
      exact ⟨_, _, Step.sortNone hm (fun v h' => by cases h'), by simpa using hl⟩
  | _ => exact hf.elim

end Lemma.Ir
