module
public import Proofs.ProgressBase

/-! Progress (theorem 2): the step of a unit and of a primitive, a range, its ends and `member`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace ProgressUnitPrim

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- A value of an outcome of a part that has an element type is of it. -/
theorem ofElem_of_out (hS : Setup c A L) {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (h : At c A Φ e d Γ ns a T) (hn : e.bodyOp? = none)
    (hg : ¬ e.IsGiven) (hp : p ∈ e.parts) {Ep : Elem} (hty : Typed c.prog Γ p (.elem Ep))
    (hni : Ep.NoInstance) {o : Outcome} (ho : OutTy c A Φ d Γ ns p o) :
    ∀ v, o = .val v → v.OfElem Ep := by
  obtain ⟨pa, Tp, hat⟩ := part_at hS h hn hg hp
  intro v hv
  have := ho pa _ hat.2.1 hty
  rw [hv] at this
  exact ValTy.ofElem this ⟨fun s hs => by subst hs; exact hni, fun d hd => by subst hd; exact hni⟩

theorem operands_of {es : List Expr} {ts : List Elem} {out : Expr → Outcome}
    (hl : es.length = ts.length)
    (hv : ∀ x ∈ es.zip ts, ∀ v, out x.1 = .val v → v.OfElem x.2)
    (hlit : ∀ x ∈ es, ∀ q, x.lit? = some q → out x = .val (.num q)) :
    ∀ vs, (es.map out).mapM Outcome.value? = some vs → Operands vs ts (es.map Expr.lit?) := by
  induction es generalizing ts with
  | nil =>
    intro vs h
    cases ts with
    | nil => simp at h; subst h; simp [Operands]
    | cons => simp at hl
  | cons x es ih =>
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      intro vs h
      cases hx : out x with
      | violation S hS => simp [List.mapM_cons, hx, Outcome.value?] at h
      | val v =>
        cases hm : (es.map out).mapM Outcome.value? with
        | none => simp [List.mapM_cons, hx, Outcome.value?, hm] at h
        | some vs' =>
          simp [List.mapM_cons, hx, Outcome.value?, hm] at h
          subst h
          obtain ⟨h1, h2, h3, h4⟩ := ih (ts := ts) (by simpa using hl)
            (fun y hy => hv y (List.mem_cons_of_mem _ hy))
            (fun y hy => hlit y (List.mem_cons_of_mem _ hy)) vs' hm
          refine ⟨by simp [h1], by simp [h2], ?_, ?_⟩
          · intro p hp
            rw [List.zip_cons_cons] at hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hv (x, t) (by simp) v hx
            · exact h3 p hp
          · intro p hp q hq
            rw [List.map_cons, List.zip_cons_cons] at hp
            rcases List.mem_cons.mp hp with rfl | hp
            · have := hlit x (by simp) q hq
              rw [hx] at this
              simpa using this
            · exact h4 p hp q hq

theorem zip_swap_mem {α β γ : Type} {f : α → γ} {l : List α} {m : List β} {a : α} {b : β}
    (h : (a, b) ∈ l.zip m) : (b, f a) ∈ m.zip (l.map f) := by
  induction l generalizing m with
  | nil => simp at h
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      rw [List.zip_cons_cons] at h
      rw [List.map_cons, List.zip_cons_cons]
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem opCmp_some {r : RangeOf} {va vb : Value} (ha : va.OfElem r.elem) (hb : vb.OfElem r.elem) :
    ∃ ord, opCmp va vb = some ord := by
  have hE : r.elem = .number ∨ ∃ m, r.elem = .measure m := by
    cases r with
    | number => exact Or.inl rfl
    | measure m => exact Or.inr ⟨m, rfl⟩
  obtain ⟨a, b, hsa, hsb, ord, hord⟩ := FPrim.scOf_cmp hE ha hb
  exact ⟨ord, by simp [opCmp, hsa, hsb, hord]⟩

/-- The outcome of a literal number part is that number. -/
theorem lit_out (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {out : Expr → Outcome} {x : Expr} {q : ℚ}
    (hx : x.lit? = some q) (hm : M ⟨Φ, x⟩ = some (out x)) : out x = .val (.num q) := by
  cases x with
  | number q' =>
    simp only [Expr.lit?, Option.some.injEq] at hx
    subst hx
    exact (E.memo.2 _ _ hm).2.2.1 Φ q' rfl
  | _ => simp [Expr.lit?] at hx

/-- A strict read of values that a list of parts has: `os` is the outcomes of the parts. -/
theorem mapM_one {o : Outcome} {vs : List Value} (h : [o].mapM Outcome.value? = some vs) :
    ∃ v, o = .val v ∧ vs = [v] := by
  cases o <;> simp [Outcome.value?] at h
  rename_i v
  exact ⟨v, rfl, h.symm⟩

theorem stepEx_prim (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.prim e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  have hS := E.setup
  obtain ⟨T', -, hP⟩ := Typed.principal h.2.2
  cases e with
  | prim op es =>
    have hn : (Expr.prim op es).bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.prim op es).IsGiven := by simp [Expr.IsGiven]
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    cases hP with
    | @prim _ _ ts E' hl hts ho hw =>
      have hout' : ∀ p ∈ es, M ⟨Φ, p⟩ = some (out p) ∧ OutTy c A Φ d Γ ns p (out p) := hout
      obtain ⟨o, hso⟩ : ∃ o, strict (es.map out) (primOut c Φ op) = some o := by
        refine strict_exists fun vs hvs => ?_
        have hv : ∀ x ∈ es.zip ts, ∀ v, out x.1 = .val v → v.OfElem x.2 := by
          intro x hx
          exact ofElem_of_out hS h hn hg (List.of_mem_zip hx).1 (hts x hx)
            (FPrim.opType_noinst ho (x.2, x.1.lit?) (zip_swap_mem hx)) (hout' x.1 (List.of_mem_zip hx).1).2
        have hlit : ∀ x ∈ es, ∀ q, x.lit? = some q → out x = .val (.num q) :=
          fun x hx q hq => lit_out E hq (hout' x hx).1
        obtain ⟨r, hr, -⟩ := primitiveSound c.δ op vs ts _ E' (operands_of hl hv hlit vs hvs) ho
        unfold primOut
        rw [hr]
        exact ⟨_, rfl⟩
      refine ⟨_, o, Step.prim (gets_map fun p hp => (hout' p hp).1) hso, ?_⟩
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact E.spec.part Φ _ x d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hx
  | range lo hi =>
    have hn : (Expr.range lo hi).bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.range lo hi).IsGiven := by simp [Expr.IsGiven]
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    have hout' : ∀ p ∈ [lo, hi], M ⟨Φ, p⟩ = some (out p) ∧ OutTy c A Φ d Γ ns p (out p) := hout
    obtain ⟨o, hso⟩ : ∃ o, strict [out lo, out hi] rangeOut = some o := by
      refine strict_exists fun vs hvs => ?_
      obtain ⟨va, vb, -, -, rfl⟩ := mapM_value_two hvs
      exact ⟨_, rfl⟩
    refine ⟨_, o, Step.range (gets_map (es := [lo, hi]) fun p hp => (hout' p hp).1) hso, ?_⟩
    intro r hr
    have : r ∈ ([lo, hi].map fun x => (⟨Φ, x⟩ : Place)) := hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
    exact E.spec.part Φ _ x d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hx
  | lower e' =>
    have hn : (Expr.lower e').bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.lower e').IsGiven := by simp [Expr.IsGiven]
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    have hout' : ∀ p ∈ [e'], M ⟨Φ, p⟩ = some (out p) ∧ OutTy c A Φ d Γ ns p (out p) := hout
    cases hP with
    | lower hty =>
      obtain ⟨o, hso⟩ : ∃ o, strict [out e'] (endOut false) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨v, hv, rfl⟩ := mapM_one hvs
        obtain ⟨lo, hi, rfl, -, -⟩ := FPrim.ofElem_range (ofElem_of_out hS h hn hg
          (List.mem_singleton_self e') hty (by simp [Elem.NoInstance]) (hout' e' (by simp)).2 v hv)
        exact ⟨_, rfl⟩
      refine ⟨_, o, Step.lower (gets_map (es := [e']) fun p hp => (hout' p hp).1) hso, ?_⟩
      intro r hr
      have : r ∈ ([e'].map fun x => (⟨Φ, x⟩ : Place)) := hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
      exact E.spec.part Φ _ x d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hx
  | upper e' =>
    have hn : (Expr.upper e').bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.upper e').IsGiven := by simp [Expr.IsGiven]
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    have hout' : ∀ p ∈ [e'], M ⟨Φ, p⟩ = some (out p) ∧ OutTy c A Φ d Γ ns p (out p) := hout
    cases hP with
    | upper hty =>
      obtain ⟨o, hso⟩ : ∃ o, strict [out e'] (endOut true) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨v, hv, rfl⟩ := mapM_one hvs
        obtain ⟨lo, hi, rfl, -, -⟩ := FPrim.ofElem_range (ofElem_of_out hS h hn hg
          (List.mem_singleton_self e') hty (by simp [Elem.NoInstance]) (hout' e' (by simp)).2 v hv)
        exact ⟨_, rfl⟩
      refine ⟨_, o, Step.upper (gets_map (es := [e']) fun p hp => (hout' p hp).1) hso, ?_⟩
      intro r hr
      have : r ∈ ([e'].map fun x => (⟨Φ, x⟩ : Place)) := hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
      exact E.spec.part Φ _ x d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hx
  | member x r =>
    have hn : (Expr.member x r).bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.member x r).IsGiven := by simp [Expr.IsGiven]
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    have hout' : ∀ p ∈ [x, r], M ⟨Φ, p⟩ = some (out p) ∧ OutTy c A Φ d Γ ns p (out p) := hout
    cases hP with
    | member hx he =>
      rename_i rr
      obtain ⟨o, hso⟩ : ∃ o, strict [out x, out r] memberOut = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨vx, vr, hvx, hvr, rfl⟩ := mapM_value_two hvs
        have h1 := ofElem_of_out hS h hn hg (p := x) (show x ∈ (Expr.member x r).parts by simp [Expr.parts]) hx (by cases rr <;> simp [RangeOf.elem, Elem.NoInstance]) (hout' x (by simp)).2 vx hvx
        have h2 := ofElem_of_out hS h hn hg (p := r) (show r ∈ (Expr.member x r).parts by simp [Expr.parts]) he (by simp [Elem.NoInstance]) (hout' r (by simp)).2 vr hvr
        obtain ⟨lo, hi, rfl, hlo, hhi⟩ := FPrim.ofElem_range h2
        obtain ⟨o1, h3⟩ := opCmp_some hlo h1
        obtain ⟨o2, h4⟩ := opCmp_some h1 hhi
        simp only [memberOut, h3, h4]
        exact ⟨_, rfl⟩
      refine ⟨_, o, Step.member (gets_map (es := [x, r]) fun p hp => (hout' p hp).1) hso, ?_⟩
      intro r' hr
      have : r' ∈ ([x, r].map fun y => (⟨Φ, y⟩ : Place)) := hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
      exact E.spec.part Φ _ y d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) hy
  | _ => exact hf.elim

theorem unitOut_isSome {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value}
    (h : ∀ v ∈ vs, ∃ q, numOf v = some q ∧ 0 < q) (hl : vs.length = names.length) :
    ∃ o, unitOut c Φ names exps dim vs = some o := by
  obtain ⟨qs, hqs, hl', hp⟩ := mapM_numOf_of_all h
  unfold unitOut
  rw [hqs]
  simp only [Option.bind_some]
  split
  · cases unitProduct 1 (qs.zip exps) with
    | ok p => exact ⟨_, rfl⟩
    | error e => exact ⟨_, rfl⟩
  · next hn => exact absurd ⟨by omega, hp⟩ hn

theorem zip_map_eq {α β : Type} {g : α → β} {l : List α} {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map g)) : a ∈ l ∧ b = g a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.map_cons, List.zip_cons_cons] at h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem stepEx_unit (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.unit e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  have hS := E.setup
  obtain ⟨T', -, hP⟩ := Typed.principal h.2.2
  cases e with
  | unit fs =>
    have hn : (Expr.unit fs).bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.unit fs).IsGiven := by simp [Expr.IsGiven]
    obtain ⟨out, hout⟩ := E.parts_out rfl h hn hg (fun f n args h => by simp at h)
    have hout' : ∀ f ∈ fs, M ⟨Φ, f.1⟩ = some (out f.1) ∧ OutTy c A Φ d Γ ns f.1 (out f.1) :=
      fun f hf => hout f.1 (List.mem_map_of_mem hf)
    have hlowp : ∀ f ∈ fs, Lower ⟨Φ, f.1⟩ ⟨Φ, .unit fs⟩ ∧ Fr ⟨Φ, f.1⟩ := fun f hf =>
      E.spec.part Φ _ f.1 d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) (List.mem_map_of_mem hf)
    cases hP with
    | unit hne hfs hss hi ht hone hd hw =>
      rename_i ss
      have hinst : ∀ f ∈ fs, ∀ v, out f.1 = .val v → ∃ j, v = .inst j ∧ InstTy c.prog A j ∧
          ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
            D.size f.2.1 f.2.2.1 = some e := by
        intro f hf v hv
        obtain ⟨s, hs⟩ := zip_mem' hf hss.symm
        obtain ⟨pa, Tp, hat⟩ := part_at hS h hn hg (List.mem_map_of_mem hf)
        have hty := (hout' f hf).2 pa _ hat.2.1 (hi _ hs)
        rw [hv] at hty
        simp only [OutcomeTy] at hty
        cases hty with
        | scalar h' => cases v <;> simp [Value.OfElem] at h'
        | inst hi' hjs =>
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (ht _ hs _ hjs)
          obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
          exact ⟨_, rfl, hi', D, e, hD, hsz⟩
      have hvalok : ∀ f ∈ fs, ∀ j, out f.1 = .val (.inst j) →
          ValOk c A Φ d Γ ns f.1 (.inst j) := by
        intro f hf j hv al T' ho ht'
        have := (hout' f hf).2 al T' ho ht'
        rw [hv] at this
        exact this
      let os : List Outcome := fs.map fun f => out f.1
      have hGets : Gets M (fs.map fun f => (⟨Φ, f.1⟩ : Place)) os := by
        have := gets_map (M := M) (Φ := Φ) (es := fs.map (·.1)) (out := out) (by
          intro p hp
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
          exact (hout' f hf).1)
        simpa [os, List.map_map, Function.comp_def] using this
      let names : List (Nat × Nat) := fs.map fun f => (f.2.1, f.2.2.1)
      have hsz : ∀ p ∈ sizePlaces names os, FramedG c A p ∧ (Lower p ⟨Φ, .unit fs⟩ ∧ Fr p) := by
        intro p hp
        obtain ⟨f, j, hmem, rfl⟩ := mem_sizePlaces_fs (g := fun f : Expr × Nat × Nat × Int =>
          (f.2.1, f.2.2.1)) hp
        obtain ⟨hf, hv⟩ := zip_map_eq (g := fun f : Expr × Nat × Nat × Int => out f.1) hmem
        obtain ⟨j', hj', hjt, hDe⟩ := hinst f hf _ hv.symm
        have hjj : j' = j := by cases hj'; rfl
        subst hjj
        exact ⟨Or.inr ⟨f.2.1, f.2.2.1, j', rfl, hjt, hDe⟩, E.spec.unitSize Φ fs f d Γ ns a T M E.inv E.minv j' h E.memo hf (hv.symm ▸ (hout' f hf).1)
            (hvalok f hf j' hv.symm) hjt hDe⟩
      have hdef : ∀ p ∈ sizePlaces names os, ∃ o, M p = some o ∧
          ∀ v, o = .val v → ∃ x, numOf v = some x ∧ 0 < x := by
        intro p hp
        obtain ⟨hfg, hlo, hfr⟩ := hsz p hp
        obtain ⟨o, ho, hok⟩ := E.get hfg hfr hlo
        obtain ⟨f, j, hmem, rfl⟩ := mem_sizePlaces_fs (g := fun f : Expr × Nat × Nat × Int =>
          (f.2.1, f.2.2.1)) hp
        exact ⟨o, ho, fun v hv => hok.2.2 j.sizeFrame _ _ v rfl hv⟩
      obtain ⟨osS, hG⟩ := gets_exists fun p hp => (hdef p hp).imp fun o h => h.1
      have hnumS : ∀ o ∈ osS, ∀ v, o = .val v → ∃ x, numOf v = some x ∧ 0 < x := by
        intro o ho v hv
        obtain ⟨p, hp, hm⟩ := hG.mem_out o ho
        obtain ⟨o', hm', hnn⟩ := hdef p hp
        rw [hm] at hm'
        cases hm'
        exact hnn v hv
      have hlen : os.length = fs.length := by simp [os]
      have key : ∀ dim : Dimension, ∃ o, strict (os ++ osS) (fun vs => unitOut c Φ names
          (fs.map fun f => f.2.2.2) dim (vs.drop fs.length)) = some o := by
        intro dim
        apply strict_exists
        intro vs hvs
        rw [List.mapM_append] at hvs
        cases h1 : os.mapM Outcome.value? with
        | none => simp [h1] at hvs
        | some vs1 =>
          cases h2 : osS.mapM Outcome.value? with
          | none => simp [h1, h2] at hvs
          | some vs2 =>
            simp [h1, h2] at hvs
            subst hvs
            have hl1 : vs1.length = fs.length := (mapM_value h1).1.trans hlen
            rw [List.drop_left' hl1]
            have hall : ∀ o ∈ os, ∃ j, o = .val (.inst j) := by
              intro o ho
              obtain ⟨v, rfl⟩ := mapM_value_all h1 o ho
              obtain ⟨f, hf, hfo⟩ := List.mem_map.mp ho
              obtain ⟨j, rfl, -⟩ := hinst f hf v hfo
              exact ⟨j, rfl⟩
            refine unitOut_isSome ?_ ?_
            · intro v hv
              exact hnumS _ ((mapM_value h2).2 v hv) v rfl
            · rw [(mapM_value h2).1, hG.length_eq]
              simpa [names] using sizePlaces_length (names := names) (os := os)
                (by simpa [names] using hlen) hall
      obtain ⟨o, ho⟩ := key (c.prog.factorsDim (fs.map fun f =>
        (([] : Key), f.2.1, f.2.2.1, f.2.2.2)))
      refine ⟨_, o, Step.unit hGets hG ho, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
        exact hlowp f hf
      · exact (hsz r hr).2
  | _ => exact hf.elim

end ProgressUnitPrim

end Lemma.Ir
