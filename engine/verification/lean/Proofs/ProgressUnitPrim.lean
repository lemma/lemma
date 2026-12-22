module
public import Proofs.ProgressBase

/-! Progress (theorem 2): the step of a unit and of a primitive, a range, its ends and `member`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace ProgressUnitPrim

variable {c : Ctx} {A : Annotations} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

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
  obtain ⟨a, b, hsa, hsb, ord, hord⟩ := Lemma.Ir.scOf_cmp hE ha hb
  exact ⟨ord, by simp [opCmp, hsa, hsb, hord]⟩

/-- The outcome of a literal number part is that number. -/
theorem lit_out (hlit : LitMemo M) {Φ : Frame} {out : Expr → Outcome} {x : Expr} {q : ℚ}
    (hx : x.lit? = some q) (hm : M ⟨Φ, x⟩ = some (out x)) : out x = .val (.num q) := by
  cases x with
  | number q' =>
    simp only [Expr.lit?, Option.some.injEq] at hx
    subst hx
    exact hlit Φ q' _ hm
  | _ => simp [Expr.lit?] at hx

/-- A strict read of values that a list of parts has: `os` is the outcomes of the parts. -/
theorem mapM_one {o : Outcome} {vs : List Value} (h : [o].mapM Outcome.value? = some vs) :
    ∃ v, o = .val v ∧ vs = [v] := by
  cases o <;> simp [Outcome.value?] at h
  rename_i v
  exact ⟨v, rfl, h.symm⟩

theorem stepG_prim {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) (hf : Fam.prim e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨T, ht⟩ := G.typed
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  have hparts : e.bodyOp? = none → ¬ e.IsGiven → (∀ f n args, e ≠ .apply f n args) →
      ∃ out : Expr → Outcome, ∀ p ∈ e.parts, Rd ⟨Φ, p⟩ ∧ M ⟨Φ, p⟩ = some (out p) ∧
        ∀ v, out p = .val v → ∀ T, Typed c.prog Γ p T → VSh v T := G.parts_out
  have hreads : ∀ (es : List Expr), (∀ p ∈ es, p ∈ e.parts) → ∀ (out : Expr → Outcome),
      (∀ p ∈ e.parts, Rd ⟨Φ, p⟩ ∧ M ⟨Φ, p⟩ = some (out p) ∧ True) →
      Gets M (es.map fun x => (⟨Φ, x⟩ : Place)) (es.map out) ∧
        ∀ r ∈ es.map fun x => (⟨Φ, x⟩ : Place), Rd r := by
    intro es hes out hout
    refine ⟨gets_map fun p hp => (hout p (hes p hp)).2.1, fun r hr => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact (hout x (hes x hx)).1
  cases e with
  | prim op es =>
    obtain ⟨out, hout⟩ := hparts (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h)
    obtain ⟨hG, hR⟩ := hreads es (fun p hp => by simpa [Expr.parts] using hp) out
      (fun p hp => ⟨(hout p hp).1, (hout p hp).2.1, trivial⟩)
    cases hP with
    | @prim _ _ ts E' hl hts ho hw =>
      obtain ⟨o, hso⟩ : ∃ o, strict (es.map out) (primOut c Φ op) = some o := by
        refine strict_exists fun vs hvs => ?_
        have hv : ∀ x ∈ es.zip ts, ∀ v, out x.1 = .val v → v.OfElem x.2 := by
          intro x hx v hv
          exact ((hout x.1 (by simpa [Expr.parts] using (List.of_mem_zip hx).1)).2.2 v hv _
            (hts x hx)).ofElem (FPrim.opType_noinst ho (x.2, x.1.lit?) (zip_swap_mem hx))
        have hlit : ∀ x ∈ es, ∀ q, x.lit? = some q → out x = .val (.num q) :=
          fun x hx q hq => lit_out (G.lit op es rfl) hq (hout x (by simpa [Expr.parts] using hx)).2.1
        obtain ⟨r, hr, -⟩ := primitiveSound c.δ op vs ts _ E' (operands_of hl hv hlit vs hvs) ho
        unfold primOut
        rw [hr]
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.prim hG hso, hR⟩
  | range lo hi =>
    obtain ⟨out, hout⟩ := hparts (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h)
    obtain ⟨hG, hR⟩ := hreads [lo, hi] (fun p hp => by simpa [Expr.parts] using hp) out
      (fun p hp => ⟨(hout p hp).1, (hout p hp).2.1, trivial⟩)
    obtain ⟨o, hso⟩ : ∃ o, strict [out lo, out hi] rangeOut = some o := by
      refine strict_exists fun vs hvs => ?_
      obtain ⟨va, vb, -, -, rfl⟩ := mapM_value_two hvs
      exact ⟨_, rfl⟩
    exact ⟨_, o, Step.range hG hso, hR⟩
  | isVeto x =>
    obtain ⟨out, hout⟩ := hparts (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h)
    obtain ⟨rd, found, _⟩ := hout x (by simp [Expr.parts])
    exact ⟨_, _, Step.isVeto found, by simpa using rd⟩
  | lower e' =>
    obtain ⟨out, hout⟩ := hparts (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h)
    obtain ⟨hG, hR⟩ := hreads [e'] (fun p hp => by simpa [Expr.parts] using hp) out
      (fun p hp => ⟨(hout p hp).1, (hout p hp).2.1, trivial⟩)
    cases hP with
    | lower hty =>
      obtain ⟨o, hso⟩ : ∃ o, strict [out e'] (endOut false) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨v, hv, rfl⟩ := mapM_one hvs
        obtain ⟨lo, hi, rfl, -, -⟩ := FPrim.ofElem_range
          (((hout e' (by simp [Expr.parts])).2.2 v hv _ hty).ofElem (by simp [Elem.NoInstance]))
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.lower hG hso, hR⟩
  | upper e' =>
    obtain ⟨out, hout⟩ := hparts (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h)
    obtain ⟨hG, hR⟩ := hreads [e'] (fun p hp => by simpa [Expr.parts] using hp) out
      (fun p hp => ⟨(hout p hp).1, (hout p hp).2.1, trivial⟩)
    cases hP with
    | upper hty =>
      obtain ⟨o, hso⟩ : ∃ o, strict [out e'] (endOut true) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨v, hv, rfl⟩ := mapM_one hvs
        obtain ⟨lo, hi, rfl, -, -⟩ := FPrim.ofElem_range
          (((hout e' (by simp [Expr.parts])).2.2 v hv _ hty).ofElem (by simp [Elem.NoInstance]))
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.upper hG hso, hR⟩
  | member x r =>
    obtain ⟨out, hout⟩ := hparts (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h)
    obtain ⟨hG, hR⟩ := hreads [x, r] (fun p hp => by simpa [Expr.parts] using hp) out
      (fun p hp => ⟨(hout p hp).1, (hout p hp).2.1, trivial⟩)
    cases hP with
    | member hx he =>
      rename_i rr
      obtain ⟨o, hso⟩ : ∃ o, strict [out x, out r] memberOut = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨vx, vr, hvx, hvr, rfl⟩ := mapM_value_two hvs
        have h1 := ((hout x (by simp [Expr.parts])).2.2 vx hvx _ hx).ofElem
          (by cases rr <;> simp [RangeOf.elem, Elem.NoInstance])
        have h2 := ((hout r (by simp [Expr.parts])).2.2 vr hvr _ he).ofElem
          (by simp [Elem.NoInstance])
        obtain ⟨lo, hi, rfl, hlo, hhi⟩ := FPrim.ofElem_range h2
        obtain ⟨o1, h3⟩ := opCmp_some hlo h1
        obtain ⟨o2, h4⟩ := opCmp_some h1 hhi
        simp only [memberOut, h3, h4]
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.member hG hso, hR⟩
  | _ => exact hf.elim

theorem stepEx_prim (E : PEnvB c A Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ a T)
    (hf : Fam.prim e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  exact stepG_prim G hf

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

theorem stepG_unit {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) (hf : Fam.unit e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨T, ht⟩ := G.typed
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  cases e with
  | unit fs =>
    obtain ⟨out, hout⟩ := G.parts_out (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h)
    have hout' : ∀ f ∈ fs, Rd ⟨Φ, f.1⟩ ∧ M ⟨Φ, f.1⟩ = some (out f.1) ∧
        ∀ v, out f.1 = .val v → ∀ T, Typed c.prog Γ f.1 T → VSh v T :=
      fun f hf => hout f.1 (List.mem_map_of_mem hf)
    cases hP with
    | unit hne hfs hss hi ht hone hd hw =>
      rename_i ss
      have hinst : ∀ f ∈ fs, ∀ v, out f.1 = .val v → ∃ j, v = .inst j ∧
          ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
            D.size f.2.1 f.2.2.1 = some e := by
        intro f hf v hv
        obtain ⟨s, hs⟩ := Lemma.Ir.FRUnitPrim.zip_mem hf hss.symm
        obtain ⟨j, rfl, hjs⟩ := ((hout' f hf).2.2 v hv _ (hi _ hs)).2 s rfl
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (ht _ hs _ hjs)
        obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
        exact ⟨_, rfl, D, e, hD, hsz⟩
      let os : List Outcome := fs.map fun f => out f.1
      have hGets : Gets M (fs.map fun f => (⟨Φ, f.1⟩ : Place)) os := by
        have := gets_map (M := M) (Φ := Φ) (es := fs.map (·.1)) (out := out) (by
          intro p hp
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
          exact (hout' f hf).2.1)
        simpa [os, List.map_map, Function.comp_def] using this
      let names : List (Nat × Nat) := fs.map fun f => (f.2.1, f.2.2.1)
      have hdef : ∀ p ∈ sizePlaces names os, Rd p ∧ ∃ o, M p = some o ∧
          ∀ v, o = .val v → ∃ x, numOf v = some x ∧ 0 < x := by
        intro p hp
        obtain ⟨f, j, hmem, rfl⟩ := mem_sizePlaces_fs (g := fun f : Expr × Nat × Nat × Int =>
          (f.2.1, f.2.2.1)) hp
        obtain ⟨hf, hv⟩ := zip_map_eq (g := fun f : Expr × Nat × Nat × Int => out f.1) hmem
        obtain ⟨j', hj', hDe⟩ := hinst f hf _ hv.symm
        have hjj : j' = j := by cases hj'; rfl
        subst hjj
        exact G.unitSize fs f j' rfl hf (hv.symm ▸ (hout' f hf).2.1) hDe
      obtain ⟨osS, hG⟩ := gets_exists fun p hp => (hdef p hp).2.imp fun o h => h.1
      have hnumS : ∀ o ∈ osS, ∀ v, o = .val v → ∃ x, numOf v = some x ∧ 0 < x := by
        intro o ho v hv
        obtain ⟨p, hp, hm⟩ := hG.mem_out o ho
        obtain ⟨-, o', hm', hnn⟩ := hdef p hp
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
        exact (hout' f hf).1
      · exact (hdef r hr).1
  | _ => exact hf.elim

theorem stepEx_unit (E : PEnvB c A Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ a T)
    (hf : Fam.unit e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  exact stepG_unit G hf

end ProgressUnitPrim

end Lemma.Ir
