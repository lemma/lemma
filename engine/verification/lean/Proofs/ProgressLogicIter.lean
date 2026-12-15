module
public import Proofs.ProgressBase

/-! Progress (theorem 2): the step of `and`, `or`, `choose`, `append`, `map`, `filter` and `sort`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Junctions -/

theorem junction_isSome (b : Bool) (os : List Outcome) : ∃ o, junction b os = some o := by
  unfold junction
  split_ifs with h1 h2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact combined_isSome h2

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

/-! ## The step of the logic -/

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

theorem mem_places {Φ : Frame} {es : List Expr} {r : Place}
    (h : r ∈ es.map fun e => (⟨Φ, e⟩ : Place)) : ∃ p ∈ es, r = ⟨Φ, p⟩ := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

/-- A memo that has an outcome at each place of a list. -/
theorem out_of_places {Φ : Frame} {es : List Expr}
    (h : ∀ p ∈ es, ∃ o, M ⟨Φ, p⟩ = some o) :
    ∃ out : Expr → Outcome, ∀ p ∈ es, M ⟨Φ, p⟩ = some (out p) := by
  have : Nonempty Outcome := ⟨.val (.bool true)⟩
  have key : ∀ p, ∃ o, p ∈ es → M ⟨Φ, p⟩ = some o := by
    intro p
    by_cases hp : p ∈ es
    · obtain ⟨o, ho⟩ := h p hp
      exact ⟨o, fun _ => ho⟩
    · exact ⟨.val (.bool true), fun h' => absurd h' hp⟩
  choose out hout using key
  exact ⟨out, hout⟩

/-- `and` and `or`: any outcomes of the parts. -/
theorem stepG_andOr {Rd : Place → Prop} {Φ : Frame} {e : Expr}
    (he : (∃ es, e = .and es) ∨ ∃ es, e = .or es)
    (hpart : ∀ p ∈ e.parts, Rd ⟨Φ, p⟩ ∧ ∃ o, M ⟨Φ, p⟩ = some o) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  rcases he with ⟨es, rfl⟩ | ⟨es, rfl⟩
  · obtain ⟨out, hout⟩ := out_of_places (Φ := Φ) (es := es) fun p hp =>
      (hpart p (by simpa [Expr.parts] using hp)).2
    obtain ⟨rs, os, hG⟩ := getJunction_exists (b := false) (out := out) es hout
    obtain ⟨o, ho⟩ := junction_isSome false os
    refine ⟨rs, o, Step.and hG ho, fun r hr => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_places (FRLogic.GetJunction.sub hG r hr)
    exact (hpart p (by simpa [Expr.parts] using hp)).1
  · obtain ⟨out, hout⟩ := out_of_places (Φ := Φ) (es := es) fun p hp =>
      (hpart p (by simpa [Expr.parts] using hp)).2
    obtain ⟨rs, os, hG⟩ := getJunction_exists (b := true) (out := out) es hout
    obtain ⟨o, ho⟩ := junction_isSome true os
    refine ⟨rs, o, Step.or hG ho, fun r hr => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_places (FRLogic.GetJunction.sub hG r hr)
    exact (hpart p (by simpa [Expr.parts] using hp)).1

/-- `choose`: its conditions hold booleans in the memo (`hB`); its branches and default may hold
anything. -/
theorem stepG_choose {Rd : Place → Prop} {Φ : Frame} {dd : Expr} {bs : List (Expr × Expr)} {ty : Ty}
    (hpart : ∀ p ∈ (Expr.choose dd bs ty).parts, Rd ⟨Φ, p⟩ ∧ ∃ o, M ⟨Φ, p⟩ = some o)
    (hB : ∀ b ∈ bs, ∀ v, M ⟨Φ, b.1⟩ = some (.val v) → ∃ x : Bool, v = .bool x) :
    ∃ rs o, Step c M ⟨Φ, .choose dd bs ty⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨out, hout⟩ := out_of_places (Φ := Φ) (es := (Expr.choose dd bs ty).parts)
    fun p hp => (hpart p hp).2
  have hpd : dd ∈ (Expr.choose dd bs ty).parts := by simp [Expr.parts]
  have hpb : ∀ b ∈ bs, b.1 ∈ (Expr.choose dd bs ty).parts ∧ b.2 ∈ (Expr.choose dd bs ty).parts := by
    intro b hb'
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
    exact ⟨Or.inr ⟨b, hb', Or.inl rfl⟩, Or.inr ⟨b, hb', Or.inr rfl⟩⟩
  obtain ⟨rs, o, hC⟩ := chooses_exists (out := out) (hout dd hpd) bs.reverse (by
    intro b hb'
    have hb'' := List.mem_reverse.mp hb'
    exact ⟨hout _ (hpb b hb'').1, hout _ (hpb b hb'').2,
      fun v hv => hB b hb'' v (by rw [hout _ (hpb b hb'').1, hv])⟩)
  refine ⟨rs, o, Step.choose hC, fun r hr => ?_⟩
  obtain ⟨hfr, hx⟩ := FRLogic.Chooses.sub hC r hr
  have hr' : r = ⟨Φ, r.expr⟩ := by
    cases r
    simp_all
  rw [hr']
  refine (hpart _ ?_).1
  rcases hx with hx | ⟨c', b', hm, hx⟩
  · rw [hx]; exact hpd
  · have hm' := List.mem_reverse.mp hm
    rcases hx with hx | hx
    · rw [hx]; exact (hpb _ hm').1
    · rw [hx]; exact (hpb _ hm').2

theorem stepG_logic {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) (hf : Fam.logic e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨T, ht⟩ := G.typed
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  have hpart : e.bodyOp? = none → ¬ e.IsGiven → (∀ f n args, e ≠ .apply f n args) →
      ∀ p ∈ e.parts, Rd ⟨Φ, p⟩ ∧ ∃ o, M ⟨Φ, p⟩ = some o := fun hn hg hna p hp =>
    let ⟨hr, o, ho, _⟩ := G.part hn hg hna p hp
    ⟨hr, o, ho⟩
  cases e with
  | and es => exact stepG_andOr (Or.inl ⟨es, rfl⟩) (hpart rfl (fun h => h) (fun f n args h => by simp at h))
  | or es => exact stepG_andOr (Or.inr ⟨es, rfl⟩) (hpart rfl (fun h => h) (fun f n args h => by simp at h))
  | choose dd bs ty =>
    have hc : ∀ b ∈ bs, Typed c.prog Γ b.1 (.elem .boolean) := by
      cases hP with
      | choose hd hc hb hw => exact hc
    · refine stepG_choose (hpart rfl (fun h => h) (fun f n args h => by simp at h)) ?_
      intro b hb' v hv
      have hp : b.1 ∈ (Expr.choose dd bs ty).parts := by
        simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨b, hb', Or.inl rfl⟩
      obtain ⟨-, o, ho, hty⟩ := G.part rfl (fun h => h) (fun f n args h => by simp at h) b.1 hp
      rw [hv] at ho
      cases ho
      exact (hty v rfl _ (hc b hb')).bool
  | append x y =>
    cases hP with
    | append ha hb hw =>
      have hpx : x ∈ (Expr.append x y).parts := by simp [Expr.parts]
      have hpy : y ∈ (Expr.append x y).parts := by simp [Expr.parts]
      obtain ⟨hrx, ox, hox, htx⟩ := G.part rfl (fun h => h) (fun f n args h => by simp at h) x hpx
      obtain ⟨hry, oy, hoy, hty⟩ := G.part rfl (fun h => h) (fun f n args h => by simp at h) y hpy
      have hG : Gets M [⟨Φ, x⟩, ⟨Φ, y⟩] [ox, oy] := Gets.cons hox (Gets.cons hoy Gets.nil)
      obtain ⟨o, ho⟩ := strict_exists (os := [ox, oy]) (f := appendOut) (by
        intro vs hvs
        obtain ⟨va, vb, h1, h2, rfl⟩ := mapM_value_two hvs
        obtain ⟨tx, htx'⟩ := htx va h1 _ ha
        obtain ⟨ty', hty'⟩ := hty vb h2 _ hb
        exact ⟨.val (.list (tx ++ ty')), by simp [appendOut, htx', hty']⟩)
      refine ⟨_, o, Step.append hG ho, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hrx
      · exact hry
  | _ => exact hf.elim

theorem stepEx_logic (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.logic e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  exact stepG_logic G hf

/-! ## The step of the list operators -/

/-- The places of the body at the elements of the list of the operand: each is read, has an outcome
and a value of the shape of the types of the body. -/
theorem StepReads.elems {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) {l b : Expr} (hb : e.bodyOp? = some (l, b)) {v : Value}
    {ts : List Thunk} {E0 : Elem} (hl : M ⟨Φ, l⟩ = some (.val v)) (hlT : Typed c.prog Γ l (.list E0))
    (hva : v.asList? = some ts) :
    ∀ r ∈ elementPlaces e Φ ts b, Rd r ∧ ∃ o, M r = some o ∧
      ∀ u, o = .val u → ∀ T, Typed c.prog (Γ.push (.elem E0)) b T → VSh u T := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
  exact G.body l b v ts i ts[i] E0 hb hl hlT hva (List.getElem?_eq_getElem hi)

/-- The operand of an operator with a body: read, with an outcome; a value is a list, whose
elements have a typing for the body. -/
theorem StepReads.iter {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) {l b : Expr} (hb : e.bodyOp? = some (l, b)) :
    ∃ (E0 : Elem) (T0 : Ty) (o : Outcome), Typed c.prog Γ l (.list E0) ∧
      Typed c.prog (Γ.push (.elem E0)) b T0 ∧ Rd ⟨Φ, l⟩ ∧ M ⟨Φ, l⟩ = some o ∧
      ∀ v, o = .val v → ∃ ts, v.asList? = some ts := by
  obtain ⟨T, ht⟩ := G.typed
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  obtain ⟨E0, T0, hl, hbt⟩ := bodyOp_typed hP hb
  obtain ⟨hr, o, ho, hty⟩ := G.operand l b hb
  exact ⟨E0, T0, o, hl, hbt, hr, ho, fun v hv => hty v hv _ hl⟩

theorem stepG_iter {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) (hf : Fam.iter e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  have elems : ∀ {l b : Expr} {v : Value} {ts : List Thunk} {E0 : Elem},
      e.bodyOp? = some (l, b) → M ⟨Φ, l⟩ = some (.val v) → Typed c.prog Γ l (.list E0) →
      v.asList? = some ts →
      (∃ os, Gets M (elementPlaces e Φ ts b) os) ∧ ∀ r ∈ elementPlaces e Φ ts b, Rd r :=
    fun hb hl hlT hva =>
      ⟨gets_exists fun r hr => (G.elems hb hl hlT hva r hr).2.imp fun o h => h.1,
        fun r hr => (G.elems hb hl hlT hva r hr).1⟩
  cases e with
  | map l bd =>
    obtain ⟨E0, T0, o, hlT, hbt, hr, hm, hls⟩ := G.iter (l := l) (b := bd) rfl
    cases o with
    | val v =>
      obtain ⟨ts, hts⟩ := hls v rfl
      exact ⟨_, _, Step.map hm hts, by simpa using hr⟩
    | violation S hS =>
      exact ⟨_, _, Step.mapNone hm (fun v h' => by cases h'), by simpa using hr⟩
  | filter l cd =>
    obtain ⟨E0, T0, o, hlT, hbt, hr, hm, hls⟩ := G.iter (l := l) (b := cd) rfl
    cases o with
    | val v =>
      obtain ⟨ts, hts⟩ := hls v rfl
      obtain ⟨⟨os, hG⟩, hlow⟩ := elems rfl hm hlT hts
      obtain ⟨o, ho⟩ := strict_exists (os := os)
        (f := fun vs => some (.val (.list (keep ts vs)))) (fun vs _ => ⟨_, rfl⟩)
      refine ⟨_, o, Step.filter hm hts hG ho, fun r hr' => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hr
      · exact hlow r hr'
    | violation S hS =>
      exact ⟨_, _, Step.filterNone hm (fun v h' => by cases h'), by simpa using hr⟩
  | sort l ky dir =>
    obtain ⟨E0, T0, o, hlT, hbt, hr, hm, hls⟩ := G.iter (l := l) (b := ky) rfl
    cases o with
    | val v =>
      obtain ⟨ts, hts⟩ := hls v rfl
      obtain ⟨⟨os, hG⟩, hlow⟩ := elems rfl hm hlT hts
      obtain ⟨o, ho⟩ := strict_exists (os := os)
        (f := fun vs => some (.val (.list (sortThunks (dir == .desc) ts vs)))) (fun vs _ => ⟨_, rfl⟩)
      refine ⟨_, o, Step.sort hm hts hG ho, fun r hr' => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hr
      · exact hlow r hr'
    | violation S hS =>
      exact ⟨_, _, Step.sortNone hm (fun v h' => by cases h'), by simpa using hr⟩
  | _ => exact hf.elim

theorem stepEx_iter (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.iter e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  exact stepG_iter G hf

end Lemma.Ir
