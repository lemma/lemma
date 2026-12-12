module
public import Proofs.ProgressBase
public import Proofs.ProgressLogicIter

/-! Progress (theorem 2): the forms that seek in a list (`find`, `any`, `all`, `first`, `last`, `top`)
and the folds (`sum`, `product`) have a step whose reads are below the place. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem getJunction_exists' {M : Memo} (b : Bool) :
    ∀ ps : List Place, (∀ p ∈ ps, ∃ o, M p = some o) →
      ∃ rs os, GetJunction M b ps rs os ∧ ∀ r ∈ rs, r ∈ ps := by
  intro ps
  induction ps with
  | nil => intro _; exact ⟨[], [], GetJunction.nil, by simp⟩
  | cons p ps ih =>
    intro h
    obtain ⟨o, ho⟩ := h p (by simp)
    by_cases hb : o.IsBool b = true
    · exact ⟨[p], [o], GetJunction.hit ho hb, by simp⟩
    · obtain ⟨rs, os, hr, hs⟩ := ih fun q hq => h q (by simp [hq])
      refine ⟨p :: rs, o :: os, GetJunction.next ho (by simpa using hb) hr, ?_⟩
      intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp
      · exact List.mem_cons_of_mem _ (hs r hr')



section

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- Forcing a thunk of the list of the operand of `first`, `last` or `find`: the places it reads
are read. -/
theorem StepReads.force {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) {l : Expr}
    (he : e = .first l ∨ e = .last l ∨ ∃ cond, e = .find l cond) {v : Value} {ts : List Thunk}
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ∃ rt o, Forces M t rt o ∧ ∀ r ∈ rt, Rd r := by
  cases t with
  | ready v' => exact ⟨[], .val v', Forces.ready, by simp⟩
  | pending e' Φ' =>
    obtain ⟨hr, o, ho⟩ := G.element l v ts e' Φ' he hl hva ht
    exact ⟨[⟨Φ', e'⟩], o, Forces.pending ho, by simpa using hr⟩

theorem foldOut_isSome (c : Ctx) (Φ : Frame) (op : Op) (T : Elem)
    (hop : opType op [(T, none), (T, none)] = some T) :
    ∀ (vs : List Value) (acc : Value), acc.OfElem T → (∀ v ∈ vs, v.OfElem T) →
      ∃ o, foldOut c Φ op acc vs = some o := by
  intro vs
  induction vs with
  | nil => intro acc _ _; exact ⟨.val acc, by simp [foldOut]⟩
  | cons v vs ih =>
    intro acc hacc hvs
    have hv : v.OfElem T := hvs v (by simp)
    have hops : Operands [acc, v] [T, T] [none, none] := by
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro p hp
        simp at hp
        rcases hp with rfl | rfl <;> assumption
      · intro p hp q hq
        simp at hp
        rcases hp with rfl | rfl <;> simp at hq
    obtain ⟨res, hres, hok⟩ := primitiveSound c.δ op [acc, v] [T, T] [none, none] T hops hop
    unfold foldOut
    rw [hres]
    cases res with
    | ok r' => exact ih r' (hok r' rfl) (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    | error cause => exact ⟨_, rfl⟩

/-- A fold over the elements of a list: the step exists, with the operand and the bodies read. -/
theorem foldG_step {Rd : Place → Prop} {Φ : Frame} {e l b : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) {Ty0 Ee : Elem} (hb : e.bodyOp? = some (l, b))
    (hlT : Typed c.prog Γ l (.list Ee)) (hbT : Typed c.prog (Γ.push (.elem Ee)) b (.elem Ty0))
    (hT : Ty0 = .number ∨ ∃ m, Ty0 = .measure m)
    {f : List Value → Option Outcome}
    (hf : ∀ vs, (∀ v ∈ vs, v.OfElem Ty0) → ∃ o, f vs = some o)
    (hstep : ∀ (v : Value) (ts : List Thunk) (os : List Outcome) (o : Outcome),
      M ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts → Gets M (elementPlaces e Φ ts b) os →
      strict os f = some o → Step c M ⟨Φ, e⟩ (⟨Φ, l⟩ :: elementPlaces e Φ ts b) o)
    (hnone : ∀ o, M ⟨Φ, l⟩ = some o → o.NoValue → Step c M ⟨Φ, e⟩ [⟨Φ, l⟩] o) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨hlow, o, ho, hty⟩ := G.operand l b hb
  cases o with
  | violation S hS =>
    exact ⟨_, _, hnone _ ho (by intro v hv; cases hv), by simpa using hlow⟩
  | val v =>
    obtain ⟨ts, hva⟩ := hty v rfl _ hlT
    have hP := G.elems hb ho hlT hva
    obtain ⟨os, hG⟩ := gets_exists fun r hr => (hP r hr).2.imp fun o h => h.1
    have hex : ∃ o, strict os f = some o := by
      refine strict_exists fun vs hvs => hf vs ?_
      intro x hx
      have hxo := (mapM_value hvs).2 x hx
      obtain ⟨p, hp, hm⟩ := hG.mem_out _ hxo
      obtain ⟨-, o', ho', hsh⟩ := hP p hp
      rw [hm] at ho'
      cases ho'
      exact (hsh x rfl _ hbT).ofElem (by rcases hT with rfl | ⟨m, rfl⟩ <;> simp [Elem.NoInstance])
    obtain ⟨o', ho'⟩ := hex
    refine ⟨_, o', hstep v ts os o' ho hva hG ho', ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hlow
    · exact (hP r hr).1

end

theorem stepG_fold {c : Ctx} {M : Memo} {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) (hf : Fam.fold e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨T, ht⟩ := G.typed
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  cases e with
  | sum l b ty =>
    cases hP with
    | sum hlT hbT hT hw =>
      refine foldG_step (f := sumOut c Φ ty) G rfl hlT hbT hT ?_ ?_ ?_
      · intro vs hvs
        have hT' : ty = .number ∨ ∃ m, ty = .measure m ∧ m.WF c.prog := by
          rcases hT with rfl | ⟨m, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m, rfl, hw⟩
        obtain ⟨z, hz⟩ : ∃ z, zeroOf ty = some z := by
          rcases hT with rfl | ⟨m, rfl⟩
          · exact ⟨_, rfl⟩
          · cases m <;> exact ⟨_, rfl⟩
        obtain ⟨o, ho⟩ := foldOut_isSome c Φ .add ty (FFold.opType_add hT') vs z
          (FFold.zeroOf_ofElem hz) hvs
        exact ⟨o, by simp [sumOut, hz, ho]⟩
      · intro v ts os o hl hva hG ho
        exact Step.sum hl hva hG ho
      · intro o ho hn
        exact Step.sumNone ho hn
  | product l b =>
    cases hP with
    | product hlT hbT hT =>
      rename_i Ee T0
      refine foldG_step (f := productOut c Φ) G rfl hlT hbT ?_ ?_ ?_ ?_
      · rcases hT with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      · intro vs hvs
        cases vs with
        | nil => exact ⟨_, rfl⟩
        | cons v vs =>
          obtain ⟨o, ho⟩ := foldOut_isSome c Φ .mul T0 (FFold.opType_mul hT) vs v
            (hvs v (by simp)) (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
          exact ⟨o, by simpa [productOut] using ho⟩
      · intro v ts os o hl hva hG ho
        exact Step.product hl hva hG ho
      · intro o ho hn
        exact Step.productNone ho hn
  | _ => exact hf.elim

theorem stepEx_fold {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop}
    {π : Place} {M : Memo} (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.fold e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  exact stepG_fold G hf


section

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

theorem gets_defined {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ p ∈ ps, ∃ o, M p = some o := by
  induction h with
  | nil => intro p hp; simp at hp
  | cons hm _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, hm⟩
    · exact ih p hp

theorem finds_exists {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr}
    (Q : Place → Prop) :
    ∀ (ts : List Thunk) (k : Nat),
      (∀ j t, ts[j]? = some t → ∃ o, M ⟨Φ.extend op t (j + k), cond⟩ = some o ∧
        Q ⟨Φ.extend op t (j + k), cond⟩ ∧
        (o.NoValue ∨ o = .val (.bool true) ∨ o = .val (.bool false))) →
      (∀ t ∈ ts, ∃ rt o', Forces M t rt o' ∧ ∀ r ∈ rt, Q r) →
      ∃ rs o, Finds c M op Φ cond k ts rs o ∧ ∀ r ∈ rs, Q r := by
  intro ts
  induction ts with
  | nil => intro k _ _; exact ⟨[], c.raise Φ (.match_ []), Finds.nil, by simp⟩
  | cons t rest ih =>
    intro k hc hf
    obtain ⟨o, hm, hq, hcl⟩ := hc 0 t (by simp)
    simp only [Nat.zero_add] at hm hq
    rcases hcl with hn | rfl | rfl
    · refine ⟨_, o, Finds.other hm hn, ?_⟩
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hq
    · obtain ⟨rt, o', hfo, hq'⟩ := hf t (by simp)
      refine ⟨_, o', Finds.isTrue hm hfo, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hq
      · exact hq' r hr
    · obtain ⟨rs, o', hF, hq'⟩ := ih (k + 1)
        (fun j t' hj => by
          have := hc (j + 1) t' (by simpa using hj)
          rwa [show j + 1 + k = j + (k + 1) by omega] at this)
        (fun t' ht' => hf t' (List.mem_cons_of_mem _ ht'))
      refine ⟨_, o', Finds.isFalse hm hF, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hq
      · exact hq' r hr

end

/-- A value of the shape of the type boolean, or no value. -/
theorem bool_class {o : Outcome} (h : ∀ v, o = .val v → VSh v (.elem .boolean)) :
    o.NoValue ∨ o = .val (.bool true) ∨ o = .val (.bool false) := by
  cases o with
  | violation S hS => exact Or.inl (by intro v hv; cases hv)
  | val v =>
    obtain ⟨b, rfl⟩ := (h v rfl).bool
    cases b
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

section

variable {c : Ctx} {M : Memo}

/-- `any` and `all`: the places of the conditions are read up to the one that decides. -/
theorem junctionG_step {Rd : Place → Prop} {Φ : Frame} {e l b : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) {Ee : Elem} (hb : e.bodyOp? = some (l, b))
    (hlT : Typed c.prog Γ l (.list Ee)) (bs : Bool)
    (hstep : ∀ (v : Value) (ts : List Thunk) (rs : List Place) (os : List Outcome) (o : Outcome),
      M ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts →
      GetJunction M bs (elementPlaces e Φ ts b) rs os → junction bs os = some o →
      Step c M ⟨Φ, e⟩ (⟨Φ, l⟩ :: rs) o)
    (hnone : ∀ o, M ⟨Φ, l⟩ = some o → o.NoValue → Step c M ⟨Φ, e⟩ [⟨Φ, l⟩] o) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨hlow, o, ho, hty⟩ := G.operand l b hb
  cases o with
  | violation S hS =>
    exact ⟨_, _, hnone _ ho (by intro v hv; cases hv), by simpa using hlow⟩
  | val v =>
    obtain ⟨ts, hva⟩ := hty v rfl _ hlT
    have hP := G.elems hb ho hlT hva
    obtain ⟨rs, os, hJ, hsub⟩ := getJunction_exists' (M := M) bs _ fun p hp =>
      (hP p hp).2.imp fun o h => h.1
    obtain ⟨o', ho'⟩ := junction_isSome bs os
    refine ⟨_, o', hstep v ts rs os o' ho hva hJ ho', ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hlow
    · exact (hP r (hsub r hr)).1

/-- `first` and `last` (the list is a part), `find` (the list is the operand): the value of the list
read, and a list. -/
theorem StepReads.list_of {Rd : Place → Prop} {Φ : Frame} {e l : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) {El : Elem} (hlT : Typed c.prog Γ l (.list El))
    (hl : (l ∈ e.parts ∧ e.bodyOp? = none ∧ ¬ e.IsGiven ∧ ∀ f n args, e ≠ .apply f n args) ∨
      ∃ b, e.bodyOp? = some (l, b)) :
    Rd ⟨Φ, l⟩ ∧ ∃ o, M ⟨Φ, l⟩ = some o ∧ ∀ v, o = .val v → ∃ ts, v.asList? = some ts := by
  rcases hl with ⟨hp, hn, hg, hna⟩ | ⟨b, hb⟩
  · obtain ⟨hr, o, ho, hty⟩ := G.part hn hg hna l hp
    exact ⟨hr, o, ho, fun v hv => hty v hv _ hlT⟩
  · obtain ⟨hr, o, ho, hty⟩ := G.operand l b hb
    exact ⟨hr, o, ho, fun v hv => hty v hv _ hlT⟩

theorem stepG_seek {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) (hf : Fam.seek e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨T, ht⟩ := G.typed
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  cases e with
  | any l b =>
    cases hP with
    | any hlT hbT =>
      refine junctionG_step G rfl hlT true ?_ ?_
      · intro v ts rs os o hl hva hJ ho
        exact Step.any hl hva hJ ho
      · intro o ho hn
        exact Step.anyNone ho hn
  | all l b =>
    cases hP with
    | all hlT hbT =>
      refine junctionG_step G rfl hlT false ?_ ?_
      · intro v ts rs os o hl hva hJ ho
        exact Step.all hl hva hJ ho
      · intro o ho hn
        exact Step.allNone ho hn
  | find l cond =>
    cases hP with
    | find hlT hcT =>
      obtain ⟨hlow, o, ho, hls⟩ := G.list_of hlT (Or.inr ⟨cond, rfl⟩)
      cases o with
      | violation S hS =>
        exact ⟨_, _, Step.findNone ho (by intro v hv; cases hv), by simpa using hlow⟩
      | val v =>
        obtain ⟨ts, hva⟩ := hls v rfl
        have hP' := G.elems (e := .find l cond) rfl ho hlT hva
        obtain ⟨rs, o', hF, hq⟩ := finds_exists (c := c) (M := M) (op := .find l cond) (Φ := Φ)
          (cond := cond) Rd ts 1
          (fun j t hj => by
            have hr : (⟨Φ.extend (.find l cond) t (j + 1), cond⟩ : Place) ∈
                elementPlaces (.find l cond) Φ ts cond :=
              List.mem_mapIdx.mpr ⟨j, (List.getElem?_eq_some_iff.mp hj).1, by
                rw [(List.getElem?_eq_some_iff.mp hj).2]⟩
            obtain ⟨hl', o1, ho1, hty1⟩ := hP' _ hr
            exact ⟨o1, ho1, hl', bool_class fun u hu => hty1 u hu _ hcT⟩)
          (fun t ht => G.force (Or.inr (Or.inr ⟨cond, rfl⟩)) ho hva ht)
        refine ⟨_, o', Step.find ho hva hF, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hlow
        · exact hq r hr
  | first l =>
    cases hP with
    | first hlT =>
      obtain ⟨hlow, o, ho, hls⟩ := G.list_of hlT (Or.inl ⟨by simp [Expr.parts], rfl,
        by simp [Expr.IsGiven], fun f n args h => by simp at h⟩)
      cases o with
      | violation S hS =>
        exact ⟨_, _, Step.firstNone ho (by intro v hv; cases hv), by simpa using hlow⟩
      | val v =>
        obtain ⟨ts, hva⟩ := hls v rfl
        cases ts with
        | nil => exact ⟨_, _, Step.firstEmpty ho hva, by simpa using hlow⟩
        | cons t ts =>
          obtain ⟨rt, o', hfo, hq⟩ := G.force (Or.inl rfl) ho hva List.mem_cons_self
          refine ⟨_, o', Step.first ho hva hfo, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hlow
          · exact hq r hr
  | last l =>
    cases hP with
    | last hlT =>
      obtain ⟨hlow, o, ho, hls⟩ := G.list_of hlT (Or.inl ⟨by simp [Expr.parts], rfl,
        by simp [Expr.IsGiven], fun f n args h => by simp at h⟩)
      cases o with
      | violation S hS =>
        exact ⟨_, _, Step.lastNone ho (by intro v hv; cases hv), by simpa using hlow⟩
      | val v =>
        obtain ⟨ts, hva⟩ := hls v rfl
        cases hg : ts.getLast? with
        | none =>
          have : ts = [] := List.getLast?_eq_none_iff.mp hg
          subst this
          exact ⟨_, _, Step.lastEmpty ho hva, by simpa using hlow⟩
        | some t =>
          have hmem : t ∈ ts := List.mem_of_getLast? hg
          obtain ⟨rt, o', hfo, hq⟩ := G.force (Or.inr (Or.inl rfl)) ho hva hmem
          refine ⟨_, o', Step.last ho hva hg hfo, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hlow
          · exact hq r hr
  | top l n =>
    cases hP with
    | top hlT hnT =>
      obtain ⟨hlow1, o1, ho1, hty1⟩ := G.part (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
        (fun f n args h => by simp at h) l (by simp [Expr.parts])
      obtain ⟨hlow2, o2, ho2, hty2⟩ := G.part (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
        (fun f n args h => by simp at h) n (by simp [Expr.parts])
      have hG : Gets M [⟨Φ, l⟩, ⟨Φ, n⟩] [o1, o2] := Gets.cons ho1 (Gets.cons ho2 Gets.nil)
      have hex : ∃ o, strict [o1, o2] (topOut c Φ) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨va, vb, h1, h2, rfl⟩ := mapM_value_two hvs
        obtain ⟨ts, hts⟩ := hty1 va h1 _ hlT
        have hv := (hty2 vb h2 _ hnT).ofElem (by simp [Elem.NoInstance])
        cases vb <;> simp only [Value.OfElem] at hv
        simp only [topOut, hts, Option.map_some]
        exact ⟨_, rfl⟩
      obtain ⟨o, ho⟩ := hex
      refine ⟨_, o, Step.top hG ho, ?_⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hlow1
      · exact hlow2
  | _ => exact hf.elim

end

theorem stepEx_seek {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop}
    {π : Place} {M : Memo} (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.seek e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  exact stepG_seek G hf

end Lemma.Ir
