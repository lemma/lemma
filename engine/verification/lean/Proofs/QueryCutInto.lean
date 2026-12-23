module

public import Proofs.QueryCutWorld

/-! **What a round finds, the world with no table gives** (`MayOut.into`): at a good place the
relations of a round are within those of the world whose places that may change are `Ch`, when its table
is (`Round.Into`). The two differ in the places that may change only at frames that are not clean, and a
good place reads none. -/

@[expose] public section

namespace Lemma.Ir

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.QueryTwo

/-- The table of a round holds only what the world with no table gives. -/
structure Into (w : World) (A : Annotations) (Ch : Place → Prop) : Prop where
  out : ∀ {π o}, GoodP w A π → w.out π o → Ir.MayOut (w.truth Ch) π o
  elem : ∀ {π t}, GoodP w A π → w.elem π t → Ir.ElemFrom (w.truth Ch) π t
  some : ∀ {π t}, GoodP w A π → w.elem π t → ∃ o, Ir.MayOut (w.truth Ch) π o

variable {w : World} {A : Annotations} {Ch : Place → Prop}

theorem Round.below (R : Round w A Ch) (π : Place) : Below w A Ch π := fun ρ hρ _ => R.at ρ hρ

theorem Round.unchanged (R : Round w A Ch) {π : Place} (hg : GoodP w A π) {l b : Expr}
    (hb : π.expr.bodyOp? = some (l, b)) (h : ¬ w.Changes ⟨π.frame, l⟩) : ¬ Ch ⟨π.frame, l⟩ :=
  fun hc => h ((R.changes _).mpr ⟨hc, (good_operand R.hyp hg (Or.inl (by simp [hb]))).1⟩)

theorem Round.ch (R : Round w A Ch) {π : Place} (h : w.Changes π) : Ch π := ((R.changes π).mp h).1

mutual

theorem AStep.into (R : Round w A Ch) (I : Into w A Ch) {M : Memo} {π : Place} {rs : List Place}
    {o : Outcome} (hg : GoodP w A π) (hd : ∀ r ∈ rs, GoodP w A r) :
    AStep w M π rs o → Ir.AStep (w.truth Ch) M π rs o
  | .step h he hc _ => .step h he fun l b hb => R.unchanged hg hb (hc l b hb)
  | .supplied hb hD hm hs ho => .supplied hb hD hm hs (by
    cases ho with
    | shape => exact .shape
    | rows hT => exact .rows hT)
  | .openReads _ _ _ _ _ _ _ hl => absurd R.cut hl
  | .member hj hD hm h _ => .member (MayOut.into R I (hd _ List.mem_cons_self) hj) hD hm h
  | .head hl hv h _ => .head (MayOut.into R I (hd _ List.mem_cons_self) hl) hv h
  | .tail hl hv ht h _ => .tail (MayOut.into R I (hd _ List.mem_cons_self) hl) hv ht h
  | .found (Φ := Φ) (l := l) (cond := cond) hl hv ht hf hc h hch =>
    have hm : ∀ k' t', k' < _ + 1 → _ → GoodP w A ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ :=
      fun k' t' hk (ht' : _[k']? = some t') => hd _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_mapIdx.mpr ⟨k', by
          rw [List.length_take]
          exact Nat.lt_min.mpr ⟨hk, (List.getElem?_eq_some_iff.mp ht').1⟩, by
          simp [(List.getElem?_eq_some_iff.mp ht').2]⟩)))
    .found (MayOut.into R I (hd _ (List.mem_append_left _ List.mem_cons_self)) hl) hv ht
      (fun k' t' hk ht' => MayOut.into R I (hm k' t' (Nat.lt_succ_of_lt hk) ht') (hf k' t' hk ht'))
      (MayOut.into R I (hm _ _ (Nat.lt_succ_self _) ht) hc) h (R.unchanged hg rfl hch)
  | .keys hx hl hv h ho _ =>
    .keys hx (MayOut.into R I (hd _ List.mem_cons_self) hl) hv
      (KeysW.into R I (fun r hr => hd r (List.mem_cons_of_mem _ hr)) h) ho

theorem KeysW.into (R : Round w A Ch) (I : Into w A Ch) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (hd : ∀ r ∈ rs, GoodP w A r) : KeysW w ts rs os → Ir.KeysW (w.truth Ch) ts rs os
  | .nil => .nil
  | .cons h hp hl hk hr =>
    .cons (ForceOut.into R I (fun r hr => hd r (by simp [hr])) h) hp hl
      (fun n p x hn hx => MayOut.into R I (hd p (by simp [List.mem_of_getElem? hn])) (hk n p x hn hx))
      (KeysW.into R I (fun r hr => hd r (by simp [hr])) hr)
  | .none h hn hr => .none (ForceOut.into R I (fun r hr => hd r (by simp [hr])) h) hn
    (KeysW.into R I (fun r hr => hd r (by simp [hr])) hr)

/-- **An outcome of a round is one of the world with no table.** -/
theorem MayOut.into (R : Round w A Ch) (I : Into w A Ch) {π : Place} {o : Outcome} (hg : GoodP w A π) :
    MayOut w π o → Ir.MayOut (w.truth Ch) π o
  | .step h hr =>
    have hd := fun r hm => ((R.at π hg).step h hr r hm).1
    .step (AStep.into R I hg hd h) fun r hr' o' hm => MayOut.into R I (hd r hr') (hr r hr' o' hm)
  | .free h₁ hp hv => .free (MayOut.into R I hg h₁) hp hv
  | .split h₁ h₂ hne hv => .split (MayOut.into R I hg h₁) (MayOut.into R I hg h₂) hne hv
  | .opened hb hD hm hs hv => .opened hb hD hm hs hv
  | .unknown he hv => .unknown he hv
  | .element hk ht ho =>
    have hd := (good_element R.hyp hg hk).1
    have h := (R.at _ hd).elem ht
    .element hk (ElemFrom.into R I hd ht) (PickOut.into R I (fun _ _ he => by
      subst he; exact good_pending h.1 h.2.1) ho)
  | .pick hx h₁ hp ht ho =>
    have hd := (good_operand R.hyp hg (Or.inr (Or.inl hx))).1
    have h := (R.at _ hd).elem ht
    .pick hx (MayOut.into R I hd h₁) hp (ElemFrom.into R I hd ht) (PickOut.into R I (fun _ _ he => by
      subst he; exact good_pending h.1 h.2.1) ho)
  | .pickFree hx h₁ hp hv =>
    .pickFree hx (MayOut.into R I (good_operand R.hyp hg (Or.inr (Or.inl hx))).1 h₁) hp hv
  | .product h₁ hp ho =>
    .product (MayOut.into R I (good_operand R.hyp hg (Or.inl rfl)).1 h₁) hp
      (MayOut.into R I (good_body R.hyp hg rfl).1 ho)
  | .changing hb hc hv => .changing hb (R.ch hc) hv
  | .lateMember _ hj _ hD hm h =>
    mayOut_member (MayOut.into R I (good_project R.hyp hg).1 hj) hD hm
      (I.out (member_goodP R hg (R.below _) hj hD hm) h)

theorem ForceOut.into (R : Round w A Ch) (I : Into w A Ch) {t : Thunk} {o : Outcome}
    (hg : ∀ r ∈ t.reads, GoodP w A r) : ForceOut w t o → Ir.ForceOut (w.truth Ch) t o
  | .ready => .ready
  | .pending h => .pending (MayOut.into R I (hg _ List.mem_cons_self) h)

theorem PickOut.into (R : Round w A Ch) (I : Into w A Ch) {t : Thunk} {o : Outcome}
    (hg : ∀ e Ψ, t = .pending e Ψ → GoodP w A ⟨Ψ, e⟩) : PickOut w t o → Ir.ForceOut (w.truth Ch) t o
  | .ready => .ready
  | .pending hn _ => absurd R.cut hn
  | .late _ h => .pending (I.out (hg _ _ rfl) h)

theorem ElemFrom.into (R : Round w A Ch) (I : Into w A Ch) {π : Place} {t : Thunk} (hg : GoodP w A π) :
    ElemFrom w π t → Ir.ElemFrom (w.truth Ch) π t
  | .list h hv ht _ => .list (MayOut.into R I hg h) hv ht
  | .lateRows _ hb hD hm hs hT => .list (v := .list [.ready (.inst (w.toWorld.possibleRow _ _ _))])
      (.step (M := fun _ => none) (.supplied hb hD hm hs (.rows hT)) (by simp)) rfl (by simp)
  | .map h₁ hp => .map (MayOut.into R I (good_operand R.hyp hg (Or.inl rfl)).1 h₁) hp
  | .pass hr hf ht => .pass (MayRead'.into R I hg hr) hf (ElemFrom.into R I ((R.at π hg).read hr).1 ht)
  | .member hj hD hm hr ht =>
    .member (MayOut.into R I (good_project R.hyp hg).1 hj) hD hm (MayRead'.into R I hg hr)
      (ElemFrom.into R I ((R.at _ hg).read hr).1 ht)
  | .picked _ _ _ _ _ hn => absurd R.cut hn
  | .head hl hv ho ht hn =>
    have hl' := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    have hd := (elem_reads R hl'.1 hl'.2 (R.below _) (fun h => hn ⟨R.cut, h⟩) hl hv List.mem_cons_self _
      List.mem_cons_self).1
    .head (MayOut.into R I hl'.1 hl) hv (MayOut.into R I hd ho) (ElemFrom.into R I hd ht)
  | .tail hl hv hlt ho ht hn =>
    have hl' := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    have hd := (elem_reads R hl'.1 hl'.2 (R.below _) (fun h => hn ⟨R.cut, h⟩) hl hv
      (List.mem_of_getLast? hlt) _ List.mem_cons_self).1
    .tail (MayOut.into R I hl'.1 hl) hv hlt (MayOut.into R I hd ho) (ElemFrom.into R I hd ht)
  | .found hl hv hk hf hc hch ho ht =>
    have hl' := good_operand R.hyp hg (Or.inl rfl)
    have hd := (elem_reads R hl'.1 hl'.2 (R.below _) hch hl hv (List.mem_of_getElem? hk) _
      List.mem_cons_self).1
    have hb : ∀ k' t', _ → GoodP w A _ := fun k' t' (ht' : _[k']? = some t') =>
      (body_good R.hyp hg rfl hch ((R.at _ hl'.1).fact hl) hv (List.mem_of_getElem? ht')
        (Nat.succ_ne_zero k')).1
    .found (MayOut.into R I hl'.1 hl) hv hk
      (fun k' t' hk' ht' => MayOut.into R I (hb k' t' ht') (hf k' t' hk' ht'))
      (MayOut.into R I (hb _ _ hk) hc) (R.unchanged hg rfl hch) (MayOut.into R I hd ho) (ElemFrom.into R I hd ht)
  | .fallback hb hr ho ht =>
    have hd := (good_fallback R hg).1
    .fallback hb hr (MayOut.into R I hd ho) (ElemFrom.into R I hd ht)
  | .lateMember _ hj _ hD hm ht =>
    have hd := member_goodP R hg (R.below _) hj hD hm
    have hj' := MayOut.into R I (good_project R.hyp hg).1 hj
    let ⟨_, ho⟩ := I.some hd ht
    .member hj' hD hm (mayRead_member hj' hD hm ho) (I.elem hd ht)
  | .lateElement _ hk he ht =>
    have hd := (good_element R.hyp hg hk).1
    have h := (R.at _ hd).elem he
    .pass (.element hk (ElemFrom.into R I hd he)) trivial (I.elem (good_pending h.1 h.2.1) ht)
  | .latePicked _ hx h₁ hp hl ht =>
    have hd := (good_operand R.hyp hg (Or.inr (Or.inl hx))).1
    have h := (R.at _ hd).elem hl
    .picked hx (MayOut.into R I hd h₁) hp (ElemFrom.into R I hd hl) (I.elem (good_pending h.1 h.2.1) ht)

theorem MayRead'.into (R : Round w A Ch) (I : Into w A Ch) {π ρ : Place} (hg : GoodP w A π) :
    MayRead' w π ρ → Ir.MayRead' (w.truth Ch) π ρ
  | .step h hr hρ =>
    have hd := fun r hm => ((R.at π hg).step h hr r hm).1
    .step (AStep.into R I hg hd h) (fun r hr' o' hm => MayOut.into R I (hd r hr') (hr r hr' o' hm)) hρ
  | .listOf hb hc => .listOf hb (R.ch hc)
  | .body hb h₁ hp => .body hb (MayOut.into R I (good_operand R.hyp hg (Or.inl (by simp [hb]))).1 h₁) hp
  | .element _ _ hn => absurd R.cut hn
  | .pick _ _ _ _ hn => absurd R.cut hn
  | .keyElem _ _ _ _ hn => absurd R.cut hn
  | .keyPlace _ _ _ _ _ _ _ hn => absurd R.cut hn
  | .supplied _ _ _ hr _ _ _ _ => by rw [R.req] at hr; cases hr

end

end Late

end Lemma.Ir
