module

public import Proofs.QueryCutInto
public import Proofs.Machine.PrefixStep

/-! **A place that a round finished keeps what it may be** (`MayOut.back`).

`Closed w A C`: the places `C` hold every place that the rules of their places read, late reads and the
lists that late reads are of included. Let another round have the table of `w` at the places `C`, and any
table elsewhere. Then what the other round finds of a place of `C` the round `w` finds too.

The proof takes the rules of the other round one by one. That a read is of `C` needs a whole rule of `w`
that has it: the outcomes read before are of `w` already, and each outcome that is read later has one of
`w` in its place (`closed_step`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.QueryTwo ChangesMono

/-- The places `C` are closed under the reads of the rules of `w`. -/
structure Closed (w : World) (A : Annotations) (C : Place → Prop) : Prop where
  good : ∀ {π}, C π → GoodP w A π
  read : ∀ {π ρ}, C π → MayRead' w π ρ → C ρ
  list : ∀ {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}, C ⟨Φ, .binder k⟩ →
    Φ.bound[k]? = some ((.pending l Ψ, 0), op) → C ⟨Ψ, l⟩
  element : ∀ {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op e : Expr} {Ψ' : Frame},
    C ⟨Φ, .binder k⟩ → Φ.bound[k]? = some ((.pending l Ψ, 0), op) →
    ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ') → C ⟨Ψ', e⟩
  pickList : ∀ {Φ : Frame} {x l : Expr}, C ⟨Φ, x⟩ → x.picksFrom? = some l → C ⟨Φ, l⟩
  pick : ∀ {Φ : Frame} {x l e : Expr} {Ψ : Frame}, C ⟨Φ, x⟩ → x.picksFrom? = some l →
    MayBePresent w ⟨Φ, l⟩ → ElemFrom w ⟨Φ, l⟩ (.pending e Ψ) → C ⟨Ψ, e⟩
  member : ∀ {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
    {D : Definition} {m : MemberDecl}, C ⟨Φ, .project e l ds ty⟩ → MayBePresent w ⟨Φ, e⟩ →
    MayOut w ⟨Φ, e⟩ (.val (.inst j)) → j.path = rowPath →
    w.ctx.prog.definitions[j.definition]? = some D → D.member l = some m → C ⟨j.frame l, m.expr⟩

variable {w : World} {A : Annotations} {Ch : Place → Prop} {C : Place → Prop}

/-- A projection whose operand may have a `present` source reads it. -/
theorem read_operand {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (h : MayBePresent w ⟨Φ, e⟩) : MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩ := by
  obtain ⟨p, hp, hpp⟩ := h
  have hn := Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp
  exact .step (M := single ⟨Φ, e⟩ p) (.step (.projectNone (single_eq _ _) hn)
    (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h) (no_body rfl) (fun x hx _ => by
      simp only [Expr.through?, Option.some.injEq] at hx
      subst hx
      exact .none (Or.inl rfl) hn)) (fun r _ x h => single_valid hp r x h) List.mem_cons_self

/-- A projection that reads a place reads its operand. -/
theorem read_project {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {ρ : Place}
    (h : MayRead' w ⟨Φ, .project e l ds ty⟩ ρ) : MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩ := by
  cases h with
  | step hA hr _ =>
    refine .step hA hr ?_
    cases hA with
    | step hs => cases hs <;> exact List.mem_cons_self
    | member => exact List.mem_cons_self
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | listOf hb => cases hb
  | body hb => cases hb
  | pick hx => cases hx
  | keyElem hx => rcases hx with h | h <;> cases h
  | keyPlace hx => rcases hx with h | h <;> cases h

/-- **The reads of a rule at a place of `C` are of `C`**, when the outcomes read are covered by the
round, and are of the round at the places of `C`. -/
theorem closed_step (R : Round w A Ch) (K : Closed w A C) {π : Place} (hC : C π) {M : Memo}
    {rs : List Place} {o : Outcome} (hs : Step w.ctx M π rs o) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hl : ∀ x, π.expr.through? = some x → w.CutAt π.frame x → Short π x rs o)
    (hd : ∀ r ∈ rs, GoodP w A r)
    (hcov : ∀ r ∈ rs, ∀ x, M r = some x → MayOut w r x ∨ MayBePresent w r)
    (hb : ∀ r ∈ rs, C r → ∀ x, M r = some x → MayOut w r x) : ∀ r ∈ rs, C r := by
  have hg := K.good hC
  by_cases hcut : ∃ x, π.expr.through? = some x ∧ w.CutAt π.frame x
  · obtain ⟨x, hx, hcx⟩ := hcut
    obtain ⟨M', rs', o', hA, hs', -, hv⟩ := lost_step R hg (R.below π) hs he
      (fun r hr _ _ x hx => hcov r hr x hx) hc
    have hrd : ∀ r ∈ rs', C r := fun r hr =>
      K.read hC (.step hA (fun r hr x hx => ((hv r hr).2 x hx).1) hr)
    rcases (hl x hx hcx).1 with hrs | ⟨t, ks, hlk⟩
    · intro r hr
      rw [hrs] at hr hs hb
      obtain rfl := List.mem_singleton.mp hr
      exact hrd _ (Step.read_forced (pre := []) (post := []) hs hs' (by simp))
    · obtain ⟨Φ, e⟩ := π
      simp only at hlk
      subst hlk
      cases hs with
      | lookup hG _ =>
        cases hs' with
        | lookup hG' _ => exact hrd
  · let M₂ : Memo := fun r => if (∃ x, M r = some x ∧ ¬ MayOut w r x) ∧ MayBePresent w r then
      some (pw w.toWorld r) else M r
    have hM₂ : ∀ r x, M₂ r = some x → r ∈ rs → MayOut w r x := by
      intro r x hx hr
      simp only [M₂] at hx
      split at hx
      · rename_i h
        cases hx
        exact rigid_out h.2 pw_noVal
      · rename_i h
        by_contra hn
        exact h ⟨⟨x, hx, hn⟩, (hcov r hr x hx).resolve_left hn⟩
    have hL : LMemo M M₂ rs := by
      intro r hr x hx
      simp only [M₂]
      split
      · rename_i h
        obtain ⟨⟨y, hy, hny⟩, hp⟩ := h
        rw [hx] at hy
        cases hy
        refine ⟨_, rfl, Or.inr ⟨?_, pw_present _ _⟩⟩
        by_contra hn
        exact hny (rigid_out hp fun v hv => by
          by_contra hr
          exact hn ⟨v, hv, hr⟩)
      · exact ⟨x, hx, Or.inl rfl⟩
    obtain ⟨rs₂, o₂, hs₂, hsub, -⟩ := step_lose R.req hs hL
    have hrd : ∀ r ∈ rs₂, C r := fun r hr => K.read hC
      (.step (.step hs₂ he hc fun x hx h => absurd ⟨x, hx, h⟩ hcut) (fun r hr x hx => hM₂ r x hx (hsub r hr)) hr)
    have key : ∀ (k : Nat) (r : Place), rs[k]? = some r → C r := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro r hk
        have hkl := (List.getElem?_eq_some_iff.mp hk).1
        have hsp : rs = rs.take k ++ r :: rs.drop (k + 1) := by
          rw [← (List.getElem?_eq_some_iff.mp hk).2, List.getElem_cons_drop, List.take_append_drop]
        refine hrd r (Step.read_forced (pre := rs.take k) (hsp ▸ hs) hs₂ fun q hq => ?_)
        obtain ⟨i, hi, hqi⟩ := RankPrefix.mem_take_index hq
        have hqr := List.mem_of_getElem? hqi
        have hv := hb q hqr (ih i hi q hqi)
        simp only [M₂]
        split
        · rename_i h
          obtain ⟨⟨x, hx, hn⟩, -⟩ := h
          exact absurd (hv x hx) hn
        · rfl
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact key k _ (List.getElem?_eq_getElem hk)

/-- The reads of the elements that `unique` and `index` read. -/
theorem keysW_elem_reads : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    KeysW w ts rs os → ∀ t ∈ ts, ∀ r ∈ t.reads, r ∈ rs
  | _, _, _, .nil, _, h, _, _ => by cases h
  | _, _, _, .cons _ _ _ _ hr, t, ht, r, h => by
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [h]
    · simp [keysW_elem_reads hr t ht r h]
  | _, _, _, .none _ _ hr, t, ht, r, h => by
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [h]
    · simp [keysW_elem_reads hr t ht r h]

/-- The round `w` with another table. -/
def World.table (w : World) (O : Place → Outcome → Prop) (E : Place → Thunk → Prop) : World :=
  { w with out := O, elem := E }

/-- What `MayOut.back` takes: the round `w`, the other round, and the places `C`, at which the tables
agree. -/
structure Back (w : World) (A : Annotations) (Ch C : Place → Prop) (O : Place → Outcome → Prop)
    (E : Place → Thunk → Prop) : Prop where
  round : Round w A Ch
  other : Round (w.table O E) A Ch
  into : Into (w.table O E) A Ch
  closed : Closed w A C
  out : ∀ {ρ o}, C ρ → O ρ o → w.out ρ o
  elem : ∀ {ρ t}, C ρ → E ρ t → w.elem ρ t

variable {O : Place → Outcome → Prop} {E : Place → Thunk → Prop}

theorem Back.cov (B : Back w A Ch C O E) {r : Place} (hg : GoodP w A r) {x : Outcome}
    (h : MayOut (w.table O E) r x) : MayOut w r x ∨ MayBePresent w r :=
  (B.round.at r hg).cov (MayOut.into B.other B.into hg h)

theorem Back.exists (B : Back w A Ch C O E) {r : Place} (hg : GoodP w A r) {x : Outcome}
    (h : MayOut (w.table O E) r x) : ∃ y, MayOut w r y :=
  (B.cov hg h).elim (fun h => ⟨x, h⟩) fun ⟨p, hp, _⟩ => ⟨p, hp⟩

/-- An outcome of a list that does not change is one of the round. -/
theorem Back.still (B : Back w A Ch C O E) {r : Place} (hg : GoodP w A r) (hc : ¬ w.Changes r)
    {x : Outcome} (h : MayOut (w.table O E) r x) : MayOut w r x :=
  (B.cov hg h).resolve_right fun hp => hc (B.round.change hg hp)

theorem Back.bool (B : Back w A Ch C O E) {r : Place} (hg : GoodP w A r) {b : Bool}
    (h : MayOut (w.table O E) r (.val (.bool b))) : MayOut w r (.val (.bool b)) :=
  (B.cov hg h).elim id fun hp => rigid_out hp fun v hv => by cases hv; exact Decide.rigid_bool b

/-- The reads of a rule of the round are of `C`. -/
theorem Back.rd (B : Back w A Ch C O E) {π : Place} (hC : C π) {M : Memo} {rs : List Place}
    {o : Outcome} (h : AStep w M π rs o) (hr : ∀ r ∈ rs, ∀ x, M r = some x → MayOut w r x) :
    ∀ r ∈ rs, C r := fun _ hm => B.closed.read hC (.step h hr hm)

/-- A list operator whose list may have a `present` source reads it. -/
theorem Back.listOf (B : Back w A Ch C O E) {Φ : Frame} {e l b : Expr} (hC : C ⟨Φ, e⟩)
    (hb : e.bodyOp? = some (l, b)) (h : MayBePresent (w.table O E) ⟨Φ, l⟩) : C ⟨Φ, l⟩ :=
  have hg := (good_operand B.round.hyp (B.closed.good hC) (Or.inl (by simp [hb]))).1
  B.closed.read hC (.listOf hb (B.other.change hg h))

/-- A forced thunk as a memo of one outcome. -/
theorem Back.forced (B : Back w A Ch C O E) {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) (hd : ∀ r ∈ t.reads, GoodP w A r)
    (hr : ∀ r ∈ rt, ∀ x, M r = some x → MayOut (w.table O E) r x) :
    ∃ M' y, Forces M' t rt y ∧ ∀ r x, M' r = some x → MayOut w r x := by
  cases h with
  | ready => exact ⟨fun _ => none, _, .ready, fun _ _ h => by cases h⟩
  | pending hM =>
    obtain ⟨y, hy⟩ := B.exists (hd _ List.mem_cons_self) (hr _ List.mem_cons_self _ hM)
    exact ⟨single _ y, y, .pending (single_eq _ _), single_valid hy⟩

mutual

theorem AStep.back (B : Back w A Ch C O E) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hC : C π) (hv : ∀ r ∈ rs, ∀ x, M r = some x → MayOut (w.table O E) r x)
    (hb : ∀ r ∈ rs, C r → ∀ x, M r = some x → MayOut w r x)
    (hd : ∀ r ∈ rs, GoodP w A r) :
    AStep (w.table O E) M π rs o → AStep w M π rs o ∧ ∀ r ∈ rs, C r
  | .step h he hc hl => ⟨.step h he hc hl, closed_step B.round B.closed hC h he hc hl hd
      (fun r hr x hx => B.cov (hd r hr) (hv r hr x hx)) hb⟩
  | .supplied hb' hD hm hs ho => ⟨.supplied hb' hD hm hs (by
      cases ho with
      | shape => exact .shape
      | rows hT => exact .rows hT), by simp⟩
  | .openReads _ _ _ _ _ _ _ hl => absurd B.round.cut hl
  | .member (Φ := Φ) (e := e) (j := j) (l := l) (m := m) hj hD hm h hl => by
    have hge := hd _ List.mem_cons_self
    have hCe : C ⟨Φ, e⟩ := by
      rcases B.cov hge hj with hj' | hp
      · obtain ⟨y, hy⟩ := B.exists (hd ⟨j.frame l, m.expr⟩ (by simp)) (hv _ (by simp) _ h)
        exact B.rd hC (.member hj' hD hm (single_eq _ y) hl) (fun r _ x hx => single_valid hy r x hx) _
          List.mem_cons_self
      · exact B.closed.read hC (read_operand hp)
    have hj' := MayOut.back B hCe hj
    obtain ⟨y, hy⟩ := B.exists (hd ⟨j.frame l, m.expr⟩ (by simp)) (hv _ (by simp) _ h)
    exact ⟨.member hj' hD hm h hl, B.rd hC (.member hj' hD hm (single_eq _ y) hl)
      fun r _ x hx => single_valid hy r x hx⟩
  | .head hl hv' h hn => by
    have hl' := B.still (hd _ List.mem_cons_self) (fun hc => hn ⟨B.round.cut, hc⟩) hl
    refine ⟨.head hl' hv' h hn, ?_⟩
    obtain ⟨M', y, hF, hM'⟩ := B.forced h (fun r hr => hd r (List.mem_cons_of_mem _ (by
      rwa [Lemma.Ir.QuerySimStepList.forces_reads h]))) fun r hr => hv r (List.mem_cons_of_mem _ hr)
    exact B.rd hC (.head hl' hv' hF hn) fun r _ x hx => hM' r x hx
  | .tail hl hv' ht h hn => by
    have hl' := B.still (hd _ List.mem_cons_self) (fun hc => hn ⟨B.round.cut, hc⟩) hl
    refine ⟨.tail hl' hv' ht h hn, ?_⟩
    obtain ⟨M', y, hF, hM'⟩ := B.forced h (fun r hr => hd r (List.mem_cons_of_mem _ (by
      rwa [Lemma.Ir.QuerySimStepList.forces_reads h]))) fun r hr => hv r (List.mem_cons_of_mem _ hr)
    exact B.rd hC (.tail hl' hv' ht hF hn) fun r _ x hx => hM' r x hx
  | .found (Φ := Φ) (l := l) (cond := cond) (ts := ts) (k := k) hl hv' ht hf hc h hch => by
    have hl' := B.still (hd _ (List.mem_append_left _ List.mem_cons_self)) hch hl
    have hm : ∀ k' t', k' < k + 1 → ts[k']? = some t' →
        GoodP w A ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ :=
      fun k' t' hk ht' => hd _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_mapIdx.mpr ⟨k', by
          rw [List.length_take]
          exact Nat.lt_min.mpr ⟨hk, (List.getElem?_eq_some_iff.mp ht').1⟩, by
          simp [(List.getElem?_eq_some_iff.mp ht').2]⟩)))
    have hf' := fun k' t' (hk : k' < k) ht' => B.bool (hm k' t' (Nat.lt_succ_of_lt hk) ht') (hf k' t' hk ht')
    have hc' := B.bool (hm k _ (Nat.lt_succ_self k) ht) hc
    refine ⟨.found hl' hv' ht hf' hc' h hch, ?_⟩
    obtain ⟨M', y, hF, hM'⟩ := B.forced h (fun r hr => hd r (List.mem_append_right _ (by
      rwa [Lemma.Ir.QuerySimStepList.forces_reads h]))) fun r hr => hv r (List.mem_append_right _ hr)
    exact B.rd hC (.found hl' hv' ht hf' hc' hF hch) fun r _ x hx => hM' r x hx
  | .keys (Φ := Φ) (x := x) (l := l) (b := b) (ts := ts) (os := os) hx hl hv' h ho hn => by
    have hl' := B.still (hd _ List.mem_cons_self) (fun hc => hn ⟨B.round.cut, hc⟩) hl
    have hgd := fun r hr => hd r (List.mem_cons_of_mem _ hr)
    have step : ∀ {rs' os'}, KeysW w ts rs' os' → (os' = os ∨ ∃ y ∈ os', y.HasPresent) → ∀ r ∈ rs', C r := by
      intro rs' os' hK hos r hr
      obtain ⟨o', ho'⟩ : ∃ o', strict os' (keyedOut w.ctx Φ b) = some o' := by
        rcases hos with rfl | ⟨y, hy, hyp⟩
        · exact ⟨_, ho⟩
        · exact (strict_present hy hyp (keyedOut w.ctx Φ b)).imp fun _ h => h.1
      exact B.rd hC (.keys (M := fun _ => none) hx hl' hv' hK ho' hn) (fun _ _ _ h => by cases h) r
        (List.mem_cons_of_mem _ hr)
    have h1 : ∀ t ∈ ts, ∀ r ∈ t.reads, C r := by
      obtain ⟨rs', os', hK, hos⟩ := keysW_cov (w := w) (c := w.truth Ch) rfl (KeysW.into B.other B.into hgd h)
        (fun t ht o hF => by
          cases hF with
          | ready => exact Or.inl .ready
          | pending hm =>
            exact ((B.round.at _ (hgd _ (keysW_elem_reads h _ ht _ List.mem_cons_self))).cov hm).imp .pending
              fun ⟨p, hp, hpp⟩ => ⟨p, .pending hp, hpp⟩)
        fun t ht j hj ps hps p hp x hm =>
          (B.round.at _ (by
            have hgl := good_operand B.round.hyp (B.closed.good hC) (Or.inr (Or.inr (hx.imp (·.1) (·.1))))
            exact (elem_keys B.round hgl.1 hgl.2 (B.round.below _) (fun hc => hn ⟨B.round.cut, hc⟩) hl' hv' ht
              (B.closed.good hC) (hx.imp (·.1) (·.1)) hj hps p hp).1)).cov hm
      exact fun t ht r hr => step hK hos r (keysW_elem_reads hK t ht r hr)
    obtain ⟨os', hK, hos, hall⟩ := KeysW.back B h1 hgd h
    have h2 := step hK hos
    refine ⟨.keys hx hl' hv' (hall h2) ho hn, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact B.rd hC (.keys (M := fun _ => none) hx hl' hv' (hall h2) ho hn) (fun _ _ _ h => by cases h) _
        List.mem_cons_self
    · exact h2 r hr

theorem KeysW.back (B : Back w A Ch C O E) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (hC : ∀ t ∈ ts, ∀ r ∈ t.reads, C r) (hd : ∀ r ∈ rs, GoodP w A r) : KeysW (w.table O E) ts rs os →
    ∃ os', KeysW w ts rs os' ∧ (os' = os ∨ ∃ y ∈ os', y.HasPresent) ∧ ((∀ r ∈ rs, C r) → KeysW w ts rs os)
  | .nil => ⟨[], .nil, Or.inl rfl, fun _ => .nil⟩
  | .cons (j := j) (ps := ps) (oks := oks) h hp hl hk hr => by
    obtain ⟨os', hr', hos, hall⟩ := KeysW.back B (fun t ht => hC t (List.mem_cons_of_mem _ ht))
      (fun r hr => hd r (by simp [hr])) hr
    have hF := ForceOut.back B (hC _ List.mem_cons_self) h
    obtain ⟨oks', hl', hk', hoks⟩ := keys_covered ps oks hl fun n p x h1 h2 =>
      B.cov (hd p (by simp [List.mem_of_getElem? h1])) (hk n p x h1 h2)
    refine ⟨_, .cons hF hp hl' hk' hr', ?_, fun hCr => .cons hF hp hl (fun n p x h1 h2 =>
      MayOut.back B (hCr p (by simp [List.mem_of_getElem? h1])) (hk n p x h1 h2))
        (hall fun r hr => hCr r (by simp [hr]))⟩
    rcases hoks with rfl | ⟨y, hy, hyp⟩
    · rcases hos with rfl | ⟨y, hy, hyp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, by simp [hy], hyp⟩
    · exact Or.inr ⟨y, by simp [hy], hyp⟩
  | .none h hn hr => by
    obtain ⟨os', hr', hos, hall⟩ := KeysW.back B (fun t ht => hC t (List.mem_cons_of_mem _ ht))
      (fun r hr => hd r (by simp [hr])) hr
    have hF := ForceOut.back B (hC _ List.mem_cons_self) h
    refine ⟨_, .none hF hn hr', ?_, fun hCr => .none hF hn (hall fun r hr => hCr r (by simp [hr]))⟩
    rcases hos with rfl | ⟨y, hy, hyp⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyp⟩

/-- **The outcomes that another round finds of a place of `C` are those of the round.** -/
theorem MayOut.back (B : Back w A Ch C O E) {π : Place} {o : Outcome} (hC : C π) :
    MayOut (w.table O E) π o → MayOut w π o
  | .step h hr =>
    have hd := fun r hm => ((B.other.at π (B.closed.good hC)).step h hr r hm).1
    .step (AStep.back B hC hr (fun r hr' hCr x hx => MayOut.back B hCr (hr r hr' x hx)) hd h).1
      fun r hr' x hx => MayOut.back B ((AStep.back B hC hr
        (fun r hr' hCr x hx => MayOut.back B hCr (hr r hr' x hx)) hd h).2 r hr') (hr r hr' x hx)
  | .free h₁ hp hv => .free (MayOut.back B hC h₁) hp hv
  | .split h₁ h₂ hne hv => .split (MayOut.back B hC h₁) (MayOut.back B hC h₂) hne hv
  | .opened hb hD hm hs hv => .opened hb hD hm hs hv
  | .unknown he hv => .unknown he hv
  | .element hk ht ho =>
    have ht' := ElemFrom.back B (B.closed.list hC hk) ht
    .element hk ht' (PickOut.back B (fun _ _ he => by subst he; exact B.closed.element hC hk ht') ho)
  | .pick hx h₁ hp ht ho =>
    have hl := B.closed.pickList hC hx
    have h₁' := MayOut.back B hl h₁
    have ht' := ElemFrom.back B hl ht
    .pick hx h₁' hp ht' (PickOut.back B (fun _ _ he => by
      subst he; exact B.closed.pick hC hx ⟨_, h₁', hp⟩ ht') ho)
  | .pickFree hx h₁ hp hv => .pickFree hx (MayOut.back B (B.closed.pickList hC hx) h₁) hp hv
  | .product h₁ hp ho =>
    have h₁' := MayOut.back B (B.listOf hC rfl ⟨_, h₁, hp⟩) h₁
    .product h₁' hp (MayOut.back B (B.closed.read hC (.body rfl h₁' hp)) ho)
  | .changing hb hc hv => .changing hb hc hv
  | .lateMember hl hj hp hD hm h =>
    have hpr := B.round.fam.changes _ hl.2
    have hj' := MayOut.back B (B.closed.read hC (read_operand hpr)) hj
    .lateMember hl hj' hp hD hm (B.out (B.closed.member hC hpr hj' hp hD hm) h)

theorem ForceOut.back (B : Back w A Ch C O E) {t : Thunk} {o : Outcome} (hC : ∀ r ∈ t.reads, C r) :
    ForceOut (w.table O E) t o → ForceOut w t o
  | .ready => .ready
  | .pending h => .pending (MayOut.back B (hC _ List.mem_cons_self) h)

theorem PickOut.back (B : Back w A Ch C O E) {t : Thunk} {o : Outcome}
    (hC : ∀ e Ψ, t = .pending e Ψ → C ⟨Ψ, e⟩) : PickOut (w.table O E) t o → PickOut w t o
  | .ready => .ready
  | .pending hn _ => absurd B.round.cut hn
  | .late hl h => .late hl (B.out (hC _ _ rfl) h)

theorem ElemFrom.back (B : Back w A Ch C O E) {π : Place} {t : Thunk} (hC : C π) :
    ElemFrom (w.table O E) π t → ElemFrom w π t
  | .list h hv ht hn => .list (MayOut.back B hC h) hv ht hn
  | .lateRows hl hb hD hm hs hT => .lateRows hl hb hD hm hs hT
  | .map h₁ hp => .map (MayOut.back B (B.listOf hC rfl ⟨_, h₁, hp⟩) h₁) hp
  | .pass hr hf ht =>
    have hr' := MayRead'.back B hC hr
    .pass hr' hf (ElemFrom.back B (B.closed.read hC hr') ht)
  | .member hj hD hm hr ht =>
    have hr' := MayRead'.back B hC hr
    .member (MayOut.back B (B.closed.read hC (read_project hr')) hj) hD hm hr'
      (ElemFrom.back B (B.closed.read hC hr') ht)
  | .picked _ _ _ _ _ hn => absurd B.round.cut hn
  | .head hl hv ho ht hn => by
    have hg := good_operand B.round.hyp (B.closed.good hC) (Or.inr (Or.inl rfl))
    have hl' := B.still hg.1 (fun hc => hn ⟨B.round.cut, hc⟩) hl
    have hd := (elem_reads B.round hg.1 hg.2 (B.round.below _) (fun h => hn ⟨B.round.cut, h⟩) hl' hv
      List.mem_cons_self _ List.mem_cons_self).1
    obtain ⟨y, hy⟩ := B.exists hd ho
    have hCe := B.rd hC (.head hl' hv (.pending (single_eq _ y)) hn) (fun r _ x hx => single_valid hy r x hx) _
      (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .head hl' hv (MayOut.back B hCe ho) (ElemFrom.back B hCe ht) hn
  | .tail hl hv hlt ho ht hn => by
    have hg := good_operand B.round.hyp (B.closed.good hC) (Or.inr (Or.inl rfl))
    have hl' := B.still hg.1 (fun hc => hn ⟨B.round.cut, hc⟩) hl
    have hd := (elem_reads B.round hg.1 hg.2 (B.round.below _) (fun h => hn ⟨B.round.cut, h⟩) hl' hv
      (List.mem_of_getLast? hlt) _ List.mem_cons_self).1
    obtain ⟨y, hy⟩ := B.exists hd ho
    have hCe := B.rd hC (.tail hl' hv hlt (.pending (single_eq _ y)) hn)
      (fun r _ x hx => single_valid hy r x hx) _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .tail hl' hv hlt (MayOut.back B hCe ho) (ElemFrom.back B hCe ht) hn
  | .found hl hv hk hf hc hch ho ht => by
    have hgπ := B.closed.good hC
    have hg := good_operand B.round.hyp hgπ (Or.inl rfl)
    have hl' := B.still hg.1 hch hl
    have hd := (elem_reads B.round hg.1 hg.2 (B.round.below _) hch hl' hv (List.mem_of_getElem? hk) _
      List.mem_cons_self).1
    have hb : ∀ k' t', _ → GoodP w A _ := fun k' t' (ht' : _[k']? = some t') =>
      (body_good B.round.hyp hgπ rfl hch ((B.round.at _ hg.1).fact hl') hv (List.mem_of_getElem? ht')
        (Nat.succ_ne_zero k')).1
    have hf' := fun k' t' hk' ht' => B.bool (hb k' t' ht') (hf k' t' hk' ht')
    have hc' := B.bool (hb _ _ hk) hc
    obtain ⟨y, hy⟩ := B.exists hd ho
    have hCe := B.rd hC (.found hl' hv hk hf' hc' (.pending (single_eq _ y)) hch)
      (fun r _ x hx => single_valid hy r x hx) _ (List.mem_append_right _ List.mem_cons_self)
    exact .found hl' hv hk hf' hc' hch (MayOut.back B hCe ho) (ElemFrom.back B hCe ht)
  | .fallback hb hr ho ht => by
    obtain ⟨y, hy⟩ := B.exists (good_fallback B.round (B.closed.good hC)).1 ho
    have hCe := B.rd hC (.step (.givenFallback hb hr (single_eq _ y)) (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
      (no_body rfl)) (fun r _ x hx => single_valid hy r x hx) _ List.mem_cons_self
    exact .fallback hb hr (MayOut.back B hCe ho) (ElemFrom.back B hCe ht)
  | .lateMember hl hj hp hD hm ht =>
    have hpr := B.round.fam.changes _ hl.2
    have hj' := MayOut.back B (B.closed.read hC (read_operand hpr)) hj
    .lateMember hl hj' hp hD hm (B.elem (B.closed.member hC hpr hj' hp hD hm) ht)
  | .lateElement hl hk he ht =>
    have he' := ElemFrom.back B (B.closed.list hC hk) he
    .lateElement hl hk he' (B.elem (B.closed.element hC hk he') ht)
  | .latePicked hl hx h₁ hp he ht =>
    have hCl := B.closed.pickList hC hx
    have h₁' := MayOut.back B hCl h₁
    have he' := ElemFrom.back B hCl he
    .latePicked hl hx h₁' hp he' (B.elem (B.closed.pick hC hx ⟨_, h₁', hp⟩ he') ht)

theorem MayRead'.back (B : Back w A Ch C O E) {π ρ : Place} (hC : C π) :
    MayRead' (w.table O E) π ρ → MayRead' w π ρ
  | .step h hr hρ =>
    have hd := fun r hm => ((B.other.at π (B.closed.good hC)).step h hr r hm).1
    have hb := fun r hr' hCr x hx => MayOut.back B hCr (hr r hr' x hx)
    .step (AStep.back B hC hr hb hd h).1 (fun r hr' x hx => hb r hr' ((AStep.back B hC hr hb hd h).2 r hr') x hx) hρ
  | .listOf hb hc => .listOf hb hc
  | .body hb h₁ hp => .body hb (MayOut.back B (B.listOf hC hb ⟨_, h₁, hp⟩) h₁) hp
  | .element _ _ hn => absurd B.round.cut hn
  | .pick _ _ _ _ hn => absurd B.round.cut hn
  | .keyElem _ _ _ _ hn => absurd B.round.cut hn
  | .keyPlace _ _ _ _ _ _ _ hn => absurd B.round.cut hn
  | .supplied _ _ _ hr _ _ _ _ => by rw [B.other.req] at hr; cases hr

end

end Late

end Lemma.Ir
