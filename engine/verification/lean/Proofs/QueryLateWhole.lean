module
public import Proofs.QueryLate

/-! The relations of a world with late reads, next to those of the specification: they are within
them when the late table is (`Late.World.Sound`), and they are them when the world has no late read
(`Ir.World.whole`). -/

@[expose] public section

namespace Lemma.Ir

namespace Late

/-- The late table holds only what the specification gives. A place with an element has an outcome. -/
structure World.Sound (w : World) : Prop where
  out : ∀ {π o}, w.out π o → Ir.MayOut w.toWorld π o
  elem : ∀ {π t}, w.elem π t → Ir.ElemFrom w.toWorld π t
  some : ∀ {π t}, w.elem π t → ∃ o, Ir.MayOut w.toWorld π o

/-- The memo of one outcome, at one place. -/
noncomputable def one (ρ : Place) (o : Outcome) : Memo := fun r => open Classical in if r = ρ then some o else none

theorem one_at (ρ : Place) (o : Outcome) : one ρ o ρ = some o := by simp [one]

theorem one_eq {ρ r : Place} {o o' : Outcome} (h : one ρ o r = some o') : r = ρ ∧ o = o' := by
  unfold one at h
  split_ifs at h with h1
  exact ⟨h1, by simpa using h⟩

/-- A projection may be what a member that it reads may be. -/
theorem mayOut_member {w : Ir.World} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hj : Ir.MayOut w ⟨Φ, e⟩ (.val (.inst j))) (hD : w.ctx.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m) (h : Ir.MayOut w ⟨j.frame l, m.expr⟩ o) :
    Ir.MayOut w ⟨Φ, .project e l ds ty⟩ o :=
  .step (.member hj hD hm (one_at _ o)) fun _ _ _ h' => by
    obtain ⟨rfl, rfl⟩ := one_eq h'
    exact h

/-- A projection may read a member that may have an outcome. -/
theorem mayRead_member {w : Ir.World} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hj : Ir.MayOut w ⟨Φ, e⟩ (.val (.inst j))) (hD : w.ctx.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m) (h : Ir.MayOut w ⟨j.frame l, m.expr⟩ o) :
    Ir.MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩ :=
  .step (.member hj hD hm (one_at _ o)) (fun _ _ _ h' => by
    obtain ⟨rfl, rfl⟩ := one_eq h'
    exact h) (by simp)

mutual

theorem AStep.sound {w : World} (S : w.Sound) {M : Memo} {π : Place} {rs : List Place} {o : Outcome} :
    AStep w M π rs o → Ir.AStep w.toWorld M π rs o
  | .step h he hc _ => .step h he hc
  | .supplied hb hD hm hs ho => .supplied hb hD hm hs ho
  | .openReads hb hD hm hs hsh hf hu _ => .openReads hb hD hm hs hsh hf (UnitReads.sound S hu)
  | .member hj hD hm h _ => .member (MayOut.sound S hj) hD hm h
  | .head hl hv h _ => .head (MayOut.sound S hl) hv h
  | .tail hl hv ht h _ => .tail (MayOut.sound S hl) hv ht h
  | .found hl hv ht hf hc h hch =>
    .found (MayOut.sound S hl) hv ht (fun k' t' hk ht' => MayOut.sound S (hf k' t' hk ht'))
      (MayOut.sound S hc) h hch
  | .keys hx hl hv h ho _ => .keys hx (MayOut.sound S hl) hv (KeysW.sound S h) ho

theorem KeysW.sound {w : World} (S : w.Sound) {ts : List Thunk} {rs : List Place} {os : List Outcome} :
    KeysW w ts rs os → Ir.KeysW w.toWorld ts rs os
  | .nil => .nil
  | .cons h hp hl hk hr =>
    .cons (ForceOut.sound S h) hp hl (fun n p x hn hx => MayOut.sound S (hk n p x hn hx))
      (KeysW.sound S hr)
  | .none h hn hr => .none (ForceOut.sound S h) hn (KeysW.sound S hr)

theorem AInstanceAt.sound {w : World} (S : w.Sound) {p : Key} {i : Instance} {rs : List Place} :
    AInstanceAt w p i rs → Ir.AInstanceAt w.toWorld p i rs
  | .root => .root
  | .app hi he h hp => .app (AInstanceAt.sound S hi) he (MayOut.sound S h) hp
  | .row hi hD hmm hr ht h hp =>
    .row (AInstanceAt.sound S hi) hD hmm hr (ElemFrom.sound S ht) (ForceOut.sound S h) hp

theorem UnitReads.sound {w : World} (S : w.Sound) {f : Key × Nat × Nat × Int} {rs : List Place} :
    UnitReads w f rs → Ir.UnitReads w.toWorld f rs
  | .size hκ hi => .size hκ (AInstanceAt.sound S hi)
  | .list hq hκ hi hD hm hr => .list hq hκ (AInstanceAt.sound S hi) hD hm hr

theorem MayOut.sound {w : World} (S : w.Sound) {π : Place} {o : Outcome} :
    MayOut w π o → Ir.MayOut w.toWorld π o
  | .step h hr => .step (AStep.sound S h) fun r hr' o' hm => MayOut.sound S (hr r hr' o' hm)
  | .free h₁ hp hv => .free (MayOut.sound S h₁) hp hv
  | .split h₁ h₂ hne hv => .split (MayOut.sound S h₁) (MayOut.sound S h₂) hne hv
  | .opened hb hD hm hs hv => .opened hb hD hm hs hv
  | .unknown he hv => .unknown he hv
  | .element hk ht ho => .element hk (ElemFrom.sound S ht) (PickOut.sound S ho)
  | .pick hx h₁ hp ht ho => .pick hx (MayOut.sound S h₁) hp (ElemFrom.sound S ht) (PickOut.sound S ho)
  | .pickFree hx h₁ hp hv => .pickFree hx (MayOut.sound S h₁) hp hv
  | .product h₁ hp ho => .product (MayOut.sound S h₁) hp (MayOut.sound S ho)
  | .changing hb hc hv => .changing hb hc hv
  | .lateMember _ hj _ hD hm h =>
    mayOut_member (MayOut.sound S hj) hD hm (S.out h)

theorem ForceOut.sound {w : World} (S : w.Sound) {t : Thunk} {o : Outcome} :
    ForceOut w t o → Ir.ForceOut w.toWorld t o
  | .ready => .ready
  | .pending h => .pending (MayOut.sound S h)

theorem PickOut.sound {w : World} (S : w.Sound) {t : Thunk} {o : Outcome} :
    PickOut w t o → Ir.ForceOut w.toWorld t o
  | .ready => .ready
  | .pending _ h => .pending (MayOut.sound S h)
  | .late _ h => .pending (S.out h)

theorem ElemFrom.sound {w : World} (S : w.Sound) {π : Place} {t : Thunk} :
    ElemFrom w π t → Ir.ElemFrom w.toWorld π t
  | .list h hv ht _ => .list (MayOut.sound S h) hv ht
  | .lateRows _ hb hD hm hs hT => .list (v := .list [.ready (.inst (.mk _ rowPath []))])
      (.step (M := fun _ => none) (.supplied hb hD hm hs (.rows hT)) (by simp)) rfl (by simp)
  | .map h₁ hp => .map (MayOut.sound S h₁) hp
  | .pass hr hf ht => .pass (MayRead'.sound S hr) hf (ElemFrom.sound S ht)
  | .member hj hD hm hr ht =>
    .member (MayOut.sound S hj) hD hm (MayRead'.sound S hr) (ElemFrom.sound S ht)
  | .picked hx h₁ hp hl ht _ =>
    .picked hx (MayOut.sound S h₁) hp (ElemFrom.sound S hl) (ElemFrom.sound S ht)
  | .head hl hv ho ht _ => .head (MayOut.sound S hl) hv (MayOut.sound S ho) (ElemFrom.sound S ht)
  | .tail hl hv hlt ho ht _ =>
    .tail (MayOut.sound S hl) hv hlt (MayOut.sound S ho) (ElemFrom.sound S ht)
  | .found hl hv hk hf hc hch ho ht =>
    .found (MayOut.sound S hl) hv hk (fun k' t' hk' ht' => MayOut.sound S (hf k' t' hk' ht'))
      (MayOut.sound S hc) hch (MayOut.sound S ho) (ElemFrom.sound S ht)
  | .fallback hb hr ho ht => .fallback hb hr (MayOut.sound S ho) (ElemFrom.sound S ht)
  | .lateMember _ hj _ hD hm ht =>
    let ⟨_, ho⟩ := S.some ht
    .member (MayOut.sound S hj) hD hm (mayRead_member (MayOut.sound S hj) hD hm ho) (S.elem ht)
  | .lateElement _ hk he ht => .pass (.element hk (ElemFrom.sound S he)) trivial (S.elem ht)
  | .latePicked _ hx h₁ hp hl ht =>
    .picked hx (MayOut.sound S h₁) hp (ElemFrom.sound S hl) (S.elem ht)

theorem MayRead'.sound {w : World} (S : w.Sound) {π ρ : Place} :
    MayRead' w π ρ → Ir.MayRead' w.toWorld π ρ
  | .step h hr hρ =>
    .step (AStep.sound S h) (fun r hr' o' hm => MayOut.sound S (hr r hr' o' hm)) hρ
  | .listOf hb hc => .listOf hb hc
  | .body hb h₁ hp => .body hb (MayOut.sound S h₁) hp
  | .element hk ht _ => .element hk (ElemFrom.sound S ht)
  | .pick hx h₁ hp ht _ => .pick hx (MayOut.sound S h₁) hp (ElemFrom.sound S ht)
  | .keyElem hx h₁ hp ht _ => .keyElem hx (MayOut.sound S h₁) hp (ElemFrom.sound S ht)
  | .keyPlace hx h₁ hp ht hj hk hρ _ =>
    .keyPlace hx (MayOut.sound S h₁) hp (ElemFrom.sound S ht) (ForceOut.sound S hj) hk hρ
  | .supplied hb hD hm hr hsh hf hu hρ => .supplied hb hD hm hr hsh hf (UnitReads.sound S hu) hρ

end

theorem MayBePresent.sound {w : World} (S : w.Sound) {π : Place} :
    MayBePresent w π → Ir.MayBePresent w.toWorld π
  | ⟨o, ho, hp⟩ => ⟨o, ho.sound S, hp⟩

/-! ## A world with no late read -/

end Late

/-- The world `w` as a world with no late read. -/
def World.whole (w : World) : Late.World := { w with cut := False, out := fun _ _ => False, elem := fun _ _ => False }

namespace Late

theorem whole_sound (w : Ir.World) : w.whole.Sound := ⟨fun h => h.elim, fun h => h.elim, fun h => h.elim⟩

theorem not_cutAt {w : World} (hc : ¬ w.cut) (Φ : Frame) (x : Expr) : ¬ w.CutAt Φ x := fun h => hc h.1

mutual

theorem AStep.whole {w : World} (hc : ¬ w.cut) {M : Memo} {π : Place} {rs : List Place} {o : Outcome} :
    Ir.AStep w.toWorld M π rs o → AStep w M π rs o
  | .step h he hb => .step h he hb fun _ _ h' => absurd h' (not_cutAt hc _ _)
  | .supplied hb hD hm hs ho => .supplied hb hD hm hs ho
  | .openReads hb hD hm hs hsh hf hu => .openReads hb hD hm hs hsh hf (UnitReads.whole hc hu) hc
  | .member hj hD hm h => .member (MayOut.whole hc hj) hD hm h fun h' => absurd h' (not_cutAt hc _ _)
  | .head hl hv h => .head (MayOut.whole hc hl) hv h (not_cutAt hc _ _)
  | .tail hl hv ht h => .tail (MayOut.whole hc hl) hv ht h (not_cutAt hc _ _)
  | .found hl hv ht hf hc' h hch =>
    .found (MayOut.whole hc hl) hv ht (fun k' t' hk ht' => MayOut.whole hc (hf k' t' hk ht'))
      (MayOut.whole hc hc') h hch
  | .keys hx hl hv h ho => .keys hx (MayOut.whole hc hl) hv (KeysW.whole hc h) ho (not_cutAt hc _ _)

theorem KeysW.whole {w : World} (hc : ¬ w.cut) {ts : List Thunk} {rs : List Place} {os : List Outcome} :
    Ir.KeysW w.toWorld ts rs os → KeysW w ts rs os
  | .nil => .nil
  | .cons h hp hl hk hr =>
    .cons (ForceOut.whole hc h) hp hl (fun n p x hn hx => MayOut.whole hc (hk n p x hn hx))
      (KeysW.whole hc hr)
  | .none h hn hr => .none (ForceOut.whole hc h) hn (KeysW.whole hc hr)

theorem AInstanceAt.whole {w : World} (hc : ¬ w.cut) {p : Key} {i : Instance} {rs : List Place} :
    Ir.AInstanceAt w.toWorld p i rs → AInstanceAt w p i rs
  | .root => .root
  | .app hi he h hp => .app (AInstanceAt.whole hc hi) he (MayOut.whole hc h) hp
  | .row hi hD hmm hr ht h hp =>
    .row (AInstanceAt.whole hc hi) hD hmm hr (ElemFrom.whole hc ht) (ForceOut.whole hc h) hp

theorem UnitReads.whole {w : World} (hc : ¬ w.cut) {f : Key × Nat × Nat × Int} {rs : List Place} :
    Ir.UnitReads w.toWorld f rs → UnitReads w f rs
  | .size hκ hi => .size hκ (AInstanceAt.whole hc hi)
  | .list hq hκ hi hD hm hr => .list hq hκ (AInstanceAt.whole hc hi) hD hm hr

theorem MayOut.whole {w : World} (hc : ¬ w.cut) {π : Place} {o : Outcome} :
    Ir.MayOut w.toWorld π o → MayOut w π o
  | .step h hr => .step (AStep.whole hc h) fun r hr' o' hm => MayOut.whole hc (hr r hr' o' hm)
  | .free h₁ hp hv => .free (MayOut.whole hc h₁) hp hv
  | .split h₁ h₂ hne hv => .split (MayOut.whole hc h₁) (MayOut.whole hc h₂) hne hv
  | .opened hb hD hm hs hv => .opened hb hD hm hs hv
  | .unknown he hv => .unknown he hv
  | .element hk ht ho => .element hk (ElemFrom.whole hc ht) (PickOut.whole hc ho)
  | .pick hx h₁ hp ht ho =>
    .pick hx (MayOut.whole hc h₁) hp (ElemFrom.whole hc ht) (PickOut.whole hc ho)
  | .pickFree hx h₁ hp hv => .pickFree hx (MayOut.whole hc h₁) hp hv
  | .product h₁ hp ho => .product (MayOut.whole hc h₁) hp (MayOut.whole hc ho)
  | .changing hb hc hv => .changing hb hc hv

theorem ForceOut.whole {w : World} (hc : ¬ w.cut) {t : Thunk} {o : Outcome} :
    Ir.ForceOut w.toWorld t o → ForceOut w t o
  | .ready => .ready
  | .pending h => .pending (MayOut.whole hc h)

theorem PickOut.whole {w : World} (hc : ¬ w.cut) {t : Thunk} {o : Outcome} :
    Ir.ForceOut w.toWorld t o → PickOut w t o
  | .ready => .ready
  | .pending h => .pending hc (MayOut.whole hc h)

theorem ElemFrom.whole {w : World} (hc : ¬ w.cut) {π : Place} {t : Thunk} :
    Ir.ElemFrom w.toWorld π t → ElemFrom w π t
  | .list h hv ht => .list (MayOut.whole hc h) hv ht fun h' => absurd h' hc
  | .map h₁ hp => .map (MayOut.whole hc h₁) hp
  | .pass hr hf ht => .pass (MayRead'.whole hc hr) hf (ElemFrom.whole hc ht)
  | .member hj hD hm hr ht =>
    .member (MayOut.whole hc hj) hD hm (MayRead'.whole hc hr) (ElemFrom.whole hc ht)
  | .picked hx h₁ hp hl ht =>
    .picked hx (MayOut.whole hc h₁) hp (ElemFrom.whole hc hl) (ElemFrom.whole hc ht) hc
  | .head hl hv ho ht =>
    .head (MayOut.whole hc hl) hv (MayOut.whole hc ho) (ElemFrom.whole hc ht) (not_cutAt hc _ _)
  | .tail hl hv hlt ho ht =>
    .tail (MayOut.whole hc hl) hv hlt (MayOut.whole hc ho) (ElemFrom.whole hc ht) (not_cutAt hc _ _)
  | .found hl hv hk hf hc' hch ho ht =>
    .found (MayOut.whole hc hl) hv hk (fun k' t' hk' ht' => MayOut.whole hc (hf k' t' hk' ht'))
      (MayOut.whole hc hc') hch (MayOut.whole hc ho) (ElemFrom.whole hc ht)
  | .fallback hb hr ho ht => .fallback hb hr (MayOut.whole hc ho) (ElemFrom.whole hc ht)

theorem MayRead'.whole {w : World} (hc : ¬ w.cut) {π ρ : Place} :
    Ir.MayRead' w.toWorld π ρ → MayRead' w π ρ
  | .step h hr hρ =>
    .step (AStep.whole hc h) (fun r hr' o' hm => MayOut.whole hc (hr r hr' o' hm)) hρ
  | .listOf hb hc => .listOf hb hc
  | .body hb h₁ hp => .body hb (MayOut.whole hc h₁) hp
  | .element hk ht => .element hk (ElemFrom.whole hc ht) hc
  | .pick hx h₁ hp ht => .pick hx (MayOut.whole hc h₁) hp (ElemFrom.whole hc ht) hc
  | .keyElem hx h₁ hp ht => .keyElem hx (MayOut.whole hc h₁) hp (ElemFrom.whole hc ht) hc
  | .keyPlace hx h₁ hp ht hj hk hρ =>
    .keyPlace hx (MayOut.whole hc h₁) hp (ElemFrom.whole hc ht) (ForceOut.whole hc hj) hk hρ hc
  | .supplied hb hD hm hr hsh hf hu hρ => .supplied hb hD hm hr hsh hf (UnitReads.whole hc hu) hρ

end

theorem MayBePresent.whole {w : World} (hc : ¬ w.cut) {π : Place} :
    Ir.MayBePresent w.toWorld π → MayBePresent w π
  | ⟨o, ho, hp⟩ => ⟨o, MayOut.whole hc ho, hp⟩

section

variable (w : Ir.World)

theorem mayOut_whole {π : Place} {o : Outcome} : MayOut w.whole π o ↔ Ir.MayOut w π o :=
  ⟨MayOut.sound (whole_sound w), MayOut.whole (w := w.whole) id⟩

theorem elemFrom_whole {π : Place} {t : Thunk} : ElemFrom w.whole π t ↔ Ir.ElemFrom w π t :=
  ⟨ElemFrom.sound (whole_sound w), ElemFrom.whole (w := w.whole) id⟩

theorem forceOut_whole {t : Thunk} {o : Outcome} : ForceOut w.whole t o ↔ Ir.ForceOut w t o :=
  ⟨ForceOut.sound (whole_sound w), ForceOut.whole (w := w.whole) id⟩

theorem pickOut_whole {t : Thunk} {o : Outcome} : PickOut w.whole t o ↔ Ir.ForceOut w t o :=
  ⟨PickOut.sound (whole_sound w), PickOut.whole (w := w.whole) id⟩

theorem mayRead_whole {π ρ : Place} : MayRead' w.whole π ρ ↔ Ir.MayRead' w π ρ :=
  ⟨MayRead'.sound (whole_sound w), MayRead'.whole (w := w.whole) id⟩

theorem astep_whole {M : Memo} {π : Place} {rs : List Place} {o : Outcome} :
    AStep w.whole M π rs o ↔ Ir.AStep w M π rs o :=
  ⟨AStep.sound (whole_sound w), AStep.whole (w := w.whole) id⟩

theorem unitReads_whole {f : Key × Nat × Nat × Int} {rs : List Place} :
    UnitReads w.whole f rs ↔ Ir.UnitReads w f rs :=
  ⟨UnitReads.sound (whole_sound w), UnitReads.whole (w := w.whole) id⟩

theorem mayBePresent_whole {π : Place} : MayBePresent w.whole π ↔ Ir.MayBePresent w π :=
  ⟨MayBePresent.sound (whole_sound w), MayBePresent.whole (w := w.whole) id⟩

end

end Late

end Lemma.Ir
