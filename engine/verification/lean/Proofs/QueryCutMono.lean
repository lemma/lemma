module

public import Proofs.QueryCutStable

/-! **A round with a larger table finds no less** (`MayOut.mono`), so the tables of the rounds only grow,
and the record of a place that an earlier round finished is the record of every later round
(`ARec.Rep.keep`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.QueryTwo

/-- The table `O`, `E` holds what the table of `w` does. -/
structure World.Within (w : World) (O : Place → Outcome → Prop) (E : Place → Thunk → Prop) : Prop where
  out : ∀ {π o}, w.out π o → O π o
  elem : ∀ {π t}, w.elem π t → E π t

variable {O : Place → Outcome → Prop} {E : Place → Thunk → Prop}

theorem Supplied.table {w : World} {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome} (h : Supplied w Φ l T o) :
    Supplied (w.table O E) Φ l T o := by
  cases h with
  | shape => exact .shape
  | rows hT => exact .rows hT

mutual

theorem AStep.mono {w : World} (S : w.Within O E) {M : Memo} {π : Place} {rs : List Place} {o : Outcome} :
    AStep w M π rs o → AStep (w.table O E) M π rs o
  | .step h he hc hl => .step h he hc hl
  | .supplied hb hD hm hs ho => .supplied hb hD hm hs (Supplied.table ho)
  | .openReads hb hD hm hs hsh hf hu hl => .openReads hb hD hm hs hsh hf (UnitReads.mono S hu) hl
  | .member hj hD hm h hl => .member (MayOut.mono S hj) hD hm h hl
  | .head hl hv h hn => .head (MayOut.mono S hl) hv h hn
  | .tail hl hv ht h hn => .tail (MayOut.mono S hl) hv ht h hn
  | .found hl hv ht hf hc h hch =>
    .found (MayOut.mono S hl) hv ht (fun k' t' hk ht' => MayOut.mono S (hf k' t' hk ht'))
      (MayOut.mono S hc) h hch
  | .keys hx hl hv h ho hn => .keys hx (MayOut.mono S hl) hv (KeysW.mono S h) ho hn

theorem KeysW.mono {w : World} (S : w.Within O E) {ts : List Thunk} {rs : List Place} {os : List Outcome} :
    KeysW w ts rs os → KeysW (w.table O E) ts rs os
  | .nil => .nil
  | .cons h hp hl hk hr =>
    .cons (ForceOut.mono S h) hp hl (fun n p x hn hx => MayOut.mono S (hk n p x hn hx))
      (KeysW.mono S hr)
  | .none h hn hr => .none (ForceOut.mono S h) hn (KeysW.mono S hr)

theorem AInstanceAt.mono {w : World} (S : w.Within O E) {p : Key} {i : Instance} {rs : List Place} :
    AInstanceAt w p i rs → AInstanceAt (w.table O E) p i rs
  | .root => .root
  | .app hi he h hp => .app (AInstanceAt.mono S hi) he (MayOut.mono S h) hp
  | .row hi hD hmm hr ht h hp =>
    .row (AInstanceAt.mono S hi) hD hmm hr (ElemFrom.mono S ht) (ForceOut.mono S h) hp

theorem UnitReads.mono {w : World} (S : w.Within O E) {f : Key × Nat × Nat × Int} {rs : List Place} :
    UnitReads w f rs → UnitReads (w.table O E) f rs
  | .size hκ hi => .size hκ (AInstanceAt.mono S hi)
  | .list hq hκ hi hD hm hr => .list hq hκ (AInstanceAt.mono S hi) hD hm hr

/-- **A round with a larger table finds no less.** -/
theorem MayOut.mono {w : World} (S : w.Within O E) {π : Place} {o : Outcome} :
    MayOut w π o → MayOut (w.table O E) π o
  | .step h hr => .step (AStep.mono S h) fun r hr' o' hm => MayOut.mono S (hr r hr' o' hm)
  | .free h₁ hp hv => .free (MayOut.mono S h₁) hp hv
  | .split h₁ h₂ hne hv => .split (MayOut.mono S h₁) (MayOut.mono S h₂) hne hv
  | .opened hb hD hm hs hv => .opened hb hD hm hs hv
  | .unknown he hv => .unknown he hv
  | .element hk ht ho => .element hk (ElemFrom.mono S ht) (PickOut.mono S ho)
  | .pick hx h₁ hp ht ho => .pick hx (MayOut.mono S h₁) hp (ElemFrom.mono S ht) (PickOut.mono S ho)
  | .pickFree hx h₁ hp hv => .pickFree hx (MayOut.mono S h₁) hp hv
  | .product h₁ hp ho => .product (MayOut.mono S h₁) hp (MayOut.mono S ho)
  | .changing hb hc hv => .changing hb hc hv
  | .lateMember hl hj hp hD hm h => .lateMember hl (MayOut.mono S hj) hp hD hm (S.out h)

theorem ForceOut.mono {w : World} (S : w.Within O E) {t : Thunk} {o : Outcome} :
    ForceOut w t o → ForceOut (w.table O E) t o
  | .ready => .ready
  | .pending h => .pending (MayOut.mono S h)

theorem PickOut.mono {w : World} (S : w.Within O E) {t : Thunk} {o : Outcome} :
    PickOut w t o → PickOut (w.table O E) t o
  | .ready => .ready
  | .pending hn h => .pending hn (MayOut.mono S h)
  | .late hl h => .late hl (S.out h)

theorem ElemFrom.mono {w : World} (S : w.Within O E) {π : Place} {t : Thunk} :
    ElemFrom w π t → ElemFrom (w.table O E) π t
  | .list h hv ht hn => .list (MayOut.mono S h) hv ht hn
  | .lateRows hl hb hD hm hs hT => .lateRows hl hb hD hm hs hT
  | .map h₁ hp => .map (MayOut.mono S h₁) hp
  | .pass hr hf ht => .pass (MayRead'.mono S hr) hf (ElemFrom.mono S ht)
  | .member hj hD hm hr ht =>
    .member (MayOut.mono S hj) hD hm (MayRead'.mono S hr) (ElemFrom.mono S ht)
  | .picked hx h₁ hp hl ht hn =>
    .picked hx (MayOut.mono S h₁) hp (ElemFrom.mono S hl) (ElemFrom.mono S ht) hn
  | .head hl hv ho ht hn => .head (MayOut.mono S hl) hv (MayOut.mono S ho) (ElemFrom.mono S ht) hn
  | .tail hl hv hlt ho ht hn =>
    .tail (MayOut.mono S hl) hv hlt (MayOut.mono S ho) (ElemFrom.mono S ht) hn
  | .found hl hv hk hf hc hch ho ht =>
    .found (MayOut.mono S hl) hv hk (fun k' t' hk' ht' => MayOut.mono S (hf k' t' hk' ht'))
      (MayOut.mono S hc) hch (MayOut.mono S ho) (ElemFrom.mono S ht)
  | .fallback hb hr ho ht => .fallback hb hr (MayOut.mono S ho) (ElemFrom.mono S ht)
  | .lateMember hl hj hp hD hm ht => .lateMember hl (MayOut.mono S hj) hp hD hm (S.elem ht)
  | .lateElement hl hk he ht => .lateElement hl hk (ElemFrom.mono S he) (S.elem ht)
  | .latePicked hl hx h₁ hp he ht =>
    .latePicked hl hx (MayOut.mono S h₁) hp (ElemFrom.mono S he) (S.elem ht)

theorem MayRead'.mono {w : World} (S : w.Within O E) {π ρ : Place} :
    MayRead' w π ρ → MayRead' (w.table O E) π ρ
  | .step h hr hρ =>
    .step (AStep.mono S h) (fun r hr' o' hm => MayOut.mono S (hr r hr' o' hm)) hρ
  | .listOf hb hc => .listOf hb hc
  | .body hb h₁ hp => .body hb (MayOut.mono S h₁) hp
  | .element hk ht hn => .element hk (ElemFrom.mono S ht) hn
  | .pick hx h₁ hp ht hn => .pick hx (MayOut.mono S h₁) hp (ElemFrom.mono S ht) hn
  | .keyElem hx h₁ hp ht hn => .keyElem hx (MayOut.mono S h₁) hp (ElemFrom.mono S ht) hn
  | .keyPlace hx h₁ hp ht hj hk hρ hn =>
    .keyPlace hx (MayOut.mono S h₁) hp (ElemFrom.mono S ht) (ForceOut.mono S hj) hk hρ hn
  | .supplied hb hD hm hr hsh hf hu hρ => .supplied hb hD hm hr hsh hf (UnitReads.mono S hu) hρ

end

/-! ## Records -/

/-- In a world with late reads every read is an own read. -/
theorem astep_own {w : World} (hc : w.cut) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep w M π rs o) : AStepOwn w M π rs o := by
  cases h with
  | step h he hb hl => exact .step h he hb hl
  | supplied hb hD hm hs ho => exact .supplied hb hD hm hs ho
  | openReads _ _ _ _ _ _ _ hl => exact absurd hc hl
  | member hj hD hm h hl => exact .member hj hD hm h hl
  | head hl hv h hn => exact .head hl hv h hn
  | tail hl hv ht h hn => exact .tail hl hv ht h hn
  | found hl hv ht hf hc h hch => exact .found hl hv ht hf hc h hch
  | keys hx hl hv h ho hn => exact .keys hx hl hv h ho hn

theorem mayRead_own {w : World} (hc : w.cut) {π ρ : Place} (h : MayRead' w π ρ) : MayReadOwn w π ρ := by
  cases h with
  | step h hr hρ => exact .step (astep_own hc h) hr hρ
  | listOf hb hc => exact .listOf hb hc
  | body hb h₁ hp => exact .body hb h₁ hp
  | element _ _ hn => exact absurd hc hn
  | pick _ _ _ _ hn => exact absurd hc hn
  | keyElem _ _ _ _ hn => exact absurd hc hn
  | keyPlace _ _ _ _ _ _ _ hn => exact absurd hc hn
  | supplied hb hD hm hr hsh hf hu hρ => exact .supplied hb hD hm hr hsh hf hu hρ

/-- A record that is exact for a place in a world is exact in another with the same outcomes, elements
and reads of the place. -/
theorem ARec.Rep.congr {w : World} {π : Place} {a : ARec} (hc : w.cut) (h : ARec.Rep w π a)
    (ho : ∀ o, MayOut (w.table O E) π o ↔ MayOut w π o)
    (he : ∀ t, ElemFrom (w.table O E) π t ↔ ElemFrom w π t)
    (hr : ∀ ρ, MayRead' (w.table O E) π ρ ↔ MayRead' w π ρ) : ARec.Rep (w.table O E) π a := by
  have hp : MayBePresent (w.table O E) π ↔ MayBePresent w π := by simp only [MayBePresent, ho]
  refine ⟨h.top.trans hp.symm, fun r hr => ?_, fun f p hr => ?_, fun v hv => ?_, h.listsLike, h.topLists,
    fun j => (ho _).trans (h.insts j), fun v h1 h2 h3 => (ho _).trans (h.other v h1 h2 h3), h.otherKind,
    fun t => ?_, fun hn => absurd hc hn, fun ρ => ?_, h.global, fun ρ hρ => mayRead_own (w := w.table O E) hc ?_,
    fun hn => absurd hc hn, fun hn => absurd hc hn⟩
  · simpa only [ho] using h.single r hr
  · simpa only [ho] using h.plain f p hr
  · rw [ho, h.lists v hv]
    cases hrep : a.rep <;> simp [ARep.Lists, ho]
  · rw [he, h.elems t]
    exact or_congr_right ⟨fun h => absurd hc h.1, fun h => absurd hc h.1⟩
  · rw [hr, h.reads ρ]
    exact or_congr_right ⟨fun h => absurd hc h.1, fun h => absurd hc h.1⟩
  · exact (hr ρ).mpr ((h.reads ρ).mpr (Or.inl hρ))

/-- **The record of a place that a round finished is its record in a later round**, whose table is larger
and holds nothing new of the finished places. -/
theorem ARec.Rep.keep {w : World} {A : Annotations} {Ch C : Place → Prop} (B : Back w A Ch C O E)
    (S : w.Within O E) {π : Place} (hC : C π) {a : ARec} (h : ARec.Rep w π a) :
    ARec.Rep (w.table O E) π a :=
  h.congr B.round.cut (fun _ => ⟨MayOut.back B hC, MayOut.mono S⟩)
    (fun _ => ⟨ElemFrom.back B hC, ElemFrom.mono S⟩) fun _ => ⟨MayRead'.back B hC, MayRead'.mono S⟩

/-- The finished places are closed in a later round too. -/
theorem Closed.keep {w : World} {A : Annotations} {Ch C : Place → Prop} (B : Back w A Ch C O E) :
    Closed (w.table O E) A C where
  good h := B.closed.good h
  read hC h := B.closed.read hC (MayRead'.back B hC h)
  list := B.closed.list
  element hC hk h := B.closed.element hC hk (ElemFrom.back B (B.closed.list hC hk) h)
  pickList := B.closed.pickList
  pick hC hx hp h :=
    have hl := B.closed.pickList hC hx
    B.closed.pick hC hx (hp.imp fun _ h => ⟨MayOut.back B hl h.1, h.2⟩) (ElemFrom.back B hl h)
  member {Φ e l ds ty j D m} hC hp hj hpath hD hm := by
    have hge := (good_project B.round.hyp (B.closed.good hC)).1
    have hp' : MayBePresent w ⟨Φ, e⟩ := B.round.fam.changes _ (B.other.change hge hp)
    exact B.closed.member hC hp' (MayOut.back B (B.closed.read hC (read_operand hp')) hj) hpath hD hm

end Late

end Lemma.Ir
