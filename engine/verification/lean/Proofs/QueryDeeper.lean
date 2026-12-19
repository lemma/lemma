module

public import Specification.Ir.QueryAbs

/-! What a place may be in a world does not depend on how deep the rows are that the world follows
(`World.more`): that only says which places are good. -/

@[expose] public section

namespace Lemma.Ir.Deeper

variable {w : World} {n : Nat}

mutual

theorem aStep {M : Memo} {π : Place} {rs : List Place} {o : Outcome} :
    AStep w M π rs o → AStep (w.deeper n) M π rs o
  | .step h he hc => .step h he hc
  | .supplied hb hD hm hs ho => .supplied hb hD hm hs (by
      cases ho with
      | shape => exact .shape
      | rows hT => exact .rows hT)
  | .openReads hb hD hm hs hsh hf hu => .openReads hb hD hm hs hsh hf (unitReads hu)
  | .member hj hD hm h => .member (mayOut hj) hD hm h
  | .head hl hv h => .head (mayOut hl) hv h
  | .tail hl hv ht h => .tail (mayOut hl) hv ht h
  | .found hl hv ht hf hc h hch =>
    .found (mayOut hl) hv ht (fun k' t' hk ht' => mayOut (hf k' t' hk ht')) (mayOut hc) h hch
  | .keys hx hl hv h ho => .keys hx (mayOut hl) hv (keysW h) ho

theorem keysW {ts : List Thunk} {rs : List Place} {os : List Outcome} :
    KeysW w ts rs os → KeysW (w.deeper n) ts rs os
  | .nil => .nil
  | .cons h hp hl hk hr => .cons (forceOut h) hp hl (fun i p x hn hx => mayOut (hk i p x hn hx)) (keysW hr)
  | .none h hn hr => .none (forceOut h) hn (keysW hr)

theorem aInstanceAt {k : Key} {i : Instance} {rs : List Place} :
    AInstanceAt w k i rs → AInstanceAt (w.deeper n) k i rs
  | .root => .root
  | .app hi he h hp => .app (aInstanceAt hi) he (mayOut h) hp
  | .row hi hD hmm hr ht h hp => .row (aInstanceAt hi) hD hmm hr (elemFrom ht) (forceOut h) hp

theorem unitReads {f : Key × Nat × Nat × Int} {rs : List Place} :
    UnitReads w f rs → UnitReads (w.deeper n) f rs
  | .size hκ hi => .size hκ (aInstanceAt hi)
  | .list hq hκ hi hD hm hr => .list hq hκ (aInstanceAt hi) hD hm hr

/-- An outcome of a place in a world is one when the world follows deeper rows. -/
theorem mayOut {π : Place} {o : Outcome} : MayOut w π o → MayOut (w.deeper n) π o
  | .step h hr => .step (aStep h) fun r hr' o' hm => mayOut (hr r hr' o' hm)
  | .free h₁ hp hv => .free (mayOut h₁) hp hv
  | .split h₁ h₂ hne hv => .split (mayOut h₁) (mayOut h₂) hne hv
  | .opened hb hD hm hs hv => .opened hb hD hm hs hv
  | .unknown he hv => .unknown he hv
  | .element hk ht ho => .element hk (elemFrom ht) (forceOut ho)
  | .pick hx h₁ hp ht ho => .pick hx (mayOut h₁) hp (elemFrom ht) (forceOut ho)
  | .pickFree hx h₁ hp hv => .pickFree hx (mayOut h₁) hp hv
  | .product h₁ hp ho => .product (mayOut h₁) hp (mayOut ho)
  | .changing hb hc hv => .changing hb hc hv

theorem forceOut {t : Thunk} {o : Outcome} : ForceOut w t o → ForceOut (w.deeper n) t o
  | .ready => .ready
  | .pending h => .pending (mayOut h)

theorem elemFrom {π : Place} {t : Thunk} : ElemFrom w π t → ElemFrom (w.deeper n) π t
  | .list h hv ht => .list (mayOut h) hv ht
  | .map h₁ hp => .map (mayOut h₁) hp
  | .pass hr hf ht => .pass (mayRead hr) hf (elemFrom ht)
  | .member hj hD hm hr ht => .member (mayOut hj) hD hm (mayRead hr) (elemFrom ht)
  | .picked hx h₁ hp hl ht => .picked hx (mayOut h₁) hp (elemFrom hl) (elemFrom ht)
  | .head hl hv ho ht => .head (mayOut hl) hv (mayOut ho) (elemFrom ht)
  | .tail hl hv hlt ho ht => .tail (mayOut hl) hv hlt (mayOut ho) (elemFrom ht)
  | .found hl hv hk hf hc hch ho ht =>
    .found (mayOut hl) hv hk (fun k' t' hk ht' => mayOut (hf k' t' hk ht')) (mayOut hc) hch (mayOut ho)
      (elemFrom ht)
  | .fallback hb hr ho ht => .fallback hb hr (mayOut ho) (elemFrom ht)

theorem mayRead {π ρ : Place} : MayRead' w π ρ → MayRead' (w.deeper n) π ρ
  | .step h hr hρ => .step (aStep h) (fun r hr' o' hm => mayOut (hr r hr' o' hm)) hρ
  | .listOf hb hc => .listOf hb hc
  | .body hb h₁ hp => .body hb (mayOut h₁) hp
  | .element hk ht => .element hk (elemFrom ht)
  | .pick hx h₁ hp ht => .pick hx (mayOut h₁) hp (elemFrom ht)
  | .keyElem hx h₁ hp ht => .keyElem hx (mayOut h₁) hp (elemFrom ht)
  | .keyPlace hx h₁ hp ht hj hk hρ => .keyPlace hx (mayOut h₁) hp (elemFrom ht) (forceOut hj) hk hρ
  | .supplied hb hD hm hr hsh hf hu hρ => .supplied hb hD hm hr hsh hf (unitReads hu) hρ

end

end Lemma.Ir.Deeper
