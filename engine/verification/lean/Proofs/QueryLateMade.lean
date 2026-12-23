module

public import Specification.Link.Works
public import Proofs.QueryLateHold
public import Proofs.QueryLateWhole
public import Proofs.QueryCutRounds

/-! **The places that a world with late reads makes** (`Late.MadeP`): the good places whose frames, and
the frames of everything their binders and arguments hold, are made by the rules (`Ir.MadeP`). Every
place that a made place reads is made (`Late.Kept`), so the places that the Rust adds to its table are
made, and `World.places` counts them. -/

@[expose] public section

namespace Lemma.Ir

/-! ## A check is kept by a weaker one -/

namespace FrameHold

mutual

theorem HoldV.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {v : Value} : HoldV C v → HoldV C' v
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .text s => .text s
  | .range ha hc => .range (ha.mono hi hb) (hc.mono hi hb)
  | .list h => .list fun t ht => (h t ht).mono hi hb
  | .inst h => .inst (h.mono hi hb)
  | .keyed h hk => .keyed (fun r hr => (h r hr).mono hi hb) fun r hr x hx => (hk r hr x hx).mono hi hb

theorem HoldT.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {t : Thunk} : HoldT C t → HoldT C' t
  | .ready h => .ready (h.mono hi hb)
  | .pending h => .pending (h.mono hi hb)

theorem HoldI.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {i : Instance} : HoldI C i → HoldI C' i
  | .mk h ha => .mk (hi _ h) fun a hm => (ha a hm).mono hi hb

theorem HoldF.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {Φ : Frame} : HoldF C Φ → HoldF C' Φ
  | .mk h ht hc => .mk (h.mono hi hb) (fun b hm => (ht b hm).mono hi hb) fun k b hk => hb _ _ _ _ (hc k b hk)

end

theorem HoldO.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {o : Outcome} (h : HoldO C o) : HoldO C' o := by
  cases o with
  | val v => exact HoldV.mono hi hb h
  | violation => trivial

end FrameHold

namespace Late

open Classical
open QueryDepthW QueryDepthW.Rank QueryDepthW.Family FrameHold

mutual

/-- `Ir.MadeI`, in a world with late reads. -/
inductive MadeI (w : World) (A : Annotations) (S : Start) : Instance → Prop where
  | start {i : Instance} (h : S.inst i) : MadeI w A S i
  | root : MadeI w A S (.mk w.ctx.prog.root [] [])
  | pending {d : Nat} (hd : w.ctx.prog.RowOf d) : MadeI w A S (.mk d rowPath [])
  | row {i : Instance} {l n j d : Nat} (hi : MadeI w A S i)
      (hr : w.ctx.req (i.path ++ [.label l]) = some (.rows n)) (h1 : 1 ≤ j)
      (hj : j ≤ n) (hd : w.ctx.prog.RowOf d) : MadeI w A S (w.ctx.prog.rowInstance i l d j)
  | apply {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (hf : MadeF w A S Φ)
      (hg : GoodP w A ⟨Φ, .apply f n args⟩) :
      MadeI w A S (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
        (args.map fun a => (a.1, .pending a.2 Φ)))

/-- `Ir.MadeF`, in a world with late reads. -/
inductive MadeF (w : World) (A : Annotations) (S : Start) : Frame → Prop where
  | start {Φ : Frame} (h : S.frame Φ) : MadeF w A S Φ
  | base {i : Instance} (hi : MadeI w A S i) (ow : Option Nat) : MadeF w A S (i.frameOf ow)
  | unknown {Φ : Frame} {op l b : Expr} (hf : MadeF w A S Φ) (hg : GoodP w A ⟨Φ, op⟩)
      (hb : op.bodyOp? = some (l, b)) (hp : MayBePresent w ⟨Φ, l⟩) :
      MadeF w A S (Φ.extend op (.pending l Φ) 0)
  | element {Φ : Frame} {op l b : Expr} {v : Value} {ts : List Thunk} {k : Nat} {t : Thunk}
      (hf : MadeF w A S Φ) (hg : GoodP w A ⟨Φ, op⟩) (hb : op.bodyOp? = some (l, b))
      (hn : ¬ w.Changes ⟨Φ, l⟩) (hv : MayOut w ⟨Φ, l⟩ (.val v)) (hl : v.asList? = some ts)
      (hk : ts[k]? = some t) : MadeF w A S (Φ.extend op t (k + 1))

end

/-- Every instance of a frame is made, and so is every frame in it. -/
def madeCheck (w : World) (A : Annotations) (S : Start) : Check where
  inst := MadeI w A S
  bind Φ op t j := MadeF w A S (Φ.extend op t j)

variable {w : World} {A : Annotations} {S : Start}

theorem madeF_of_hold : ∀ {Φ : Frame}, HoldF (madeCheck w A S) Φ → MadeF w A S Φ
  | .mk _ [] ow, h => .base h.instance'.holds ow
  | .mk _ (b :: _) _, h => h.binds 0 b rfl

/-- A place that a query makes: a good place in a frame that is made. -/
def MadeP (w : World) (A : Annotations) (S : Start) (π : Place) : Prop :=
  GoodP w A π ∧ HoldF (madeCheck w A S) π.frame

instance {π : Place} : CoeOut (MadeP w A S π) (GoodP w A π) := ⟨fun h => h.1⟩

/-- The table of a round holds values and elements of made frames. -/
structure MadeTable (w : World) (A : Annotations) (S : Start) : Prop where
  out : ∀ {ρ : Place} {o : Outcome}, w.out ρ o → HoldO (madeCheck w A S) o
  elem : ∀ {ρ : Place} {t : Thunk}, w.elem ρ t → HoldT (madeCheck w A S) t

theorem rowOf {P : Program} {d l dd : Nat} {D : Definition} {m : MemberDecl}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) : P.RowOf dd :=
  ⟨D, List.mem_of_getElem? hD, m, List.mem_of_find?_eq_some hm, hT⟩

theorem madeCheck_world (T : MadeTable w A S) : Hold.WorldCheck w A (madeCheck w A S) where
  root := .root
  app hg hF := .apply (madeF_of_hold hF) hg
  row _ hF hD hm hT _ hr _ hj := .row hF.instance'.holds hr (Nat.succ_le_succ (Nat.zero_le _)) hj (rowOf hD hm hT)
  sup _ _ hD hm hT _ := .pending (rowOf hD hm hT)
  list hg hb hF hn hv hl hk := .element (madeF_of_hold hF) hg hb hn hv hl hk
  pend hg hb hp hF := .unknown (madeF_of_hold hF) hg hb hp
  out := T.out
  elem := T.elem

/-- **What a made place reads is made**: `RankedWorld`, for made places. -/
structure Kept (w : World) (A : Annotations) (S : Start) : Prop where
  read : ∀ {π ρ : Place}, MadeP w A S π → MayRead' w π ρ → MadeP w A S ρ
  step : ∀ {M : Memo} {π : Place} {rs : List Place} {o : Outcome}, MadeP w A S π → AStep w M π rs o →
    (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') → ∀ r ∈ rs, MadeP w A S r
  operand : ∀ {Φ : Frame} {e l : Expr}, MadeP w A S ⟨Φ, e⟩ →
    (e.bodyOp?.map (·.1) = some l ∨ e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) →
    MadeP w A S ⟨Φ, l⟩
  project : ∀ {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty},
    MadeP w A S ⟨Φ, .project e l ds ty⟩ → MadeP w A S ⟨Φ, e⟩
  body : ∀ {Φ : Frame} {e l b : Expr}, MadeP w A S ⟨Φ, e⟩ → e.bodyOp? = some (l, b) →
    MayBePresent w ⟨Φ, l⟩ → MadeP w A S ⟨Φ.extend e (.pending l Φ) 0, b⟩
  element : ∀ {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr},
    MadeP w A S ⟨Φ, .binder k⟩ → Φ.bound[k]? = some ((.pending l Ψ, 0), op) → MadeP w A S ⟨Ψ, l⟩
  elem : ∀ {π : Place} {e : Expr} {Ψ : Frame}, MadeP w A S π → ElemFrom w π (.pending e Ψ) →
    MadeP w A S ⟨Ψ, e⟩
  thunk : ∀ {π : Place} {t : Thunk}, MadeP w A S π → ElemFrom w π t → HoldT (madeCheck w A S) t
  out : ∀ {π : Place} {o : Outcome}, MadeP w A S π → MayOut w π o → HoldO (madeCheck w A S) o

theorem kept_of (hR : RankedWorld w A) (T : MadeTable w A S) : Kept w A S :=
  have H := madeCheck_world T
  { read := fun hg h => ⟨(hR.read hg.1 h).1, Hold.hold_mayRead H hR h hg.1 hg.2⟩
    step := fun hg h hr r hm =>
      ⟨(hR.step hg.1 h hr r hm).1, Hold.hold_mayRead H hR (.step h hr hm) hg.1 hg.2⟩
    operand := fun hg h => ⟨(hR.operand hg.1 h).1, hg.2⟩
    project := fun hg => ⟨(hR.project hg.1).1, hg.2⟩
    body := fun hg hb hp => ⟨(hR.body hg.1 hb).1, hg.2.extend (.pending hg.2) (H.pend hg.1 hb hp hg.2)⟩
    element := fun hg hk => ⟨(hR.element hg.1 hk).1, pending_frame (bound_frame hg.2 hk)⟩
    elem := fun hg h => ⟨(hR.elem hg.1 h).1, pending_frame (Hold.hold_elem H hR h hg.1 hg.2)⟩
    thunk := fun hg h => Hold.hold_elem H hR h hg.1 hg.2
    out := fun hg h => Hold.hold_mayOut H hR h hg.1 hg.2 }

/-! ## From one world to another -/

mutual

theorem MadeI.mono {w w' : World} {S' : Start} (hI : ∀ i, S.inst i → S'.inst i)
    (hF : ∀ Φ, S.frame Φ → S'.frame Φ) (hc : w'.ctx = w.ctx) (hG : ∀ π, GoodP w A π → GoodP w' A π)
    (hV : ∀ {Φ : Frame} {op l b : Expr} {v : Value}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      ¬ w.Changes ⟨Φ, l⟩ → MayOut w ⟨Φ, l⟩ (.val v) →
      ¬ w'.Changes ⟨Φ, l⟩ ∧ MayOut w' ⟨Φ, l⟩ (.val v))
    (hP : ∀ {Φ : Frame} {op l b : Expr}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      MayBePresent w ⟨Φ, l⟩ → MayBePresent w' ⟨Φ, l⟩) {i : Instance} : MadeI w A S i → MadeI w' A S' i
  | .start h => .start (hI _ h)
  | .root => hc ▸ .root
  | .pending hd => .pending (hc ▸ hd)
  | .row hi hr h1 hj hd => by
    rw [← hc]
    exact .row (hi.mono hI hF hc hG hV hP) (hc ▸ hr) h1 hj (hc ▸ hd)
  | .apply hf hg => .apply (hf.mono hI hF hc hG hV hP) (hG _ hg)

theorem MadeF.mono {w w' : World} {S' : Start} (hI : ∀ i, S.inst i → S'.inst i)
    (hF : ∀ Φ, S.frame Φ → S'.frame Φ) (hc : w'.ctx = w.ctx) (hG : ∀ π, GoodP w A π → GoodP w' A π)
    (hV : ∀ {Φ : Frame} {op l b : Expr} {v : Value}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      ¬ w.Changes ⟨Φ, l⟩ → MayOut w ⟨Φ, l⟩ (.val v) →
      ¬ w'.Changes ⟨Φ, l⟩ ∧ MayOut w' ⟨Φ, l⟩ (.val v))
    (hP : ∀ {Φ : Frame} {op l b : Expr}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      MayBePresent w ⟨Φ, l⟩ → MayBePresent w' ⟨Φ, l⟩) {Φ : Frame} : MadeF w A S Φ → MadeF w' A S' Φ
  | .start h => .start (hF _ h)
  | .base hi ow => .base (hi.mono hI hF hc hG hV hP) ow
  | .unknown hf hg hb hp => .unknown (hf.mono hI hF hc hG hV hP) (hG _ hg) hb (hP hg hb hp)
  | .element hf hg hb hn hv hl hk =>
    have h := hV hg hb hn hv
    .element (hf.mono hI hF hc hG hV hP) (hG _ hg) hb h.1 h.2 hl hk

end

mutual

theorem MadeI.toIr {w : World} {w' : Ir.World} {S' : Start} (hI : ∀ i, S.inst i → S'.inst i)
    (hF : ∀ Φ, S.frame Φ → S'.frame Φ) (hc : w'.ctx = w.ctx)
    (hG : ∀ π, GoodP w A π → Ir.GoodP w' A π)
    (hV : ∀ {Φ : Frame} {op l b : Expr} {v : Value}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      ¬ w.Changes ⟨Φ, l⟩ → MayOut w ⟨Φ, l⟩ (.val v) →
      ¬ w'.Changes ⟨Φ, l⟩ ∧ Ir.MayOut w' ⟨Φ, l⟩ (.val v))
    (hP : ∀ {Φ : Frame} {op l b : Expr}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      MayBePresent w ⟨Φ, l⟩ → Ir.MayBePresent w' ⟨Φ, l⟩) {i : Instance} :
    MadeI w A S i → Ir.MadeI w' A S' i
  | .start h => .start (hI _ h)
  | .root => hc ▸ .root
  | .pending hd => .pending (hc ▸ hd)
  | .row hi hr h1 hj hd => by
    rw [← hc]
    exact .row (hi.toIr hI hF hc hG hV hP) (hc ▸ hr) h1 hj (hc ▸ hd)
  | .apply hf hg => .apply (hf.toIr hI hF hc hG hV hP) (hG _ hg)

theorem MadeF.toIr {w : World} {w' : Ir.World} {S' : Start} (hI : ∀ i, S.inst i → S'.inst i)
    (hF : ∀ Φ, S.frame Φ → S'.frame Φ) (hc : w'.ctx = w.ctx)
    (hG : ∀ π, GoodP w A π → Ir.GoodP w' A π)
    (hV : ∀ {Φ : Frame} {op l b : Expr} {v : Value}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      ¬ w.Changes ⟨Φ, l⟩ → MayOut w ⟨Φ, l⟩ (.val v) →
      ¬ w'.Changes ⟨Φ, l⟩ ∧ Ir.MayOut w' ⟨Φ, l⟩ (.val v))
    (hP : ∀ {Φ : Frame} {op l b : Expr}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
      MayBePresent w ⟨Φ, l⟩ → Ir.MayBePresent w' ⟨Φ, l⟩) {Φ : Frame} :
    MadeF w A S Φ → Ir.MadeF w' A S' Φ
  | .start h => .start (hF _ h)
  | .base hi ow => .base (hi.toIr hI hF hc hG hV hP) ow
  | .unknown hf hg hb hp => .unknown (hf.toIr hI hF hc hG hV hP) (hG _ hg) hb (hP hg hb hp)
  | .element hf hg hb hn hv hl hk =>
    have h := hV hg hb hn hv
    .element (hf.toIr hI hF hc hG hV hP) (hG _ hg) hb h.1 h.2 hl hk

end

end Late

end Lemma.Ir
