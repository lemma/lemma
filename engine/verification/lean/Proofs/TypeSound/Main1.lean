module
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra

/-! Type soundness, the global part, first half (theorem 1): the outcome of every
place of an answer is typed, when its frame and expression are. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem OutcomeTy.sub {mode : LengthMode} (hS : ValTySub mode) {P : Program} {A : Annotations} {Φ : Frame} {T T' : Ty}
    {n : Nat} {o : Outcome} (h : OutcomeTyFor mode P A Φ T n o) (hs : Ty.Sub T T') :
    OutcomeTyFor mode P A Φ T' n o := by
  cases o with
  | val v => exact hS.1 P A Φ v T T' n h hs
  | violation S hS => trivial

/-- The local soundness lemma for every typing of every form of expression. -/
theorem stepSound {mode : LengthMode} (I : InfraFor mode) (F : FamiliesFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    {Φ : Frame} {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} {T : Ty}
    {rs : List Place} {o : Outcome} (hl : LocalHypFor mode c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a)
    (ht : Typed c.prog Γ e T) (hstep : Step c Mi ⟨Φ, e⟩ rs o) :
    OutcomeTyFor mode c.prog A Φ T a.length o := by
  obtain ⟨T', hs, hP⟩ := Typed.principal ht
  refine OutcomeTy.sub I.valTySub ?_ hs
  cases e
  case boolean => exact F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case number => exact F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case text => exact F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case given => exact F.given c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case self => exact F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case name => exact F.read c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case binder => exact F.read c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case project => exact F.read c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case apply => exact F.apply c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case unit => exact F.unit c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case prim => exact F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case range => exact F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case lower => exact F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case upper => exact F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case member => exact F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case and => exact F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case or => exact F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case choose => exact F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case violate => exact F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case list => exact F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case append => exact F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case map => exact F.iter c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case filter => exact F.iter c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case sort => exact F.iter c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case find => exact F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case any => exact F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case all => exact F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case sum => exact F.fold c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case product => exact F.fold c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case top => exact F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case first => exact F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case last => exact F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case unique => exact F.keyed c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case index => exact F.keyed c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case lookup => exact F.keyed c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case sizeOf => exact absurd trivial (Typed.not_sizeOf ht)

/-- The framing lemma for every typing of every form of expression. -/
theorem stepFramed {mode : LengthMode} (F : FramedFamiliesFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    {Φ : Frame} {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} {T : Ty}
    {rs : List Place} {o : Outcome} (hl : LocalHypFor mode c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a)
    (ht : Typed c.prog Γ e T) (hstep : Step c Mi ⟨Φ, e⟩ rs o) :
    ∀ r ∈ rs, FramedGFor mode c A r := by
  obtain ⟨T', hs, hP⟩ := Typed.principal ht
  cases e
  case boolean => exact fun r hr => FramedG.of_typed (F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case number => exact fun r hr => FramedG.of_typed (F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case text => exact fun r hr => FramedG.of_typed (F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case given => exact F.given c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case self => exact fun r hr => FramedG.of_typed (F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case name => exact fun r hr => FramedG.of_typed (F.read c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case binder => exact fun r hr => FramedG.of_typed (F.read c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case project => exact fun r hr => FramedG.of_typed (F.read c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case apply => exact fun r hr => FramedG.of_typed (F.apply c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case unit => exact F.unit c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep
  case prim => exact fun r hr => FramedG.of_typed (F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case range => exact fun r hr => FramedG.of_typed (F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case lower => exact fun r hr => FramedG.of_typed (F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case upper => exact fun r hr => FramedG.of_typed (F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case member => exact fun r hr => FramedG.of_typed (F.prim c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case and => exact fun r hr => FramedG.of_typed (F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case or => exact fun r hr => FramedG.of_typed (F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case choose => exact fun r hr => FramedG.of_typed (F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case violate => exact fun r hr => FramedG.of_typed (F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case list => exact fun r hr => FramedG.of_typed (F.leaf c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case append => exact fun r hr => FramedG.of_typed (F.logic c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case map => exact fun r hr => FramedG.of_typed (F.iter c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case filter => exact fun r hr => FramedG.of_typed (F.iter c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case sort => exact fun r hr => FramedG.of_typed (F.iter c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case find => exact fun r hr => FramedG.of_typed (F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case any => exact fun r hr => FramedG.of_typed (F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case all => exact fun r hr => FramedG.of_typed (F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case sum => exact fun r hr => FramedG.of_typed (F.fold c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case product => exact fun r hr => FramedG.of_typed (F.fold c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case top => exact fun r hr => FramedG.of_typed (F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case first => exact fun r hr => FramedG.of_typed (F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case last => exact fun r hr => FramedG.of_typed (F.seek c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case unique => exact fun r hr => FramedG.of_typed (F.keyed c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case index => exact fun r hr => FramedG.of_typed (F.keyed c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case lookup => exact fun r hr => FramedG.of_typed (F.keyed c A L Mi Φ Γ ns d _ a T' rs o (by trivial) hl hocc hP hstep r hr)
  case sizeOf => exact absurd trivial (Typed.not_sizeOf ht)

end Lemma.Ir
