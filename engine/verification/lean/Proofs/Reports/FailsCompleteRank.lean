module

public import Proofs.Reports.FailsCompleteWalk

/-! `FailsComplete`: the ranking and the lengths fail innermost at the end of a walk. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Ranked.failsAt_exists {P : Program} {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    (h : ¬ Ranked P A Γ [] e a) : ∃ ns, Ranked.FailsAt P A Γ e a ns :=
  Walk.failsAt_exists P.RankStep (fun c n => Ranked P A c.1 c.2 n.1 n.2)
    (fun n => SizeOf.sizeOf n.1) (fun _ _ _ _ _ hs => Expr.sizeOf_lt_of_getElem? hs.1)
    (Γ, []) (e, a) h

theorem Program.not_ranked_iff (P : Program) (A : Annotations) (d : Nat) (e : Expr) (a : Ann) :
    ¬ Ranked P A ⟨d, []⟩ [] e a ↔ ∃ c, P.RankFails A d e a c := by
  constructor
  · intro h
    obtain ⟨ns, hns⟩ := Ranked.failsAt_exists h
    exact ⟨.rank ns, hns⟩
  · rintro ⟨c, hc⟩ h
    cases c with
    | rank ns => exact hc.1 h
    | _ => exact False.elim hc

theorem Long.failsAt_exists {P : Program} {A : Annotations} {N d : Nat} {e : Expr} {a : Ann}
    (h : ¬ Long P A N d (P.framesOf A N d) false [] e a) :
    ∃ ns, Long.FailsAt P A N d e a ns :=
  Walk.failsAt_exists Expr.LongStep (fun c n => Long P A N d c.1 c.2.1 c.2.2 n.1 n.2)
    (fun n => SizeOf.sizeOf n.1) (fun _ _ _ _ _ hs => Expr.sizeOf_lt_of_getElem? hs.1)
    (P.framesOf A N d, false, []) (e, a) h

end Lemma.Ir
