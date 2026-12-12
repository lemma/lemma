module
public import Proofs.Query.RoomCountEntSwap
public import Proofs.Query.RoomCountRenOwn
public import Proofs.Query.RustWorldGlobalMemo

/-! Entry provenance for reads routed into a deeper region. -/

@[expose] public section

namespace Lemma.Link.RoomCount.ThunkProv

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.OutcomeChain Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- The instances counted by the world hold their arguments at prefixes of their own paths. -/
theorem madeL_argPre {i : Instance} (h : MadeL w A i) : ArgPre i := by
  cases h with
  | root => exact argPre_nil
  | row => exact argPre_nil
  | app =>
    intro l e Ψ ha
    obtain ⟨x, hx⟩ := argument_map ha
    cases hx
    rw [appInstW_path, List.append_assoc]
    exact List.prefix_append _ _

/-- Counted frames carry both provenance checks for own reads. -/
theorem kind_of_cw (hR : RankedWorld w A) {Φ : Frame} (hF : HoldF (CW w A) Φ) :
    HoldF (KindC w A) Φ := by
  refine OutcomeChain.ReachHold.monoF (C := CW w A) (C' := KindC w A)
    (fun i hi => madeL_argPre hi.1) ?_ hF
  intro Ψ op t j hb hj e Ξ ht
  subst t
  obtain ⟨l, b, hop, hbind⟩ := hb.2.1
  rcases hbind with ⟨h0, -⟩ | ⟨k, rfl, -, v, ts, hmo, hv, hk⟩
  · exact absurd h0 hj
  · rcases hb.2.2 with h0 | ⟨l', b', hop', hg⟩
    · omega
    · rw [hop] at hop'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hop')
      exact mayOut_site hR hg hmo hv (List.mem_of_getElem? hk)

/-- When a read has a deeper innermost root, its path cannot be a prefix of the reader's. -/
theorem not_near_of_deeper {π ρ : Place} {b n : Nat}
    (hb : Innermost (Place.path π) b) (hn : Innermost (Place.path ρ) n) (hlt : b < n) :
    ¬ Near π ρ := by
  intro hp
  rcases hn with ⟨h0, -⟩ | ⟨hr, -⟩
  · omega
  · obtain ⟨suffix, he⟩ := hp
    have hr' : RootAt (Place.path π) n := by
      change RootAt π.frame.instance.path n
      rw [← he]
      exact (rootAt_append hr.le_length).2 hr
    rcases hb with ⟨-, hnone⟩ | ⟨-, hmax⟩
    · exact hnone _ hr'
    · exact (Nat.not_le_of_lt hlt) (hmax _ hr')

/-- The canonical entry of a deeper region has a counted entry kind. -/
theorem done_kind_of_deeper (E : Env w A L) {T : List Key} (hG : GoodMet w T)
    {π ρ c : Place} (hg : GoodP w A π) (hF : HoldF (KindC w A) π.frame)
    (hFr : FramesSitedProof.HoldF (Region w) ρ.frame)
    (hr : MayReadOwn w π ρ) (hd : Done w T ρ c) {b n : Nat}
    (hb : Innermost (Place.path π) b) (hn : Innermost (Place.path ρ) n) (hlt : b < n) :
    EntKind w A c := by
  exact done_kind E hG (firstMet_choice E (goodMet_roots hG)) hFr hd
    ((readOwn_kind E.ranked hg hF hr).resolve_right (not_near_of_deeper hb hn hlt))

/-- The closure loop's entry provenance, stated over the raw read and its canonical result. -/
def EntryOrigin (w : World) (T : List Key) (base : Nat → Key) (entry : Nat → Option Place)
    (nodes : Nat) (met : Nat → Place → Prop) : Prop :=
  ∀ n c, n < nodes → entry n = some c →
    ∃ src π ρ j, src < nodes ∧ met src π ∧ MayReadOwn w π ρ ∧ Done w T ρ c ∧
      Innermost (Place.path π) (base src).length ∧ Innermost (Place.path ρ) j ∧
      (base src).length < j ∧ InOwn (base n) c.frame.instance

end Lemma.Link.RoomCount.ThunkProv
