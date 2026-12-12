module
public import Proofs.QueryDemand
public import Proofs.Query.RoomCountBase

/-! Layer 9 of the room (route B): the run kinds, and B3a's demand sets of a run with their
finiteness (`Proofs/QueryDemandDefs.lean`):
- `Asked`: the places whose records B3a's demand asks for, `DemRaw` for `query` and `MustDem` for
  `must`;
- `Computed`: their canonical places;
- `Met`: the roots that canonicalizing a place asked for meets (`MetBy`, `MetByMust`);
- `MetReached`: those reached.
Each is finite from a good place (`demRaw_finite`, `mustDem_finite`, `canon_finite`,
`meets_finite`).

The universe of the ledger is not built on these: the Rust ensures the places of `Ens`
(`RoomCountPlaces`, lc-run-5 and lc-run-7), and `RoomCountUnivEns` builds `RoomLedger.Univ` on them. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link Lemma.Link.RoomLedger Lemma.Proofs

/-- The run whose world the ledger counts: `query` (`close`) or `must`. -/
inductive RunKind where
  | query
  | must

section Sets

variable (k : RunKind) (w : World) (ch : Key → Key) (π₀ : Place)

/-- The places whose records the run asks for from the entry `π₀`. -/
def Asked : Place → Prop :=
  match k with
  | .query => DemRaw w ch π₀
  | .must => MustDem w ch π₀

/-- The canonical places whose records the run computes: the places whose abstract step runs. -/
def Computed (π : Place) : Prop := ∃ ρ, Asked k w ch π₀ ρ ∧ Canon w ch 0 ρ π

/-- The roots met. -/
def Met (R : Key) : Prop := ∃ σ, Asked k w ch π₀ σ ∧ Meets w ch 0 σ R

/-- The roots met that are reached. -/
def MetReached (R : Key) : Prop := Met k w ch π₀ R ∧ ∃ dd, Ren.Reached w R dd

end Sets

/-! ## Finiteness -/

section Finite

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key} {π₀ : Place}

theorem asked_finite (k : RunKind) (E : Env w A L) (hch : ClassChoice w ch) (hg : GoodP w A π₀) :
    {σ | Asked k w ch π₀ σ}.Finite := by
  cases k
  · exact demRaw_finite E hch hg
  · exact mustDem_finite E hch hg

theorem computed_finite (k : RunKind) (E : Env w A L) (hch : ClassChoice w ch)
    (hg : GoodP w A π₀) : {π | Computed k w ch π₀ π}.Finite := by
  refine ((asked_finite k E hch hg).biUnion fun ρ _ => canon_finite (w := w) (ch := ch) 0 ρ).subset ?_
  rintro π ⟨ρ, hρ, hc⟩
  exact Set.mem_biUnion hρ hc

theorem met_finite (k : RunKind) (E : Env w A L) (hch : ClassChoice w ch) (hg : GoodP w A π₀) :
    {R | Met k w ch π₀ R}.Finite := by
  refine ((asked_finite k E hch hg).biUnion fun σ _ =>
    meets_finite (w := w) (ch := ch) (Place.path σ).length 0 σ (by omega)).subset ?_
  rintro R ⟨σ, hσ, hm⟩
  exact Set.mem_biUnion hσ hm

theorem metReached_subset (k : RunKind) :
    {R | MetReached k w ch π₀ R} ⊆ {R | Met k w ch π₀ R} :=
  fun _ h => h.1

theorem metReached_finite (k : RunKind) (E : Env w A L) (hch : ClassChoice w ch)
    (hg : GoodP w A π₀) : {R | MetReached k w ch π₀ R}.Finite :=
  (met_finite k E hch hg).subset (metReached_subset k)

end Finite

end Lemma.Link.RoomCount
