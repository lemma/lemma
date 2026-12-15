module
public import Proofs.Query.RoomCountCntFamStep
public import Proofs.QueryRecordRename

/-! Layer 9 of the room (route B), CNT: **`FamStep` survives the swaps** of `materialize`.

A renaming of the keys of two regions with `WLaws` keeps the reads other than `openReads`
(`mayReadOwn_ren`), the flow of a read into a value (`flows_ren`), the outcomes (`mayOut_ren`) and
the element sources (`elemFrom_ren`) of a place of the regions. So it keeps every `FamStep` from
such a place (`famStep_ren`): the reads it passes on, the far element rules (`elemFar_ren`) and the
fallback of a `given` no argument binds (a key of the regions has no request: `req_keyOf_rF`).
Chains of them follow (`famReach_ren`), and so the families of a record `materialize`d from a
record whose families are reached from its place are reached from the place it is set at
(`materialize_reach`). -/

@[expose] public section

namespace Lemma.Ir.Ren

open Classical
open Lemma.Link.RoomCount

variable {fk : Key → Key} {K : Key → Prop}

/-- **The far element rules of a place of the regions, renamed.** -/
theorem elemFar_ren {w : World} (hW : WLaws w fk K) {π ρ : Place} (h : ElemFar w π ρ)
    (hπ : oP K π) : oP K ρ ∧ ElemFar w (rP fk π) (rP fk ρ) := by
  cases h with
  | @member Φ e l ds ty j D m hj hD hm =>
    have hΦ : oF K Φ := hπ
    obtain ⟨hjo, hj'⟩ := mayOut_ren hW hj hΦ
    have hjI : oI K j := (oV_inst K j).1 ((oO_val K).1 hjo)
    refine ⟨oI_frame K hjI l, ?_⟩
    have := ElemFar.member (w := w) (ds := ds) (ty := ty) hj' (by simpa using hD) hm
    simpa using this
  | picked hx hl =>
    obtain ⟨hpe, hl'⟩ := elemFrom_ren hW hl hπ
    exact ⟨(oT_pending K _ _).1 hpe, .picked hx hl'⟩
  | @head Φ l e Ψ v ts hl hv =>
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hπ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    exact ⟨(oT_pending K e Ψ).1 (hts (.pending e Ψ) (by simp)), .head hl' (asList_some hv)⟩
  | @tail Φ l e Ψ v ts hl hv hlt =>
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hπ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    exact ⟨(oT_pending K e Ψ).1 (hts (.pending e Ψ) (List.mem_of_getLast? hlt)),
      .tail hl' (asList_some hv) (by rw [List.getLast?_map, hlt]; rfl)⟩
  | @found Φ l c e Ψ v ts k hl hv hk =>
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hπ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    exact ⟨(oT_pending K e Ψ).1 (hts (.pending e Ψ) (List.mem_of_getElem? hk)),
      .found hl' (asList_some hv) (by rw [List.getElem?_map, hk]; rfl)⟩

/-- **A `FamStep` of a place of the regions, renamed.** -/
theorem famStep_ren {w : World} (hW : WLaws w fk K) {π ρ : Place} (h : FamStep w π ρ)
    (hπ : oP K π) : oP K ρ ∧ FamStep w (rP fk π) (rP fk ρ) := by
  cases h with
  | pass h hf =>
    obtain ⟨hρ, h'⟩ := mayReadOwn_ren hW h hπ
    exact ⟨hρ, .pass h' (flows_ren hf)⟩
  | far h =>
    obtain ⟨hρ, h'⟩ := elemFar_ren hW h hπ
    exact ⟨hρ, .far h'⟩
  | @fallback Φ l e hb hr =>
    have hΦ : oF K Φ := hπ
    exact ⟨hΦ, .fallback (argument_none hb) (req_keyOf_rF hW.laws hΦ l)⟩

/-- **Chains of `FamStep`s from a place of the regions, renamed.** -/
theorem famReach_ren {w : World} (hW : WLaws w fk K) {π σ : Place}
    (h : Relation.ReflTransGen (FamStep w) π σ) (hπ : oP K π) :
    oP K σ ∧ Relation.ReflTransGen (FamStep w) (rP fk π) (rP fk σ) := by
  induction h with
  | refl => exact ⟨hπ, .refl⟩
  | tail _ hr ih =>
    obtain ⟨hρ, ih'⟩ := ih
    obtain ⟨hσ, hr'⟩ := famStep_ren hW hr hρ
    exact ⟨hσ, ih'.tail hr'⟩

/-- **The families of a `materialize`d record are reached from its place** when the families of
the record of the canonical place are reached from that place: each swap, undone, maps a chain of
`FamStep`s from the place it swaps to to a chain from the place it is undone at. -/
theorem materialize_reach {w : World} {a : ARec} :
    ∀ (ss : List (Key × Key)) (π : Place), SwapsOk w ss π →
      (∀ σ ∈ a.families, Relation.ReflTransGen (FamStep w) (canonOf ss π) σ) →
      ∀ σ ∈ (materialize ss a).families, Relation.ReflTransGen (FamStep w) π σ
  | [], π, _, h => h
  | s :: ss, π, ⟨_, hW, hπ, hs⟩, h => by
    have ih := materialize_reach ss _ hs h
    intro σ hσ
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hσ
    have := (famReach_ren hW (ih σ' hσ') (oP_rP hW.laws.keep hπ)).2
    rwa [rP_rP hW.laws.inv] at this

end Lemma.Ir.Ren
