module
public import Proofs.Query.RoomCountRho

/-! Layer 9 of the room (route B), lc-run-23: **the premises of `entR_le_entMax` for a root on the
way** (`RoomCountCloseMeets`).

A root `R` of a set of roots on the way (`RootsWay`) at the site of `dd` is the row at the position
`0` of a `given` list of rows of `dd` in a frame of a definition `d0` (`site_root`) whose key `κ` is
a key on the way of `d0` (`CK`). So `d0` has a frame (`ck_card_le`: `CK` is at most
`Cm * framesOf d0`, and holds `κ`), it has a row member of `dd`, and `rootsMet dd` counts at least
that member in that frame: `0 < rootsMet dd`, and `dd` is a definition. Then
`entR dd ≤ entMax` (`entR_le_entMax_way`), with no premise but those of the roots of the run. -/

@[expose] public section

open Classical

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal} {ch : Key → Key}

/-- The entries of a region of a root met are at most `entMax`. -/
theorem entR_le_entMax {P : Program} {A : Annotations} {N dd : Nat}
    (hdd : dd < P.definitions.length) (hm : 0 < rootsMet P A N dd) :
    entR P A N dd ≤ entMax P A N := by
  have h := le_foldr_max' (List.mem_map_of_mem
    (f := fun dd => if 0 < rootsMet P A N dd then entR P A N dd else 0) (List.mem_range.mpr hdd))
  simpa [entMax, hm] using h

/-- **A root on the way at the site of `dd` makes `0 < rootsMet dd`**, and `dd` is a definition. -/
theorem rootsMet_pos_of_way (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) {R : Key} (hR : R ∈ X) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) :
    dd < w.ctx.prog.definitions.length ∧ 0 < rootsMet w.ctx.prog A L.rows dd := by
  have hwt := E.typed
  obtain ⟨κ, l, rfl, -⟩ := hX R hR
  obtain ⟨d0, D, m, hs0, hD, hm, hg, ht⟩ := site_root hdd
  have hmem := List.mem_of_find?_eq_some hm
  have hlt : dd < w.ctx.prog.definitions.length := by
    have hwf := ((hwt.2.2 d0 D hD).2.1 m hmem).1
    rcases ht with ht | ht
    · rw [ht] at hwf
      exact hwf.2 dd (Finset.mem_singleton_self dd)
    · rw [ht] at hwf
      exact hwf.2
  refine ⟨hlt, ?_⟩
  have hκ : κ ∈ CK w X d0 :=
    mem_CK.mpr ⟨⟨_, hR, List.prefix_append _ _, by simp⟩, hs0⟩
  have hF : 0 < w.ctx.prog.framesOf A L.rows d0 := by
    have hc := ck_card_le E hch hreq hX d0
    have hpos : 0 < (CK w X d0).card := Finset.card_pos.mpr ⟨κ, hκ⟩
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, Nat.mul_zero] at hc
    omega
  have hRM : 0 < rowMembers w.ctx.prog d0 dd := by
    unfold rowMembers
    rw [hD]
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hmem, by simp [hg, ht]⟩))
  have hzip : (D, d0) ∈ w.ctx.prog.definitions.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hD
  have hle : w.ctx.prog.framesOf A L.rows d0 * rowMembers w.ctx.prog d0 dd ≤
      ((w.ctx.prog.definitions.zipIdx).map fun p =>
        w.ctx.prog.framesOf A L.rows p.2 * rowMembers w.ctx.prog p.2 dd).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨(D, d0), hzip, rfl⟩)
  have hpos : 0 < w.ctx.prog.framesOf A L.rows d0 * rowMembers w.ctx.prog d0 dd :=
    Nat.mul_pos hF hRM
  unfold rootsMet Cm
  omega

/-- **`entR dd ≤ entMax` for a root on the way at the site of `dd`** (`entR_le_entMax` with its
premises from `rootsMet_pos_of_way`). -/
theorem entR_le_entMax_way (E : Env w A L) (hch : ClassChoice w ch) (hreq : ReqRowsIn r L.rows)
    {X : Finset Key} (hX : RootsWay w A r ch X) {R : Key} (hR : R ∈ X) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) :
    entR w.ctx.prog A L.rows dd ≤ entMax w.ctx.prog A L.rows :=
  have h := rootsMet_pos_of_way E hch hreq hX hR hdd
  entR_le_entMax h.1 h.2

end Lemma.Link.RoomCount
