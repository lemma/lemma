module
public import Proofs.Query.RoomCountEntKind
public import Proofs.Query.RoomCountLegitEns

/-! Layer 9 of the room (route B), lc-run-24, job 1 step 3: **the canonical swap keeps the kind of a
place** (lc-run-23, (P3)).

A swap of a root `R` for a root `R'` of its class (`next`, `rP (swapK R R')`) renames keys only:
the instance of a member, size or application place keeps its definition, so the renamed place is
a member, size or application place of the renamed instance; and a site of an element (`ElemSite`)
is a good place, so it stays good renamed (`goodP_ren`, at a place holding only keys below `R`), and
a `map` frame renames to the `map` frame of the renamed frame (`rF_extend`). So the canonical place
of a place of a kind of `EntKind` is of a kind of `EntKind` (`canon_kind`, `done_kind`). -/

@[expose] public section

open Classical

namespace Lemma.Link.RoomCount.ThunkProv

open Lemma.Ir Lemma.Ir.FrameHold Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-- A frame extended holds only keys of `K` when it does: its instance and its binders. -/
theorem oF_of_extend {K : Key → Prop} {Φ : Frame} {op : Expr} {t : Thunk} {j : Nat}
    (h : oF K (Φ.extend op t j)) : oF K Φ := by
  rw [oF_iff] at h ⊢
  obtain ⟨Φi, bs, ow⟩ := Φ
  refine ⟨by simpa [Frame.extend, Frame.instance] using h.1, fun b hb => h.2 b ?_⟩
  simp only [Frame.extend, Frame.bound] at hb ⊢
  exact List.mem_cons_of_mem _ hb

/-- **A site of an element renamed is a site**, at a frame that holds only keys of `K`, for a
renaming with the laws of the world. -/
theorem elemSite_ren {fk : Key → Key} {K : Key → Prop} (hW : WLaws w fk K) {e : Expr} {Ψ : Frame}
    (h : ElemSite w A e Ψ) (hΨ : oF K Ψ) : ElemSite w A e (rF fk Ψ) := by
  rcases h with ⟨es, ty, he, hg⟩ | ⟨Φ, l, t, j, rfl, hg⟩
  · exact Or.inl ⟨es, ty, he, goodP_ren hW.laws hW.rows hg hΨ⟩
  · refine Or.inr ⟨rF fk Φ, l, rT fk t, j, rF_extend fk Φ _ t j, ?_⟩
    exact goodP_ren hW.laws hW.rows hg (oF_of_extend hΨ)

/-- **A renaming with the laws of the world keeps the kind of a place** that holds only keys of
`K`. -/
theorem entKind_ren {fk : Key → Key} {K : Key → Prop} (hW : WLaws w fk K) {π : Place}
    (h : EntKind w A π) (hπ : oP K π) : EntKind w A (rP fk π) := by
  cases h with
  | @member j l D m hD hm =>
    rw [rP_mk, rI_frame]
    exact EntKind.member (by rw [rI_definition]; exact hD) hm
  | @size j m u =>
    rw [rP_mk, rI_sizeFrame]
    exact EntKind.size
  | @app i n l e he =>
    rw [rP_mk, rI_frameOf]
    exact EntKind.app (by rw [rI_definition]; exact he)
  | thunk hs =>
    rw [rP_mk]
    exact EntKind.thunk (elemSite_ren hW hs hπ)

/-- **Meeting a root keeps the kind of a place.** -/
theorem next_kind (E : Env w A L) (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Below R R) π)
    (hk : EntKind w A π) : EntKind w A (next ch R π) := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hk
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact entKind_ren (E.wlaws (hch.rep R dd hR)) hk
      (oF_mono (fun _ hk => hk.elim Or.inl Or.inl) (hb he))

/-- **(P3) Canonicalizing keeps the kind of a place.** -/
theorem canon_kind (E : Env w A L) (hch : ClassChoice w ch) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') (hk : EntKind w A π) : EntKind w A π' := by
  induction h with
  | stop => exact hk
  | swap _ _ hr hb _ ih => exact ih (next_kind E hch hr hb hk)

/-- **(P3) The place that `canonicalize` ends at has the kind of the place**, for a place of a
region (`done_canon`). -/
theorem done_kind {T : List Key} (E : Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T)) {ρ c : Place}
    (hF : FramesSitedProof.HoldF (Region w) ρ.frame)
    (h : Done w T ρ c) (hk : EntKind w A ρ) : EntKind w A c :=
  canon_kind E hch (done_canon E hG hch hF h) hk

end Lemma.Link.RoomCount.ThunkProv
