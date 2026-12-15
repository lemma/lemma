module
public import Proofs.QueryDemandOrderWf

/-! The regions of the roots (part B3c, G5 and the `IsRoot` premise of `Canon.swap`): every root on
the path of an instance of the world is a root (`IsRoot`), and an instance, or a frame, whose path
has a root `R` holds only keys below `R` (`oI (Below R R)`, the Rust's `all_below`). The check
`Region` says so of each instance and of each binder of a frame; the world keeps it
(`worldCheck_region`): an application adds no root and its arguments are pending in a frame of the
regions of its roots; a row of a request adds no root; the row at the position `0` of an unsettled
`given` is a root, and has no arguments; the elements of a list that a place of a region may have
are of the region (`mayOut_ren`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Roots after a part -/

theorem getElem?_after {p x : Key} {k : Nat} (hk : p.length ≤ k) :
    (p ++ x)[k]? = x[k - p.length]? := List.getElem?_append_right hk

/-- The roots of a path that an application extends are those of the path. -/
theorem rootAt_app {p : Key} {n : Nat} {ps : List Nat} {k : Nat}
    (h : RootAt (p ++ [.application n] ++ ps.map Segment.position) k) :
    k ≤ p.length ∧ RootAt p k := by
  have hk : k ≤ p.length := by
    by_contra hlt
    obtain ⟨h2, l, hl, hp⟩ := h
    rw [List.append_assoc, getElem?_after (by omega)] at hp
    rcases Nat.lt_or_ge (k - 2) p.length with h1 | h1
    · have : k - 1 - p.length = 0 := by omega
      rw [this] at hp
      simp at hp
    · rw [List.append_assoc, getElem?_after h1] at hl
      have e : k - 1 - p.length = (k - 2 - p.length) + 1 := by omega
      rw [e] at hp
      rcases hq : k - 2 - p.length with _ | q
      · rw [hq] at hl
        simp at hl
      · rw [hq] at hl
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_map] at hl
        cases (ps[q]?) <;> simp at hl
  exact ⟨hk, (rootAt_append (x := [.application n] ++ ps.map Segment.position) hk).mp
    (by rwa [← List.append_assoc])⟩

/-- The roots of a path that a row extends: those of the path, and the row when it is at the
position `0`. -/
theorem rootAt_row {p : Key} {l j : Nat} {k : Nat}
    (h : RootAt (p ++ [.label l, .position j]) k) :
    (k ≤ p.length ∧ RootAt p k) ∨ (j = 0 ∧ k = p.length + 2) := by
  by_cases hk : k ≤ p.length
  · exact Or.inl ⟨hk, (rootAt_append hk).mp h⟩
  · obtain ⟨h2, l', hl, hp⟩ := h
    rw [getElem?_after (by omega)] at hp
    rcases hq : k - 1 - p.length with _ | _ | q
    · rw [hq] at hp
      simp at hp
    · rw [hq] at hp
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Segment.position.injEq] at hp
      exact Or.inr ⟨hp, by omega⟩
    · rw [hq] at hp
      simp at hp

/-! ## The check of the regions -/

/-- Every root on the key is a root of the world. -/
def RootsOK (w : World) (p : Key) : Prop := ∀ n, RootAt p n → ∃ dd, IsRoot w (p.take n) dd

/-- The check of the regions: an instance is at the site of its path, the roots on its path are
roots, and it holds only keys below each of them; a binder of a frame holds only keys below each
root on the path of the instance of the frame. -/
def Region (w : World) : Check where
  inst i := MS w.ctx.evidence i.definition i.path ∧ RootsOK w i.path ∧
    ∀ n, RootAt i.path n → oI (Below (i.path.take n) (i.path.take n)) i
  bind i t := ∀ n, RootAt i.path n → oT (Below (i.path.take n) (i.path.take n)) t

theorem region_inst {i : Instance} (h : HoldI (Region w) i) :
    MS w.ctx.evidence i.definition i.path ∧ RootsOK w i.path ∧
      ∀ n, RootAt i.path n → oI (Below (i.path.take n) (i.path.take n)) i :=
  h.holds

/-- **A frame that satisfies the check holds only keys below each root on its path.** -/
theorem region_frame {Φ : Frame} (h : HoldF (Region w) Φ) {n : Nat}
    (hn : RootAt Φ.instance.path n) :
    oF (Below (Φ.instance.path.take n) (Φ.instance.path.take n)) Φ :=
  (oF_iff _ Φ).2 ⟨(region_inst h.instance').2.2 n hn, fun b hb => h.binds b hb n hn⟩

theorem no_root_nil {n : Nat} (h : RootAt [] n) : False := by
  have h1 := h.1
  have h2 := h.le_length
  simp at h2
  omega

theorem rootsOK_take {p : Key} (h : RootsOK w p) {k : Nat} (hk : RootAt p k) : RootsOK w (p.take k) := by
  intro n hn
  have hle0 := hn.le_length
  rw [List.length_take] at hle0
  have hle : n ≤ k := le_trans hle0 (Nat.min_le_left _ _)
  have hn' : RootAt p n := by
    have e : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
    rw [e]
    exact (rootAt_append (by rw [List.length_take]; have := hk.le_length; omega)).mpr hn
  obtain ⟨dd, hd⟩ := h n hn'
  refine ⟨dd, ?_⟩
  rw [List.take_take, min_eq_left (by omega)]
  exact hd

/-- **The world keeps the check of the regions.** -/
theorem worldCheck_region (E : Env w A L) : WorldCheck w A (Region w) where
  root := ⟨ms_root w.ctx, fun _ hn => (no_root_nil hn).elim, fun _ hn => (no_root_nil hn).elim⟩
  app {Φ f n args} hg hF _ := by
    have hI := region_inst hF.instance'
    refine ⟨ms_apply E.hyp.setup hg hI.1, fun k hk => ?_, fun k hk => ?_⟩
    · change RootAt (Φ.instance.path ++ [Segment.application n] ++ Φ.positions.map Segment.position) k at hk
      obtain ⟨hle, hk'⟩ := rootAt_app hk
      obtain ⟨dd, hd⟩ := hI.2.1 k hk'
      refine ⟨dd, ?_⟩
      change IsRoot w ((Φ.instance.path ++ [Segment.application n] ++
        Φ.positions.map Segment.position).take k) dd
      rw [List.append_assoc, List.take_append_of_le_length hle]
      exact hd
    · change RootAt (Φ.instance.path ++ [Segment.application n] ++ Φ.positions.map Segment.position) k at hk
      obtain ⟨hle, hk'⟩ := rootAt_app hk
      have hO := region_frame hF hk'
      change oI (Below ((Φ.instance.path ++ [Segment.application n] ++
        Φ.positions.map Segment.position).take k) ((Φ.instance.path ++ [Segment.application n] ++
        Φ.positions.map Segment.position).take k)) (.mk f (Φ.instance.path ++ [Segment.application n] ++
        Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
      rw [List.append_assoc, List.take_append_of_le_length hle]
      refine (oI_mk _ _ _ _).2 ⟨Or.inl ((List.take_prefix _ _).trans
        (List.prefix_append _ _)), fun a ha => ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact (oT_pending _ _ _).2 hO
  row {Φ l _ D m dd _} _ hF hD hm hT _ _ j _ := by
    have hI := region_inst hF.instance'
    have hr : ∀ {k}, RootAt (Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]) k →
        k ≤ Φ.instance.path.length ∧ RootAt Φ.instance.path k := fun hk => by
      rcases rootAt_row hk with h | ⟨h, -⟩
      · exact h
      · omega
    refine ⟨ms_row hI.1 hD hm hT (j + 1), fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨hle, hk'⟩ := hr hk
      obtain ⟨d, hd⟩ := hI.2.1 k hk'
      refine ⟨d, ?_⟩
      change IsRoot w ((Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]).take k) d
      rw [List.take_append_of_le_length hle]
      exact hd
    · obtain ⟨hle, -⟩ := hr hk
      change oI (Below ((Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]).take k)
        ((Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]).take k))
        (.mk dd (Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]) [])
      rw [List.take_append_of_le_length hle]
      exact (oI_mk _ _ _ _).2 ⟨Or.inl ((List.take_prefix _ _).trans (List.prefix_append _ _)),
        by simp⟩
  sup {Φ l D m dd} hF hb hD hm hT hs _ := by
    have hI := region_inst hF.instance'
    have hkey : Φ.keyOf l ++ [Segment.position 0] = Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    have hR : IsRoot w (Φ.keyOf l ++ [Segment.position 0]) dd := ⟨Φ, l, D, m, rfl, hI.1, hD, hm, hT, hs⟩
    refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
    · show MS w.ctx.evidence dd (Φ.keyOf l ++ [Segment.position 0])
      rw [hkey]
      exact ms_row hI.1 hD hm hT 0
    · change RootAt (Φ.keyOf l ++ [Segment.position 0]) k at hk
      show ∃ dd', IsRoot w ((Φ.keyOf l ++ [Segment.position 0]).take k) dd'
      rw [hkey] at hk ⊢
      rcases rootAt_row hk with ⟨hle, hk'⟩ | ⟨-, rfl⟩
      · obtain ⟨d, hd⟩ := hI.2.1 k hk'
        exact ⟨d, by rw [List.take_append_of_le_length hle]; exact hd⟩
      · refine ⟨dd, ?_⟩
        have e : Φ.instance.path.length + 2 = (Φ.instance.path ++ [Segment.label l, Segment.position 0]).length := by
          simp
        rw [e, List.take_length, ← hkey]
        exact hR
    · show oI (Below ((Φ.keyOf l ++ [Segment.position 0]).take k) ((Φ.keyOf l ++ [Segment.position 0]).take k))
        (.mk dd (Φ.keyOf l ++ [Segment.position 0]) [])
      exact (oI_mk _ _ _ _).2 ⟨Or.inl (List.take_prefix _ _), by simp⟩
  list {π v ts t} hg hF hm hv ht := fun n hn => by
    obtain ⟨dd, hd⟩ := (region_inst hF.instance').2.1 n hn
    have hW := E.wlaws (oneClass_refl hd)
    have ho := (mayOut_ren hW hm (region_frame hF hn)).1
    exact oV_asList _ ((oO_val _).1 ho) hv t ht
  pend {Φ e} hF := fun n hn => (oT_pending _ _ _).2 (region_frame hF hn)

end Demand

end Lemma.Ir
