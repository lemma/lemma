module
public import Proofs.QueryWorldTSDefs
public import Proofs.QueryDepth

/-! Part TS of the finite world (`sim_plan.md` section F): a frame typed by `FrameTy` is typed by
`FrameTyW` when every binder in it, and in every frame nested in its thunks and instances, is bound at
a position of `1` or more (`Frame.PositionsPos`); and the places and outcomes of an answer of `total`
are such (`answer_positionsPos`), so the places of an answer start well typed in the world.

Without the premise the statement is false: a binder at the position `0` bound to an element is typed
by `FrameTy` as an element, by `FrameTyW.hz` as a list
(`scratchpad/ts/FrameTyCex.lean`, `CexFrameTy.frameTy_to_frameTyW_false`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TSPos

theorem frame_inv {Φ : Frame} (h : Frame.PositionsPos Φ) :
    (∀ b ∈ Φ.bound, 1 ≤ b.1.2) ∧ Instance.PositionsPos Φ.instance ∧
      ∀ b ∈ Φ.bound, Thunk.PositionsPos b.1.1 := by
  cases h with
  | mk hp hi hb => exact ⟨hp, hi, hb⟩

theorem frame_of {Φ : Frame} (hp : ∀ b ∈ Φ.bound, 1 ≤ b.1.2)
    (hi : Instance.PositionsPos Φ.instance) (hb : ∀ b ∈ Φ.bound, Thunk.PositionsPos b.1.1) :
    Frame.PositionsPos Φ := by
  cases Φ with
  | mk i bs ow => exact .mk hp hi hb

theorem inst_inv {d : Nat} {p : Key} {args : List (Nat × Thunk)}
    (h : Instance.PositionsPos (.mk d p args)) : ∀ a ∈ args, Thunk.PositionsPos a.2 := by
  cases h with
  | mk h => exact h

theorem mem_zip_bound {Φ : Frame} {ys : List (Ty × Nat)} {p : ((Thunk × Nat) × Expr) × Ty × Nat}
    (hp : p ∈ Φ.bound.zip ys) : (p.1.1.1, p.2) ∈ Φ.binders.zip ys := by
  unfold Frame.binders
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

end TSPos

open TSPos

mutual

/-- A value typed by `ValTy` whose frames bind at positions of `1` or more is typed by `ValTyW`. -/
theorem valTy_w {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty} {n : Nat}
    (h : ValTy P A Φ v T n) (hp : Value.PositionsPos v) : ValTyW P A Φ v T n :=
  match v, h, hp with
  | _, .scalar h, _ => .scalar h
  | _, .list hl h, .list hp => .list hl fun t ht => thunkTy_w (h t ht) (hp t ht)
  | _, .keyed hl hd _ hi hs hk, .keyed hpi _ =>
    .keyed hl hd (fun r hr => instTy_w (hi r hr) (hpi r hr)) hs
      (fun r hr => (hk r hr).length_eq)
  | _, .keyedList hl hi hs, .keyed hpi _ =>
    .keyedList hl (fun r hr => instTy_w (hi r hr) (hpi r hr)) hs
  | _, .inst hi hs, .inst hp => .inst (instTy_w hi hp) hs
  | _, .row hi hd hr, .inst hp => by
    obtain ⟨D', m, j, h1, h2, h3, -, h5⟩ := hr
    exact .row (instTy_w hi hp) hd ⟨D', m, j, h1, h2, h3, h5⟩
termination_by structural h

/-- A thunk typed by `ThunkTy` whose frames bind at positions of `1` or more is typed by
`ThunkTyW`. -/
theorem thunkTy_w {P : Program} {A : Annotations} {Φ : Frame} {t : Thunk} {T : Ty} {n : Nat}
    (h : ThunkTy P A Φ t T n) (hp : Thunk.PositionsPos t) : ThunkTyW P A Φ t T n :=
  match t, h, hp with
  | _, .ready h, .ready hp => .ready (valTy_w h hp)
  | _, .pending hf ho ht hl htr, .pending hp => .pending (frameTy_w hf hp) ho ht hl htr
termination_by structural h

/-- An instance typed by `InstTy` whose frames bind at positions of `1` or more is typed by
`InstTyW`. -/
theorem instTy_w {P : Program} {A : Annotations} {i : Instance} (h : InstTy P A i)
    (hp : Instance.PositionsPos i) : InstTyW P A i :=
  match i, h with
  | _, .mk hb hs => .mk hb fun a ha D m hD hm => thunkTy_w (hs a ha D m hD hm) (inst_inv hp a ha)
termination_by structural h

/-- **TS, answer frames**: a frame typed by `FrameTy` in which every binder, also in the frames
nested in it, is bound at a position of `1` or more is typed by `FrameTyW`. -/
theorem frameTy_w {P : Program} {A : Annotations} {Φ : Frame} {Γ : Scope} {ns : List Nat}
    (h : FrameTy P A Φ Γ ns) (hp : Frame.PositionsPos Φ) : FrameTyW P A Φ Γ ns :=
  match h with
  | .mk hw hi hd hl hn hb =>
    have hpos := frame_inv hp
    .mk hw (instTy_w hi hpos.2.1) hd (by simpa [Frame.binders] using hl) hn
      (fun p hpm _ => thunkTy_w (hb _ (mem_zip_bound hpm))
        (hpos.2.2 p.1 (List.of_mem_zip hpm).1))
      (fun p hpm h0 => absurd h0 (by have := hpos.1 p.1 (List.of_mem_zip hpm).1; omega))
termination_by structural h

end

/-! ## The places and outcomes of an answer bind at positions of `1` or more -/

namespace TSPos

open BoundProof QueryDepth

variable {cov : Place → Prop} {mad : Instance → Prop}

mutual

theorem vc_pos (hcov : ∀ π, cov π → ∀ b ∈ π.frame.bound, 1 ≤ b.1.2) {v : Value}
    (h : VC cov mad v) : Value.PositionsPos v :=
  match v, h with
  | _, .bool _ => .bool
  | _, .num _ => .num
  | _, .amt _ _ => .amt
  | _, .text _ => .text
  | _, .range h1 h2 => .range (vc_pos hcov h1) (vc_pos hcov h2)
  | _, .list h => .list fun t ht => tc_pos hcov (h t ht)
  | _, .inst h => .inst (ic_pos hcov h)
  | _, .keyed hi hk => .keyed (fun r hr => ic_pos hcov (hi r hr))
      (fun r hr x hx => vc_pos hcov (hk r hr x hx))

theorem tc_pos (hcov : ∀ π, cov π → ∀ b ∈ π.frame.bound, 1 ≤ b.1.2) {t : Thunk}
    (h : TC cov mad t) : Thunk.PositionsPos t :=
  match t, h with
  | _, .ready h => .ready (vc_pos hcov h)
  | _, .pending hc hi hb =>
    .pending (frame_of (hcov _ hc) (ic_pos hcov hi) fun b hb' => tc_pos hcov (hb b hb'))

theorem ic_pos (hcov : ∀ π, cov π → ∀ b ∈ π.frame.bound, 1 ≤ b.1.2) {j : Instance}
    (h : IC cov mad j) : Instance.PositionsPos j :=
  match j, h with
  | _, .mk _ h => .mk fun a ha => tc_pos hcov (h a ha)

end

/-- The frames of the parts of an expression are its frames, or frames of the body of a list
operator, which extend its frames by an element at a position of `1` or more. -/
theorem kids_pos {M : Memo} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    (hS : ∀ Φ ∈ S, ∀ x ∈ Φ.bound, 1 ≤ x.1.2)
    {c : Expr × Ann × Nat × Bool × Finset Frame} (hc : c ∈ Expr.kids M S F b a e) {Φ : Frame}
    (hΦ : Φ ∈ c.2.2.2.2) : ∀ x ∈ Φ.bound, 1 ≤ x.1.2 := by
  unfold Expr.kids at hc
  split at hc
  · split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hS Φ hΦ
      · simp only [bodyFrames, Finset.mem_biUnion] at hΦ
        obtain ⟨Φ₀, h0, h1⟩ := hΦ
        split at h1
        · split at h1
          · simp only [List.mem_toFinset, List.mem_mapIdx] at h1
            obtain ⟨j, _, rfl⟩ := h1
            intro x hx
            simp only [extend_bound, List.mem_cons] at hx
            rcases hx with rfl | hx
            · simp
            · exact hS Φ₀ h0 x hx
          · simp at h1
        · simp at h1
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
      exact hS Φ hΦ
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact hS Φ hΦ

theorem occS_pos (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann)
    (e : Expr), (∀ Φ ∈ S, ∀ x ∈ Φ.bound, 1 ≤ x.1.2) →
    ∀ n ∈ Expr.occS M k S F b a e, ∀ Φ ∈ n.2.2.2.2, ∀ x ∈ Φ.bound, 1 ≤ x.1.2
  | 0, _, _, _, _, _, _, n, hn, _, _ => by simp [Expr.occS] at hn
  | k + 1, S, F, b, a, e, hS, n, hn, Φ, hΦ => by
    simp only [Expr.occS, List.mem_cons, List.mem_flatMap] at hn
    rcases hn with rfl | ⟨c, hc, hn⟩
    · exact hS Φ hΦ
    · exact occS_pos M k _ _ _ _ _ (fun Φ' hΦ' => kids_pos hS hc hΦ') n hn Φ hΦ

/-- A place of the cover of an answer binds at positions of `1` or more. -/
theorem cov_pos {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {π : Place}
    (h : Cov c A L es π) : ∀ x ∈ π.frame.bound, 1 ≤ x.1.2 := by
  rcases h with h | h
  · obtain ⟨d, D, ro, n, hD, hro, hn, Φ, hΦ, rfl⟩ := mem_rootPlaces.mp h
    refine occS_pos _ _ _ _ _ _ _ ?_ n hn Φ hΦ
    intro Φ' hΦ'
    simp only [rootFrames, Finset.mem_image] at hΦ'
    obtain ⟨i, _, rfl⟩ := hΦ'
    simp [Frame.bound]
  · obtain ⟨d, D, j, t, r, -, -, -, -, rfl⟩ := mem_sizeOfPlaces.mp h
    simp [Instance.sizeFrame, Frame.bound]

end TSPos

open TSPos BoundProof

/-- **TS, answers**: the frame of every place of an answer of `total`, and its outcome, bind every
binder at a position of `1` or more. -/
theorem answer_positionsPos {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ e ∈ es, Frame.PositionsPos e.place.frame ∧ Outcome.PositionsPos e.outcome := by
  intro e he
  have hA := hT.1
  have hall := TotalLaw.placedIn hT
  have hcv := answer_cv hS hA hall e he
  have ho := memo_cv hS hA (Memo.ofEntries_of_mem hA.1 he) hcv
  have hcov : ∀ π, Cov c A L es π → ∀ x ∈ π.frame.bound, 1 ≤ x.1.2 := fun π h => cov_pos h
  refine ⟨frame_of (cov_pos hcv.1) (ic_pos hcov hcv.2.1)
    (fun b hb => tc_pos hcov (hcv.2.2 b hb)), ?_⟩
  cases ho' : e.outcome with
  | val v => rw [ho'] at ho; exact vc_pos hcov ho
  | violation => simp [Outcome.PositionsPos]

/-- The places of an answer of `total` start well typed in the world: a frame of a place of the
answer typed by `FrameTy` is typed by `FrameTyW`. -/
theorem answer_frameTyW {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) {e : Entry} (he : e ∈ es)
    {Γ : Scope} {ns : List Nat} (hF : FrameTy c.prog A e.place.frame Γ ns) :
    FrameTyW c.prog A e.place.frame Γ ns :=
  frameTy_w hF (answer_positionsPos hS hT e he).1

end QueryDepthW

end Lemma.Ir
