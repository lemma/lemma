module
public import Proofs.Query.RoomCountInst
public import Proofs.Query.RoomCountRenKb
public import Proofs.Query.RoomCountCntLen
public import Proofs.Room.GivenRelObjs

/-! Layer 9 of the room (route B), lc-run-22: **the region G14 of the own region of a root, on the
paths of its instances**, and from it rp-run-11's `GivenRelCount`.

1. `occAl`: the planner's region occurrences (`occWF .. true`) with the evidence of the operand of
   each list operator around them; the frames of an occurrence are those of the root times
   `len al + 1` per such operand (`occWF_occAl`, `occAl_F`). `posSet als`: the positions a frame
   may have at an occurrence, at most `prodLen als` lists (`card_posSet`).
2. `occR_occAl`: a good place of a `Legit` frame, well typed, is an occurrence of `occAl` of a root
   of its definition whose positions are in `posSet` (each binder at a position other than `0` is
   an element of a list of its operand, at most `al.length` long: `world_listLen_le_occ`).
3. `ownPaths s R g`: the paths of the instances of `g` on the way to the places `s` (`instS`) whose
   innermost root is `R`. The chain of makers inside the region (`chainLen`) has at most as many
   steps as there are definitions (each maker is an application, `Program.dnum_lt`), and by the
   number of steps the paths of `g` are at most `ownF dd k g` (`ownPathsK_card`): the root itself,
   or an application at an occurrence of a definition `p` in the frames of a path of `p` with
   positions of `posSet`. So `(ownPaths s R g).card ≤ ownFrames dd g` (`ownPaths_card`).
4. `givenRel_cover`: a nonempty prefix of the part of the path of a place below its innermost root
   `R` is a prefix of the part below `R` of a path of `ownPaths`, at most `bmax` shorter (the
   positions after an application). So `givenRelObjs Ps R` has at most
   `(1 + bmax) * Σ_g ownFrames dd g` keys (`givenRelObjs_card_own`), which is `GivenRelCount`
   (`givenRelCount_way`, in the form `UnivRun.robj_card` takes). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain Lemma.Link.QueryWorld

/-! ## Frames one binder out (LCN's `holdF_tail`, `frameW_tail` of RoomCountCntArg, mirrored here so
that this file does not import the CNT chain) -/

theorem holdF_tailO {C : Check} {i : Instance} {x : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} (h : HoldF C (.mk i (x :: bs) ow)) :
    HoldF C (.mk i bs ow) := by
  refine HoldF.mk h.instance' (fun b hb => h.bound b (List.mem_cons_of_mem _ hb)) ?_
  intro k b hk
  have := h.binds (k + 1) b (by simpa [Frame.bound] using hk)
  have e : outside (Frame.mk i (x :: bs) ow).instance (Frame.mk i (x :: bs) ow).bound
      (Frame.mk i (x :: bs) ow).owner (k + 1) = outside i bs ow k := rfl
  rw [e] at this
  exact this

theorem frameW_tailO {P : Program} {A : Annotations} {i : Instance} {x : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {Γ : Scope} {T : Ty} {n : Nat}
    {ns : List Nat} (h : FrameTyW P A (.mk i (x :: bs) ow) (Γ.push T) (n :: ns)) :
    FrameTyW P A (.mk i bs ow) Γ ns := by
  have := QueryDepthW.Rank.frameW_drop h 1
  simpa [Frame.instance, Frame.bound, Frame.owner, Scope.push] using this

/-! ## 1. The region occurrences with the evidence of their operands -/

section OccAl

/-- The frames of an occurrence per frame of its root: `len al + 1` per operand around it. -/
def prodLen (als : List Ann) : Nat := (als.map fun al => len al + 1).prod

/-- The occurrences of `occWF .. true` (expression, frames), each with the evidence of the operands
of the list operators around it, the nearest first. -/
noncomputable def occAl : Nat → Nat → List Ann → Expr → Ann → List (Expr × Nat × List Ann)
  | 0, _, _, _, _ => []
  | k + 1, F, als, e, a =>
    (e, F, als) ::
      match e.bodyOp?, e.parts, a.parts with
      | some _, [l, body], [al, ab] =>
        occAl k F als l al ++ occAl k (F * (len al + 1)) (al :: als) body ab
      | _, ps, qs => (ps.zip qs).flatMap fun p => occAl k F als p.1 p.2

theorem occWF_occAl (P : Program) (A : Annotations) (N : Nat) :
    ∀ (k d : Nat) (W C : Env) (xs : List Abs) (pr : Bool) (F : Nat) (als : List Ann) (e : Expr)
      (a : Ann), (occWF P A N true k d W C xs pr F e a).map (fun o => (o.e, o.F)) =
        (occAl k F als e a).map (fun x => (x.1, x.2.1)) := by
  intro k
  induction k with
  | zero => intro d W C xs pr F als e a; simp [occWF, occAl]
  | succ k ih =>
    intro d W C xs pr F als e a
    simp only [occWF, occAl, List.map_cons]
    congr 1
    generalize e.bodyOp? = o
    generalize e.parts = ps
    generalize a.parts = qs
    rcases o with _ | v <;> rcases ps with _ | ⟨l, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
      rcases qs with _ | ⟨al, _ | ⟨ab, _ | ⟨_, _⟩⟩⟩ <;>
      simp [List.map_flatMap, ih _ _ _ _ _ _ als]
    exact (ih d W C xs false _ als _ _).symm.trans (ih d W C xs false _ (_ :: als) _ _)

theorem occAl_none (k F : Nat) (als : List Ann) {e : Expr} (a : Ann) (hn : e.bodyOp? = none) :
    occAl (k + 1) F als e a =
      (e, F, als) :: (e.parts.zip a.parts).flatMap fun p => occAl k F als p.1 p.2 := by
  simp only [occAl]
  congr 1
  split
  · simp_all
  · rfl

theorem occAl_some (k F : Nat) (als : List Ann) {e l b : Expr} {a al ab : Ann}
    (hb : e.bodyOp? = some (l, b)) (ha : a.parts = [al, ab]) :
    occAl (k + 1) F als e a =
      (e, F, als) :: (occAl k F als l al ++ occAl k (F * (len al + 1)) (al :: als) b ab) := by
  simp only [occAl]
  congr 1
  have hp := Expr.parts_of_bodyOp hb
  split
  · simp_all
  · rename_i hn
    exact absurd ha (fun h => hn _ _ _ _ _ hb hp h)

/-- **The frames of an occurrence of `occAl`** are those of the root times `len al + 1` per
operand it adds. -/
theorem occAl_F : ∀ (k F : Nat) (als : List Ann) (e : Expr) (a : Ann),
    ∀ x ∈ occAl k F als e a, ∃ als', x.2.2 = als' ++ als ∧ x.2.1 = F * prodLen als' := by
  intro k
  induction k with
  | zero => intro F als e a x hx; simp [occAl] at hx
  | succ k ih =>
    intro F als e a x hx
    simp only [occAl] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[], by simp, by simp [prodLen]⟩
    · split at hx
      next val l body al ab hb hp ha =>
        rcases List.mem_append.mp hx with hx | hx
        · exact ih F als _ _ x hx
        · obtain ⟨als', h1, h2⟩ := ih _ _ _ _ x hx
          refine ⟨als' ++ [al], by rw [h1]; simp, ?_⟩
          rw [h2]
          simp only [prodLen, List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil]
          ring
      · obtain ⟨p, -, hx⟩ := List.mem_flatMap.mp hx
        exact ih F als _ _ x hx

/-- The occurrences of `occAl` of the roots of `d` with `F` frames each (`occD .. true`). -/
noncomputable def occAlD (P : Program) (A : Annotations) (d F : Nat) : List (Expr × Nat × List Ann) :=
  match P.definitions[d]? with
  | some D => (D.roots A d).flatMap fun r => occAl (SizeOf.sizeOf r.1 + 1) F [] r.1 r.2
  | none => []

theorem occD_occAlD (P : Program) (A : Annotations) (N d F : Nat) :
    (occD P A N true d F).map (fun o => (o.e, o.F)) =
      (occAlD P A d F).map (fun x => (x.1, x.2.1)) := by
  unfold occD occAlD
  cases P.definitions[d]? with
  | none => rfl
  | some D =>
    simp only [List.map_flatMap]
    exact List.flatMap_congr fun r _ => occWF_occAl P A N _ _ _ _ _ _ _ [] _ _

/-- The weight of an application of `g` at an occurrence: its frames. -/
def appW (g : Nat) (e : Expr) (F : Nat) : Nat :=
  match e with
  | .apply f _ _ => if f = g then F else 0
  | _ => 0

theorem ownStep_eq (P : Program) (A : Annotations) (N dd : Nat) (val : Nat → Nat) (g : Nat) :
    ownStep P A N dd val g = (if g = dd then 1 else 0) +
      ((List.range P.definitions.length).map fun p =>
        ((occAlD P A p (val p)).map fun x => appW g x.1 x.2.1).sum).sum := by
  unfold ownStep
  congr 1
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  have h : (occAlD P A p (val p)).map (fun x => appW g x.1 x.2.1) =
      ((occD P A N true p (val p)).map fun o => (o.e, o.F)).map (fun y => appW g y.1 y.2) := by
    rw [occD_occAlD]
    simp only [List.map_map]
    rfl
  rw [h, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
  rcases o with ⟨d, W, C, e, a, F, xs, pr⟩
  cases e <;> rfl

end OccAl

/-! ## The positions at an occurrence -/

section Pos

/-- The position lists with one position `≤ len al` per operand evidence `al`. -/
def posSet : List Ann → Finset (List Nat)
  | [] => {[]}
  | al :: als => ((Finset.range (len al + 1)) ×ˢ posSet als).image fun p => p.1 :: p.2

theorem card_posSet : ∀ als : List Ann, (posSet als).card ≤ prodLen als
  | [] => by simp [posSet, prodLen]
  | al :: als => by
    simp only [posSet]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    have := card_posSet als
    simp only [prodLen, List.map_cons, List.prod_cons] at this ⊢
    exact Nat.mul_le_mul_left _ this

theorem mem_posSet {ps : List Nat} {als : List Ann}
    (h : List.Forall₂ (fun j al => j ≤ len al) ps als) : ps ∈ posSet als := by
  induction h with
  | nil => simp [posSet]
  | @cons j al ps als hj _ ih =>
    simp only [posSet]
    exact Finset.mem_image.mpr ⟨(j, ps), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), ih⟩, rfl⟩

end Pos

/-! ## 2. A good place is an occurrence of `occAl` -/

section Occ

variable {w : World} {A : Annotations} {L : Limits}

theorem not_sizeOf_part {e p : Expr} (hp : p ∈ e.parts) : ¬ e.IsSizeOf := by
  intro hs
  cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp

/-- **An occurrence tied to a `Legit` frame, well typed, is an occurrence of `occAl` of a root of
its definition**, for every number of frames of the root, with the evidence of its operands, and the
positions of the frame are at most `len` of them. -/
theorem occR_occAl (H : TS.Hyp w A L) :
    ∀ {d : Nat} {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e : Expr} {a : Ann}, OccR w.ctx.prog A d Γ ns os oe ow e a →
      ¬ e.IsSizeOf → ∀ Φ : Frame, Φ.instance.definition = d → Φ.operators = oe →
      Φ.owner = ow → FrameTyW w.ctx.prog A Φ Γ ns → HoldF (Legit w) Φ →
      ∃ (D : Definition) (r : Expr × Ann), w.ctx.prog.definitions[d]? = some D ∧
        r ∈ D.roots A d ∧ ∃ (als : List Ann) (k : Nat), SizeOf.sizeOf e < k ∧
        (∀ (F : Nat) x, x ∈ occAl k (F * prodLen als) als e a →
          x ∈ occAl (SizeOf.sizeOf r.1 + 1) F [] r.1 r.2) ∧
        List.Forall₂ (fun j al => j ≤ len al) Φ.positions als := by
  intro d Γ ns os oe ow e a h
  induction h with
  | @member D m hD hm =>
    intro _ Φ hd hoe how hF hH
    have hb : Φ.bound = [] := by simpa [Frame.operators] using hoe
    refine ⟨D, (m.expr, A.member d m.label), hD, Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩),
      [], _, Nat.lt_succ_self _, fun F x hx => by simpa [prodLen] using hx, ?_⟩
    simp [Frame.positions, hb]
  | @size D t r hD ht hr =>
    intro _ Φ hd hoe how hF hH
    have hb : Φ.bound = [] := by simpa [Frame.operators] using hoe
    refine ⟨D, (r.size, A.size d t.measure r.name), hD,
      Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩),
      [], _, Nat.lt_succ_self _, fun F x hx => by simpa [prodLen] using hx, ?_⟩
    simp [Frame.positions, hb]
  | sizeOf => intro hs; exact absurd trivial hs
  | @part Γ ns os oe ow e p a pa ho hp hn hg ih =>
    intro _ Φ hd hoe how hF hH
    have hpe : p ∈ e.parts := (List.of_mem_zip hp).1
    obtain ⟨D, r, hD, hr, als, k, hk, hsub, hpos⟩ := ih (not_sizeOf_part hpe) Φ hd hoe how hF hH
    have hlt := Expr.sizeOf_lt_of_mem_parts hpe
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨D, r, hD, hr, als, k, by omega, fun F x hx => hsub F x ?_, hpos⟩
    rw [occAl_none k _ als a hn]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(p, pa), hp, hx⟩)
  | @operand Γ ns os oe ow e l b a al ab ho hb hp ih =>
    intro _ Φ hd hoe how hF hH
    have hl : l ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
    obtain ⟨D, r, hD, hr, als, k, hk, hsub, hpos⟩ := ih (not_sizeOf_part hl) Φ hd hoe how hF hH
    have hlt := Expr.sizeOf_lt_of_mem_parts hl
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨D, r, hD, hr, als, k, by omega, fun F x hx => hsub F x ?_, hpos⟩
    rw [occAl_some k _ als hb hp]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  | @body Γ ns os oe ow e l b a al ab El ho hb hp hT T₀ hty hrb ih =>
    intro _ Φ hd hoe how hF hH
    obtain ⟨i, bs, ow'⟩ := Φ
    change i.definition = d at hd
    change ow' = ow at how
    cases bs with
    | nil => simp [Frame.operators, Frame.bound] at hoe
    | cons x bs =>
      obtain ⟨⟨t, pos⟩, op⟩ := x
      simp only [Frame.operators, Frame.bound, List.map_cons, List.cons.injEq] at hoe
      obtain ⟨hop, hoe'⟩ := hoe
      subst op
      have hl : l ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
      have hbe : b ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
      have hF' := frameW_tailO hF
      have hH' := holdF_tailO hH
      obtain ⟨D, r, hD, hr, als, k, hk, hsub, hpos⟩ := ih (not_sizeOf_part hl) (.mk i bs ow') hd
        (by simpa [Frame.operators, Frame.bound] using hoe') how hF' hH'
      have hlt := Expr.sizeOf_lt_of_mem_parts hbe
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨D, r, hD, hr, al :: als, k, by omega, fun F x hx => hsub F x ?_, ?_⟩
      · rw [occAl_some k _ als hb hp]
        refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        have e1 : F * prodLen (al :: als) = F * prodLen als * (len al + 1) := by
          simp only [prodLen, List.map_cons, List.prod_cons]
          ring
        rw [e1] at hx
        exact hx
      · have hpos' : List.Forall₂ (fun j al => j ≤ len al) (Frame.mk i bs ow').positions als :=
          hpos
        refine List.Forall₂.cons ?_ hpos'
        have hbd := hH.binds 0 ((t, pos), e) (by simp [Frame.bound])
        have eo : outside (Frame.mk i (((t, pos), e) :: bs) ow').instance
            (Frame.mk i (((t, pos), e) :: bs) ow').bound (Frame.mk i (((t, pos), e) :: bs) ow').owner 0 =
            Frame.mk i bs ow' := rfl
        rw [eo] at hbd
        obtain ⟨l', b', hb', hc⟩ := hbd
        rw [hb] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        rcases hc with ⟨rfl, -⟩ | ⟨j', rfl, -, v, ts, hmo, hv, ht⟩
        · exact Nat.zero_le _
        · subst how
          have hocc : OccR w.ctx.prog A d Γ ns os (Frame.mk i bs ow').operators
              (Frame.mk i bs ow').owner l al := by
            rw [show (Frame.mk i bs ow').operators = oe by simpa [Frame.operators, Frame.bound] using hoe']
            exact OccR.operand ho hb hp
          have hlen := world_listLen_le_occ H (π := ⟨Frame.mk i bs ow', l⟩) hmo hv hocc hF'
            (Typed.not_sizeOf hT)
          have := (List.getElem?_eq_some_iff.mp ht).1
          unfold len
          show j' + 1 ≤ al.length + 1
          omega
  | @fallback Γ ns os oe ow l fb a pa f ho hp ih =>
    intro _ Φ hd hoe how hF hH
    obtain ⟨D, r, hD, hr, als, k, hk, hsub, hpos⟩ := ih (by simp [Expr.IsSizeOf]) Φ hd hoe how hF hH
    have hpe : f ∈ (Expr.given l fb).parts := by
      simpa [Expr.parts] using (List.of_mem_zip hp).1
    have hlt := Expr.sizeOf_lt_of_mem_parts hpe
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨D, r, hD, hr, als, k, by omega, fun F x hx => hsub F x ?_, hpos⟩
    rw [occAl_none k _ als a (by simp [Expr.bodyOp?])]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(f, pa), by simpa [Expr.parts] using hp, hx⟩)

/-- **An application at a good place of a `Legit` frame is an occurrence of `occAlD` of the
definition of its frame**, for every number of frames of the roots, with frames `F * prodLen als`,
and the positions of the frame in `posSet als`. -/
theorem good_occAlD (H : TS.Hyp w A L) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) (hL : HoldF (Legit w) Φ) (F : Nat) :
    Φ.instance.definition < w.ctx.prog.definitions.length ∧ ∃ als : List Ann,
      (Expr.apply f n args, F * prodLen als, als) ∈ occAlD w.ctx.prog A Φ.instance.definition F ∧
      Φ.positions ∈ posSet als := by
  cases hg with
  | mk ht _ =>
    obtain ⟨-, -, d, Γ, ns, os, a, hd, ho, hFT, -⟩ := ht
    obtain ⟨D, r, hD, hr, als, k, hk, hsub, hpos⟩ :=
      occR_occAl H ho (by simp [Expr.IsSizeOf]) Φ hd.symm rfl rfl hFT hL
    subst hd
    refine ⟨(List.getElem?_eq_some_iff.mp hD).1, als, ?_, mem_posSet hpos⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hx := hsub F (Expr.apply f n args, F * prodLen als, als) (by simp [occAl])
    unfold occAlD
    rw [hD]
    exact List.mem_flatMap.mpr ⟨r, hr, hx⟩

end Occ

/-! ## Unions over lists -/

section Union

/-- The union of the finsets `f x` over a list. -/
def listUnion {α β : Type} [DecidableEq β] (L : List α) (f : α → Finset β) : Finset β :=
  L.foldr (fun x acc => f x ∪ acc) ∅

theorem card_listUnion {α β : Type} [DecidableEq β] (L : List α) (f : α → Finset β) :
    (listUnion L f).card ≤ (L.map fun x => (f x).card).sum := by
  induction L with
  | nil => simp [listUnion]
  | cons x L ih =>
    simp only [listUnion, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem mem_listUnion {α β : Type} [DecidableEq β] {L : List α} {f : α → Finset β} {x : α}
    {y : β} (hx : x ∈ L) (hy : y ∈ f x) : y ∈ listUnion L f := by
  induction L with
  | nil => exact absurd hx List.not_mem_nil
  | cons z L ih =>
    simp only [listUnion, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Finset.mem_union_left _ hy
    · exact Finset.mem_union_right _ (ih hx)

end Union

/-! ## 3. The paths of the own region of a root -/

section Own

variable {w : World} {A : Annotations} {L : Limits}

/-- The instance `j` is in the region of the root `R` without the regions below it: `R` is the
innermost root on its path. -/
def InOwn (R : Key) (j : Instance) : Prop := R <+: j.path ∧ Innermost j.path R.length

/-- The steps of the chain of makers of `j` (`ancL`) longer than `b`. -/
noncomputable def chainLen (w : World) (A : Annotations) (b : Nat) (j : Instance) : Nat :=
  ((ancL w A j).filter fun x => decide (b < x.path.length)).length

/-- The paths of the instances of `g` on the way to the places `s` in the own region of `R`. -/
noncomputable def ownPaths (w : World) (A : Annotations) (s : Finset Place) (R : Key) (g : Nat) :
    Finset Key :=
  ((instS w A s g).filter fun j => InOwn R j).image Instance.path

/-- `ownPaths` with fewer than `k` steps of the chain inside the region. -/
noncomputable def ownPathsK (w : World) (A : Annotations) (s : Finset Place) (R : Key) (g k : Nat) :
    Finset Key :=
  ((instS w A s g).filter fun j => InOwn R j ∧ chainLen w A R.length j < k).image Instance.path

/-- The paths on the way to `i` are prefixes of its path. -/
theorem ancL_prefixO : ∀ (m : Nat) (i : Instance), i.path.length = m →
    ∀ x ∈ ancL w A i, x.path <+: i.path := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm x hx
  rw [ancL_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.prefix_refl _
    · have hsp := Classical.choose_spec h
      have hlt := appMadeL_lt hsp
      refine (ih _ (by rw [← hm]; exact hlt) _ rfl x hx).trans ?_
      obtain ⟨f, n, args, he, -⟩ := hsp
      have hp := congrArg Instance.path he
      rw [appInstW_path] at hp
      rw [hp, List.append_assoc]
      exact List.prefix_append _ _
  · rw [List.mem_singleton] at hx
    subst hx
    exact List.prefix_refl _

theorem ancL_cons {i : Instance} (h : ∃ Φ, AppMadeL w A i Φ) :
    ancL w A i = i :: ancL w A (Classical.choose h).instance := by
  rw [ancL_eq, dite_eq_left_of_eq_true (eq_true h)]

/-- A root-shaped key on a key, as a prefix, is a root of it. -/
theorem rootAt_of_prefix {R k : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0])
    (hp : R <+: k) : RootAt k R.length := by
  obtain ⟨q, l, rfl⟩ := hR
  obtain ⟨t, rfl⟩ := hp
  refine (rootAt_append (by simp)).mpr ⟨by simp, l, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    rw [List.getElem?_append_right (by omega)]
    simp
  · simp only [List.length_append, List.length_cons, List.length_nil]
    rw [List.getElem?_append_right (by omega)]
    simp

/-- **The cases of an instance of the own region of a root**: the root itself, a row at the
position `0` of the definition of a root of the world at `R`; or a longer path, whose maker (the
one `ancL` takes) is again in the own region. A row the request gives is below no root (its key has
no position `0`), so it is not in a region. -/
theorem own_cases (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {j : Instance} (hj : MadeL w A j)
    (ho : InOwn R j) :
    (j.path = R ∧ IsRoot w R j.definition) ∨
      (R.length < j.path.length ∧ ∃ h : ∃ Φ, AppMadeL w A j Φ,
        InOwn R (Classical.choose h).instance) := by
  have hroot : RootAt j.path R.length := rootAt_of_prefix hR ho.1
  have hRl : 2 ≤ R.length := by obtain ⟨q, l, rfl⟩ := hR; simp
  rcases madeL_cases hj with rfl | ⟨d, q, l, k, rfl, -, hk⟩ | h
  · have : R.length ≤ 0 := hroot.le_length
    omega
  · simp only [Instance.path, Instance.definition] at hroot ho ⊢
    rcases hk with ⟨rfl, hIs, -⟩ | ⟨n, hn, h1, -⟩
    · left
      have hr2 : RootAt (q ++ [Segment.label l, Segment.position 0])
          (q ++ [Segment.label l, Segment.position 0]).length :=
        rootAt_of_prefix ⟨q, l, rfl⟩ (List.prefix_refl _)
      have hle : (q ++ [Segment.label l, Segment.position 0]).length ≤ R.length := by
        rcases ho.2 with ⟨h0, -⟩ | ⟨-, hm⟩
        · omega
        · exact hm _ hr2
      have heq : R = q ++ [Segment.label l, Segment.position 0] :=
        List.IsPrefix.eq_of_length ho.1 (le_antisymm ho.1.length_le hle)
      subst heq
      exact ⟨rfl, hIs⟩
    · exfalso
      obtain ⟨-, l', hl', hp⟩ := hroot
      have hz' := hz _ (by rw [hn]; simp)
      by_cases hlt : R.length - 1 < (q ++ [Segment.label l]).length
      · have e : (q ++ [Segment.label l, Segment.position k]) = (q ++ [Segment.label l]) ++
            [Segment.position k] := by simp
        rw [e, List.getElem?_append_left hlt] at hp
        exact hz' (List.mem_of_getElem? hp)
      · have hlen := ho.1.length_le
        simp only [Instance.path, List.length_append, List.length_cons, List.length_nil] at hlt hlen
        have e : R.length - 1 = q.length + 1 := by omega
        rw [e] at hp
        simp at hp
        omega
  · right
    have hsp := Classical.choose_spec h
    obtain ⟨f, n, args, he, -⟩ := hsp
    have hjp : j.path = (Classical.choose h).instance.path ++ [.application n] ++
        (Classical.choose h).positions.map Segment.position := by
      have hp := congrArg Instance.path he
      rw [appInstW_path] at hp
      exact hp
    rw [hjp] at hroot
    obtain ⟨hle, hrX⟩ := rootAt_app hroot
    refine ⟨?_, h, ?_, ?_⟩
    · rw [hjp]; simp; omega
    · have h1 : R = j.path.take R.length := (List.prefix_iff_eq_take.mp ho.1)
      rw [h1, hjp, List.append_assoc, List.take_append_of_le_length hle]
      exact List.take_prefix _ _
    · refine Or.inr ⟨hrX, fun n' hn' => ?_⟩
      have hj' : RootAt j.path n' := by
        rw [hjp, List.append_assoc]
        exact (rootAt_append hn'.le_length).mpr hn'
      rcases ho.2 with ⟨h0, -⟩ | ⟨-, hm⟩
      · omega
      · exact hm _ hj'

/-- The maker of an instance of the own region is counted and in the regions. -/
theorem maker_cw {j : Instance} (h : ∃ Φ, AppMadeL w A j Φ) :
    MadeL w A (Classical.choose h).instance ∧ (RegionL w).inst (Classical.choose h).instance := by
  obtain ⟨-, -, -, -, -, hF, hi⟩ := Classical.choose_spec h
  exact ⟨hi, regionL_inst (regionF_lp hF).instance'⟩

/-- The chain inside the region of a longer instance is one step more than its maker's. -/
theorem chainLen_cons {b : Nat} {j : Instance} (h : ∃ Φ, AppMadeL w A j Φ)
    (hb : b < j.path.length) :
    chainLen w A b j = chainLen w A b (Classical.choose h).instance + 1 := by
  unfold chainLen
  rw [ancL_cons h, List.filter_cons_of_pos (by simpa using hb), List.length_cons]

/-- The root of a region has no step of the chain inside it. -/
theorem chainLen_root {j : Instance} : chainLen w A j.path.length j = 0 := by
  unfold chainLen
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  have := (ancL_prefixO _ j rfl x hx).length_le
  simp only [decide_eq_true_eq]
  omega

/-- **The chain inside the region is at most the definitions**: each step is an application, to a
definition of a smaller number. -/
theorem chain_dnum (E : Env w A L) (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {R : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0]) :
    ∀ (m : Nat) (j : Instance), j.path.length = m → MadeL w A j → (RegionL w).inst j →
      InOwn R j → chainLen w A R.length j + w.ctx.prog.dnum A j.definition ≤
        w.ctx.prog.definitions.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j hm hj hjr ho
  rcases own_cases hz hR hj ho with ⟨hp, -⟩ | ⟨hlt, h, ho'⟩
  · have := finC_dnum_le w.ctx.prog A j.definition
    rw [← hp, chainLen_root]
    omega
  · rw [chainLen_cons h hlt]
    have hsp := Classical.choose_spec h
    have hlt' := appMadeL_lt hsp
    obtain ⟨hm1, hm2⟩ := maker_cw h
    have ih' := ih _ (by rw [← hm]; exact hlt') _ rfl hm1 hm2 ho'
    obtain ⟨f, n, args, he, hg, -⟩ := hsp
    have happ := (good_applies L.rows hg).1
    have hdl := Program.dnum_lt E.scope happ
    have hdef : j.definition = f := by rw [he]; rfl
    rw [hdef]
    omega

/-- **The definition of an instance of the own region is one of the program.** -/
theorem own_def_lt (E : Env w A L) (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {R : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd)
    (hddl : dd < w.ctx.prog.definitions.length) {j : Instance} (hj : MadeL w A j)
    (ho : InOwn R j) : j.definition < w.ctx.prog.definitions.length := by
  rcases own_cases hz hR hj ho with ⟨-, hIs⟩ | ⟨-, h, -⟩
  · have := isRoot_site E hIs
    rw [hdd] at this
    cases this
    exact hddl
  · obtain ⟨f, n, args, he, hg, -⟩ := Classical.choose_spec h
    obtain ⟨a, ha, -, h2⟩ := (good_applies L.rows hg).1
    rw [he]
    exact h2 ▸ E.scope.2.1 a ha

end Own

/-! ## The count of the own region -/

section Count

variable {w : World} {A : Annotations} {L : Limits}

/-- The paths an occurrence `x` of an application of `g` makes from the paths `S` of the
definition it occurs in: a path of `S`, the application, and positions of `posSet`. -/
noncomputable def appPaths (g : Nat) (S : Finset Key) (x : Expr × Nat × List Ann) : Finset Key :=
  match x.1 with
  | .apply f n _ =>
    if f = g then (S ×ˢ posSet x.2.2).image
      (fun q => q.1 ++ [.application n] ++ q.2.map Segment.position) else ∅
  | _ => ∅

theorem card_appPaths (g : Nat) (S : Finset Key) (x : Expr × Nat × List Ann) (F0 : Nat)
    (hx : ∃ als', x.2.2 = als' ++ [] ∧ x.2.1 = F0 * prodLen als') (hS : S.card ≤ F0) :
    (appPaths g S x).card ≤ appW g x.1 x.2.1 := by
  obtain ⟨e, F, als⟩ := x
  obtain ⟨als', h1, h2⟩ := hx
  simp only [List.append_nil] at h1 h2
  subst h1
  by_cases happ : ∃ f n args, e = Expr.apply f n args
  · obtain ⟨f, n, args, rfl⟩ := happ
    simp only [appPaths, appW]
    split_ifs with hfg
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, h2]
      exact Nat.mul_le_mul hS (card_posSet _)
    · simp
  · have h0 : appPaths g S (e, F, als) = ∅ := by
      cases e <;> simp_all [appPaths]
    rw [h0]
    simp

theorem occAlD_F (P : Program) (A : Annotations) (d F : Nat) :
    ∀ x ∈ occAlD P A d F, ∃ als', x.2.2 = als' ++ [] ∧ x.2.1 = F * prodLen als' := by
  intro x hx
  unfold occAlD at hx
  cases hD : P.definitions[d]? with
  | none => rw [hD] at hx; simp at hx
  | some D =>
    rw [hD] at hx
    obtain ⟨r, -, hx⟩ := List.mem_flatMap.mp hx
    exact occAl_F _ _ _ _ _ x hx

/-- **The paths of the own region of `R` with fewer than `k` steps of the chain** are at most
`ownF dd k g` per definition `g`: the root itself (`dd`), or an application at an occurrence of a
definition `p` in the frames of a path of `p` with fewer steps, with positions of `posSet`. -/
theorem ownPathsK_card (E : Env w A L) (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) (N : Nat) :
    ∀ k g, (ownPathsK w A s R g k).card ≤ ownF w.ctx.prog A N dd k g := by
  intro k
  induction k with
  | zero =>
    intro g
    simp [ownPathsK]
  | succ k ih =>
    intro g
    have hstep : ownF w.ctx.prog A N dd (k + 1) g =
        ownStep w.ctx.prog A N dd (ownF w.ctx.prog A N dd k) g := rfl
    rw [hstep, ownStep_eq]
    let T0 : Finset Key := if g = dd then {R} else ∅
    let T : Finset Key := listUnion (List.range w.ctx.prog.definitions.length) fun p =>
      listUnion (occAlD w.ctx.prog A p (ownF w.ctx.prog A N dd k p))
        (appPaths g (ownPathsK w A s R p k))
    have hsub : ownPathsK w A s R g (k + 1) ⊆ T0 ∪ T := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hjs, ho, hc⟩ := Finset.mem_filter.mp hj
      have hjg : j.definition = g := (mem_instS.mp hjs).2
      obtain ⟨hjm, -⟩ := instS_cw hs hjs
      rcases own_cases hz hR hjm ho with ⟨hp, hIs⟩ | ⟨hlt, h, ho'⟩
      · have := isRoot_site E hIs
        rw [hdd] at this
        cases this
        refine Finset.mem_union_left _ ?_
        simp only [T0, ← hjg, ite_true, hp, Finset.mem_singleton]
      · refine Finset.mem_union_right _ ?_
        have hsp := Classical.choose_spec h
        obtain ⟨f, n, args, he, hg, hF, -⟩ := hsp
        obtain ⟨hpl, als, hx, hpos⟩ := good_occAlD E.hyp hg (legit_of_lp hF)
          (ownF w.ctx.prog A N dd k (Classical.choose h).instance.definition)
        refine mem_listUnion (List.mem_range.mpr hpl) (mem_listUnion hx ?_)
        have hfg : f = g := by rw [← hjg, he]; rfl
        have hmk : (Classical.choose h).instance.path ∈
            ownPathsK w A s R (Classical.choose h).instance.definition k := by
          refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨instS_maker hjs h, ho', ?_⟩, rfl⟩
          have := chainLen_cons h hlt
          omega
        simp only [appPaths, hfg, ite_true]
        refine Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hmk, hpos⟩, ?_⟩
        have hp := congrArg Instance.path he
        rw [appInstW_path] at hp
        exact hp.symm
    have h0 : T0.card ≤ if g = dd then 1 else 0 := by
      by_cases hg : g = dd <;> simp [T0, hg]
    have h1 : T.card ≤ ((List.range w.ctx.prog.definitions.length).map fun p =>
        ((occAlD w.ctx.prog A p (ownF w.ctx.prog A N dd k p)).map fun x =>
          appW g x.1 x.2.1).sum).sum := by
      refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun p _ => ?_)
      refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun x hx => ?_)
      exact card_appPaths g _ x _ (occAlD_F _ _ _ _ x hx) (ih p)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h0 h1))

/-- **Region G14 of the own region, on paths**: the paths of the instances of `g` on the way to
the places `s` whose innermost root is `R` (a root of the definition `dd`) are at most
`ownFrames dd g`. -/
theorem ownPaths_card (E : Env w A L) (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) (N : Nat) (g : Nat) :
    (ownPaths w A s R g).card ≤ ownFrames w.ctx.prog A N dd g := by
  have hsub : ownPaths w A s R g ⊆ ownPathsK w A s R g (w.ctx.prog.definitions.length + 1) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hjs, ho⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjm, hjr⟩ := instS_cw hs hjs
    have := chain_dnum E hz hR _ j rfl hjm hjr ho
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjs, ho, by omega⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (ownPathsK_card E hz hs hR hdd N _ g)

end Count

/-! ## 4. The keys below a root at the places, `GivenRelCount` -/

section GivenRel

variable {w : World} {A : Annotations} {L : Limits}

/-- **A nonempty key below `R` on the path of an instance of the own region is on the path of an
instance on its way, of the own region, at most `bmax` parts shorter**: the positions after the
application that made that instance. -/
theorem own_prefix (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) :
    ∀ (m : Nat) (j : Instance), j.path.length = m → MadeL w A j → (RegionL w).inst j →
      InOwn R j → ∀ k : Key, k ≠ [] → R ++ k <+: j.path →
      ∃ x ∈ ancL w A j, InOwn R x ∧ R ++ k <+: x.path ∧
        x.path.length ≤ (R ++ k).length + bmax w.ctx.prog A L.rows := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j hm hj hjr ho k hk hpre
  rcases own_cases hz hR hj ho with ⟨hp, -⟩ | ⟨hlt, h, ho'⟩
  · exfalso
    have := hpre.length_le
    rw [hp, List.length_append] at this
    have : k.length = 0 := by omega
    exact hk (List.length_eq_zero_iff.mp this)
  · have hsp := Classical.choose_spec h
    have hlt' := appMadeL_lt hsp
    obtain ⟨hm1, hm2⟩ := maker_cw h
    obtain ⟨f, n, args, he, hg, -⟩ := hsp
    have hb := (good_applies L.rows hg).2
    have hjp : j.path = (Classical.choose h).instance.path ++ [.application n] ++
        (Classical.choose h).positions.map Segment.position := by
      have hp := congrArg Instance.path he
      rw [appInstW_path] at hp
      exact hp
    have hpl : (Classical.choose h).positions.length = (Classical.choose h).bound.length := by
      simp [Frame.positions]
    by_cases hle : (R ++ k).length ≤ (Classical.choose h).instance.path.length
    · have hX : (Classical.choose h).instance.path <+: j.path := by
        rw [hjp, List.append_assoc]
        exact List.prefix_append _ _
      have hpre' := List.prefix_of_prefix_length_le hpre hX hle
      obtain ⟨x, hx, hxo, hxp, hxl⟩ :=
        ih _ (by rw [← hm]; exact hlt') _ rfl hm1 hm2 ho' k hk hpre'
      refine ⟨x, ?_, hxo, hxp, hxl⟩
      rw [ancL_cons h]
      exact List.mem_cons_of_mem _ hx
    · refine ⟨j, self_mem_ancL j, ho, hpre, ?_⟩
      have hjl : j.path.length = (Classical.choose h).instance.path.length + 1 +
          (Classical.choose h).positions.length := by
        rw [hjp]; simp; omega
      omega

theorem of_mem_inits_tail {k l : Key} (h : k ∈ l.inits.tail) : k <+: l ∧ k ≠ [] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.inits_cons, List.tail_cons, List.mem_map] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨u, hu⟩ := (List.mem_inits _ _).mp ht
    exact ⟨⟨u, by rw [← hu]; rfl⟩, List.cons_ne_nil _ _⟩

/-- **The keys below the root `R` at the places `Ps`** are at most `1 + bmax` per path of the own
region of `R`, so at most `(1 + bmax) * ownSum dd`. -/
theorem givenRelObjs_card_own (E : Env w A L)
    (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) {Ps : Finset Place}
    (hPs : ∀ π ∈ Ps, HoldF (CW w A) π.frame) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd)
    (hddl : dd < w.ctx.prog.definitions.length) :
    (givenRelObjs Ps R).card ≤
      (1 + bmax w.ctx.prog A L.rows) * ownSum w.ctx.prog A L.rows dd := by
  let B := bmax w.ctx.prog A L.rows
  let C : Finset RoomLedger.SObj := listUnion (List.range w.ctx.prog.definitions.length) fun g =>
    ((ownPaths w A Ps R g) ×ˢ Finset.range (1 + B)).image fun q =>
      RoomLedger.SObj.key ((q.1.drop R.length).take (q.1.length - R.length - q.2))
  have hsub : givenRelObjs Ps R ⊆ C := by
    intro o ho
    unfold givenRelObjs at ho
    obtain ⟨σ, hσ, ho⟩ := Finset.mem_biUnion.mp ho
    obtain ⟨hσP, hRσ, hin⟩ := Finset.mem_filter.mp hσ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    obtain ⟨hkp, hkne⟩ := of_mem_inits_tail hk
    have hF := hPs σ hσP
    have hm := madeL_of_cw hF
    have hr := regionL_inst (regionF_cw hF).instance'
    have hoσ : InOwn R σ.frame.instance := ⟨hRσ, hin⟩
    have hpre : R ++ k <+: σ.frame.instance.path := by
      obtain ⟨t, ht⟩ := hRσ
      have e1 : (Place.path σ).drop R.length = t := by
        rw [← ht]; simp
      rw [e1] at hkp
      show R ++ k <+: Place.path σ
      rw [← ht]
      exact List.prefix_append_right_inj R |>.mpr hkp
    obtain ⟨x, hx, hxo, hxp, hxl⟩ := own_prefix (L := L) hz hR _ _ rfl hm hr hoσ k hkne hpre
    have hxs : x ∈ instS w A Ps x.definition := mem_instS.mpr ⟨⟨σ, hσP, hx⟩, rfl⟩
    have hxm := (instS_cw hPs hxs).1
    have hxd := own_def_lt E hz hR hdd hddl hxm hxo
    refine mem_listUnion (List.mem_range.mpr hxd) (Finset.mem_image.mpr
      ⟨(x.path, x.path.length - (R ++ k).length), Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hxo⟩, rfl⟩,
          Finset.mem_range.mpr (by simp only [B]; omega)⟩, ?_⟩)
    obtain ⟨t, ht⟩ := hxp
    have hl := congrArg List.length ht
    simp only [List.length_append] at hl ⊢
    have e2 : x.path.length - R.length - (x.path.length - (R.length + k.length)) = k.length := by
      omega
    rw [e2, ← ht]
    simp
  have hC : C.card ≤ ((List.range w.ctx.prog.definitions.length).map fun g =>
      ownFrames w.ctx.prog A L.rows dd g * (1 + B)).sum := by
    refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun g _ => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ (ownPaths_card E hz hPs hR hdd L.rows g)
  refine (Finset.card_le_card hsub).trans (hC.trans (le_of_eq ?_))
  unfold ownSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [B]
  ring

/-- **`GivenRelCount` (rp-run-11's premise of the third sum of `Hglob`)**, in the form
`UnivRun.robj_card` takes: the roots `X` on the way (`RootsWay`), sited and within the rows, and
places `Ps` in frames of `CW` (the places of the table of `query`: `ids_cw_widening`), in a world
whose request has no position `0` (`req_noZero`). -/
theorem givenRelCount_way (E : Env w A L)
    (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) {Ps : Finset Place}
    (hPs : ∀ π ∈ Ps, HoldF (CW w A) π.frame) {r : Key → Option ReqVal} {ch : Key → Key}
    {X : Finset Key} (hX : RootsWay w A r ch X) (hs : ∀ R ∈ X, Sited w R)
    (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) : GivenRelCount w A L Ps X := by
  intro R hR dd hdd
  obtain ⟨κ, l, rfl, -⟩ := hX R hR
  obtain ⟨dd', hdd', hlt, -⟩ := sited_root_len E (hs _ hR) ⟨κ, l, rfl⟩ (hrows _ hR)
  rw [hdd] at hdd'
  cases hdd'
  exact givenRelObjs_card_own E hz hPs ⟨κ, l, rfl⟩ hdd hlt

/-- **`GivenRelCount` for the universe of `query`**: its places are exactly those of the table
(`placesE`), each in a frame of `CW` (`ids_cw_widening`), and the request has no position `0`
(`req_noZero`). -/
theorem givenRelCount_widening {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key}
    {rec : Place → ARec → Prop} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {P : Program} {N : Nat}
    (h : PlaceCounts .query (c.widening A L) ch e.place rec P A N) {r : Key → Option ReqVal}
    {ch' : Key → Key} {X : Finset Key} (hX : RootsWay (c.widening A L) A r ch' X)
    (hs : ∀ R ∈ X, Sited (c.widening A L) R) (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows) :
    GivenRelCount (c.widening A L) A L (placesE (places_fit .query (c.widening A L) ch e.place rec h))
      X :=
  givenRelCount_way (env_widening hS) (fun k hk => req_noZero hS k hk)
    (fun π hπ => (ids_cw_widening hS hT he hch hrep ((mem_placesE (π := π) _).mp hπ)).2) hX hs hrows

end GivenRel

end Lemma.Link.RoomCount
