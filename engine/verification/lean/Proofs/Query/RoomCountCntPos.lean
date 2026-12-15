module
public import Proofs.Query.RoomCountCntOccW
public import Proofs.BoundNodes
public import Proofs.QueryRoomCount
public import Proofs.QueryRankStatic
public import Proofs.Query.RoomCountMustLift
public import Proofs.Query.RoomCountCntNodes

/-! Layer 9 of the room (route B), CNT: **the occurrence at the position of a node** (`occS_pos`).

`occW_chain` gives, for a place tied to its frame, some entry of `occW` with its expression and
evidence whose environments bound what it reads. A node of the bound (`Expr.occS`) and the planner's
occurrence at the same index (`occWF`) are at one position of a root; the same expression and
evidence can be at several positions with other environments. A place lifted into a node must be
counted against the occurrence at that position.

`occS_pos` walks the nodes and the occurrences of a root together (as `occS_occWF`) and keeps, for
every frame `Ψ` that lifts into a frame of the node and is good and legit (`PosInv`): an occurrence
tied to `Ψ` along that position (`OccR`, built step by step: `part`, `fallback`, `operand`, and
`body` with the element type of the ranked program, `Ranked.body_inv`), `Ψ` typed for its scope, and
the environments `W` and `C` of the occurrence bound what `Ψ` binds (`EnvOK`, as in `occW_chain`).
A frame of the body of a node is the frame of the operator extended by one binder
(`bodyFrames`); its preimage is a preimage of the operator's frame extended by a legit binder (the
list itself at `0`, an element of a list that does not change at `j + 1`), so it is typed as in
`body_framesTyW` but for any memo. At the root a preimage of `Frame.mk i [] ow` is that frame.

So the counts of the occurrence at the position bound every place lifted into the node
(`cntOK_pos`), and so do the counts of its parts (`cntOK_pos_kid`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold Lemma.Ir.BoundProof

variable {w : World} {A : Annotations} {L : Limits} {lf : Frame → Frame}

/-! ## The invariant -/

/-- **What a frame `Ψ` has at the occurrence `o` of a node it lifts into**: an occurrence along the
position of `o` tied to it, its scope typing `Ψ`, and the environments of `o` bounding what it
binds. -/
def PosOK (w : World) (A : Annotations) (o : Occ) (Ψ : Frame) : Prop :=
  Ψ.instance.definition = o.d ∧
  ∃ (Γ : Scope) (ns : List Nat) (os : List (Nat × Nat)),
    OccR w.ctx.prog A o.d Γ ns os Ψ.operators Ψ.owner o.e o.a ∧ FrameTyW w.ctx.prog A Ψ Γ ns ∧
    (∀ X, EnvOK w A o.W Ψ os X True) ∧ (Concrete Ψ → ∀ X, EnvOK w A o.C Ψ os X True)

/-- **Every good, legit frame with a typed instance that lifts into a frame of `S` has `PosOK` at
`o`.** -/
def PosInv (w : World) (A : Annotations) (lf : Frame → Frame) (S : Finset Frame) (o : Occ) :
    Prop :=
  ∀ Φ ∈ S, ∀ Ψ : Frame, lf Ψ = Φ → GoodF w A Ψ → HoldF (LegitA w A) Ψ →
    InstTyW w.ctx.prog A Ψ.instance → PosOK w A o Ψ

/-- A node and the planner's occurrence at its position. -/
def NodePos (w : World) (A : Annotations) (lf : Frame → Frame)
    (n : Expr × Nat × Bool × Ann × Finset Frame) (o : Occ) : Prop :=
  n.1 = o.e ∧ n.2.2.2.1 = o.a ∧ PosInv w A lf n.2.2.2.2 o

/-- **A lift of frames that peels binder by binder**: a frame that lifts to one with no binders
has none, and a frame that lifts to an extended frame is a frame with the same thunk and operator
at its head whose tail lifts to the frame extended. `liftF` (`query`) and `liftFM` (`must`) are. -/
structure LiftOK (lf : Frame → Frame) : Prop where
  nil : ∀ {Ψ : Frame} {i : Instance} {ow : Option Nat}, lf Ψ = .mk i [] ow → Ψ = .mk i [] ow
  cons : ∀ {Ψ Φ' : Frame} {op : Expr} {t : Thunk} {j : Nat}, lf Ψ = Φ'.extend op t j →
    ∃ (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) (k0 : Nat),
      Ψ = .mk i (((t, k0), op) :: bs) ow ∧ lf (.mk i bs ow) = Φ'

theorem liftOK_liftF : LiftOK liftF where
  nil {Ψ i ow} h := by
    obtain ⟨i0, bs, ow0⟩ := Ψ
    simp only [liftF, Frame.mk.injEq, List.map_eq_nil_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  cons {Ψ Φ' op t j} h := by
    obtain ⟨i, bs, ow⟩ := Ψ
    cases bs with
    | nil => simp [liftF, Frame.extend] at h
    | cons b0 bs =>
      obtain ⟨⟨t0, k0⟩, op0⟩ := b0
      obtain ⟨i', bs', ow'⟩ := Φ'
      simp only [liftF, Frame.extend, Frame.instance, Frame.bound, Frame.owner, List.map_cons, liftB,
        Frame.mk.injEq, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, ⟨⟨⟨h2, -⟩, h3⟩, hbs⟩, h4⟩ := h
      subst h2 h3 h1 h4 hbs
      exact ⟨i, bs, ow, k0, rfl, rfl⟩

theorem liftOK_liftFM (w : World) : LiftOK (liftFM w) where
  nil {Ψ i ow} h := by
    obtain ⟨i0, bs, ow0⟩ := Ψ
    cases bs with
    | nil =>
      simp only [liftFM, shiftF, shiftBs, liftF, List.map_nil, Frame.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rfl
    | cons b0 bs =>
      obtain ⟨⟨t0, k0⟩, op0⟩ := b0
      simp [liftFM, shiftF, shiftBs, liftF] at h
  cons {Ψ Φ' op t j} h := by
    obtain ⟨i, bs, ow⟩ := Ψ
    cases bs with
    | nil => simp [liftFM, shiftF, shiftBs, liftF, Frame.extend] at h
    | cons b0 bs =>
      obtain ⟨⟨t0, k0⟩, op0⟩ := b0
      obtain ⟨i', bs', ow'⟩ := Φ'
      simp only [liftFM, shiftF, shiftBs, liftF, Frame.extend, Frame.instance, Frame.bound,
        Frame.owner, List.map_cons, liftB, Frame.mk.injEq, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, ⟨⟨⟨h2, -⟩, h3⟩, hbs⟩, h4⟩ := h
      subst h2 h3 h1 h4 hbs
      exact ⟨i, bs, ow, k0, rfl, rfl⟩

/-! ## Steps -/

/-- The evidence of an occurrence with `PosOK` has the shape of its parts. -/
theorem posOK_length (H : TS.Hyp w A L) {o : Occ} {Ψ : Frame} (h : PosOK w A o Ψ) :
    o.a.parts.length = o.e.parts.length := by
  obtain ⟨-, Γ, ns, os, hocc, -⟩ := h
  exact (hocc.ranked H.setup.planned.haccepted.hranked).length_eq

/-- **A part that holds no binder**: the same frames and environments. -/
theorem posInv_part (H : TS.Hyp w A L) {S : Finset Frame} {d : Nat} {W C : Env} {e p : Expr}
    {a pa : Ann} {F F' : Nat} {xs xs' : List Abs} {pr pr' : Bool}
    (h : PosInv w A lf S ⟨d, W, C, e, a, F, xs, pr⟩) (hp : (p, pa) ∈ e.parts.zip a.parts)
    (hn : e.bodyOp? = none ∨ ¬ ∃ al ab, a.parts = [al, ab]) :
    PosInv w A lf S ⟨d, W, C, p, pa, F', xs', pr'⟩ := by
  intro Φ hΦ Ψ hl hG hH hI
  have hok := h Φ hΦ Ψ hl hG hH hI
  have hlen : a.parts.length = e.parts.length := posOK_length H hok
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, hC⟩ := hok
  have hn' : e.bodyOp? = none := by
    rcases hn with hn | hn
    · exact hn
    · cases hb : e.bodyOp? with
      | none => rfl
      | some x =>
        exfalso
        obtain ⟨l, b⟩ := x
        apply hn
        have hl2 : a.parts.length = 2 := by rw [hlen, Expr.parts_of_bodyOp hb]; rfl
        obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hl2
        exact ⟨x, y, hxy⟩
  refine ⟨hd, Γ, ns, os, ?_, hF, hW, hC⟩
  by_cases hg : e.IsGiven
  · obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = Expr.given l fb := by
      cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hg (by simp [Expr.IsGiven])
    exact OccR.fallback hocc (by simpa [Expr.parts] using hp)
  · exact OccR.part hocc hp hn' hg

/-- **The list operand of an operator**: the same frames and environments. -/
theorem posInv_operand {S : Finset Frame} {d : Nat} {W C : Env} {e l b : Expr} {a al ab : Ann}
    {F F' : Nat} {xs xs' : List Abs} {pr pr' : Bool}
    (h : PosInv w A lf S ⟨d, W, C, e, a, F, xs, pr⟩) (hb : e.bodyOp? = some (l, b))
    (hp : a.parts = [al, ab]) : PosInv w A lf S ⟨d, W, C, l, al, F', xs', pr'⟩ := by
  intro Φ hΦ Ψ hl hG hH hI
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, hC⟩ := h Φ hΦ Ψ hl hG hH hI
  exact ⟨hd, Γ, ns, os, OccR.operand hocc hb hp, hF, hW, hC⟩

/-- A frame of the body of a node is the frame of the operator extended by one binder. -/
theorem mem_bodyFrames {M : Memo} {op l : Expr} {S : Finset Frame} {Φ'' : Frame}
    (h : Φ'' ∈ bodyFrames M op l S) : ∃ Φ' ∈ S, ∃ j t, Φ'' = Φ'.extend op t (j + 1) := by
  unfold bodyFrames at h
  obtain ⟨Φ', hΦ'S, hΦ''⟩ := Finset.mem_biUnion.mp h
  refine ⟨Φ', hΦ'S, ?_⟩
  cases hM : M ⟨Φ', l⟩ with
  | none => rw [hM] at hΦ''; simp at hΦ''
  | some o =>
    rw [hM] at hΦ''
    cases o with
    | violation => simp at hΦ''
    | val v =>
      simp only at hΦ''
      cases hva : v.asList? with
      | none => rw [hva] at hΦ''; simp at hΦ''
      | some ts =>
        rw [hva] at hΦ''
        simp only [List.mem_toFinset] at hΦ''
        obtain ⟨i, -, rfl⟩ := List.mem_mapIdx.mp hΦ''
        exact ⟨i, _, rfl⟩

/-- **The body of an operator**: a preimage of a frame of the body is a preimage of a frame of the
operator extended by a legit binder; the occurrence is the body's, the scope gets the element type
of the ranked program, and the environments the counts of the operand. -/
theorem posInv_body (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (M : Memo) (hL : LiftOK lf)
    {S : Finset Frame} {d : Nat} {W C : Env} {e l b : Expr} {a al ab : Ann} {Fs F' : Nat} {xs xs' : List Abs}
    {pr pr' : Bool} (h : PosInv w A lf S ⟨d, W, C, e, a, Fs, xs, pr⟩) (hb : e.bodyOp? = some (l, b))
    (hp : a.parts = [al, ab]) :
    PosInv w A lf (bodyFrames M e l S)
      ⟨d, W.push (cnt w.ctx.prog A N W l al), C.push (cntB w.ctx.prog A N true C l al), b, ab, F',
        xs', pr'⟩ := by
  have H := F.hyp
  intro Φ'' hΦ'' Ψ hlift hG hH hI
  obtain ⟨Φ', hΦ'S, j, t, rfl⟩ := mem_bodyFrames hΦ''
  obtain ⟨i, bs, ow, k0, rfl, hl0⟩ := hL.cons hlift
  have hG0 : GoodF w A (.mk i bs ow) := goodF_cons hG
  have hH0 : HoldF (LegitA w A) (.mk i bs ow) := holdF_tail hH
  obtain ⟨hd, Γ, ns, os, hocc, hF0, hW, hC⟩ :=
    h _ hΦ'S (.mk i bs ow) hl0 hG0 hH0 hI
  obtain ⟨-, -, E, T₀, hT, hty, hrb⟩ :=
    (hocc.ranked H.setup.planned.haccepted.hranked).body_inv hb hp
  have hP : PlaceTyW w.ctx.prog A ⟨.mk i bs ow, e⟩ d Γ ns a := ⟨hocc.toOcc, hF0⟩
  have hol : OccR w.ctx.prog A d Γ ns os (Frame.mk i bs ow).operators (Frame.mk i bs ow).owner
      l al := OccR.operand hocc hb hp
  have Sl : Site w A (.mk i bs ow) os l al := ⟨⟨Γ, ns, hd ▸ hol, hF0⟩, hG0, hH0⟩
  have hin : Inner w.ctx.prog A (Frame.mk i bs ow).instance.definition l al := by
    rw [hd]
    exact occR_part_inner hocc (by rw [Expr.parts_of_bodyOp hb, hp]; simp)
  have heq : (Frame.mk i (((t, k0), e) :: bs) ow) = (Frame.mk i bs ow).extend e t k0 := rfl
  refine ⟨hd, Γ.push (.elem E), 0 :: ns, (al.rank, al.layer) :: os, ?_, ?_, ?_, ?_⟩
  · exact OccR.body hocc hb hp hT hty hrb
  · have hw := TS.elem_wf H hP hT
    obtain ⟨l', b', hb', hcase⟩ := holdF_headC (C := LegitA w A) hH
    simp only at hb'
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨j', rfl, hnc, v, ts, hmo, hv, ht⟩
    · exact TS.frameW_extend_zero (Φ := Frame.mk i bs ow) (op := e) 0 hF0
        (TS.operand_thunk H hP hb hT _ rfl) hw
    · have hgl : GoodP w A ⟨.mk i bs ow, l⟩ :=
        Sl.good (fun hs => by
          obtain ⟨m, u, hmu⟩ : ∃ m u, l = Expr.sizeOf m u := by
            cases l <;> first | exact ⟨_, _, rfl⟩ | exact absurd hs (by simp [Expr.IsSizeOf])
          exact (OccR.operand_not_sizeOf H.setup hocc hb).1 m u hmu)
      have hnp : ¬ MayBePresent w ⟨.mk i bs ow, l⟩ := fun hm => hnc ((F.fix _ hgl).2 hm)
      have hval := TS.pinned_typed H _ hgl v hmo hnp d Γ ns al ⟨hol.toOcc, hF0⟩ _ hT
      have hel := (TS.valTyW_elems hval hv).2 _ (List.mem_of_getElem? ht)
      exact TS.frameW_extend_pos (Φ := Frame.mk i bs ow) (op := e) hF0 hel hw
        (Nat.succ_ne_zero _)
  · intro X
    rw [heq]
    refine envOK_push (hW X) hb (r₀ := (al.rank, al.layer)) (fun _ => ?_) t k0
    exact cnt_struct F N hN _ l al W _ os al True (Nat.lt_succ_self _) Sl (notAbove_refl _)
      (hW al) (Or.inr hin)
  · intro hcon X
    have ⟨_, hcon'⟩ := concrete_tail hcon
    rw [heq]
    refine envOK_push (hC hcon' X) hb (r₀ := (al.rank, al.layer)) (fun _ => ?_) t k0
    exact cnt_structC F N hN _ true l al C _ os al True (Nat.lt_succ_self _) Sl
      (notAbove_refl _) (hC hcon' al) (Or.inr hin) fun _ => hcon'

/-- **The root**: a preimage of `Frame.mk i [] ow` is that frame, tied to the root, with the root
environment. -/
theorem posInv_root (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    (hL : LiftOK lf)
    {d : Nat} {D : Definition} (hD : w.ctx.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d) {I : Finset Instance}
    (hdefn : ∀ i ∈ I, i.definition = d) (Fs : Nat) :
    PosInv w A lf (rootFrames I ro.1)
      ⟨d, rootEnv w.ctx.prog A N d, rootEnv w.ctx.prog A N d, ro.2.1, ro.2.2, Fs, [], false⟩ := by
  intro Φ hΦ Ψ hlift hG hH hI
  obtain ⟨i0, hi, rfl⟩ := Finset.mem_image.mp hΦ
  obtain rfl := hL.nil hlift
  have hd : i0.definition = d := hdefn i0 hi
  have hF : FrameTyW w.ctx.prog A (Frame.mk i0 [] ro.1) ⟨d, []⟩ [] := by
    have := TS.frameW_of (i := i0) hI ro.1
    rw [hd] at this
    exact this
  have hocc : OccR w.ctx.prog A d ⟨d, []⟩ [] [] [] ro.1 ro.2.1 ro.2.2 := by
    rcases mem_rootsOf.mp hro with ⟨m, hm, rfl⟩ | ⟨t, ht, r, hr, rfl⟩
    · exact OccR.member hD hm
    · exact OccR.size hD ht hr
  exact ⟨hd, ⟨d, []⟩, [], [], hocc, hF,
    fun X => envOK_root F N hN hR d (Frame.mk i0 [] ro.1) hd rfl hG hH hF X,
    fun _ X => envOK_root F N hN hR d (Frame.mk i0 [] ro.1) hd rfl hG hH hF X⟩

/-! ## The nodes and the occurrences, position by position -/

/-- Paired induction over the bound's nodes and the planner occurrences. The two
ordinary child steps retain the frame set. Only the body extends the frames
and pushes the counts of that occurrence's operand. -/
theorem occS_invariant {P : Program} {A : Annotations} {N : Nat} {M : Memo} (reg : Bool)
    (J : Finset Frame → Occ → Prop)
    (part : ∀ {S d W C e a F xs pr p pa F' xs' pr'},
      J S ⟨d, W, C, e, a, F, xs, pr⟩ → (p, pa) ∈ e.parts.zip a.parts →
      (e.bodyOp? = none ∨ ¬ ∃ al ab, a.parts = [al, ab]) → J S ⟨d, W, C, p, pa, F', xs', pr'⟩)
    (operand : ∀ {S d W C e a F xs pr l b al ab F' xs' pr'},
      J S ⟨d, W, C, e, a, F, xs, pr⟩ → e.bodyOp? = some (l, b) → a.parts = [al, ab] →
      J S ⟨d, W, C, l, al, F', xs', pr'⟩)
    (body : ∀ {S d W C e a F xs pr l b al ab F' xs' pr'},
      J S ⟨d, W, C, e, a, F, xs, pr⟩ → e.bodyOp? = some (l, b) → a.parts = [al, ab] →
      J (bodyFrames M e l S) ⟨d, W.push (cnt P A N W l al), C.push (cntB P A N true C l al),
        b, ab, F', xs', pr'⟩) :
    ∀ (k : Nat) (S : Finset Frame) (Fs : Nat) (b : Bool) (a : Ann) (e : Expr) (d : Nat)
      (W C : Env) (xs : List Abs) (pr : Bool) (F' : Nat),
      J S ⟨d, W, C, e, a, F', xs, pr⟩ →
      List.Forall₂ (fun (n : Expr × Nat × Bool × Ann × Finset Frame) (o : Occ) =>
        n.1 = o.e ∧ n.2.2.2.1 = o.a ∧ J n.2.2.2.2 o) (Expr.occS M k S Fs b a e)
        (occWF P A N reg k d W C xs pr F' e a) := by
  intro k
  induction k with
  | zero => intro S Fs b a e d W C xs pr F' _; simp [Expr.occS, occWF]
  | succ k ih =>
    intro S Fs b a e d W C xs pr F' h
    have key : ∀ (pr' : Bool) (ps : List Expr) (qs : List Ann), e.parts = ps → a.parts = qs →
        (e.bodyOp? = none ∨ ¬ ∃ al ab, a.parts = [al, ab]) →
        List.Forall₂ (fun (n : Expr × Nat × Bool × Ann × Finset Frame) (o : Occ) =>
          n.1 = o.e ∧ n.2.2.2.1 = o.a ∧ J n.2.2.2.2 o)
          (((ps.zip qs).map fun p => (p.1, p.2, Fs, b, S)).flatMap fun c =>
            Expr.occS M k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1)
          ((ps.zip qs).flatMap fun p => occWF P A N reg k d W C xs pr' F' p.1 p.2) := by
      intro pr' ps qs hps hqs hn
      rw [List.flatMap_map]
      exact forall₂_flatMap_same _ _ _ fun p hp => ih S Fs b p.2 p.1 d W C xs pr' F'
        (part h (by rw [hps, hqs]; exact hp) hn)
    simp only [Expr.occS, occWF]
    refine List.Forall₂.cons ⟨rfl, rfl, h⟩ ?_
    unfold Expr.kids
    cases hbo : e.bodyOp? with
    | none => exact key _ _ _ rfl rfl (Or.inl hbo)
    | some x =>
      obtain ⟨l0, b0⟩ := x
      have hpe := Expr.parts_of_bodyOp hbo
      simp only
      by_cases hm : ∃ al ab, a.parts = [al, ab]
      · obtain ⟨al, ab, ha⟩ := hm
        rw [hpe, ha]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.rel_append (ih S Fs b al l0 d W C xs false F' (operand h hbo ha))
          (ih _ _ true ab b0 d _ _ _ _ _ (body h hbo ha))
      · rw [hpe]
        rcases ha : a.parts with _ | ⟨al, _ | ⟨ab, _ | ⟨x, y⟩⟩⟩
        · exact key _ _ _ hpe ha (Or.inr hm)
        · exact key _ _ _ hpe ha (Or.inr hm)
        · exact absurd ⟨al, ab, ha⟩ hm
        · exact key _ _ _ hpe ha (Or.inr hm)

/-- **The nodes of the bound and the planner's occurrences, index by index, with `PosInv`**: as
`occS_occWF`, for any memo and with regions or not. -/
theorem occS_pos (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (reg : Bool) (M : Memo)
    (hL : LiftOK lf) :
    ∀ (k : Nat) (S : Finset Frame) (Fs : Nat) (b : Bool) (a : Ann) (e : Expr) (d : Nat)
      (W C : Env) (xs : List Abs) (pr : Bool) (F' : Nat),
      PosInv w A lf S ⟨d, W, C, e, a, F', xs, pr⟩ →
      List.Forall₂ (NodePos w A lf) (Expr.occS M k S Fs b a e)
        (occWF w.ctx.prog A N reg k d W C xs pr F' e a) :=
  occS_invariant reg (PosInv w A lf) (fun h => posInv_part F.hyp h)
    (fun h => posInv_operand h) (fun h => posInv_body F N hN M hL h)

/-- **The nodes of a root and the planner's occurrences of the root, with `PosInv`.** -/
theorem rootNodes_pos (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    (reg : Bool) (M : Memo) (hL : LiftOK lf) {d : Nat} {D : Definition}
    (hD : w.ctx.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d) {I : Finset Instance} (hdefn : ∀ i ∈ I, i.definition = d)
    (F0 F' : Nat) :
    List.Forall₂ (NodePos w A lf) (rootNodes M I F0 ro)
      (occWF w.ctx.prog A N reg (SizeOf.sizeOf ro.2.1 + 1) d (rootEnv w.ctx.prog A N d)
        (rootEnv w.ctx.prog A N d) [] false F' ro.2.1 ro.2.2) :=
  occS_pos F N hN reg M hL _ _ _ _ _ _ d _ _ _ _ _ (posInv_root F N hN hR hL hD hro hdefn F')

theorem forall₂_mem_zip {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ x ∈ l₁.zip l₂, R x.1 x.2 := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact ih x hx

/-! ## The counts of the occurrence at the position -/

/-- **The counts of the occurrence at the position of a node bound every place lifted into it**:
a good place whose frame is legit and lifts into a frame of the node, at the occurrence paired with
the node, has its abstract count, and its concrete count at a concrete frame. -/
theorem cntOK_pos (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    {n : Expr × Nat × Bool × Ann × Finset Frame} {o : Occ} (hx : NodePos w A lf n o)
    {Φ : Frame} (hΦ : Φ ∈ n.2.2.2.2) {π : Place} (hl : lf π.frame = Φ) (he : π.expr = n.1) (hg : GoodP w A π)
    (hH : HoldF (LegitA w A) π.frame) (hs : ¬ π.expr.IsSizeOf) :
    CntOK w π (cnt w.ctx.prog A N o.W o.e o.a) ∧
      (Concrete π.frame → CntOK w π (cntB w.ctx.prog A N true o.C o.e o.a)) := by
  obtain ⟨he', ha, hP⟩ := hx
  have hex : π.expr = o.e := he.trans he'
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, hC⟩ :=
    hP Φ hΦ π.frame hl hg.inv.2 hH (RoomCount.goodP_instTyW hg)
  have S : Site w A π.frame os o.e o.a := ⟨⟨Γ, ns, hd ▸ hocc, hF⟩, hg.inv.2, hH⟩
  obtain ⟨Φ0, x⟩ := π
  simp only at hex
  subst hex
  exact ⟨cnt_struct F N hN _ _ o.a o.W Φ0 os o.a True (Nat.lt_succ_self _) S (notAbove_refl _)
      (hW o.a) (Or.inl trivial),
    fun hcon => cnt_structC F N hN _ true _ o.a o.C Φ0 os o.a True (Nat.lt_succ_self _) S
      (notAbove_refl _) (hC hcon o.a) (Or.inl trivial) fun _ => hcon⟩

end Lemma.Link.RoomCount.CntS
