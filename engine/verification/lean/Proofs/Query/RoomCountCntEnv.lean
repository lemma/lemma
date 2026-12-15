module
public import Proofs.Query.RoomCountCntSite

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 10: **what an environment bounds**
(`EnvOK`), and the body of a list operator (`site_body`, `envOK_push`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-- The frame outside the binder `k` of a frame. -/
def outF (Φ : Frame) (k : Nat) : Frame := outside Φ.instance Φ.bound Φ.owner k

/-- The rank and layer `r` of an operand are not above `X`. -/
def NotAboveP (r : Nat × Nat) (X : Ann) : Prop := r.1 < X.rank ∨ (r.1 = X.rank ∧ r.2 ≤ X.layer)

/-- **What an environment bounds** in the frame `Φ` whose operators have operands of the ranks and
layers `os`, below the ceiling `X`: the operands not above `X`, the members below `X`, the members of a
lower rank, the rows of a rank not above `X`, and, when `ga` (the expression counted may be a
`given`), the arguments of a member not above `X`. -/
structure EnvOK (w : World) (A : Annotations) (E : Env) (Φ : Frame) (os : List (Nat × Nat))
    (X : Ann) (ga : Prop) : Prop where
  d : E.d = Φ.instance.definition
  ops : ∀ k t pos op l b, Φ.bound[k]? = some ((t, pos), op) → op.bodyOp? = some (l, b) →
    (∀ r, os[k]? = some r → NotAboveP r X) → CntOK w ⟨outF Φ k, l⟩ (E.ops.getD k Cnt.zero)
  nm : ∀ l D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (A.member Φ.instance.definition l).Below X →
    CntOK w ⟨Φ.instance.frame l, m.expr⟩ (E.low Φ.instance.definition l)
  low : ∀ j l D m, GoodI w A j → InstTyW w.ctx.prog A j → HoldI (LegitA w A) j →
    w.ctx.prog.definitions[j.definition]? = some D → D.member l = some m →
    (A.member j.definition l).rank < X.rank → CntOK w ⟨j.frame l, m.expr⟩ (E.low j.definition l)
  row : ∀ j l D m, RowOfW w.ctx.prog Φ j → GoodI w A j → InstTyW w.ctx.prog A j →
    HoldI (LegitA w A) j →
    w.ctx.prog.definitions[j.definition]? = some D → D.member l = some m →
    (A.member j.definition l).rank ≤ X.rank → CntOK w ⟨j.frame l, m.expr⟩ (E.row j.definition l)
  arg : ga → ∀ l x Ψ, Φ.instance.argument l = some (.pending x Ψ) →
    (A.member Φ.instance.definition l).rank ≤ X.rank → CntOK w ⟨Ψ, x⟩ (E.arg Φ.instance.definition l)

theorem rowOfW_extend {P : Program} {Φ : Frame} {op : Expr} {t : Thunk} {pos : Nat} {j : Instance} :
    RowOfW P (Φ.extend op t pos) j ↔ RowOfW P Φ j := by
  simp [RowOfW, Frame.extend, Frame.instance]

/-- **The environment of a body**: the operand of the list operator pushed, in the frame of an
element, with the rank and layer `r₀` of the operand; its count bounds the operand when `r₀` is not
above the ceiling. -/
theorem envOK_push {E : Env} {Φ : Frame} {os : List (Nat × Nat)} {X : Ann} {ga : Prop}
    (hE : EnvOK w A E Φ os X ga) {e l b : Expr} (hb : e.bodyOp? = some (l, b)) {c : Cnt}
    {r₀ : Nat × Nat} (hc : NotAboveP r₀ X → CntOK w ⟨Φ, l⟩ c) (t : Thunk) (pos : Nat) :
    EnvOK w A (E.push c) (Φ.extend e t pos) (r₀ :: os) X ga := by
  rcases Φ with ⟨i, bs, ow⟩
  refine ⟨hE.d, ?_, hE.nm, hE.low, fun j l D m hr => hE.row j l D m (rowOfW_extend.mp hr),
    hE.arg⟩
  intro k t' pos' op l' b' hk hb' hg
  cases k with
  | zero =>
    simp only [Frame.extend, Frame.bound, Frame.instance, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    rw [hb] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    simp only [Env.push, List.getD_cons_zero]
    exact hc (hg r₀ rfl)
  | succ k =>
    simp only [Frame.extend, Frame.bound, Frame.instance, List.getElem?_cons_succ] at hk
    have h := hE.ops k t' pos' op l' b' hk hb' (fun r hr => hg r (by simpa using hr))
    simp only [Env.push, List.getD_cons_succ]
    have hout : outF (Frame.extend (.mk i bs ow) e t pos) (k + 1) = outF (.mk i bs ow) k := by
      simp [outF, outside, Frame.extend, Frame.bound, Frame.instance, Frame.owner]
    rw [hout]
    exact h

/-- **The body of a list operator** at the frame of an element the world binds is a site. -/
theorem site_body_check {K : Check} (check : WorldCheck w A K) (F : FamWorld w A L) {Φ : Frame} {ops : List (Nat × Nat)} {e l b : Expr}
    {a al ab : Ann} (S : Site w A Φ ops e a K) (hb : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab])
    {t : Thunk} {pos : Nat} (hbf : BodyFrame w Φ l t pos) (hgb : GoodP w A ⟨Φ.extend e t pos, b⟩) :
    Site w A (Φ.extend e t pos) ((al.rank, al.layer) :: ops) b ab K := by
  have H := F.hyp
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  have hr := hocc.ranked H.setup.planned.haccepted.hranked
  obtain ⟨-, -, E, T₀, hT, hty, hrb⟩ := hr.body_inv hb hp
  have hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ Φ.instance.definition Γ ns a := ⟨hocc.toOcc, hF⟩
  have hgl := (ranked_operand H (S.good (by
    cases e <;> simp_all [Expr.bodyOp?, Expr.IsSizeOf])) (l := l) (Or.inl (by simp [hb]))).1
  have hF' : FrameTyW w.ctx.prog A (Φ.extend e t pos) (Γ.push (.elem E)) (0 :: ns) := by
    rcases hbf with ⟨rfl, rfl, -⟩ | ⟨j, v, ts, rfl, -, hl, hv, hj⟩
    · exact TS.frameW_extend_zero 0 hF (TS.operand_thunk H hP hb hT _ rfl) (TS.elem_wf H hP hT)
    · have hPl : PlaceTyW w.ctx.prog A ⟨Φ, l⟩ Φ.instance.definition Γ ns al :=
        ⟨(OccR.operand hocc hb hp).toOcc, hF⟩
      have hvt := TS.mayOut_ok H hl v rfl (TS.not_rigid_of_asList hv) _ Γ ns al hPl _ hT
      have ht := (TS.valTyW_elems hvt hv).2 t (List.mem_of_getElem? hj)
      exact TS.frameW_extend_pos hF ht (TS.elem_wf H hP hT) (by omega)
  have hocc' : OccR w.ctx.prog A (Φ.extend e t pos).instance.definition (Γ.push (.elem E)) (0 :: ns)
      ((al.rank, al.layer) :: ops) (Φ.extend e t pos).operators (Φ.extend e t pos).owner b ab := by
    have h1 : (Φ.extend e t pos).operators = e :: Φ.operators := by
      simp [Frame.extend, Frame.operators, Frame.bound]
    have h2 : (Φ.extend e t pos).owner = Φ.owner := by simp [Frame.extend, Frame.owner]
    have h3 : (Φ.extend e t pos).instance = Φ.instance := by simp [Frame.extend, Frame.instance]
    rw [h1, h2, h3]
    exact OccR.body hocc hb hp hT hty hrb
  have hHt : HoldT K t := by
    rcases hbf with ⟨-, rfl, -⟩ | ⟨j, v, ts, -, -, hl, hv, hj⟩
    · exact HoldT.pending S.lg
    · exact HoldV.asList_inv (hold_mayOut check F.ranked hl hgl S.lg) hv _
        (List.mem_of_getElem? hj)
  refine ⟨⟨_, _, hocc', hF'⟩, hgb.inv.2, HoldF.extend S.lg hHt ?_⟩
  rcases hbf with h | ⟨j, v, ts, hpos, hch, hl, hv, hj⟩
  · obtain ⟨rfl, rfl, present⟩ := h
    exact check.pend hb present S.lg
  · subst pos
    exact check.list hgl S.lg hch hl hv hj e b hb

theorem site_body (F : FamWorld w A L) {Φ : Frame} {ops : List (Nat × Nat)} {e l b : Expr}
    {a al ab : Ann} (S : Site w A Φ ops e a) (hb : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab])
    {t : Thunk} {pos : Nat} (hbf : BodyFrame w Φ l t pos) (hgb : GoodP w A ⟨Φ.extend e t pos, b⟩) :
    Site w A (Φ.extend e t pos) ((al.rank, al.layer) :: ops) b ab :=
  site_body_check worldCheck_legitA F S hb hp hbf hgb

end Lemma.Link.RoomCount.CntS
