module
public import Proofs.Query.RoomCountCntMustSplitSelected

/-! Locating the operand counts pushed by the source of a binder at the exact
occurrence of its use, including binders selected by a different world. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Demand
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank
  Lemma.Link.QueryTop Lemma.Link.QueryWorld CntS RoomQ

variable {w : World} {A : Annotations} {L : Limits} {lf : Frame → Frame} {N : Nat}

/-- The two counts at each binder slot of the current occurrence were pushed
by the same ancestor occurrence. This holds of every original frame that
lifts into the node, including a frame with no accepting binding witness. -/
def BinderSources (w : World) (A : Annotations) (N : Nat) (lf : Frame → Frame)
    (S : Finset Frame) (W C : Room.Env) (J : Finset Frame → Occ → Prop := PosInv w A lf) : Prop :=
  ∀ (i : Instance) bs ow, lf (.mk i bs ow) ∈ S → ∀ k t j op, bs[k]? = some ((t, j), op) →
    ∃ (o : Occ) (sf : Finset Frame) (l b : Expr) (al ab : Ann), o.e = op ∧ op.bodyOp? = some (l, b) ∧
      o.a.parts = [al, ab] ∧ lf (outside i bs ow k) ∈ sf ∧ J sf o ∧
      W.ops[k]? = some (cnt w.ctx.prog A N o.W l al) ∧
      C.ops[k]? = some (cntB w.ctx.prog A N true o.C l al)

/-- The new head is charged at this operator. All older slots are inherited
from the actual preimage of its parent. -/
theorem BinderSources.push {J : Finset Frame → Occ → Prop} (M : Memo) (hL : LiftOK lf)
    {S : Finset Frame} {o : Occ} {l b : Expr} {al ab : Ann}
    (h : BinderSources w A N lf S o.W o.C J) (hp : J S o)
    (hop : o.e.bodyOp? = some (l, b)) (ha : o.a.parts = [al, ab]) :
    BinderSources w A N lf (bodyFrames M o.e l S)
      (o.W.push (cnt w.ctx.prog A N o.W l al)) (o.C.push (cntB w.ctx.prog A N true o.C l al)) J := by
  intro i bs ow hx k t j op hk
  obtain ⟨parent, hparent, n, u, he⟩ := mem_bodyFrames hx
  obtain ⟨ip, bp, owner, pos, hf, hl⟩ := hL.cons he
  cases hf
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    exact ⟨o, S, l, b, al, ab, rfl, hop, ha, hl ▸ hparent, hp, rfl, rfl⟩
  | succ k =>
    obtain ⟨src, sf, l', b', al', ab', he', hb', ha', hm, hp', hw, hc⟩ :=
      h _ _ _ (hl ▸ hparent) k t j op hk
    exact ⟨src, sf, l', b', al', ab', he', hb', ha', hm, hp', hw, hc⟩

/-- Pushing the position invariant preserves the original slot statement. -/
theorem binderSources_body (M : Memo) (hL : LiftOK lf)
    {S : Finset Frame} {o : Occ} {l b : Expr} {al ab : Ann}
    (h : BinderSources w A N lf S o.W o.C) (hp : PosInv w A lf S o)
    (hop : o.e.bodyOp? = some (l, b)) (ha : o.a.parts = [al, ab]) :
    BinderSources w A N lf (bodyFrames M o.e l S)
      (o.W.push (cnt w.ctx.prog A N o.W l al)) (o.C.push (cntB w.ctx.prog A N true o.C l al)) :=
  BinderSources.push M hL h hp hop ha

/-- Member reads in either environment of a root or of an enclosing operator
use the planner's full member count. -/
def MemberTables (P : Program) (A : Annotations) (N : Nat) (E : Room.Env) : Prop :=
  E.low = member P A N ∧ E.row = member P A N

/-- On the same zipped roots used by the must stack charge, recover the
ancestor for any binder from its original frame and exact position. -/
theorem rootNodes_binderSourceTables (F : FamWorld w A L)
    (hN : ∀ k n, w.ctx.req k = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    (M : Memo) (hL : LiftOK lf) {d : Nat} {D : Definition} (hD : w.ctx.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {I : Finset Instance} (hi : ∀ i ∈ I, i.definition = d) :
    ∀ x ∈ (rootNodes M I (w.ctx.prog.framesOf A N d) ro).zip (rootOccs w.ctx.prog A N d ro),
      BinderSources w A N lf x.1.2.2.2.2 x.2.W x.2.C (fun S o =>
        PosInv w A lf S o ∧ MemberTables w.ctx.prog A N o.W ∧ MemberTables w.ctx.prog A N o.C) := by
  let source := fun S (o : Occ) => PosInv w A lf S o ∧
    MemberTables w.ctx.prog A N o.W ∧ MemberTables w.ctx.prog A N o.C
  let J := fun S (o : Occ) => source S o ∧ BinderSources w A N lf S o.W o.C source
  have root := posInv_root F N hN hR hL hD hro hi (w.ctx.prog.framesOf A N d)
  have hr : BinderSources w A N lf (rootFrames I ro.1)
      (rootEnv w.ctx.prog A N d) (rootEnv w.ctx.prog A N d) source := by
    intro i bs ow hm k t j op hk
    obtain ⟨i', _, he⟩ := Finset.mem_image.mp hm
    cases hL.nil he.symm
    simp at hk
  have gathered := occS_invariant (P := w.ctx.prog) (M := M) (A := A) (N := N) false J
    (fun h hm hn => ⟨⟨posInv_part F.hyp h.1.1 hm hn, h.1.2⟩, h.2⟩)
    (fun h hb ha => ⟨⟨posInv_operand h.1.1 hb ha, h.1.2⟩, h.2⟩)
    (fun {S d W C e a f xs pr l b al ab f' xs' pr'} h hb ha =>
      ⟨⟨posInv_body F N hN M hL h.1.1 hb ha, h.1.2⟩,
        BinderSources.push (J := source) (o := ⟨d, W, C, e, a, f, xs, pr⟩) M hL h.2 h.1 hb ha⟩)
    (sizeOf ro.2.1 + 1) (rootFrames I ro.1) (w.ctx.prog.framesOf A N d)
    false ro.2.2 ro.2.1 d (rootEnv w.ctx.prog A N d) (rootEnv w.ctx.prog A N d) [] false
    (w.ctx.prog.framesOf A N d) ⟨⟨root, ⟨rfl, rfl⟩, rfl, rfl⟩, hr⟩
  intro x hx
  exact (forall₂_mem_zip gathered x hx).2.2.2

/-- The positional invariant at all the sources of a paired node. -/
theorem rootNodes_binderSources (F : FamWorld w A L)
    (hN : ∀ k n, w.ctx.req k = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    (M : Memo) (hL : LiftOK lf) {d : Nat} {D : Definition} (hD : w.ctx.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {I : Finset Instance} (hi : ∀ i ∈ I, i.definition = d) :
    ∀ x ∈ (rootNodes M I (w.ctx.prog.framesOf A N d) ro).zip (rootOccs w.ctx.prog A N d ro),
      BinderSources w A N lf x.1.2.2.2.2 x.2.W x.2.C := by
  intro x hx i bs ow hf k t j op hk
  obtain ⟨o, sf, l, b, al, ab, ho, hb, ha, hp, info, counts⟩ :=
    rootNodes_binderSourceTables F hN hR M hL hD hro hi x hx i bs ow hf k t j op hk
  exact ⟨o, sf, l, b, al, ab, ho, hb, ha, hp, info.1, counts⟩

/-- Read the two pushed slot counts at a binder projection. The world used
to type the source can differ from the world used for the lift. -/
theorem BinderSources.projection {J : Finset Frame → Occ → Prop} {S : Finset Frame} {x : Occ}
    (routes : BinderSources w A N lf S x.W x.C J)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j lab : Nat} {op : Expr} {t : Thunk} {ds : Finset Nat} {ty : Ty}
    (hf : lf (.mk i bs ow) ∈ S) (hk : bs[k]? = some ((t, j), op))
    (hpr : x.e = .project (.binder k) lab ds ty) :
    ∃ (o : Occ) (sf : Finset Frame) (l body : Expr) (al ab : Ann),
      o.e = op ∧ op.bodyOp? = some (l, body) ∧ o.a.parts = [al, ab] ∧
      lf (outside i bs ow k) ∈ sf ∧ J sf o ∧
      (x.kidC w.ctx.prog A N 0).v = 1 + (cntB w.ctx.prog A N true o.C l al).ee ∧
      (x.kidW w.ctx.prog A N 0).v = 1 + (cnt w.ctx.prog A N o.W l al).ei := by
  obtain ⟨o, sf, l, body, al, ab, ho, hb, ha, hp, pos, hw, hc⟩ := routes i bs ow hf k t j op hk
  refine ⟨o, sf, l, body, al, ab, ho, hb, ha, hp, pos, ?_, ?_⟩
  · rw [Occ.kidC, hpr]
    change 1 + (x.C.ops.getD k Cnt.zero).ee = _
    rw [List.getD_eq_getElem?_getD, hc]
    rfl
  · rw [Occ.kidW, hpr]
    change 1 + (x.W.ops.getD k Cnt.zero).ei = _
    rw [List.getD_eq_getElem?_getD, hw]
    rfl

/-- The receiving projection's two value counts in terms of the list at the
binding occurrence. The operand slot, the annotation, and the original frame
are fixed by this run even when more operators intervene. -/
theorem mdc_projection_binder_source {c : Ctx} {es : List Entry} {e : Entry} {Tf : List Key}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hR : MRun c A L e Tf) (b : Bool) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j lab : Nat} {op : Expr} {t : Thunk} {ds : Finset Nat} {ty : Ty}
    (hk : bs[k]? = some ((t, j), op)) :
    let w := c.accepting A L
    let s := MDcT hS hT he Tf
    let Φ := outside i bs ow k
    let pr := Expr.project (.binder k) lab ds ty
    let π : Place := ⟨.mk i bs ow, pr⟩
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb w (c.widening A L) A b s d)
      (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
      x.2.e = pr → π ∈ atNode w (s.filter fun ρ =>
        decide (Fam0 w (c.widening A L) A ρ.frame.instance) = b) x.1.2.2.2.2 x.1.1 →
      ∃ (o : Occ) (sf : Finset Frame) (l body : Expr) (al ab : Ann),
        o.e = op ∧ op.bodyOp? = some (l, body) ∧ o.a.parts = [al, ab] ∧
        liftFM w Φ ∈ sf ∧ PosInv w A (liftFM w) sf o ∧
        (x.2.kidC c.prog A L.rows 0).v = 1 + (cntB c.prog A L.rows true o.C l al).ee ∧
        (x.2.kidW c.prog A L.rows 0).v = 1 + (cnt c.prog A L.rows o.W l al).ei ∧
        (LegitBind w Φ op t j ∨ SelectedEntry es Φ op t j) := by
  intro w s Φ pr π x hx hpr hπ
  obtain ⟨hs, _, hframe⟩ := Finset.mem_filter.mp hπ
  have hrun := (Finset.mem_filter.mp hs).1
  have hn : ∀ key n, w.ctx.req key = some (.rows n) → n ≤ L.rows := fun _ _ h => by cases h
  have routes := rootNodes_binderSources (famW_accepting hS) hn (le_refl _) (MfM c A L)
    (liftOK_liftFM w) hD hro (instSMb_defn (w := w) (w' := c.widening A L) (A := A) b s d) x hx
  obtain ⟨o, sf, l, body, al, ab, ho, hb, ha, hf, hp, hc, hw⟩ :=
    BinderSources.projection (x := x.2) routes hframe hk hpr
  refine ⟨o, sf, l, body, al, ab, ho, hb, ha, hf, hp, hc, hw, ?_⟩
  have H := mdc_selected_binds hS hT he hR (π := π) hrun
  cases H with
  | mk _ _ hb => exact hb k _ hk

/-- The selected identity-map body over a filtered literal at any binder slot of
the paired projection. The operand of the operator that made the binding is
charged once here, including when the same producer feeds other projections. -/
theorem mdc_filtered_projection {c : Ctx} {es : List Entry} {e : Entry} {Tf : List Key}
    (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (hR : MRun c A L e Tf)
    (b : Bool) {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j lab : Nat} {op body item cond : Expr} {Ψ : Frame} {xs : List Expr} {et : Elem}
    {ds : Finset Nat} {ty : Ty} (hk : bs[k]? = some ((.pending item Ψ, j), op)) :
    let w := c.accepting A L
    let s := MDcT hS hT he Tf
    let Φ := outside i bs ow k
    let src := Expr.map (.filter (.list xs et) cond) (.binder 0)
    let pr := Expr.project (.binder k) lab ds ty
    let π : Place := ⟨.mk i bs ow, pr⟩
    op.bodyOp? = some (src, body) → HoldF (LegitA w A) Φ →
      ¬ LegitBind w Φ op (.pending item Ψ) j →
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb w (c.widening A L) A b s d)
      (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
      x.2.e = pr → π ∈ atNode w (s.filter fun ρ =>
        decide (Fam0 w (c.widening A L) A ρ.frame.instance) = b) x.1.2.2.2.2 x.1.1 →
        (Concrete π.frame → QueryMust.nd w π ≤ (x.2.kidC c.prog A L.rows 0).v) ∧
        QueryMust.nd w π ≤ (x.2.kidW c.prog A L.rows 0).v := by
  intro w s Φ src pr π hop legit foreign x hx hpr hπ
  obtain ⟨o, sf, l, b', al, ab, ho, hb, ha, hf, pos, hc, hw, hs⟩ :=
    mdc_projection_binder_source hS hT he hR b hD hro hk x hx hpr hπ
  rw [hop] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have sel := hs.resolve_left foreign
  obtain ⟨hj, hg, t, n, hitem, hΨ, _, ht⟩ := sel.map_input hS hT hop
  have good := (mdc_frames hS hT he hR π (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).1).1
  have outer := OutcomeSib.goodF_outside good.inv.2 k
  obtain ⟨hd, Γ, ns, os, hocc, hty, hW, hC⟩ := pos _ hf Φ rfl outer legit (goodP_instTyW good)
  rw [ho] at hocc
  have So : Site w A Φ os op o.a := ⟨⟨Γ, ns, hd ▸ hocc, hty⟩, outer, legit⟩
  have site := site_operand So hop ha
  have hn : ∀ key n, w.ctx.req key = some (.rows n) → n ≤ L.rows := fun _ _ h => by cases h
  have charge (mode : Bool) (E : Room.Env) (env : ∀ X, EnvOK w A E Φ os X True)
      (cm : mode = true → Concrete Φ) :=
    selected_identity_bound (famW_accepting hS) (famW_widening hS) (n := n) hn site env cm hg ht
  have hsub := positive_binder (w := w) (i := i) (ow := ow) hk hj
  rw [hitem, hΨ] at hsub
  constructor
  · intro hcon
    rw [hc]
    have base : Concrete Φ := fun v hv => hcon v (List.mem_of_mem_drop hv)
    exact nd_of_operand (π := π) rfl ((charge true o.C (hC base) (fun _ => base)).1.mono hsub
      (Nat.le_add_left _ 1))
  · rw [hw]
    exact nd_of_operand (π := π) rfl ((charge false o.W hW (fun h => by cases h)).2.mono hsub
      (Nat.le_add_left _ 1))

end Lemma.Link.RoomCount.MustSplit
