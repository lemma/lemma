module
public import Proofs.Query.RoomCountCntMustSplitBinders
public import Proofs.Room.Q5Node

/-! Charges for the selected item at its source occurrence. Both modes use
the environment and annotations of that occurrence. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room CntS RoomQ

/-- A literal's concrete element allowance is a maximum over items. Its
abstract allowance sums the items. Both include the count at this index. -/
theorem literal_item_le (P : Program) (A : Annotations) (N : Nat) (mode : Bool)
    (E : Room.Env) (es : List Expr) (ty : Elem) (a : Ann) {i : Nat} {x : Expr}
    (hi : es[i]? = some x) :
    let item := cntB P A N mode E x (a.parts.getD i default)
    let source := cntB P A N mode E (.list es ty) a
    item.v ≤ source.ee ∧ item.v ≤ source.ei := by
  dsimp only
  rw [cntB_unfold P A N mode E (.list es ty)]
  let K := kidB P A N mode E (.list es ty) a
  have hm : (K i).v ∈ (List.range es.length).map (fun n => (K n).v) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, rfl⟩
  have he : K i = cntB P A N mode E x (a.parts.getD i default) := by
    simp [K, kidB, partB, Expr.parts, hi]
  rw [← he]
  exact ⟨CntS.le_foldr_max hm, List.le_sum_of_mem hm⟩

/-- For a captured map body use its operand's count in the pushed environment.
The single body count fits either element allowance, including at a zero
binder where the planner uses the abstract body count. -/
theorem map_body_le (P : Program) (A : Annotations) (N : Nat) (mode : Bool)
    (E : Room.Env) (l b : Expr) (a : Ann) (zero : Bool) :
    let operand := cntB P A N mode E l (a.parts.getD 0 default)
    let body := cntB P A N (if zero then false else mode) (E.push operand) b (a.parts.getD 1 default)
    let source := cntB P A N mode E (.map l b) a
    body.v ≤ source.ee ∧ body.v ≤ source.ei := by
  dsimp only
  rw [cntB_unfold P A N mode E (.map l b)]
  cases mode <;> cases zero <;>
    simp [cntNode, kidB, partB, Expr.parts, len, Nat.add_mul]

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.FrameHold

/-- Count a selected literal item at its precise index, in the accepting world
of the force. The enclosing operator need not select this item in that world. -/
theorem literal_pending_at_source {w : World} {A : Annotations} {L : Limits}
    (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k j ix : Nat}
    {x op : Expr} {Ψ : Frame} (hk : bs[k]? = some ((.pending x Ψ, j), op)) (hp : j ≠ 0)
    {lf : Frame → Frame} {n : Expr × Nat × Bool × Ann × Finset Frame} {o : Occ}
    (hn : NodePos w A lf n o) (hf : lf Ψ ∈ n.2.2.2.2) {es : List Expr} {ty : Elem}
    (he : o.e = .list es ty) (hi : es[ix]? = some x)
    (hg : GoodP w A ⟨Ψ, .list es ty⟩) (hl : HoldF (LegitA w A) Ψ) :
    AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) (cnt w.ctx.prog A N o.W o.e o.a).ei ∧
      (Concrete Ψ → AtMost (InstS w ⟨.mk i bs ow, .binder k⟩)
        (cntB w.ctx.prog A N true o.C o.e o.a).ee) := by
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, hC⟩ :=
    hn.2.2 _ hf _ rfl hg.inv.2 hl (goodP_instTyW hg)
  rw [he] at hocc ⊢
  let S : Site w A Ψ os (.list es ty) o.a := ⟨⟨Γ, ns, hd ▸ hocc, hF⟩, hg.inv.2, hl⟩
  let pa := o.a.parts.getD ix default
  have item : Site w A Ψ os x pa :=
    site_part S rfl id (part_mem F.hyp S (i := ix) (by exact hi))
  have count (mode : Bool) (E : Room.Env) (hE : EnvOK w A E Ψ os pa True)
      (hc : mode = true → Concrete Ψ) :=
    pending_binder_bound (i := i) (ow := ow) hk hp (cnt_structC F N hN _ mode x pa E Ψ os pa True
      (Nat.lt_succ_self _) item (notAbove_refl _) hE (Or.inl trivial) hc).v
  exact ⟨(count false o.W (hW pa) (fun h => by cases h)).mono (fun _ h => h)
      (literal_item_le w.ctx.prog A N false o.W es ty o.a hi).2,
    fun hc => (count true o.C (hC hc pa) (fun _ => hc)).mono (fun _ h => h)
      (literal_item_le w.ctx.prog A N true o.C es ty o.a hi).1⟩

/-- The selected map body may have a different position from the receiving
binder. Its own position controls the body mode while the map's operand
is counted in the parent's mode. -/
theorem map_pending_at_source {w : World} {A : Annotations} {L : Limits}
    (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k j pos : Nat}
    {l b op : Expr} {Φ : Frame} {t : Thunk}
    (hk : bs[k]? = some ((.pending b (Φ.extend (.map l b) t pos), j), op)) (hp : j ≠ 0)
    {lf : Frame → Frame} {n : Expr × Nat × Bool × Ann × Finset Frame} {o : Occ}
    (hn : NodePos w A lf n o) (hf : lf Φ ∈ n.2.2.2.2) (he : o.e = .map l b)
    (hg : GoodP w A ⟨Φ, .map l b⟩) (hl : HoldF (LegitA w A) Φ)
    (hb : BodyFrame w Φ l t pos) (hgb : GoodP w A ⟨Φ.extend (.map l b) t pos, b⟩) :
    AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) (cnt w.ctx.prog A N o.W o.e o.a).ei ∧
      (Concrete Φ → AtMost (InstS w ⟨.mk i bs ow, .binder k⟩)
        (cntB w.ctx.prog A N true o.C o.e o.a).ee) := by
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, hC⟩ :=
    hn.2.2 _ hf _ rfl hg.inv.2 hl (goodP_instTyW hg)
  rw [he] at hocc ⊢
  let S : Site w A Φ os (.map l b) o.a := ⟨⟨Γ, ns, hd ▸ hocc, hF⟩, hg.inv.2, hl⟩
  obtain ⟨al, ab, ha⟩ := two_parts (hocc.ranked F.hyp.setup.planned.haccepted.hranked).length_eq
  have operand := site_operand S (l := l) (b := b) rfl ha
  have body := site_body F S (l := l) (b := b) rfl ha hb hgb
  have counts (mode : Bool) (E : Room.Env) (hE : ∀ X, EnvOK w A E Φ os X True)
      (hc : mode = true → Concrete Φ) :
      let src := cntB w.ctx.prog A N mode E (.map l b) o.a
      AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) src.ee ∧
        AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) src.ei := by
    let zero := decide (pos = 0)
    have hmode : (if zero then false else mode) = true → Concrete (Φ.extend (.map l b) t pos) := by
      by_cases hz : pos = 0
      · simp [zero, hz]
      · simp only [zero, hz, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact fun hm => concrete_extend (hc hm) hz
    have hop := cnt_structC F N hN _ mode l al E Φ os al True (Nat.lt_succ_self _)
      operand (notAbove_refl _) (hE al) (Or.inl trivial) hc
    have henv := envOK_push (hE ab) (e := .map l b) (b := b) (r₀ := (al.rank, al.layer))
      rfl (fun _ => hop) t pos
    have hv := (cnt_structC F N hN _ (if zero then false else mode) b ab _ _ _ ab True
      (Nat.lt_succ_self _) body (notAbove_refl _) henv (Or.inl trivial) hmode).v
    have hsel := pending_binder_bound (i := i) (ow := ow) hk hp hv
    have hle := map_body_le w.ctx.prog A N mode E l b o.a zero
    simp only [ha, List.getD_cons_zero, List.getD_cons_succ] at hle
    exact ⟨hsel.mono (fun _ h => h) hle.1, hsel.mono (fun _ h => h) hle.2⟩
  exact ⟨(counts false o.W hW (fun h => by cases h)).2,
    fun hc => (counts true o.C (hC hc) (fun _ => hc)).1⟩

end Lemma.Link.RoomCount.MustSplit
