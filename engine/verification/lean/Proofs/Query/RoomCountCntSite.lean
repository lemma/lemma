module
public import Proofs.Query.RoomCountCntMap
public import Proofs.TypeSound.P_OccB

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 9: **where an expression is counted**.

A place is counted at an occurrence of its expression with the evidence `a` (`Site`): the
occurrence in the definition of its instance, with the operators and the owner of its frame, at which
its frame is typed; its frame good and legit. The parts of an occurrence are occurrences of the
parts, with their evidence (`site_part`, `site_operand`, `site_fallback`), and the body of a list
operator is an occurrence in the frame of an element the world binds (`site_body`).

The count reads an environment (`EnvOK`), below a ceiling `X` (the evidence of the member being
counted; every evidence of the occurrence is not above it, `NotAbove`): the operands of the
enclosing list operators (`ops`), the members of the instance below `X` (`name`), the members of a
lower rank in any good instance (`low`), the members of a rank not above `X` in a row of the
instance (`row`), and the arguments of a member not above `X` (`arg`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The order of evidence -/

/-- `a` is not above `X`: a lower rank, or the same rank and a layer not above. -/
def NotAbove (a X : Ann) : Prop := a.rank < X.rank ∨ (a.rank = X.rank ∧ a.layer ≤ X.layer)

theorem notAbove_refl (a : Ann) : NotAbove a a := Or.inr ⟨rfl, le_rfl⟩

theorem below_notAbove {b a X : Ann} (h : b.Below a) (ha : NotAbove a X) : b.Below X := by
  unfold Ann.Below at *
  unfold NotAbove at ha
  omega

theorem NotAbove.of_below {b a X : Ann} (h : b.Below a) (ha : NotAbove a X) : NotAbove b X := by
  have := below_notAbove h ha
  unfold Ann.Below at this
  unfold NotAbove
  omega

theorem NotAbove.of_rank {b a X : Ann} (h : b.rank < a.rank) (ha : NotAbove a X) :
    NotAbove b X := by
  unfold NotAbove at *
  omega

theorem NotAbove.rank_le {a X : Ann} (h : NotAbove a X) : a.rank ≤ X.rank := by
  unfold NotAbove at h
  omega

/-- The parts of a ranked occurrence are not above it. -/
theorem Ranked.part_notAbove {P : Program} {Γ : Scope} {ops : List (Nat × Nat)} {e : Expr} {a : Ann}
    (h : Ranked P A Γ ops e a) {p : Expr} {pa : Ann} (hp : (p, pa) ∈ e.parts.zip a.parts)
    {X : Ann} (hX : NotAbove a X) : NotAbove pa X := by
  cases h with
  | plain _ _ hb => exact NotAbove.of_below (hb _ hp) hX
  | «name» hp' => simp [hp'] at hp
  | binder hp' => simp [hp'] at hp
  | project hp' hb =>
    simp only [hp', Expr.parts, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact NotAbove.of_below hb hX
  | apply _ hb =>
    simp only [Expr.parts, List.zip_map_left, List.mem_map] at hp
    obtain ⟨q, hq, hpe⟩ := hp
    simp only [Prod.map, id, Prod.mk.injEq] at hpe
    obtain ⟨-, rfl⟩ := hpe
    exact NotAbove.of_below (hb _ hq) hX
  | unit _ hb =>
    simp only [Expr.parts, List.zip_map_left, List.mem_map] at hp
    obtain ⟨q, hq, hpe⟩ := hp
    simp only [Prod.map, id, Prod.mk.injEq] at hpe
    obtain ⟨-, rfl⟩ := hpe
    exact NotAbove.of_below (hb _ hq) hX
  | given _ _ hfb => exact NotAbove.of_rank (hfb _ hp) hX
  | body ho hp' hbl hbb =>
    rw [Expr.parts_of_bodyOp ho, hp'] at hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact NotAbove.of_below hbl hX
    · exact NotAbove.of_below hbb hX
  | keyed hx hp' hb =>
    rcases hx with rfl | rfl <;>
    · simp only [hp', Expr.parts, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
        Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact NotAbove.of_below hb hX

/-! ## Legit frames whose arguments come from applications -/

/-- Every pending argument of the instance comes from an application of its definition, a good
place in the frame of the argument. -/
def ArgApp (w : World) (A : Annotations) (j : Instance) : Prop :=
  ∀ l x Ψ, j.argument l = some (.pending x Ψ) →
    ∃ n args, (l, x) ∈ args ∧ GoodP w A ⟨Ψ, .apply j.definition n args⟩

/-- The check: `ArgApp` on instances, `LegitBind` on binders. -/
def LegitA (w : World) (A : Annotations) : Check where
  inst := ArgApp w A
  bind := LegitBind w

theorem argument_of_map {f : Nat} {p : Key} {Φ : Frame} {args : List (Nat × Expr)} {l : Nat}
    {t : Thunk} (h : (Instance.mk f p (args.map fun a => (a.1, Thunk.pending a.2 Φ))).argument l =
      some t) : ∃ x, (l, x) ∈ args ∧ t = .pending x Φ := by
  unfold Instance.argument Instance.arguments at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hl := List.find?_some ha
  have hm := List.mem_of_find?_eq_some ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  simp only [decide_eq_true_eq] at hl
  subst hl
  exact ⟨x.2, by simpa using hx, rfl⟩

theorem argument_nil {d : Nat} {p : Key} {l : Nat} : (Instance.mk d p []).argument l = none := by
  simp [Instance.argument, Instance.arguments]

/-- **The world keeps `LegitA`.** -/
theorem worldCheck_legitA : WorldCheck w A (LegitA w A) where
  root := fun l x Ψ h => by simp [argument_nil] at h
  app := by
    intro Φ f n args hg _ _ l x Ψ h
    obtain ⟨x', hx', ht⟩ := argument_of_map h
    simp only [Thunk.pending.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨n, args, hx', hg⟩
  row := fun _ _ _ _ _ _ _ _ _ l x Ψ h => by simp [argument_nil] at h
  sup := fun _ _ _ _ _ _ _ l x Ψ h => by simp [argument_nil] at h
  list := by
    intro π v ts j t _ _ hch hm hv ht op b hb
    obtain ⟨Φ, l⟩ := π
    exact ⟨l, b, hb, Or.inr ⟨j, rfl, hch, v, ts, hm, hv, ht⟩⟩
  pend := by
    intro Φ op l b hb hm _
    exact ⟨l, b, hb, Or.inl ⟨rfl, rfl, hm⟩⟩

/-- The argument thunks of an instance that satisfies a check satisfy it. -/
theorem HoldI.argument {C : Check} {j : Instance} (h : HoldI C j) {l : Nat} {t : Thunk}
    (ht : j.argument l = some t) : HoldT C t := by
  cases h with
  | mk _ ha =>
    unfold Instance.argument Instance.arguments at ht
    obtain ⟨a, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ha a (List.mem_of_find?_eq_some hx)

theorem HoldI.inst {C : Check} {j : Instance} (h : HoldI C j) : C.inst j := by
  cases h with
  | mk hi _ => exact hi

/-! ## Occurrences strictly inside a root -/

/-- An occurrence strictly inside a root of its definition. -/
def Inner (P : Program) (A : Annotations) (d : Nat) (e : Expr) (a : Ann) : Prop :=
  ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d,
    (∃ F b, (e, F, b, a) ∈ Expr.occ 0 r.2 r.1) ∧ SizeOf.sizeOf e < SizeOf.sizeOf r.1

/-- **A part of an occurrence is strictly inside a root.** -/
theorem occR_part_inner {P : Program} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e p : Expr} {a pa : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) (hp : (p, pa) ∈ e.parts.zip a.parts) :
    Inner P A d p pa := by
  have hne : ¬ e.IsSizeOf := by
    intro hs
    have := (List.of_mem_zip hp).1
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs this
  obtain ⟨D, hD, r, hr, ⟨F, b, hm⟩, -⟩ := occ_reach h.toOcc hne
  obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp
  have hm' := Expr.mem_occ_child hm hc
  have hsz := Expr.occFuel_size _ _ _ _ _ _ hm
  have hlt := Expr.sizeOf_lt_of_mem_parts (List.of_mem_zip hp).1
  simp only at h1 h2 hm' hsz
  rw [h1, h2] at hm'
  exact ⟨D, hD, r, hr, ⟨_, _, hm'⟩, by omega⟩

/-- **No `given` is strictly inside a root**: a `given` is the whole expression of its member. -/
theorem inner_not_given {c : Ctx} {L : Limits} (hS : Setup c A L) {d l : Nat} {fb : Option Expr}
    {a : Ann} (h : Inner c.prog A d (.given l fb) a) : False := by
  obtain ⟨D, hD, r, hr, ⟨F, b, hm⟩, hlt⟩ := h
  have hdef := hS.definitionOk hD
  rcases Definition.mem_roots.mp hr with ⟨m, hmD, rfl⟩ | ⟨t, ht, r', hr', rfl⟩
  · have hmo := hdef.2.1 m hmD
    have heq : Expr.given l fb = m.expr := hmo.2.2.2.2.1 _ hm trivial
    simp only at hlt
    rw [← heq] at hlt
    exact absurd hlt (lt_irrefl _)
  · have hso := hdef.2.2 t ht r' hr'
    exact absurd (List.any_eq_true.mpr ⟨_, hm,
      decide_eq_true (show Expr.IsGiven (Expr.given l fb) from trivial)⟩) hso.2.2.1

/-! ## Sites -/

/-- **A site**: the place `⟨Φ, e⟩` at an occurrence with the evidence `a` and the ranks and layers
`os` of the operands of its operators, its frame good and legit. -/
structure Site (w : World) (A : Annotations) (Φ : Frame) (os : List (Nat × Nat)) (e : Expr)
    (a : Ann) (K : Check := LegitA w A) : Prop where
  occ : ∃ Γ ns, OccR w.ctx.prog A Φ.instance.definition Γ ns os Φ.operators Φ.owner e a ∧
    FrameTyW w.ctx.prog A Φ Γ ns
  gf : GoodF w A Φ
  lg : HoldF K Φ

variable {K : Check}

theorem Site.good {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann} (S : Site w A Φ os e a K)
    (hs : ¬ e.IsSizeOf) : GoodP w A ⟨Φ, e⟩ := by
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  exact GoodP.mk ⟨_, _, tiedW_of (π := ⟨Φ, e⟩)
    (fun m u h => hs (by simp only at h; rw [h]; trivial)) rfl hocc hF⟩ S.gf

theorem Site.ranked (H : TS.Hyp w A L) {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann}
    (S : Site w A Φ os e a K) : ∃ Γ, Ranked w.ctx.prog A Γ os e a := by
  obtain ⟨Γ, ns, hocc, -⟩ := S.occ
  exact ⟨Γ, hocc.ranked H.setup.planned.haccepted.hranked⟩

/-- A part of a site is strictly inside a root. -/
theorem Site.inner {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann} (S : Site w A Φ os e a K)
    {p : Expr} {pa : Ann} (hp : (p, pa) ∈ e.parts.zip a.parts) :
    Inner w.ctx.prog A Φ.instance.definition p pa := by
  obtain ⟨Γ, ns, hocc, -⟩ := S.occ
  exact occR_part_inner hocc hp

/-- A part of an occurrence that is no list operator and no `given`. -/
theorem site_part {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann} (S : Site w A Φ os e a K)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) {p : Expr} {pa : Ann}
    (hp : (p, pa) ∈ e.parts.zip a.parts) : Site w A Φ os p pa K := by
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  exact ⟨⟨Γ, ns, OccR.part hocc hp hn hg, hF⟩, S.gf, S.lg⟩

/-- The list operand of a list operator. -/
theorem site_operand {Φ : Frame} {os : List (Nat × Nat)} {e l b : Expr} {a al ab : Ann}
    (S : Site w A Φ os e a K) (hb : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab]) :
    Site w A Φ os l al K := by
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  exact ⟨⟨Γ, ns, OccR.operand hocc hb hp, hF⟩, S.gf, S.lg⟩

/-- The fallback of a `given`. -/
theorem site_fallback {Φ : Frame} {os : List (Nat × Nat)} {l : Nat} {f : Expr} {a pa : Ann}
    (S : Site w A Φ os (.given l (some f)) a K) (hp : a.parts = [pa]) : Site w A Φ os f pa K := by
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  exact ⟨⟨Γ, ns, OccR.fallback hocc (by simp [hp]), hF⟩, S.gf, S.lg⟩

/-- The part `i` of an occurrence, with its evidence. -/
theorem part_mem (H : TS.Hyp w A L) {Φ : Frame} {os : List (Nat × Nat)} {e : Expr} {a : Ann}
    (S : Site w A Φ os e a K) {i : Nat} {p : Expr} (hi : e.parts[i]? = some p) :
    (p, a.parts.getD i default) ∈ e.parts.zip a.parts := by
  obtain ⟨Γ, hr⟩ := S.ranked H
  have hl := hr.length_eq
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have hlt' : i < a.parts.length := by omega
  rw [List.getD_eq_getElem _ _ hlt']
  exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

end Lemma.Link.RoomCount.CntS
