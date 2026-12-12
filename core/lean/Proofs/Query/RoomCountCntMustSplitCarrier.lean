module
public import Proofs.Query.RoomCountCntMustSplitForce

/-! Follow a list through the member reads and application arguments in the answer.
Every step keeps its particular indexed thunk and its accepting force. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- The annotated occurrence charged by the application argument table. The frame and
the pushed operands are those of the caller of that application. -/
structure ArgumentOccurrence (P : Program) (A : Annotations) (N : Nat) (π : Place) where
  ceiling : Nat
  E : Room.Env
  a : Ann
  Γ : Scope
  ns : List Nat
  os : List (Nat × Nat)
  path : OperandEnv P A N (argumentRoot P A N ceiling) E π.frame os
  occ : OccR P A π.frame.instance.definition Γ ns os π.frame.operators π.frame.owner π.expr a
  ty : FrameTyW P A π.frame Γ ns
  inner : Inner P A π.frame.instance.definition π.expr a
  lower : a.rank < ceiling

noncomputable def ArgumentOccurrence.cost {P A N π} (s : ArgumentOccurrence P A N π) :=
  cnt P A N s.E π.expr s.a

/-- The selected thunk of the list value at this index of the actual answer. -/
structure ListItemAt (es : List Entry) (idx : Nat) (π : Place) (t : Thunk) : Prop where
  entry : ∃ (e : Entry) (v : Value) (ts : List Thunk) (k : Nat), es[idx]? = some e ∧ e.place = π ∧ e.outcome = .val v ∧
    v.asList? = some ts ∧ ts[k]? = some t

theorem ArgumentOccurrence.site {π : Place} (s : ArgumentOccurrence c.prog A L.rows π)
    {w : World} (world : w.ctx.prog = c.prog) (F : FamWorld w A L)
    (rows : ∀ key n, w.ctx.req key = some (.rows n) → n ≤ L.rows) (limit : w.rowLimit ≤ L.rows)
    (good : GoodF w A π.frame) (held : HoldF (LegitA w A) π.frame) :
    Site w A π.frame s.os π.expr s.a ∧ EnvOK w A s.E π.frame s.os s.a False := by
  obtain ⟨ceiling, E, a, Γ, ns, os, path, occ, ty, _, lower⟩ := s
  rw [← world] at path occ ty
  exact ⟨⟨⟨Γ, ns, occ, ty⟩, good, held⟩, argument_env F L.rows rows limit path good held lower⟩

/-- If the recorded list at this place is fixed in accepting, its recorded
item is an accepting element there, even when its enclosing projection changes. -/
theorem ListItemAt.accepting_elem (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {idx : Nat} {π : Place} {t : Thunk} (item : ListItemAt es idx π t)
    (fixed : ¬ (c.accepting A L).Changes π) : ElemFrom (c.accepting A L) π t := by
  obtain ⟨e, v, ts, k, hi, whereAt, hv, hl, ht⟩ := item.entry
  have good := answer_good_widening hS (chOf c A L) hT e (List.mem_of_getElem? hi)
  have read := OutcomeChain.ReachHold.entries_mayOut_widening hS hT idx e hi
  rw [whereAt, hv] at read
  rw [whereAt] at good
  exact .list (cross_out hS good fixed read).1 hl (List.mem_of_getElem? ht)

/-- A positive accepting selection at a recorded source is the selection of
that very same total list. Only the source needs an entry. -/
theorem selected_of_legit_source (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ : Frame} {op src b : Expr} {t : Thunk} {pos : Nat}
    (legit : LegitBind (c.accepting A L) Φ op t pos) (body : op.bodyOp? = some (src,b))
    (positive : pos ≠ 0) (entry : HasEntry es ⟨Φ,src⟩) : SelectedEntry es Φ op t pos := by
  obtain ⟨src', b', hb, selected⟩ := legit
  rw [body] at hb
  cases hb
  rcases selected with ⟨zero, _⟩ | ⟨idx, eq, fixed, v, ts, accepts, hl, ht⟩
  · exact (positive zero).elim
  · obtain ⟨e, he, whereAt⟩ := entry
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    have good := answer_good_widening hS (chOf c A L) hT e he
    have widened := OutcomeChain.ReachHold.entries_mayOut_widening hS hT i e hi
    rw [whereAt] at good widened
    exact ⟨src, b, body, e, he, whereAt, v, ts, idx, ((cross_out hS good fixed widened).2 _ accepts).symm,
      hl, ht, eq⟩

/-- A part evaluated in the same caller inherits that caller's argument
environment. The index fixes its annotation even when the expression occurs
more than once among the parts. -/
theorem ArgumentOccurrence.child (hS : Setup c A L) {Φ : Frame} {x p : Expr} {i : Nat}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, x⟩) (atPart : x.parts[i]? = some p)
    (same : (x.bodyOp? = none ∧ ¬ x.IsGiven) ∨ ∃ b, x.bodyOp? = some (p,b) ∧ i = 0) :
    ∃ r : ArgumentOccurrence c.prog A L.rows ⟨Φ, p⟩,
      r.ceiling = s.ceiling ∧ r.E = s.E ∧ r.a = s.a.parts.getD i default ∧ r.a.Below s.a := by
  have ranked := s.occ.ranked hS.planned.haccepted.hranked
  have length : s.a.parts.length = x.parts.length := ranked.length_eq
  have lt : i < s.a.parts.length := by rw [length]; exact (List.getElem?_eq_some_iff.mp atPart).1
  let a := s.a.parts[i]
  have annotation : s.a.parts[i]? = some a := List.getElem?_eq_getElem lt
  have mem : (p, a) ∈ x.parts.zip s.a.parts := List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨atPart, annotation⟩⟩
  have less := (ranked.part atPart annotation).1
  have occ : OccR c.prog A Φ.instance.definition s.Γ s.ns s.os Φ.operators Φ.owner p a := by
    rcases same with ⟨plain, given⟩ | ⟨b, body, rfl⟩
    · exact .part s.occ mem plain given
    · rw [Expr.parts_of_bodyOp body] at length
      obtain ⟨al, ab, parts⟩ := two_parts length
      have ha : a = al := by simpa [parts] using annotation.symm
      rw [ha]
      exact .operand s.occ body parts
  exact ⟨⟨s.ceiling, s.E, a, s.Γ, s.ns, s.os, s.path, occ, s.ty, occR_part_inner s.occ mem,
    lt_of_le_of_lt (by unfold Ann.Below at less; omega) s.lower⟩, rfl, rfl, (List.getD_eq_getElem _ _ lt).symm, less⟩

/-- A direct list literal charges its particular item at the actual argument occurrence.
No condition on which items of the literal accepting may select is needed. -/
theorem ArgumentOccurrence.literal_occurrence (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {idx : Nat} {Φ Θ : Frame} {xs : List Expr} {ty : Elem} {y : Expr}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, .list xs ty⟩)
    (item : ListItemAt es idx ⟨Φ, .list xs ty⟩ (.pending y Θ))
    : ∃ src : ArgumentOccurrence c.prog A L.rows ⟨Θ, y⟩,
      src.ceiling = s.ceiling ∧ src.a.Below s.a ∧ src.cost.v ≤ s.cost.ei := by
  obtain ⟨e, v, ts, k, hi, atList, hv, hl, ht⟩ := item.entry
  have step := hT.1.2 idx e hi
  rw [atList, hv] at step
  generalize e.reads = rs at step
  cases step
  simp only [Value.asList?, Option.some.injEq] at hl
  subst ts
  rw [List.getElem?_map] at ht
  obtain ⟨x, ix, eq⟩ := Option.map_eq_some_iff.mp ht
  cases eq
  obtain ⟨r, ceiling, env, ann, below⟩ := s.child hS (i := k) ix (Or.inl ⟨rfl, id⟩)
  exact ⟨r, ceiling, below, by
    change (cnt c.prog A L.rows r.E y r.a).v ≤ _
    rw [env, ann]
    exact (literal_item_le c.prog A L.rows false s.E xs ty s.a ix).2⟩

/-- A projection returns this earlier member's very same list. When its member is bound to
a pending argument, that argument is a new annotated occurrence, at a strictly lower rank
than the projection, whose own element budget is no greater. -/
theorem ArgumentOccurrence.project (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {idx l : Nat} {Φ : Frame} {p : Expr} {ds : Finset Nat} {ty : Ty} {t : Thunk}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, .project p l ds ty⟩)
    (item : ListItemAt es idx ⟨Φ, .project p l ds ty⟩ t) :
    ∃ (j : Instance) (D : Definition) (m : MemberDecl) (mi : Nat),
      Memo.ofEntries es ⟨Φ, p⟩ = some (.val (.inst j)) ∧
      c.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧ mi < idx ∧
      ListItemAt es mi ⟨j.frame l, m.expr⟩ t ∧
      (member c.prog A L.rows j.definition l).ei ≤ s.cost.ei ∧
      ∀ fb x Θ, m.expr = .given l fb → j.argument l = some (.pending x Θ) →
        ∃ (ai : Nat) (arg : ArgumentOccurrence c.prog A L.rows ⟨Θ, x⟩),
          ai < mi ∧ ListItemAt es ai ⟨Θ, x⟩ t ∧ arg.a.rank < s.a.rank ∧ arg.cost.ei ≤ s.cost.ei := by
  obtain ⟨e, v, ts, k, hi, hp, hv, hl, ht⟩ := item.entry
  have he := List.mem_of_getElem? hi
  have good := answer_good_widening hS (chOf c A L) hT e he
  have legit := legitA_of_cw (entry_cw_widening hS hT he)
  rw [hp] at good legit
  obtain ⟨site, env⟩ := s.site (w := c.widening A L) rfl (famW_widening hS)
    (hN_of_reqRowsIn hS.intake.2.2) (le_refl _) good.inv.2 legit
  obtain ⟨j, D, m, mi, read, earlier, im, pm, vm, operand, hd, hm, rank, _, cost⟩ :=
    project_list_read hS hT hi hp hv site (argument_tables s.lower s.path) env false
  refine ⟨j, D, m, mi, operand, hd, hm, earlier, ⟨read, v, ts, k, im, pm, vm, hl, ht⟩, cost, ?_⟩
  intro fb x Θ given bound
  obtain ⟨ai, arg, E, a, os, Γ, ns, lt, ia, pa, va, path, occ, ty, inner, lower, cap⟩ :=
    answer_argument_occurrence hS hT im pm hd hm given bound (L.rows + 1)
  exact ⟨ai, ⟨_, E, a, Γ, ns, os, path, occ, ty, inner, lower⟩, lt,
    ⟨arg, v, ts, k, ia, pa, va.trans vm, hl, ht⟩, lt_of_lt_of_le lower rank, cap.2.1.trans cost⟩


/-- Total records the force place even when its pending element disappears in accepting. -/
theorem ListItemAt.pending {bound idx : Nat} {π : Place} {Θ : Frame} {y : Expr}
    (hT : TotalLaw c bound es) (item : ListItemAt es idx π (.pending y Θ)) :
    HasEntry es ⟨Θ, y⟩ := by
  obtain ⟨e, v, ts, k, hi, _, hv, hl, ht⟩ := item.entry
  have he := List.mem_of_getElem? hi
  have hmem := List.mem_of_getElem? ht
  have eq : v = .list ts := by
    cases v <;> simp only [Value.asList?, reduceCtorEq, Option.some.injEq] at hl
    case list => rw [hl]
    case keyed =>
      subst ts
      obtain ⟨_, _, eq⟩ := List.mem_map.mp hmem
      cases eq
  rw [eq] at hv
  exact hT.2.1 _ (.list (hT.2.2.2 e he) ((Memo.ofEntries_of_mem hT.1.1 he).trans
    (congrArg some hv)) hmem rfl)

/-- The positive frame in an actual map value is charged at the body's own
lexical occurrence, including when its parent is foreign in accepting. -/
theorem ArgumentOccurrence.map (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {idx : Nat} {Φ Θ : Frame} {l b y : Expr}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, .map l b⟩)
    (item : ListItemAt es idx ⟨Φ, .map l b⟩ (.pending y Θ)) :
    ∃ src : ArgumentOccurrence c.prog A L.rows ⟨Θ, y⟩,
      src.ceiling = s.ceiling ∧ src.a.Below s.a ∧ src.cost.v ≤ s.cost.ei := by
  obtain ⟨ent, hin, hloc⟩ := item.pending hT
  have captured := answer_good_widening hS (chOf c A L) hT ent hin
  rw [hloc] at captured
  obtain ⟨e, v, ts, k, hi, atMap, hv, hl, ht⟩ := item.entry
  have step := hT.1.2 idx e hi
  rw [atMap, hv] at step
  generalize e.reads = rs at step
  cases step with
  | map src value =>
    simp only [Value.asList?, Option.some.injEq] at hl
    subst ts
    rw [List.getElem?_mapIdx] at ht
    obtain ⟨t, hget, eq⟩ := Option.map_eq_some_iff.mp ht
    cases eq
    obtain ⟨earlier, read, _, ir, pr, vr⟩ := Memo.ofEntries_take src
    have he := List.mem_of_getElem? hi
    have good := answer_good_widening hS (chOf c A L) hT e he
    have legit := legitA_of_cw (entry_cw_widening hS hT he)
    rw [atMap] at good legit
    let F := famW_widening hS
    obtain ⟨site, _⟩ := s.site (w := c.widening A L) rfl F (hN_of_reqRowsIn hS.intake.2.2)
      (le_refl _) good.inv.2 legit
    have ranked := s.occ.ranked hS.planned.haccepted.hranked
    obtain ⟨al, ab, parts⟩ := two_parts ranked.length_eq
    have bind := answer_legitBind_widening hS hT (op := .map l b) rfl (List.mem_of_getElem? ir) pr vr value hget
    obtain ⟨left, right, eq, frame⟩ := bind
    change some (l,b) = some (left,right) at eq
    cases eq
    have bf : BodyFrame (c.widening A L) Φ l t (k + 1) := by
      rcases frame with hz | ⟨j, pos, nc, wv, ws, om, ls, ix⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j, wv, ws, pos, nc, om, ls, ix⟩
    have bodySite := site_body F site (l := l) (b := b) rfl parts bf captured
    obtain ⟨Γ, ns, occ, ty⟩ := bodySite.occ
    have below := (ranked.body_inv (l := l) (b := b) rfl parts).2.1
    have bound := (map_body_le c.prog A L.rows false s.E l b s.a false).2
    simp only [parts, List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte] at bound
    exact ⟨⟨s.ceiling, _, ab, Γ, ns, _, .push s.path s.occ s.ty rfl parts t (k + 1),
      occ, ty, site.inner (by simp [Expr.parts, parts]), lt_of_le_of_lt (by
        unfold Ann.Below at below; omega) s.lower⟩, rfl, below, bound⟩
  | mapNone _ hn => exact (hn _ rfl).elim

/-- The order on the caller's expressions. A binder can have the rank and layer
of its selecting list, but the list lies outside that binder. -/
noncomputable def ArgumentOccurrence.order {P A N π} (s : ArgumentOccurrence P A N π) :
    Nat ×ₗ Nat ×ₗ Nat := toLex (s.a.rank, toLex (s.a.layer, π.frame.bound.length))

theorem ArgumentOccurrence.order_below {P A N π ρ} (s : ArgumentOccurrence P A N π)
    (r : ArgumentOccurrence P A N ρ) (less : r.a.Below s.a) : r.order < s.order := by
  rcases less with lt | ⟨eq, lt⟩
  · exact Prod.Lex.left _ _ lt
  · unfold ArgumentOccurrence.order
    rw [eq]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ lt)

/-- The list of a pick or sublist operation is always read in the current
frame, with the count at part zero. -/
theorem ArgumentOccurrence.list_operand (hS : Setup c A L) {Φ : Frame} {x l : Expr}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, x⟩)
    (read : x.picksFrom? = some l ∨ SubOf x = some l) :
    ∃ r : ArgumentOccurrence c.prog A L.rows ⟨Φ,l⟩, r.order < s.order ∧
      (x.picksFrom? = some l → s.cost.v = 1 + r.cost.ei) ∧
      (SubOf x = some l → s.cost.ei = r.cost.ei) := by
  have shape : x.parts[0]? = some l ∧
      ((x.bodyOp? = none ∧ ¬ x.IsGiven) ∨ ∃ b, x.bodyOp? = some (l,b) ∧ (0 : Nat) = 0) := by
    rcases read with h | h <;> cases x <;> simp only [Expr.picksFrom?, SubOf, reduceCtorEq, Option.some.injEq] at h <;>
      subst l <;> exact ⟨rfl, by first | exact Or.inl ⟨rfl, id⟩ | exact Or.inr ⟨_, rfl, rfl⟩⟩
  obtain ⟨r, _, env, ann, below⟩ := s.child hS shape.1 shape.2
  refine ⟨r, s.order_below r below, ?_, ?_⟩ <;> intro h <;>
    dsimp only [ArgumentOccurrence.cost, Room.cnt, Place.expr] <;> rw [env, ann, cntB_unfold] <;>
    cases x <;> simp only [Expr.picksFrom?, SubOf, reduceCtorEq, Option.some.injEq] at h <;>
    subst l <;> rfl

/-- A positive binder read at an answer entry uses its particular selected force
also when accepting regards the slot as legitimate. Its numeric obligation descends
to the selector at a strictly smaller order. -/
theorem ArgumentOccurrence.binder (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
    (s : ArgumentOccurrence c.prog A L.rows ⟨.mk i bs ow, .binder k⟩)
    (entry : HasEntry es ⟨.mk i bs ow, .binder k⟩) :
    AtMost (InstS (c.accepting A L) ⟨.mk i bs ow, .binder k⟩) s.cost.v ∨
    ∃ (src y : Expr) (Θ : Frame) (idx : Nat)
      (r : ArgumentOccurrence c.prog A L.rows ⟨outside i bs ow k, src⟩),
      r.ceiling = s.ceiling ∧ (∃ (op : Expr) (pos : Nat) (b : Expr), bs[k]? = some ((.pending y Θ, pos), op) ∧ op.bodyOp? = some (src,b)) ∧
      ListItemAt es idx ⟨outside i bs ow k, src⟩ (.pending y Θ) ∧ r.order < s.order ∧
      InstS (c.accepting A L) ⟨.mk i bs ow, .binder k⟩ = InstS (c.accepting A L) ⟨Θ, y⟩ ∧
      s.cost.v = 1 + r.cost.ei := by
  obtain ⟨e, he, whereAt⟩ := entry
  have good := answer_good_accepting hS (chOfA c A L) hT e he
  have selected := answer_selected_frame hT he
  rw [whereAt] at good selected
  cases hk : bs[k]? with
  | none =>
    exact Or.inl (cntOK_binder_none (famW_accepting hS) good hk (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)).v
  | some slot =>
    obtain ⟨⟨t, pos⟩, op⟩ := slot
    have nonzero := selected.1 _ (List.mem_of_getElem? hk)
    cases t with
    | ready v =>
      exact Or.inl (tInst_ready_le.mono (fun _ h => positive_binder hk nonzero h) (Nat.le_add_right _ _))
    | pending y Θ =>
      obtain ⟨E, os, Γ, ns, src, b, al, hop, path, occ, ty, inner, rankAt, slotAt⟩ :=
        operandEnv_slot s.path hk
      obtain ⟨src', b', hop', list, hm, atSrc, v, ts, ix, hv, hl, ht, _⟩ := selected.2.binds k _ hk
      rw [hop] at hop'
      cases hop'
      obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
      have ranks := (s.occ.ranked hS.planned.haccepted.hranked).binder_inv rankAt
      dsimp only at ranks
      let r : ArgumentOccurrence c.prog A L.rows ⟨outside i bs ow k, src⟩ :=
        ⟨s.ceiling, E, al, Γ, ns, os, path, occ, ty, inner, by have := s.lower; omega⟩
      refine Or.inr ⟨src, y, Θ, idx, r, rfl, ⟨op, pos, b, rfl, hop⟩, ⟨list, v, ts, ix, hi, atSrc, hv, hl, ht⟩, ?_,
        positive_pending_instances hk nonzero, ?_⟩
      · change toLex (al.rank, toLex (al.layer, (bs.drop (k + 1)).length)) <
          toLex (s.a.rank, toLex (s.a.layer, bs.length))
        rcases lt_or_ge al.rank s.a.rank with lt | ge
        · exact Prod.Lex.left _ _ lt
        · have eq : al.rank = s.a.rank := by omega
          rw [eq]
          apply Prod.Lex.right
          rcases lt_or_ge al.layer s.a.layer with lt | ge
          · exact Prod.Lex.left _ _ lt
          · rw [show al.layer = s.a.layer by omega]
            apply Prod.Lex.right
            have := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_drop]
            omega
      · change 1 + (s.E.ops.getD k Cnt.zero).ei = _
        rw [List.getD_eq_getElem?_getD, slotAt]
        rfl


/-- If an application is the actual operand, its given forces the argument in
this same caller. Total includes the argument as a syntactic part of the application,
even when the accepting member computation differs from its stored outcome. -/
theorem ArgumentOccurrence.applied (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ : Frame} {f n l : Nat} {args : List (Nat × Expr)} {ds : Finset Nat} {ty : Ty}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, .project (.apply f n args) l ds ty⟩)
    (entry : HasEntry es ⟨Φ, .project (.apply f n args) l ds ty⟩)
    {D : Definition} {m : MemberDecl} {fb : Option Expr} {x : Expr}
    (hd : c.prog.definitions[f]? = some D) (hm : D.member l = some m)
    (hg : m.expr = .given l fb) (arg : (OutcomeChain.appInstW Φ f n args).argument l = some (.pending x Φ)) :
    AtMost (InstS (c.accepting A L) ⟨Φ, .project (.apply f n args) l ds ty⟩) s.cost.v ∨
    ∃ r : ArgumentOccurrence c.prog A L.rows ⟨Φ, x⟩, HasEntry es ⟨Φ, x⟩ ∧ r.order < s.order ∧
      ¬ AtMost (InstS (c.accepting A L) ⟨Φ, x⟩) r.cost.v := by
  classical
  by_cases ok : AtMost (InstS (c.accepting A L) ⟨Φ, .project (.apply f n args) l ds ty⟩) s.cost.v
  · exact Or.inl ok
  obtain ⟨e, he, whereAt⟩ := entry
  have good := answer_good_accepting hS (chOfA c A L) hT e he
  have made := entry_cwm_accepting hS hT he
  have selected := (answer_selected_frame hT he).2
  have placed := hT.2.2.2 e he
  rw [whereAt] at good made selected placed
  have mixed := OutcomeChain.ReachHold.monoF (C' := SelectedBind (c.accepting A L) es)
    (fun _ _ => trivial) (fun _ _ _ _ h => Or.inr h) selected
  have frame : ForceFrame c A L es Φ := ⟨mixed, made⟩
  rcases frame.project_member hS good s.occ s.ty (argument_tables s.lower s.path) false ok with
    operand | ⟨j, D', m', hj, hd', hm', holds, hmade, lower, _, _, fail⟩
  · have one := (cntOK_apply (famW_accepting hS).hyp ((famW_accepting hS).ranked.project good).1).v
    exact (operand.1 one).elim
  · have eq : j = OutcomeChain.appInstW Φ f n args := apply_inst hj
    subst j
    change c.prog.definitions[f]? = some D' at hd'
    rw [hd] at hd'
    cases hd'
    rw [hm] at hm'
    cases hm'
    obtain ⟨E, a, Γ, ns, os, path, occ, hty, _, _, inner, rank, same, cost⟩ :=
      member_argument hS holds hmade hd hm hg arg (L.rows + 1)
    let r : ArgumentOccurrence c.prog A L.rows ⟨Φ, x⟩ := ⟨_, E, a, Γ, ns, os, path, occ, hty, inner, rank⟩
    obtain ⟨x', mem, eq⟩ := argument_of_map arg
    cases eq
    have appPlaced := Placed.read placed (MayRead.part (p := .apply f n args) (by simp [Expr.framedParts, Expr.parts, Expr.bodyOp?]))
    have argPlaced := Placed.read appPlaced (MayRead.part (p := x) (by
      simp only [Expr.framedParts, Expr.bodyOp?, Expr.parts, List.mem_map]
      exact ⟨(l,x), mem, rfl⟩))
    exact Or.inr ⟨r, hT.2.1 _ argPlaced, s.order_below r (Or.inl (lt_trans rank lower)),
      fun h => fail (h.mono same.subset cost.1)⟩

/-- For an argument-bound application, projecting a list also carries its
entire accepting set of element instances. This applies to an accepting-only
caller, where there need not be an entry for the binder or the application. -/
theorem ArgumentOccurrence.applied_elements (hS : Setup c A L)
    {Φ : Frame} {f n l : Nat} {args : List (Nat × Expr)} {ds : Finset Nat} {ty : Ty}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, .project (.apply f n args) l ds ty⟩)
    (frame : ForceFrame c A L es Φ)
    (good : GoodP (c.accepting A L) A ⟨Φ, .project (.apply f n args) l ds ty⟩)
    {D : Definition} {m : MemberDecl} {fb : Option Expr} {x : Expr}
    (hd : c.prog.definitions[f]? = some D) (hm : D.member l = some m)
    (hg : m.expr = .given l fb) (arg : (OutcomeChain.appInstW Φ f n args).argument l = some (.pending x Φ)) :
    let w := c.accepting A L
    let π : Place := ⟨Φ, .project (.apply f n args) l ds ty⟩
    (∀ j, j ∉ ElemInst w π) ∨ ∃ r : ArgumentOccurrence c.prog A L.rows ⟨Φ, x⟩,
      r.order < s.order ∧ r.cost.ei ≤ s.cost.ei ∧ ElemInst w π ⊆ ElemInst w ⟨Φ, x⟩ := by
  classical
  intro w π
  let F := famW_accepting hS
  let j := OutcomeChain.appInstW Φ f n args
  have source {z : Instance} (hz : z ∈ ElemInst w π) :
      j ∈ InstS w ⟨Φ, .apply f n args⟩ ∧ z ∈ ElemInst w ⟨Φ, x⟩ := by
    obtain ⟨t, elem, force⟩ := hz
    rcases project_elem F good elem with ⟨i, hi, D', m', hd', hm', ht⟩ | scalar
    · have eq : i = j := apply_inst hi
      subst i
      change c.prog.definitions[f]? = some D' at hd'
      rw [hd] at hd'
      cases hd'
      rw [hm] at hm'
      cases hm'
      have gi := RKR.goodI_of (mayOutR F.hyp hi (F.ranked.project good).1 _ rfl)
      have goodM := (RKR.project_lt F.hyp good hi gi hd hm).1
      rw [hg] at ht goodM
      refine ⟨hi, ?_⟩
      rcases given_elem F goodM ht with ⟨y, Θ, bound, which⟩ | ⟨_, _, no, _⟩ | ⟨v, _, rows, _⟩ | scalar
      · change j.argument l = some (.pending y Θ) at bound
        rw [arg] at bound
        cases bound
        exact ⟨t, which, force⟩
      · exact False.elim (Option.some_ne_none _ (arg.symm.trans no))
      · cases rows with
        | supplied no | rowsInst no => exact False.elim (Option.some_ne_none _ (arg.symm.trans no))
      · exact (supScalar_tInst scalar z force).elim
    · exact (supScalar_tInst scalar z force).elim
  by_cases someInst : ∃ z, z ∈ ElemInst w π
  · obtain ⟨z, hz⟩ := someInst
    have read := (source hz).1
    obtain ⟨selected, made⟩ := frame.read_instance hS (F.ranked.project good).1 read
    obtain ⟨E, a, Γ, ns, os, path, occ, hty, _, _, inner, lower, _, cap⟩ :=
      member_argument hS selected made hd hm hg arg (L.rows + 1)
    let r : ArgumentOccurrence c.prog A L.rows ⟨Φ, x⟩ := ⟨_, E, a, Γ, ns, os, path, occ, hty, inner, lower⟩
    obtain ⟨_, defs, ranks⟩ := project_member_rank F.hyp s.occ s.ty read
    have rank := ranks.elim Nat.le_of_lt And.right
    have budget := ((argument_tables s.lower s.path).project (l := l) defs rank).2.1
    refine Or.inr ⟨r, s.order_below r (Or.inl (lt_of_lt_of_le lower rank)), cap.2.1.trans (budget.trans ?_),
      fun z hz => (source hz).2⟩
    change _ ≤ (cntB c.prog A L.rows false s.E (.project (.apply f n args) l ds ty) s.a).ei
    rw [cntB_unfold]
    simp [cntNode, kidB, partB, Expr.parts, Cnt.sup, Cnt.scale, Cnt.own, cntB_unfold c.prog A L.rows false s.E (.apply f n args)]
  · exact Or.inl (fun z hz => someInst ⟨z, hz⟩)

/-- A name reads the member in its instance, outside all the binders of
the caller. The instance alone supplies the member's legitimacy. -/
theorem ArgumentOccurrence.named (hS : Setup c A L) {Φ : Frame} {l : Nat}
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, .name l⟩)
    (gf : GoodF (c.accepting A L) A Φ) (held : HoldI (LegitA (c.accepting A L) A) Φ.instance) :
    CntOK (c.accepting A L) ⟨Φ, .name l⟩ s.cost := by
  let F := famW_accepting hS
  have good : GoodP (c.accepting A L) A ⟨Φ, .name l⟩ :=
    .mk ⟨_, _, tiedW_of (π := ⟨Φ, .name l⟩) (fun _ _ h => by cases h) rfl s.occ s.ty⟩ gf
  have defn : ∀ {E : Room.Env} {Ψ : Frame} {os : List (Nat × Nat)},
      OperandEnv c.prog A L.rows (argumentRoot c.prog A L.rows s.ceiling) E Ψ os →
      E.d = Ψ.instance.definition := by
    intro E Ψ os path
    induction path with
    | root => rfl
    | push _ _ _ _ _ _ _ ih => exact ih
  have below := (s.occ.ranked hS.planned.haccepted.hranked).name_inv
  obtain ⟨_, inst, d, _⟩ := s.ty
  change (A.member s.Γ.definition l).Below s.a at below
  rw [← d] at below
  change (A.member Φ.instance.definition l).Below s.a at below
  have table := (argument_tables s.lower s.path Φ.instance.definition l (by unfold Ann.Below at below; omega)).1
  change CntOK _ _ (cntB c.prog A L.rows false s.E (.name l) s.a)
  rw [cntB_unfold]
  change CntOK _ _ (s.E.low s.E.d l).own
  rw [defn s.path, table]
  exact cntOK_name F good (fun _ _ hd hm => member_ok F L.rows (fun _ _ h => by cases h)
    (le_refl _) (goodF_instance gf) inst held hd hm)

/-- The questions along a forwarding chain. A force asks for the instances
of the expression. An element read counts all accepting element instances. A selection asks for the instances of a particular pending
element that total found in that expression's list. -/
inductive ArgumentRead where
  | force (π : Place)
  | elements (list : Place)
  | selection (list force : Place)

def ArgumentRead.site : ArgumentRead → Place
  | .force π | .elements π | .selection π _ => π

def ArgumentRead.present (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : ArgumentRead → Prop
  | .force π => HasEntry es π
  | .elements π => GoodF (c.accepting A L) A π.frame ∧ ForceFrame c A L es π.frame
  | .selection π σ => ∃ idx, ListItemAt es idx π (.pending σ.expr σ.frame)

/-- One forwarding step. These checks describe values, list elements and caller
frames observed at the program sites. They carry no planner counts. -/
inductive ArgumentForward (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry)
    (next : ArgumentRead → Prop) : ArgumentRead → Prop where
  | pick {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l) (h : next (.elements ⟨Φ,l⟩)) :
      ArgumentForward c A L es next (.force ⟨Φ,x⟩)
  | sublist {Φ : Frame} {x l : Expr} (hx : SubOf x = some l) (h : next (.elements ⟨Φ,l⟩)) :
      ArgumentForward c A L es next (.elements ⟨Φ,x⟩)
  | application {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} :
      ArgumentForward c A L es next (.force ⟨Φ,.apply f n args⟩)
  | heldElements {π : Place} (h : HoldF (LegitA (c.accepting A L) A) π.frame) :
      ArgumentForward c A L es next (.elements π)
  | namedElements {Φ : Frame} {l : Nat} (h : HoldI (LegitA (c.accepting A L) A) Φ.instance) :
      ArgumentForward c A L es next (.elements ⟨Φ, .name l⟩)
  | namedForce {Φ : Frame} {l : Nat} (h : HoldI (LegitA (c.accepting A L) A) Φ.instance) :
      ArgumentForward c A L es next (.force ⟨Φ, .name l⟩)
  | carried {Φ : Frame} {f n l : Nat} {args : List (Nat × Expr)} {ds : Finset Nat} {ty : Ty}
      {D : Definition} {m : MemberDecl} {fb : Option Expr} {x : Expr}
      (hd : c.prog.definitions[f]? = some D) (hm : D.member l = some m) (hg : m.expr = .given l fb)
      (hx : (OutcomeChain.appInstW Φ f n args).argument l = some (.pending x Φ)) (h : next (.elements ⟨Φ, x⟩)) :
      ArgumentForward c A L es next (.elements ⟨Φ, .project (.apply f n args) l ds ty⟩)
  | held {π : Place} (h : HoldF (LegitA (c.accepting A L) A) π.frame) :
      ArgumentForward c A L es next (.force π)
  | elem {π σ : Place} (h : HoldF (LegitA (c.accepting A L) A) π.frame)
      (elem : ElemFrom (c.accepting A L) π (.pending σ.expr σ.frame)) :
      ArgumentForward c A L es next (.selection π σ)
  | literal {Φ : Frame} {xs : List Expr} {ty : Elem} {σ : Place} (h : next (.force σ)) :
      ArgumentForward c A L es next (.selection ⟨Φ, .list xs ty⟩ σ)
  | map {Φ : Frame} {l b : Expr} {σ : Place} (h : next (.force σ)) :
      ArgumentForward c A L es next (.selection ⟨Φ, .map l b⟩ σ)
  | binder {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
      (h : ∀ t pos op src b, bs[k]? = some ((t, pos), op) → op.bodyOp? = some (src, b) →
        ∀ y Θ, t = .pending y Θ → next (.selection ⟨outside i bs ow k, src⟩ ⟨Θ, y⟩)) :
      ArgumentForward c A L es next (.force ⟨.mk i bs ow, .binder k⟩)
  | applied {Φ : Frame} {f n l : Nat} {args : List (Nat × Expr)} {ds : Finset Nat} {ty : Ty}
      {D : Definition} {m : MemberDecl} {fb : Option Expr} {x : Expr}
      (hd : c.prog.definitions[f]? = some D) (hm : D.member l = some m) (hg : m.expr = .given l fb)
      (hx : (OutcomeChain.appInstW Φ f n args).argument l = some (.pending x Φ)) (h : next (.force ⟨Φ, x⟩)) :
      ArgumentForward c A L es next (.force ⟨Φ, .project (.apply f n args) l ds ty⟩)
  | computed {Φ : Frame} {p : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {σ : Place}
      (h : ∀ j D m, Memo.ofEntries es ⟨Φ, p⟩ = some (.val (.inst j)) →
        c.prog.definitions[j.definition]? = some D → D.member l = some m →
        HoldI (LegitA (c.accepting A L) A) j ∧
          (¬ (c.accepting A L).Changes ⟨j.frame l, m.expr⟩ ∨
            ElemFrom (c.accepting A L) ⟨j.frame l, m.expr⟩ (.pending σ.expr σ.frame))) :
      ArgumentForward c A L es next (.selection ⟨Φ, .project p l ds ty⟩ σ)
  | member {Φ : Frame} {p : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {σ : Place}
      (h : ∀ j D m, Memo.ofEntries es ⟨Φ, p⟩ = some (.val (.inst j)) →
        c.prog.definitions[j.definition]? = some D → D.member l = some m →
        ∃ fb x Θ, m.expr = .given l fb ∧ j.argument l = some (.pending x Θ) ∧ next (.selection ⟨Θ, x⟩ σ)) :
      ArgumentForward c A L es next (.selection ⟨Φ, .project p l ds ty⟩ σ)

def ArgumentRead.fits (w : World) : ArgumentRead → Cnt → Prop
  | .force π, k => AtMost (InstS w π) k.v
  | .elements π, k => AtMost (ElemInst w π) k.ei
  | .selection _ σ, k => AtMost (InstS w σ) k.ei

/-- All the reads of a forwarding chain fit their actual argument allocations.
The chain can alternate any number of times between forcing a binder and selecting
from a carried list. The order decreases at every such change of question. -/
theorem argument_forward_fits (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (R : ArgumentRead → Prop) (closed : ∀ q, R q → ArgumentForward c A L es R q)
    (q : ArgumentRead) (hr : R q) (entry : q.present c A L es)
    (s : ArgumentOccurrence c.prog A L.rows q.site) :
    q.fits (c.accepting A L) s.cost := by
  let w := c.accepting A L
  have terminal {π : Place} (r : ArgumentOccurrence c.prog A L.rows π)
      (gf : GoodF w A π.frame) (held : HoldF (LegitA w A) π.frame) :
      CntOK w π r.cost := by
    obtain ⟨site, env⟩ := r.site (w := w) rfl (famW_accepting hS)
      (fun _ _ h => by cases h) (le_refl _) gf held
    exact cnt_struct (famW_accepting hS) L.rows (fun _ _ h => by cases h) _ π.expr r.a r.E π.frame
      r.os r.a False (Nat.lt_succ_self _) site (notAbove_refl _) env (Or.inr r.inner)
  have original {π : Place} (atPlace : HasEntry es π) : GoodP w A π ∧ ForceFrame c A L es π.frame := by
    obtain ⟨e, he, rfl⟩ := atPlace
    exact ⟨answer_good_accepting hS (chOfA c A L) hT e he,
      OutcomeChain.ReachHold.monoF (fun _ _ => trivial) (fun _ _ _ _ h => Or.inr h) (answer_selected_frame hT he).2,
      entry_cwm_accepting hS hT he⟩
  generalize height : s.order = z
  induction z using (wellFounded_lt : WellFounded (α := Nat ×ₗ Nat ×ₗ Nat) (· < ·)).induction generalizing q with
  | h z ih =>
    cases closed q hr with
    | held held => exact (terminal s (original entry).1.inv.2 held).v
    | application => exact (cntOK_apply (famW_accepting hS).hyp (original entry).1).v
    | pick hx more =>
      obtain ⟨r, lt, cost, _⟩ := s.list_operand hS (Or.inl hx)
      have found := original entry
      have fit := ih r.order (height ▸ lt) _ more ⟨found.1.inv.2, found.2⟩ r rfl
      exact fit.mono (fun _ hz => pick_inst hx hz) ((Nat.le_add_left _ _).trans_eq (cost hx).symm)
    | sublist hx more =>
      obtain ⟨r, lt, _, cost⟩ := s.list_operand hS (Or.inr hx)
      have good := GoodP.mk ⟨_, _, tiedW_of (fun m u eq => by dsimp only [Place.expr] at eq; rw [eq] at hx; cases hx) rfl s.occ s.ty⟩ entry.1
      refine (ih r.order (height ▸ lt) _ more entry r rfl).mono ?_ (cost hx).ge
      rintro j ⟨t, elem, force⟩
      rcases sub_elems (famW_accepting hS) hx good elem with same | scalar | ⟨_, u, rfl, hu, hf⟩
      · exact ⟨t, same, force⟩
      · exact (supScalar_tInst scalar j force).elim
      · cases tInst_ready j force
        exact ⟨u, hu, hf⟩
    | namedForce held => exact (s.named hS (original entry).1.inv.2 held).v
    | heldElements held => exact (terminal s entry.1 held).ei
    | namedElements held => exact (s.named hS entry.1 held).ei
    | carried hd hm hg hx more =>
      have good := GoodP.mk ⟨_, _, tiedW_of (fun _ _ h => by cases h) rfl s.occ s.ty⟩ entry.1
      rcases s.applied_elements hS entry.2 good hd hm hg hx with empty | ⟨r, lt, cost, sub⟩
      · exact AtMost.none empty _
      · exact (ih r.order (height ▸ lt) _ more entry r rfl).mono sub cost
    | elem held elem =>
      obtain ⟨idx, item⟩ := entry
      obtain ⟨e, _, _, _, hi, hp, _⟩ := item.entry
      exact (terminal s (original ⟨e, List.mem_of_getElem? hi, hp⟩).1.inv.2 held).ei.mono
        (fun j hj => ⟨_, elem, ForceOut.pending hj⟩) le_rfl
    | literal more | map more =>
      obtain ⟨idx, item⟩ := entry
      obtain ⟨r, _, less, cost⟩ := (by first
        | exact ArgumentOccurrence.literal_occurrence hS hT s item
        | exact ArgumentOccurrence.map hS hT s item : ∃ r, _)
      have bound := ih r.order (height ▸ s.order_below r less) _ more (item.pending hT) r rfl
      exact bound.mono (fun _ h => h) cost
    | @binder i bs ow k more =>
      rcases s.binder hS hT entry with done | ⟨src, y, Θ, idx, r, _, slotInfo, sel, lt, eq, cost⟩
      · exact done
      · obtain ⟨op, pos, b, slot, body⟩ := slotInfo
        have bound := ih r.order (height ▸ lt) _ (more _ pos op src b slot body y Θ rfl) ⟨idx, sel⟩ r rfl
        change AtMost _ s.cost.v
        rw [eq]
        exact bound.mono (fun _ h => h) ((Nat.le_add_left _ 1).trans_eq cost.symm)
    | applied hd hm hg hx more =>
      rcases s.applied hS hT entry hd hm hg hx with ok | ⟨r, he, lt, fail⟩
      · exact ok
      · exact (fail (ih r.order (height ▸ lt) _ more he r rfl)).elim
    | computed field =>
      obtain ⟨idx, item⟩ := entry
      obtain ⟨j, D, m, mi, operand, hd, hm, _, memberItem, cost, _⟩ := s.project hS hT item
      obtain ⟨held, accepts⟩ := field j D m operand hd hm
      have elem := accepts.elim (memberItem.accepting_elem hS hT) id
      obtain ⟨e, _, _, _, hi, hp, _⟩ := memberItem.entry
      have good := (original ⟨e, List.mem_of_getElem? hi, hp⟩).1
      have bound := member_ok (famW_accepting hS) L.rows (fun _ _ h => by cases h) (le_refl _)
        (goodF_instance good.inv.2) (goodP_instTyW good) held hd hm
      exact bound.ei.mono (fun _ hz => ⟨_, elem, ForceOut.pending hz⟩) cost
    | member more =>
      obtain ⟨idx, item⟩ := entry
      obtain ⟨j, D, m, mi, operand, hd, hm, _, _, _, arg⟩ := s.project hS hT item
      obtain ⟨fb, x, Θ, hg, hx, go⟩ := more j D m operand hd hm
      obtain ⟨ai, r, _, next, rank, cost⟩ := arg fb x Θ hg hx
      have bound := ih r.order (height ▸ s.order_below r (Or.inl rank)) _ go ⟨ai, next⟩ r rfl
      exact bound.mono (fun _ h => h) cost


/-- The selected force at the actual binder slot, at the budget recovered from
the caller. A forwarding source pays even the count before the binder's extra one. -/
theorem SelectedEntry.forward_bound (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {Φ Θ : Frame} {op src b y : Expr} {pos : Nat}
    (sel : SelectedEntry es Φ op (.pending y Θ) pos) (hop : op.bodyOp? = some (src, b))
    (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, src⟩)
    {R : ArgumentRead → Prop} (closed : ∀ q, R q → ArgumentForward c A L es R q)
    (route : R (.selection ⟨Φ, src⟩ ⟨Θ, y⟩)) :
    AtMost (InstS (c.accepting A L) ⟨Θ, y⟩) s.cost.ei := by
  obtain ⟨src', b', srcEq, e, he, whereAt, v, ts, k, hv, hl, ht, _⟩ := sel
  rw [hop] at srcEq
  cases srcEq
  obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp he
  exact argument_forward_fits hS hT R closed _ route ⟨idx, ⟨e, v, ts, k, hi, whereAt, hv, hl, ht⟩⟩ s

/-- The aggregate of the source list is the exact obligation at position zero.
At a legitimate positive slot, even in an accepting-only caller, a shortfall
requires a particular pending force. Its list is fixed in accepting. -/
theorem legit_slot_excess {w : World} {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k pos n : Nat} {t : Thunk} {src b op : Expr}
    (slot : bs[k]? = some ((t, pos), op)) (body : op.bodyOp? = some (src,b))
    (legit : LegitBind w (outside i bs ow k) op t pos)
    (bad : ¬ AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) (1 + n)) :
    let Φ := outside i bs ow k
    (pos = 0 ∧ t = .pending src Φ ∧ InstS w ⟨.mk i bs ow, .binder k⟩ = ElemInst w ⟨Φ,src⟩) ∨
    ∃ y Θ, pos ≠ 0 ∧ t = .pending y Θ ∧ ¬ w.Changes ⟨Φ,src⟩ ∧
      ElemFrom w ⟨Φ,src⟩ t ∧ ¬ AtMost (InstS w ⟨Θ,y⟩) (1 + n) := by
  intro Φ
  have sub : InstS w ⟨.mk i bs ow, .binder k⟩ ⊆ ElemInst w ⟨Φ,src⟩ :=
    fun _ hz => binder_inst slot body legit hz
  obtain ⟨src', b', hb, fixed⟩ := legit
  rw [body] at hb
  cases hb
  rcases fixed with ⟨rfl, rfl, _⟩ | ⟨j, rfl, nc, v, ts, ho, hl, ht⟩
  · exact Or.inl ⟨rfl, rfl, Set.Subset.antisymm sub (fun _ ⟨_, elem, force⟩ =>
      MayOut.element (Φ := .mk i bs ow) slot elem force)⟩
  · have positive := Nat.succ_ne_zero j
    cases t with
    | ready v => exact (bad (tInst_ready_le.mono (fun _ hz => positive_binder slot positive hz)
        (Nat.le_add_right _ _))).elim
    | pending y Θ =>
      exact Or.inr ⟨y, Θ, positive, rfl, nc, .list ho hl (List.mem_of_getElem? ht),
        fun fits => bad (by rwa [positive_pending_instances slot positive])⟩

/-- At the failed accepting member count, rule out every closed forwarding
route at the actual positive slot. For a binder that itself has an answer
entry, all its slots use the particular total selection, including those
that are also legitimate in accepting. -/
theorem member_argument_binder_residual (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {j : Instance} {l k : Nat}
    {D : Definition} {m : MemberDecl} {fb : Option Expr} {i : Instance}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    (selected : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hgiven : m.expr = .given l fb)
    (hx : j.argument l = some (.pending (.binder k) (.mk i bs ow))) (rowsLeft : Nat) :
    let w := c.accepting A L
    let Φ := outside i bs ow k
    ¬ AtMost (InstS w ⟨j.frame l, m.expr⟩) (mc c.prog A L.rows rowsLeft j.definition l).v →
    ∃ (op src b : Expr) (t : Thunk) (pos : Nat) (s : ArgumentOccurrence c.prog A L.rows ⟨Φ, src⟩),
      s.ceiling = (A.member j.definition l).rank ∧ bs[k]? = some ((t, pos), op) ∧
      op.bodyOp? = some (src, b) ∧
      ((¬ HasEntry es ⟨.mk i bs ow, .binder k⟩ ∧ LegitBind w Φ op t pos ∧
        ((pos = 0 ∧ t = .pending src Φ ∧ InstS w ⟨.mk i bs ow, .binder k⟩ = ElemInst w ⟨Φ,src⟩) ∨
         ∃ y Θ, pos ≠ 0 ∧ ¬ HasEntry es ⟨Φ,src⟩ ∧ t = .pending y Θ ∧ ¬ w.Changes ⟨Φ,src⟩ ∧ ElemFrom w ⟨Φ,src⟩ t ∧
           ¬ AtMost (InstS w ⟨Θ,y⟩) (1 + s.cost.ei)) ∧
        ¬ AtMost (ElemInst w ⟨Φ, src⟩) (1 + s.cost.ei) ∧
        ∀ (R : ArgumentRead → Prop), (∀ q, R q → ArgumentForward c A L es R q) →
          ¬ R (.elements ⟨Φ, src⟩)) ∨
       ∃ y Θ, t = .pending y Θ ∧ SelectedEntry es Φ op t pos ∧ HasEntry es ⟨Θ, y⟩ ∧
         Concrete Θ ∧ ¬ AtMost (InstS w ⟨Θ, y⟩) (1 + s.cost.ei) ∧
         ∀ (R : ArgumentRead → Prop), (∀ q, R q → ArgumentForward c A L es R q) →
           ¬ R (.selection ⟨Φ, src⟩ ⟨Θ, y⟩)) := by
  classical
  intro w Φ bad
  have stop {src b op pos y Θ} (s : ArgumentOccurrence c.prog A L.rows ⟨Φ,src⟩)
      (hb : op.bodyOp? = some (src,b)) (sel : SelectedEntry es Φ op (.pending y Θ) pos)
      (no : ¬ AtMost (InstS w ⟨Θ,y⟩) (1 + s.cost.ei)) (R : ArgumentRead → Prop)
      (closed : ∀ q, R q → ArgumentForward c A L es R q) (route : R (.selection ⟨Φ,src⟩ ⟨Θ,y⟩)) : False :=
    no ((sel.forward_bound hS hT hb s closed route).mono (fun _ h => h) (Nat.le_add_left _ _))
  obtain ⟨E, a, Γ, ns, os, path, occ, hty, gf, frame, inner, lower, same, cap⟩ :=
    member_argument hS selected made hD hm hgiven hx rowsLeft
  by_cases entry : HasEntry es ⟨.mk i bs ow, .binder k⟩
  · let binderSite : ArgumentOccurrence c.prog A L.rows ⟨.mk i bs ow, .binder k⟩ :=
      ⟨_, E, a, Γ, ns, os, path, occ, hty, inner, lower⟩
    rcases binderSite.binder hS hT entry with fits |
      ⟨src, y, Θ, idx, r, ceiling, ⟨op, pos, b, slot, body⟩, item, _, eq, cost⟩
    · exact (bad (fits.mono same.subset cap.1)).elim
    · obtain ⟨e, he, whereAt⟩ := entry
      have all := answer_selected_frame hT he
      rw [whereAt] at all
      have sel := all.2.binds k _ slot
      have forceBad : ¬ AtMost (InstS w ⟨Θ,y⟩) (1 + r.cost.ei) := by
        intro fits
        have atBinder := fits.mono eq.subset cost.ge
        exact bad (atBinder.mono same.subset cap.1)
      exact ⟨op, src, b, _, pos, r, ceiling, slot, body, Or.inr ⟨y, Θ, rfl, sel, item.pending hT,
        (SelectedEntry.pending_frame hT sel).1, forceBad, stop r body sel forceBad⟩⟩
  · obtain ⟨E, outer, Γ, ns, op, src, b, al, t, pos, slot, hb, path, occ, hty, inner, lower, fail⟩ :=
      member_argument_binder_slot hS selected made hD hm hgiven hx rowsLeft bad
    let s : ArgumentOccurrence c.prog A L.rows ⟨Φ, src⟩ :=
      ⟨_, E, al, Γ, ns, outer, path, occ, hty, inner, lower⟩
    refine ⟨op, src, b, t, pos, s, rfl, slot, hb, ?_⟩
    by_cases noSelection : ¬ SelectedEntry es Φ op t pos
    · have legit := (frame.selected.binds k _ slot).resolve_right noSelection
      have elemBad : ¬ AtMost (ElemInst w ⟨Φ,src⟩) (1 + s.cost.ei) := fun h =>
        fail (h.mono (fun _ hz => binder_inst slot hb legit hz) le_rfl)
      refine Or.inl ⟨entry, legit, ?_, elemBad, ?_⟩
      · rcases legit_slot_excess slot hb legit fail with zero | ⟨y, Θ, posNe, eq, fixed, elem, forceBad⟩
        · exact Or.inl zero
        · exact Or.inr ⟨y, Θ, posNe, fun atSrc => noSelection (selected_of_legit_source hS hT legit hb posNe atSrc),
            eq, fixed, elem, forceBad⟩
      · intro R closed route
        have outsideFrame : ForceFrame c A L es Φ :=
          ⟨OutcomeSib.holdF_outside frame.selected k, OutcomeSib.holdF_outside frame.made k⟩
        have fit := argument_forward_fits hS hT R closed _ route ⟨OutcomeSib.goodF_outside gf k, outsideFrame⟩ s
        exact elemBad (fit.mono (fun _ h => h) (Nat.le_add_left _ _))
    · have sel := Classical.not_not.mp noSelection
      have posNe : pos ≠ 0 := by
        obtain ⟨_, _, _, _, _, _, _, _, q, _, _, _, atPos⟩ := sel
        change pos = q + 1 at atPos
        omega
      cases t with
      | ready v => exact (fail (tInst_ready_le.mono (fun _ hz => positive_binder slot posNe hz)
          (Nat.le_add_right _ _))).elim
      | pending y Θ =>
        have forceBad : ¬ AtMost (InstS w ⟨Θ,y⟩) (1 + s.cost.ei) := fun fits =>
          fail (by rwa [positive_pending_instances slot posNe])
        exact Or.inr ⟨y, Θ, rfl, sel, sel.pending_entry hT, (sel.pending_frame hT).1,
          forceBad, stop s hb sel forceBad⟩

end Lemma.Link.RoomCount.MustSplit
