module
public import Proofs.Query.RoomCountCntMustSplitPosition

/-! Counting a force in its captured frame. The accepting member of an instance
returned by that force can read an application argument in a different frame. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.BoundProof
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryTop Lemma.Link.QueryWorld CntS RoomQ

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- The provenance carried into a force and into any of its pending argument
frames. Bindings come from accepting or an indexed answer entry. Instances
retain their application maker. -/
structure ForceFrame (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) (Φ : Frame) : Prop where
  selected : HoldF (SelectedBind (c.accepting A L) es) Φ
  made : HoldF (CWM (c.accepting A L) (c.widening A L) A) Φ

theorem SelectedEntry.force_frame (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {Φ Ψ : Frame} {op body : Expr} {pos : Nat}
    (sel : SelectedEntry es Φ op (.pending body Ψ) pos) :
    GoodP (c.accepting A L) A ⟨Ψ, body⟩ ∧ ForceFrame c A L es Ψ := by
  obtain ⟨e, he, whereAt⟩ := sel.pending_entry hT
  have good := answer_good_accepting hS (chOfA c A L) hT e he
  have made := entry_cwm_accepting hS hT he
  rw [whereAt] at good made
  exact ⟨good, OutcomeChain.ReachHold.monoF (fun _ _ => trivial) (fun _ _ _ _ h => Or.inr h)
    (sel.pending_frame hT).2, made⟩

/-- The ranked accepting evaluation preserves both parts of the frame check
on every possible instance, for any expression in the frame. -/
theorem ForceFrame.read_instance {Ψ : Frame} (frame : ForceFrame c A L es Ψ) (hS : Setup c A L)
    {read : Expr} {j : Instance} (good : GoodP (c.accepting A L) A ⟨Ψ, read⟩)
    (hj : j ∈ InstS (c.accepting A L) ⟨Ψ, read⟩) :
    HoldI (SelectedBind (c.accepting A L) es) j ∧
    HoldI (CWM (c.accepting A L) (c.widening A L) A) j := by
  have env := env_accepting hS
  have world := worldCheck_cwm (w' := c.widening A L) env OutcomeChain.open_accepting (fun _ => rfl)
  exact ⟨HoldV.inst_inv (hold_mayOut worldCheck_selected env.ranked hj good frame.selected),
    HoldV.inst_inv (hold_mayOut world env.ranked hj good frame.made)⟩

/-- Each slot of an application's operand environment points to the enclosing
list at the same binder index in the caller's original frame. -/
theorem operandEnv_slot {P : Program} {N : Nat} {base : Nat → Room.Env}
    {E : Room.Env} {Φ : Frame} {os : List (Nat × Nat)}
    (path : OperandEnv P A N base E Φ os) {k pos : Nat} {t : Thunk} {op : Expr}
    (hk : Φ.bound[k]? = some ((t, pos), op)) :
    let Ψ := outF Φ k
    ∃ (parent : Room.Env) (outer : List (Nat × Nat)) (Γ : Scope) (ns : List Nat)
      (l b : Expr) (al : Ann), op.bodyOp? = some (l, b) ∧
      OperandEnv P A N base parent Ψ outer ∧
      OccR P A Ψ.instance.definition Γ ns outer Ψ.operators Ψ.owner l al ∧
      FrameTyW P A Ψ Γ ns ∧ Inner P A Ψ.instance.definition l al ∧ os[k]? = some (al.rank, al.layer) ∧
      E.ops[k]? = some (cnt P A N parent l al) := by
  induction path generalizing k with
  | root => simp [Frame.bound] at hk
  | @push E Φ os Γ ns src l b a al ab parent occ ty hb ha u j ih =>
    cases Φ with
    | mk i bs ow =>
      cases k with
      | zero =>
        change some ((u, j), src) = some ((t, pos), op) at hk
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
        exact ⟨E, os, Γ, ns, l, b, al, hb, parent, OccR.operand occ hb ha, ty,
          occR_part_inner occ (by rw [Expr.parts_of_bodyOp hb, ha]; simp), rfl, rfl⟩
      | succ k => exact ih hk

/-- At a positive slot, forcing the binder has exactly the possible instances
of its captured expression in the force world, irrespective of how a list in
that world evaluates. This equality holds at every numeric allowance. -/
theorem positive_pending_instances {w : World} {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k pos : Nat} {x op : Expr} {Θ : Frame}
    (hk : bs[k]? = some ((.pending x Θ, pos), op)) (hp : pos ≠ 0) :
    InstS w ⟨.mk i bs ow, .binder k⟩ = InstS w ⟨Θ, x⟩ := by
  apply Set.Subset.antisymm
  · intro j h
    exact (tInst_pending ▸ positive_binder hk hp h : j ∈ InstS w ⟨Θ, x⟩)
  · intro j force
    have read : (.mk i bs ow : Frame).binders[k]? = some (.pending x Θ) := by
      simp [Frame.binders, Frame.bound, List.getElem?_map, hk]
    apply MayOut.step (AStep.step (Step.binder read QueryTwo.forces_single) ?_ ?_ (MayOut.depth force))
      (QueryTwo.single_reads force _)
    · rintro ⟨slot, eq, zero⟩
      cases eq
      simp [Frame.positions, Frame.bound, List.getElem?_map, hk, hp] at zero
    · intro l b hb
      cases hb

/-- The instance values of a bound given come from its caller's original force. -/
theorem given_argument_cover {w : World} {Φ Ψ : Frame} {x : Expr} {l : Nat}
    {fb : Option Expr} (hx : Φ.instance.argument l = some (.pending x Ψ)) :
    InstS w ⟨Φ, .given l fb⟩ ⊆ InstS w ⟨Ψ, x⟩ := by
  intro j hj
  rcases given_inst hj with ⟨t, ht, hf⟩ | ⟨_, _, hn, -⟩
  · rw [hx] at ht
    cases ht
    rw [← tInst_pending]
    exact hf
  · rw [hx] at hn
    cases hn

/-- A pending application argument supplies exactly the given's possible
instances, including when it reads a binder in its original caller. -/
theorem given_argument_instances {w : World} {Φ Θ : Frame} {x : Expr} {l : Nat}
    {fb : Option Expr} (hx : Φ.instance.argument l = some (.pending x Θ)) :
    InstS w ⟨Φ, .given l fb⟩ = InstS w ⟨Θ, x⟩ := by
  apply Set.Subset.antisymm (given_argument_cover hx)
  intro j force
  exact MayOut.step (AStep.step (Step.givenBound hx QueryTwo.forces_single)
    (by rintro ⟨k, h, -⟩; cases h) (by intro a b h; cases h) (MayOut.depth force))
    (QueryTwo.single_reads force _)

/-- At the entered member's actual row budget, an argument-bound given includes
the count of this caller occurrence at a strictly lower rank. If its numeric
member bound fails, the same accepting force already fails its own count at
that occurrence. -/
theorem member_argument (hS : Setup c A L) {Θ : Frame} {x : Expr}
    {l : Nat} {fb : Option Expr} {j : Instance} {D : Definition} {m : MemberDecl}
    (selected : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hgiven : m.expr = .given l fb) (hx : j.argument l = some (.pending x Θ)) (rowsLeft : Nat) :
    let w := c.accepting A L
    let N := L.rows
    let M := fun d p => if (A.member d p).rank < (A.member j.definition l).rank
      then member c.prog A N d p else Cnt.zero
    ∃ (E : Room.Env) (xa : Ann) (Γ : Scope) (ns : List Nat) (os : List (Nat × Nat)),
      OperandEnv c.prog A N (fun d => { d := d, ops := [], low := M, row := M, arg := M }) E Θ os ∧
      OccR c.prog A Θ.instance.definition Γ ns os Θ.operators Θ.owner x xa ∧
      FrameTyW c.prog A Θ Γ ns ∧ GoodF w A Θ ∧ ForceFrame c A L es Θ ∧ Inner c.prog A Θ.instance.definition x xa ∧
      xa.rank < (A.member j.definition l).rank ∧
      InstS w ⟨j.frame l, m.expr⟩ = InstS w ⟨Θ, x⟩ ∧
      Cnt.Le (cnt c.prog A N E x xa) (mc c.prog A N rowsLeft j.definition l) := by
  intro w N M
  obtain ⟨E, xa, Γ, ns, os, path, occ, ty, good, inner, lower, budget⟩ :=
    argument_occurrence (famW_accepting hS) N M (argApp_of_madeLM made.holds.1) hx
  refine ⟨E, xa, Γ, ns, os, path, occ, ty, good, ⟨?_, ?_⟩, inner, lower, ?_, ?_⟩
  · cases CntS.HoldI.argument selected hx with | pending h => exact h
  · cases CntS.HoldI.argument made hx with | pending h => exact h
  · rw [hgiven]
    exact given_argument_instances (Φ := j.frame l) hx
  · apply Cnt.Le.trans budget
    change Cnt.Le (argCnt c.prog A N M j.definition l) _
    rw [mc]
    simp only [hD, Option.bind_some, hm, hgiven]
    unfold Room.cnt
    rw [cntB_unfold]
    simp [cntNode, Cnt.Le, Cnt.sup, M, member]
    omega

/-- For every map body selected in total, recover its own typed occurrence and
both environments under its original binder, even when the map's parent also
has foreign binders. Any accepting force at this occurrence is charged to
the paired receiver by set inclusion and the two exact planner budgets. -/
theorem mdc_map_force {e : Entry} {Tf : List Key} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (hR : MRun c A L e Tf)
    (family : Bool) {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j lab : Nat} {op l body outer item : Expr} {Ψ : Frame} {ds : Finset Nat} {ty : Ty}
    (hk : bs[k]? = some ((.pending item Ψ, j), op)) (hop : op.bodyOp? = some (.map l body, outer)) :
    let w := c.accepting A L
    let u := c.widening A L
    let s := MDcT hS hT he Tf
    let Φ := outside i bs ow k
    let ρ : Place := ⟨.mk i bs ow, .binder k⟩
    let pr := Expr.project (.binder k) lab ds ty
    ¬ LegitBind w Φ op (.pending item Ψ) j →
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb w u A family s d)
      (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
      x.2.e = pr → (⟨ρ.frame, pr⟩ : Place) ∈ atNode w (s.filter fun π =>
        decide (Fam0 w u A π.frame.instance) = family) x.1.2.2.2.2 x.1.1 →
      ∃ (t : Thunk) (n : Nat) (C W : Room.Env) (al ab : Ann) (os : List (Nat × Nat)),
        let EC := C.push (cntB c.prog A L.rows true C l al)
        let EW := W.push (cnt c.prog A L.rows W l al)
        let bC := cntB c.prog A L.rows true EC body ab
        let bW := cnt c.prog A L.rows EW body ab
        MemberTables c.prog A L.rows EC ∧ MemberTables c.prog A L.rows EW ∧
        item = body ∧ Ψ = Φ.extend (.map l body) t (n + 1) ∧
        SelectedEntry es Φ op (.pending body Ψ) j ∧ SelectedEntry es Φ (.map l body) t (n + 1) ∧
        HasEntry es ⟨Ψ, body⟩ ∧ Concrete Ψ ∧ Site u A Ψ ((al.rank, al.layer) :: os) body ab ∧
        (∀ X, EnvOK u A EC Ψ ((al.rank, al.layer) :: os) X True) ∧
        (∀ X, EnvOK u A EW Ψ ((al.rank, al.layer) :: os) X True) ∧
        InstS w ρ ⊆ InstS w ⟨Ψ, body⟩ ∧
        1 + bC.v ≤ (x.2.kidC c.prog A L.rows 0).v ∧
        1 + bW.v ≤ (x.2.kidW c.prog A L.rows 0).v := by
  intro w u s Φ ρ pr foreign x hx hpr hπ
  obtain ⟨hm, _, hf⟩ := Finset.mem_filter.mp hπ
  have sel := mdc_foreign_entry hS hT he hR (Finset.mem_filter.mp hm).1 hk foreign
  obtain ⟨jpos, goodMap, t, n, hitem, hframe, input, _⟩ := sel.map_input hS hT hop
  subst item Ψ
  obtain ⟨concrete, _⟩ := sel.pending_frame hT
  have entry := sel.pending_entry hT
  obtain ⟨ent, het, atBody⟩ := entry
  have goodBody := answer_good_widening hS (chOf c A L) hT ent het
  rw [atBody] at goodBody
  obtain ⟨src, bd, hsrc, a, hmA, atMap, -⟩ := id sel
  rw [hop] at hsrc
  cases hsrc
  have parentLegit := legitA_of_cw (entry_cw_widening hS hT hmA)
  rw [atMap] at parentLegit
  have rows : ∀ key m, u.ctx.req key = some (.rows m) → m ≤ L.rows := hN_of_reqRowsIn hS.intake.2.2
  have routes := rootNodes_binderSourceTables (famW_widening hS) rows (le_refl _) (MfM c A L)
    (liftOK_liftFM w) hD hro (instSMb_defn (w := w) (w' := u) (A := A) family s d) x hx
  obtain ⟨o, sf, src, bd, ann, outerAnn, heOp, hb, ha, hf', ⟨pos, tablesW, tablesC⟩, hc, hw⟩ :=
    BinderSources.projection (x := x.2) routes hf hk hpr
  rw [hop] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  obtain ⟨hd, Γ, ns, os, occ, hty, envW, envC⟩ :=
    pos _ hf' Φ rfl goodMap.inv.2 parentLegit (goodP_instTyW goodMap)
  rw [heOp] at occ
  have parent : Site u A Φ os op o.a := ⟨⟨Γ, ns, hd ▸ occ, hty⟩, goodMap.inv.2, parentLegit⟩
  have mapSite := site_operand parent hop ha
  have F := famW_widening hS
  obtain ⟨scope, rank⟩ := mapSite.ranked F.hyp
  obtain ⟨al, ab, parts⟩ := two_parts rank.length_eq
  have operand := site_operand mapSite (l := l) (b := body) rfl parts
  obtain ⟨il, ib, hbody, ae, hme, hplace, v, ts, q, ho, hl, ht, hind⟩ := id input
  change some (l, body) = some (il, ib) at hbody
  cases hbody
  have bind := answer_legitBind_widening hS hT (op := .map l body) rfl hme hplace ho hl ht
  obtain ⟨left, right, equation, binding⟩ := bind
  change some (l, body) = some (left, right) at equation
  cases equation
  have bodyFrame : BodyFrame u Φ l t (n + 1) := by
    rw [hind]
    rcases binding with hz | ⟨p, hp, hn, v', ts', hv', hl', ht'⟩
    · exact Or.inl hz
    · exact Or.inr ⟨p, v', ts', hp, hn, hv', hl', ht'⟩
  have bodySite := site_body F mapSite (l := l) (b := body) rfl parts bodyFrame goodBody
  have conParent : Concrete Φ := by
    intro b hb
    exact concrete b (List.mem_cons_of_mem _ hb)
  have extendEnv (mode : Bool) (E : Room.Env) (env : ∀ X, EnvOK u A E Φ os X True) (X : Ann) :=
    envOK_push (env X) (e := .map l body) (b := body) (r₀ := (al.rank, al.layer))
      (c := cntB c.prog A L.rows mode E l al) rfl (fun _ =>
        cnt_structC F L.rows rows _ mode l al E Φ os al True (Nat.lt_succ_self _)
          operand (notAbove_refl _) (env al) (Or.inl trivial) (fun _ => conParent)) t (n + 1)
  have cover := positive_binder (w := w) (i := i) (ow := ow) hk jpos
  rw [tInst_pending] at cover
  refine ⟨t, n, o.C, o.W, al, ab, os, tablesC, tablesW, rfl, rfl, sel, input, ⟨ent, het, atBody⟩, concrete, bodySite,
    extendEnv true o.C (envC conParent), extendEnv false o.W envW, cover, ?_, ?_⟩
  · change (x.2.kidC c.prog A L.rows 0).v = 1 + (cntB c.prog A L.rows true o.C (.map l body) ann).ee at hc
    rw [hc]
    have h := (map_body_le c.prog A L.rows true o.C l body ann false).1
    simpa [parts] using Nat.add_le_add_left h 1
  · change (x.2.kidW c.prog A L.rows 0).v = 1 + (Room.cnt c.prog A L.rows o.W (.map l body) ann).ei at hw
    rw [hw]
    have h := (map_body_le c.prog A L.rows false o.W l body ann false).2
    simpa [parts, Room.cnt] using Nat.add_le_add_left h 1

/-- A projection forced in its captured frame is counted from the instances of
the operand. Any failure of its planner count lies either at that operand
or at an actual lower member in the accepting evaluation. -/
theorem ForceFrame.project_descent {Ψ : Frame} (frame : ForceFrame c A L es Ψ) (hS : Setup c A L)
    {p : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (good : GoodP (c.accepting A L) A ⟨Ψ, .project p l ds ty⟩)
    (E : Room.Env) (a : Ann) (mode : Bool) :
    let w := c.accepting A L
    let π : Place := ⟨Ψ, .project p l ds ty⟩
    let kp := cntB c.prog A L.rows mode E p (a.parts.getD 0 default)
    let km := projCnt A E l ds a
    ¬ AtMost (InstS w π) (cntB c.prog A L.rows mode E π.expr a).v →
    (¬ AtMost (InstS w ⟨Ψ, p⟩) kp.v ∧ μ w A ⟨Ψ, p⟩ < μ w A π) ∨
      ∃ (j : Instance) (D : Definition) (m : MemberDecl),
        j ∈ InstS w ⟨Ψ, p⟩ ∧ c.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
        HoldI (SelectedBind w es) j ∧ HoldI (CWM w (c.widening A L) A) j ∧
        GoodP w A ⟨j.frame l, m.expr⟩ ∧ μ w A ⟨j.frame l, m.expr⟩ < μ w A π ∧
        ¬ AtMost (InstS w ⟨j.frame l, m.expr⟩) km.v := by
  intro w π kp km fail
  let F := famW_accepting hS
  have hp := F.ranked.project good
  by_cases operand : AtMost (InstS w ⟨Ψ, p⟩) kp.v
  · right
    by_contra noMember
    apply fail
    have members (j : Instance) (hj : j ∈ InstS w ⟨Ψ, p⟩) : AtMost (MemInst w l j) km.v := by
      cases hD : c.prog.definitions[j.definition]? with
      | none =>
        apply AtMost.none
        rintro z ⟨D, m, hd, -⟩
        rw [show w.ctx.prog = c.prog from rfl, hD] at hd
        cases hd
      | some D =>
        cases hm : D.member l with
        | none =>
          apply AtMost.none
          rintro z ⟨D', m, hd, hl, -⟩
          rw [show w.ctx.prog = c.prog from rfl, hD] at hd
          cases hd
          rw [hm] at hl
          cases hl
        | some m =>
          have gi := RKR.goodI_of (mayOutR F.hyp hj hp.1 _ rfl)
          have lower := RKR.project_lt F.hyp good hj gi hD hm
          have held := frame.read_instance hS hp.1 hj
          have covered : AtMost (InstS w ⟨j.frame l, m.expr⟩) km.v := by
            by_contra bad
            exact noMember ⟨j, D, m, hj, hD, hm, held.1, held.2, lower.1, lower.2, bad⟩
          apply covered.mono _ le_rfl
          rintro z ⟨D', m', hd, hl, hz⟩
          rw [show w.ctx.prog = c.prog from rfl, hD] at hd
          cases hd
          rw [hm] at hl
          cases hl
          exact hz
    refine (project_instances operand members).mono (fun _ h => h) ?_
    dsimp only [π, kp, km]
    rw [cntB_unfold c.prog A L.rows mode E (.project p l ds ty) a]
    simp [cntNode, kidB, partB, Expr.parts, Cnt.sup, Cnt.scale, Cnt.own]
  · exact Or.inl ⟨operand, hp.2⟩

/-- The failed member count fails at the very same binder and at the allowance
recorded by its own argument occurrence. This comparison needs no answer entry. -/
theorem member_argument_binder_slot (hS : Setup c A L)
    {j : Instance} {l k : Nat}
    {D : Definition} {m : MemberDecl} {fb : Option Expr} {i : Instance}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    (selected : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hgiven : m.expr = .given l fb)
    (hx : j.argument l = some (.pending (.binder k) (.mk i bs ow))) (rowsLeft : Nat) :
    let w := c.accepting A L
    let N := L.rows
    let Φ := outside i bs ow k
    let M := fun d p => if (A.member d p).rank < (A.member j.definition l).rank
      then member c.prog A N d p else Cnt.zero
    ¬ AtMost (InstS w ⟨j.frame l, m.expr⟩) (mc c.prog A N rowsLeft j.definition l).v →
    ∃ (E : Room.Env) (outer : List (Nat × Nat)) (Γ : Scope) (ns : List Nat)
      (op src b : Expr) (al : Ann) (t : Thunk) (pos : Nat),
      let allowance := 1 + (cnt c.prog A N E src al).ei
      bs[k]? = some ((t, pos), op) ∧ op.bodyOp? = some (src, b) ∧
      OperandEnv c.prog A N (fun d => { d := d, ops := [], low := M, row := M, arg := M }) E Φ outer ∧
      OccR c.prog A Φ.instance.definition Γ ns outer Φ.operators Φ.owner src al ∧
      FrameTyW c.prog A Φ Γ ns ∧ Inner c.prog A Φ.instance.definition src al ∧
      al.rank < (A.member j.definition l).rank ∧
      ¬ AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) allowance := by
  intro w N Φ M fail
  obtain ⟨E, xa, Γ, ns, os, path, occ, hty, gf, _, _, lower, cover, cost⟩ :=
    member_argument hS selected made hD hm hgiven hx rowsLeft
  have bad : ¬ AtMost (InstS w ⟨.mk i bs ow, .binder k⟩)
      (Room.cnt c.prog A N E (.binder k) xa).v := fun h => fail (h.mono cover.subset cost.1)
  have f := famW_accepting hS
  have good : GoodP w A ⟨.mk i bs ow, .binder k⟩ :=
    .mk ⟨_, _, tiedW_of (π := ⟨.mk i bs ow, .binder k⟩) (fun _ _ h => by cases h)
      rfl occ hty⟩ gf
  cases hk : bs[k]? with
  | none =>
    exact (bad (cntOK_binder_none f good hk (Nat.le_add_right _ _) (Nat.le_add_right _ _)).v).elim
  | some slot =>
    obtain ⟨⟨t, pos⟩, op⟩ := slot
    obtain ⟨parent, outer, scope, sizes, src, b, al, hb, parentPath, source, sourceTy, inner, rankAt, slotAt⟩ :=
      operandEnv_slot path hk
    have order := (occ.ranked f.hyp.setup.planned.haccepted.hranked).binder_inv rankAt
    have less : al.rank < (A.member j.definition l).rank := by dsimp at order; omega
    let budget := 1 + (Room.cnt c.prog A N parent src al).ei
    have eqBudget : (Room.cnt c.prog A N E (.binder k) xa).v = budget := by
      change 1 + (E.ops.getD k Cnt.zero).ei = _
      rw [List.getD_eq_getElem?_getD, slotAt]
      rfl
    rw [eqBudget] at bad
    exact ⟨parent, outer, scope, sizes, op, src, b, al, t, pos, rfl, hb, parentPath,
      source, sourceTy, inner, less, bad⟩

/-- If forcing a binder argument exceeded the member charge, follow the
actual caller slot to a lower-ranked list. For an inherited positive binding
only its one selected force has to be covered. -/
theorem member_argument_binder (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {j : Instance} {l k : Nat}
    {D : Definition} {m : MemberDecl} {fb : Option Expr} {i : Instance}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    (selected : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hgiven : m.expr = .given l fb)
    (hx : j.argument l = some (.pending (.binder k) (.mk i bs ow))) (rowsLeft : Nat) :
    let w := c.accepting A L
    let N := L.rows
    let Φ := outside i bs ow k
    let M := fun d p => if (A.member d p).rank < (A.member j.definition l).rank
      then member c.prog A N d p else Cnt.zero
    ¬ AtMost (InstS w ⟨j.frame l, m.expr⟩) (mc c.prog A N rowsLeft j.definition l).v →
    ∃ (E : Room.Env) (outer : List (Nat × Nat)) (Γ : Scope) (ns : List Nat)
      (op src b : Expr) (al : Ann) (t : Thunk) (pos : Nat),
      let allowance := 1 + (cnt c.prog A N E src al).ei
      bs[k]? = some ((t, pos), op) ∧ op.bodyOp? = some (src, b) ∧
      OperandEnv c.prog A N (fun d => { d := d, ops := [], low := M, row := M, arg := M }) E Φ outer ∧
      OccR c.prog A Φ.instance.definition Γ ns outer Φ.operators Φ.owner src al ∧
      FrameTyW c.prog A Φ Γ ns ∧ Inner c.prog A Φ.instance.definition src al ∧
      al.rank < (A.member j.definition l).rank ∧
      ((LegitBind w Φ op t pos ∧ ¬ AtMost (ElemInst w ⟨Φ, src⟩) allowance) ∨
        ∃ y Θ, t = .pending y Θ ∧ ¬ LegitBind w Φ op t pos ∧ SelectedEntry es Φ op t pos ∧ HasEntry es ⟨Θ, y⟩ ∧
          Concrete Θ ∧ ¬ AtMost (InstS w ⟨Θ, y⟩) allowance) := by
  intro w N Φ M fail
  obtain ⟨E, outer, scope, sizes, op, src, b, al, t, pos, hk, hb, path, source, ty, inner, less, bad⟩ :=
    member_argument_binder_slot hS selected made hD hm hgiven hx rowsLeft fail
  refine ⟨E, outer, scope, sizes, op, src, b, al, t, pos, hk, hb, path, source, ty, inner, less, ?_⟩
  have caller : HoldF (SelectedBind w es) (.mk i bs ow) := by
    cases CntS.HoldI.argument selected hx with | pending h => exact h
  by_cases legit : LegitBind w Φ op t pos
  · exact Or.inl ⟨legit, fun h => bad (h.mono (fun _ hz => binder_inst hk hb legit hz) le_rfl)⟩
  · have sel := (caller.binds k _ hk).resolve_left legit
    have hpos : pos ≠ 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, q, _, _, _, eq⟩ := sel
      change pos = q + 1 at eq
      omega
    cases t with
    | ready v =>
      exact (bad (tInst_ready_le.mono (fun _ h => positive_binder hk hpos h)
        (Nat.le_add_right 1 _))).elim
    | pending y Θ =>
      exact Or.inr ⟨y, Θ, rfl, legit, sel, sel.pending_entry hT, (sel.pending_frame hT).1,
        fun h => bad (by rwa [positive_pending_instances hk hpos])⟩

/-- Every argument of an applied instance captures the same caller frame.
If the instance lacks the accepting site invariant, a real lookup returns
an argument in that frame. Rows and the root have no such lookup. -/
theorem legit_instance_or_argument {w u : World} {j : Instance} (made : MadeLM w u A j) :
    HoldI (LegitA w A) j ∨ ∃ l y Φ, j.argument l = some (.pending y Φ) ∧
      ¬ HoldF (LegitA w A) Φ := by
  have apps := argApp_of_madeLM made
  cases made with
  | root | row => exact Or.inl (.mk apps (by simp))
  | @app Φ f n args hg hf hi =>
    by_cases legit : HoldF (LegitA w A) Φ
    · left
      apply HoldI.mk apps
      intro a ha
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      exact .pending legit
    · cases args with
      | nil => exact Or.inl (.mk apps (by simp))
      | cons p tail =>
        exact Or.inr ⟨p.1, p.2, Φ, by simp [OutcomeChain.appInstW, Instance.argument, Instance.arguments], legit⟩

/-- Member reads through this rank use the full member budgets. An argument
has this property below the rank of the member it binds. -/
def MemberTablesAt (P : Program) (A : Annotations) (N : Nat) (E : Room.Env) (rank : Nat) : Prop :=
  ∀ d l, (A.member d l).rank ≤ rank →
    E.low d l = member P A N d l ∧ E.row d l = member P A N d l

theorem MemberTables.atRank {P : Program} {N : Nat} {E : Room.Env} (h : MemberTables P A N E) (r : Nat) :
    MemberTablesAt P A N E r := fun d l _ => by rw [h.1, h.2]; exact ⟨rfl, rfl⟩

theorem argument_tables {P : Program} {N ceiling : Nat} {E : Room.Env} {Φ : Frame}
    {os : List (Nat × Nat)} {r : Nat} (hr : r < ceiling)
    (path : OperandEnv P A N (fun d =>
      let M := fun dd l => if (A.member dd l).rank < ceiling then member P A N dd l else Cnt.zero
      { d := d, ops := [], low := M, row := M, arg := M }) E Φ os) : MemberTablesAt P A N E r := by
  induction path with
  | root =>
    intro d l hl
    simp [lt_of_le_of_lt hl hr]
  | push _ _ _ _ _ _ _ ih => exact ih

theorem MemberTablesAt.project {P : Program} {N : Nat} {E : Room.Env} {a : Ann}
    (h : MemberTablesAt P A N E a.rank) {d l : Nat} {ds : Finset Nat} (hd : d ∈ ds)
    (rank : (A.member d l).rank ≤ a.rank) :
    Cnt.Le (member P A N d l) (projCnt A E l ds a) := by
  obtain ⟨low, row⟩ := h d l rank
  have cap := le_supOver (f := fun dd => if (A.member dd l).rank < a.rank then E.low dd l else E.row dd l) hd
  change Cnt.Le _ (projCnt A E l ds a) at cap
  rw [low, row, ite_self] at cap
  exact cap

/-- The two smaller count obligations that can witness failure at a mixed-frame
projection with its actual planner environment. -/
def ProjectionFailure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) (Ψ : Frame)
    (p : Expr) (l : Nat) (ds : Finset Nat) (ty : Ty) (E : Room.Env) (a : Ann) (mode : Bool) : Prop :=
    let w := c.accepting A L
    let π : Place := ⟨Ψ, .project p l ds ty⟩
    let kp := cntB c.prog A L.rows mode E p (a.parts.getD 0 default)
    (¬ AtMost (InstS w ⟨Ψ, p⟩) kp.v ∧ μ w A ⟨Ψ, p⟩ < μ w A π) ∨
      ∃ (j : Instance) (D : Definition) (m : MemberDecl),
        j ∈ InstS w ⟨Ψ, p⟩ ∧ c.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
        HoldI (SelectedBind w es) j ∧ HoldI (CWM w (c.widening A L) A) j ∧
        (A.member j.definition l).rank < a.rank ∧ μ w A ⟨j.frame l, m.expr⟩ < μ w A π ∧
        (∃ h y Θ, j.argument h = some (.pending y Θ) ∧ ¬ HoldF (LegitA w A) Θ) ∧
        ¬ AtMost (InstS w ⟨j.frame l, m.expr⟩) (member c.prog A L.rows j.definition l).v

/-- At the member tables recovered by `mdc_map_force`, a projection with an
in-budget operand can fail only at a strictly lower-ranked applied member
with a foreign caller. All row reads and all accepting-legit instances use
the existing structural member proof. -/
theorem ForceFrame.project_member {Ψ : Frame} (frame : ForceFrame c A L es Ψ) (hS : Setup c A L)
    {p : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (good : GoodP (c.accepting A L) A ⟨Ψ, .project p l ds ty⟩)
    {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)} {a : Ann}
    (occ : OccR c.prog A Ψ.instance.definition Γ ns os Ψ.operators Ψ.owner (.project p l ds ty) a)
    (hF : FrameTyW c.prog A Ψ Γ ns)
    {E : Room.Env} (tables : MemberTablesAt c.prog A L.rows E a.rank) (mode : Bool) :
    ¬ AtMost (InstS (c.accepting A L) ⟨Ψ, .project p l ds ty⟩)
      (cntB c.prog A L.rows mode E (.project p l ds ty) a).v →
    ProjectionFailure c A L es Ψ p l ds ty E a mode := by
  intro bad
  unfold ProjectionFailure
  intro w π kp
  rcases frame.project_descent hS good E a mode bad with h | ⟨j, D, m, hj, hD, hm, hs, made, good, lt, fail⟩
  · exact Or.inl h
  · let F := famW_accepting hS
    obtain ⟨instTy, defs, ranks⟩ := project_member_rank F.hyp occ hF hj
    have charge := (tables.project (l := l) defs (ranks.elim Nat.le_of_lt And.right)).1
    have failsMember : ¬ AtMost (InstS w ⟨j.frame l, m.expr⟩) (member c.prog A L.rows j.definition l).v :=
      fun h => fail (h.mono (fun _ hz => hz) charge)
    have notLegit : ¬ HoldI (LegitA w A) j := fun legit => failsMember
      (member_ok F L.rows (fun _ _ h => by cases h) (le_refl _)
        (goodF_instance good.inv.2) instTy legit hD hm).v
    obtain ⟨h, y, Θ, arg, foreign⟩ := (legit_instance_or_argument made.holds.1).resolve_left notLegit
    have rank : (A.member j.definition l).rank < a.rank := by
      rcases ranks with lower | ⟨row, _⟩
      · exact lower
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := row
        simp [argument_nil] at arg
    exact Or.inr ⟨j, D, m, hj, hD, hm, hs, made, rank, lt, ⟨h, y, Θ, arg, foreign⟩, failsMember⟩

/-- Descent from a hypothetical shortfall at the must receiver, through its
selected map body and into that body's projected operand or member. Both
branches refer to accepting instances in the original frames. -/
theorem mdc_map_project_descent {e : Entry} {Tf : List Key} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (hR : MRun c A L e Tf)
    (family mode : Bool) {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j lab l : Nat} {op src p outer : Expr} {Ψ : Frame} {ds receivers : Finset Nat} {ty result : Ty}
    (hk : bs[k]? = some ((.pending (.project p l ds ty) Ψ, j), op))
    (hop : op.bodyOp? = some (.map src (.project p l ds ty), outer)) :
    let w := c.accepting A L
    let u := c.widening A L
    let s := MDcT hS hT he Tf
    let body : Place := ⟨Ψ, .project p l ds ty⟩
    let recv : Place := ⟨.mk i bs ow, .project (.binder k) lab receivers result⟩
    ¬ LegitBind w (outside i bs ow k) op (.pending body.expr Ψ) j →
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb w u A family s d) (c.prog.framesOf A L.rows d) ro).zip
      (rootOccs c.prog A L.rows d ro), x.2.e = recv.expr →
      recv ∈ atNode w (s.filter fun π => decide (Fam0 w u A π.frame.instance) = family)
        x.1.2.2.2.2 x.1.1 →
      let allowance := if mode then (x.2.kidC c.prog A L.rows 0).v else (x.2.kidW c.prog A L.rows 0).v
      ¬ QueryMust.nd w recv ≤ allowance →
      ∃ (E : Room.Env) (a : Ann) (os : List (Nat × Nat)),
        Site u A Ψ os body.expr a ∧ MemberTables c.prog A L.rows E ∧
        1 + (cntB c.prog A L.rows mode E body.expr a).v ≤ allowance ∧
        ProjectionFailure c A L es Ψ p l ds ty E a mode := by
  intro w u s body recv foreign x hx hpr hπ allowance fail
  obtain ⟨t, n, C, W, al, ab, os, ct, wt, _, _, sel, _, _, _, site, _, _, cover, costC, costW⟩ :=
    mdc_map_force hS hT he hR family hD hro hk hop foreign x hx hpr hπ
  let env := if mode then C.push (cntB c.prog A L.rows true C src al)
    else W.push (cnt c.prog A L.rows W src al)
  have cost : 1 + (cntB c.prog A L.rows mode env body.expr ab).v ≤ allowance := by
    cases mode
    · exact costW
    · exact costC
  have tables : MemberTables c.prog A L.rows env := by cases mode <;> first | exact wt | exact ct
  obtain ⟨good, frame⟩ := sel.force_frame hS hT
  obtain ⟨Γ, ns, occ, ty⟩ := site.occ
  refine ⟨env, ab, (al.rank, al.layer) :: os, site, tables, cost,
    frame.project_member hS good occ ty (tables.atRank ab.rank) mode ?_⟩
  intro bounded
  exact fail (nd_of_operand (π := recv) rfl (bounded.mono cover ((Nat.le_add_left _ 1).trans cost)))

/-- The selected list value of this projection was read from one earlier member.
The operand present in total supplies the positive multiplier of the element count. -/
theorem project_list_read (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {Φ : Frame} {p : Expr}
    {l idx : Nat} {ds : Finset Nat} {ty : Ty} {list : Entry} {v : Value}
    (hi : es[idx]? = some list) (whereAt : list.place = ⟨Φ, .project p l ds ty⟩)
    (ho : list.outcome = .val v)
    {os : List (Nat × Nat)} {a : Ann} (site : Site (c.widening A L) A Φ os (.project p l ds ty) a)
    {E : Room.Env} (tables : MemberTablesAt c.prog A L.rows E a.rank)
    {ga : Prop} (env : EnvOK (c.widening A L) A E Φ os a ga) (mode : Bool) :
    let N := L.rows
    let src := cntB c.prog A N mode E (.project p l ds ty) a
    ∃ (j : Instance) (D : Definition) (m : MemberDecl) (earlier : Nat) (read : Entry),
      earlier < idx ∧ es[earlier]? = some read ∧ read.place = ⟨j.frame l, m.expr⟩ ∧
      read.outcome = .val v ∧ Memo.ofEntries es ⟨Φ, p⟩ = some (.val (.inst j)) ∧
      c.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
      (A.member j.definition l).rank ≤ a.rank ∧
      (member c.prog A N j.definition l).ee ≤ src.ee ∧ (member c.prog A N j.definition l).ei ≤ src.ei := by
  intro N src
  have step := hT.1.2 idx list hi
  rw [whereAt, ho] at step
  generalize list.reads = reads at step
  cases step with
  | project hp hD hm memberRead =>
    obtain ⟨earlier, read, lt, hr, whereRead, valRead⟩ := Memo.ofEntries_take memberRead
    obtain ⟨operandIdx, operandEntry, _, hiOp, whereOp, valOp⟩ := Memo.ofEntries_take hp
    have hj := OutcomeChain.ReachHold.entries_mayOut_widening hS hT operandIdx operandEntry hiOp
    rw [whereOp, valOp] at hj
    obtain ⟨Γ, ns, occ, hF⟩ := site.occ
    let F := famW_widening hS
    obtain ⟨_, defs, ranks⟩ := project_member_rank F.hyp occ hF hj
    have memberCap := tables.project (l := l) defs (ranks.elim Nat.le_of_lt And.right)
    let pa := a.parts.getD 0 default
    have part := part_mem F.hyp site (i := 0) (p := p) rfl
    have ps : Site (c.widening A L) A Φ os p pa := site_part site rfl id part
    obtain ⟨scope, ranked⟩ := site.ranked F.hyp
    have concrete := (answer_selected_frame hT (List.mem_of_getElem? hi)).1
    rw [whereAt] at concrete
    have kp := cnt_structC F N (hN_of_reqRowsIn hS.intake.2.2) _ mode p pa E Φ os a ga
      (Nat.lt_succ_self _) ps (CntS.Ranked.part_notAbove ranked part (notAbove_refl _)) env
      (Or.inr (site.inner part)) (fun _ => concrete)
    obtain ⟨instances, covered, card⟩ := kp.v
    have posOperand : 0 < (cntB c.prog A N mode E p pa).v :=
      lt_of_lt_of_le (Finset.card_pos.mpr ⟨_, covered _ hj⟩) card
    refine ⟨_, _, _, earlier, read, lt, hr, whereRead, valRead, ?_, hD, hm,
      ranks.elim Nat.le_of_lt And.right, ?_, ?_⟩
    · rw [← whereOp, ← valOp]
      exact Memo.ofEntries_of_mem hT.1.1 (List.mem_of_getElem? hiOp)
    · exact memberCap.2.2.2.1.trans (le_max_left _ _)
    · apply memberCap.2.1.trans
      apply (Nat.le_mul_of_pos_left _ posOperand).trans
      dsimp only [src]
      rw [cntB_unfold c.prog A N mode E (.project p l ds ty) a]
      simp [cntNode, kidB, partB, Expr.parts, Cnt.sup, Cnt.scale, Cnt.own, pa]
  | projectNone _ hn => exact (hn v rfl).elim

/-- When the selecting list is itself a projection, total supplies one actual
instance and an earlier member entry with the very same list and index. Its
element budgets fit the selecting occurrence in both modes. The positive
multiplier comes from the widening operand, independently of accepting. -/
theorem SelectedEntry.project_source (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {Φ : Frame} {op body p : Expr}
    {l pos : Nat} {ds : Finset Nat} {ty : Ty} {t : Thunk}
    (sel : SelectedEntry es Φ op t pos) (hop : op.bodyOp? = some (.project p l ds ty, body))
    {os : List (Nat × Nat)} {a : Ann} (site : Site (c.widening A L) A Φ os (.project p l ds ty) a)
    {E : Room.Env} (tables : MemberTablesAt c.prog A L.rows E a.rank)
    {ga : Prop} (env : EnvOK (c.widening A L) A E Φ os a ga) (mode : Bool) :
    let N := L.rows
    let src := cntB c.prog A N mode E (.project p l ds ty) a
    ∃ (j : Instance) (D : Definition) (m : MemberDecl) (idx earlier : Nat) (list read : Entry)
      (v : Value) (ts : List Thunk) (k : Nat),
      es[idx]? = some list ∧ list.place = ⟨Φ, .project p l ds ty⟩ ∧ list.outcome = .val v ∧
      earlier < idx ∧ es[earlier]? = some read ∧ read.place = ⟨j.frame l, m.expr⟩ ∧
      read.outcome = .val v ∧ v.asList? = some ts ∧ ts[k]? = some t ∧ pos = k + 1 ∧
      c.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
      (member c.prog A N j.definition l).ee ≤ src.ee ∧ (member c.prog A N j.definition l).ei ≤ src.ei := by
  intro N src
  obtain ⟨srcExpr, bd, hb, list, hmList, whereAt, v, ts, k, ho, hl, ht, hpos⟩ := sel
  rw [hop] at hb
  cases hb
  obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hmList
  obtain ⟨j, D, m, earlier, read, lt, hr, hrp, hrv, _, hd, hm, _, ee, ei⟩ :=
    project_list_read hS hT hi whereAt ho site tables env mode
  exact ⟨j, D, m, idx, earlier, list, read, v, ts, k, hi, whereAt, ho, lt, hr, hrp, hrv,
    hl, ht, hpos, hd, hm, ee, ei⟩

/-- The argument-bound member may itself supply the list selected by total.
The caller entry precedes it and holds the identical outcome, so every indexed
thunk keeps its captured frame when the selection follows this read. -/
theorem answer_argument_occurrence (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {idx l : Nat} {e : Entry} {j : Instance} {D : Definition} {m : MemberDecl}
    {fb : Option Expr} {x : Expr} {Θ : Frame} (hi : es[idx]? = some e)
    (whereAt : e.place = ⟨j.frame l, m.expr⟩) (hD : c.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m) (hgiven : m.expr = .given l fb)
    (hx : j.argument l = some (.pending x Θ)) (rowsLeft : Nat) :
    let N := L.rows
    let M := fun d p => if (A.member d p).rank < (A.member j.definition l).rank
      then member c.prog A N d p else Cnt.zero
    ∃ (earlier : Nat) (arg : Entry) (E : Room.Env) (xa : Ann) (os : List (Nat × Nat))
      (Γ : Scope) (ns : List Nat),
      earlier < idx ∧ es[earlier]? = some arg ∧ arg.place = ⟨Θ, x⟩ ∧ arg.outcome = e.outcome ∧
      OperandEnv c.prog A N (fun d => { d := d, ops := [], low := M, row := M, arg := M }) E Θ os ∧
      OccR c.prog A Θ.instance.definition Γ ns os Θ.operators Θ.owner x xa ∧
      FrameTyW c.prog A Θ Γ ns ∧ Inner c.prog A Θ.instance.definition x xa ∧
      xa.rank < (A.member j.definition l).rank ∧
      Cnt.Le (cnt c.prog A N E x xa) (mc c.prog A N rowsLeft j.definition l) := by
  intro N M
  have he := List.mem_of_getElem? hi
  have made := entry_cwm_accepting hS hT he
  have selected := (answer_selected_frame hT he).2
  rw [whereAt] at made selected
  have mixed := OutcomeChain.ReachHold.monoF (C' := SelectedBind (c.accepting A L) es)
    (fun _ _ => trivial) (fun _ _ _ _ h => Or.inr h) selected
  obtain ⟨E, xa, Γ, ns, os, path, occ, ty, _, _, inner, lower, _, budget⟩ :=
    member_argument hS mixed.instance' made.instance' hD hm hgiven hx rowsLeft
  have step := hT.1.2 idx e hi
  rw [whereAt, hgiven] at step
  generalize e.reads = reads at step
  generalize ho : e.outcome = out at step
  cases step with
  | givenBound hb force =>
    change j.argument l = _ at hb
    rw [hx] at hb
    cases hb
    cases force with
    | pending h =>
      obtain ⟨earlier, arg, lt, hiArg, place, val⟩ := Memo.ofEntries_take h
      exact ⟨earlier, arg, E, xa, os, Γ, ns, lt, hiArg, place, val, path, occ, ty, inner, lower, budget⟩
  | givenSupplied hb | givenFallback hb | givenPresent hb =>
    change j.argument l = none at hb
    rw [hx] at hb
    cases hb

theorem answer_argument_source (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {idx l : Nat} {e : Entry} {j : Instance} {D : Definition} {m : MemberDecl}
    {fb : Option Expr} {x : Expr} {Θ : Frame} (hi : es[idx]? = some e)
    (whereAt : e.place = ⟨j.frame l, m.expr⟩) (hD : c.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m) (hgiven : m.expr = .given l fb)
    (hx : j.argument l = some (.pending x Θ)) (rowsLeft : Nat) :
    let N := L.rows
    let M := fun d p => if (A.member d p).rank < (A.member j.definition l).rank
      then member c.prog A N d p else Cnt.zero
    ∃ (earlier : Nat) (arg : Entry) (E : Room.Env) (xa : Ann) (os : List (Nat × Nat)),
      earlier < idx ∧ es[earlier]? = some arg ∧ arg.place = ⟨Θ, x⟩ ∧ arg.outcome = e.outcome ∧
      OperandEnv c.prog A N (fun d => { d := d, ops := [], low := M, row := M, arg := M }) E Θ os ∧
      xa.rank < (A.member j.definition l).rank ∧
      Cnt.Le (cnt c.prog A N E x xa) (mc c.prog A N rowsLeft j.definition l) := by
  obtain ⟨earlier, arg, E, xa, os, _, _, lt, iarg, harg, hout, path, _, _, _, rank, cost⟩ :=
    answer_argument_occurrence hS hT hi whereAt hD hm hgiven hx rowsLeft
  exact ⟨earlier, arg, E, xa, os, lt, iarg, harg, hout, path, rank, cost⟩

/-- Re-enter the projection case in an application argument, including an
accepting-created caller whose own bindings span both worlds. The recovered
argument tables suffice through precisely the rank of the argument. -/
theorem member_argument_project (hS : Setup c A L) {Θ : Frame} {p : Expr}
    {l label : Nat} {ds : Finset Nat} {ty : Ty} {fb : Option Expr}
    {j : Instance} {D : Definition} {m : MemberDecl}
    (selected : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hgiven : m.expr = .given l fb) (hx : j.argument l = some (.pending (.project p label ds ty) Θ))
    (rowsLeft : Nat) :
    ¬ AtMost (InstS (c.accepting A L) ⟨j.frame l, m.expr⟩) (mc c.prog A L.rows rowsLeft j.definition l).v →
    ∃ (E : Room.Env) (xa : Ann),
      xa.rank < (A.member j.definition l).rank ∧
      (cnt c.prog A L.rows E (.project p label ds ty) xa).v ≤ (mc c.prog A L.rows rowsLeft j.definition l).v ∧
      ProjectionFailure c A L es Θ p label ds ty E xa false := by
  intro bad
  obtain ⟨E, xa, Γ, ns, os, path, occ, hF, gf, frame, _, lower, cover, cost⟩ :=
    member_argument hS selected made hD hm hgiven hx rowsLeft
  have good : GoodP (c.accepting A L) A ⟨Θ, .project p label ds ty⟩ :=
    .mk ⟨_, _, tiedW_of (π := ⟨Θ, .project p label ds ty⟩) (fun _ _ h => by cases h) rfl occ hF⟩ gf
  exact ⟨E, xa, lower, cost.1, frame.project_member hS good occ hF (argument_tables lower path) false
    (fun h => bad (h.mono cover.subset cost.1))⟩

/-- The caller tables of an argument below its bound member's rank. -/
noncomputable def argumentRoot (P : Program) (A : Annotations) (N ceiling d : Nat) : Room.Env :=
  let M := fun dd l => if (A.member dd l).rank < ceiling then member P A N dd l else Cnt.zero
  { d := d, ops := [], low := M, row := M, arg := M }

/-- Interpret the lexical operand slots of an argument in the world that forces it. -/
theorem argument_env {w : World} (F : FamWorld w A L) (N : Nat)
    (rows : ∀ key n, w.ctx.req key = some (.rows n) → n ≤ N) (limit : w.rowLimit ≤ N)
    {ceiling : Nat} {E : Room.Env} {Φ : Frame} {os : List (Nat × Nat)}
    (path : OperandEnv w.ctx.prog A N (argumentRoot w.ctx.prog A N ceiling) E Φ os)
    (good : GoodF w A Φ) (held : HoldF (LegitA w A) Φ) {X : Ann} (lower : X.rank < ceiling) :
    EnvOK w A E Φ os X False := by
  let M := fun dd l => if (A.member dd l).rank < ceiling then member w.ctx.prog A N dd l else Cnt.zero
  have lowMembers : MOK w A M ceiling := by
    intro inst l D m gi ty holds hd hm smaller
    simp only [M, smaller, ↓reduceIte]
    exact member_ok F N rows limit gi ty holds hd hm
  exact path.envOK F N rows _ (fun X => X.rank < ceiling)
    (fun a X h hX => lt_of_le_of_lt h.rank_le hX) False
    (fun d Ψ hd hb hg hh ht X hX => envOK_argRoot lowMembers d Ψ hd hb hg hh ht X hX)
    good held X lower

/-- At an inherited caller slot, the original selecting entry supplies the
widening frame invariant. The lexical path supplies the numeric environment
up to the source rank even when the accepting caller has foreign binders. -/
theorem SelectedEntry.argument_site (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {Φ : Frame} {op src b : Expr} {t : Thunk} {pos : Nat}
    (sel : SelectedEntry es Φ op t pos) (hop : op.bodyOp? = some (src, b)) {ceiling : Nat}
    {E : Room.Env} {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)} {al : Ann}
    (path : OperandEnv c.prog A L.rows (fun d =>
      let M := fun dd l => if (A.member dd l).rank < ceiling then member c.prog A L.rows dd l else Cnt.zero
      { d := d, ops := [], low := M, row := M, arg := M }) E Φ os)
    (occ : OccR c.prog A Φ.instance.definition Γ ns os Φ.operators Φ.owner src al)
    (hF : FrameTyW c.prog A Φ Γ ns) (lower : al.rank < ceiling) :
    let u := c.widening A L
    Site u A Φ os src al ∧ EnvOK u A E Φ os al False ∧ MemberTablesAt c.prog A L.rows E al.rank := by
  intro u
  obtain ⟨l, body, hb, a, hm, atSrc, -⟩ := sel
  rw [hop] at hb
  cases hb
  have good := answer_good_widening hS (chOf c A L) hT a hm
  have legit := legitA_of_cw (entry_cw_widening hS hT hm)
  rw [atSrc] at good legit
  exact ⟨⟨⟨Γ, ns, occ, hF⟩, good.inv.2, legit⟩, argument_env (famW_widening hS) L.rows
    (hN_of_reqRowsIn hS.intake.2.2) (le_refl _) path good.inv.2 legit lower, argument_tables lower path⟩

end Lemma.Link.RoomCount.MustSplit
