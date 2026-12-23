module
public import Proofs.Query.DirectChildren

public import Proofs.Query.WalkKey
public import Proofs.Query.WalkSame
public import Proofs.Query.RuleKey
public import Proofs.Query.RuleRows
public import Proofs.Query.RuleSupplied
public import Proofs.Query.WorldInsts
public import Proofs.Steps.GivenCtxAgree
public import Proofs.Steps.KeyedPlaces

/-! **The instances one part below an instance that `AInstanceAt` reaches** (`world.rs`): those at an
application (`app_children`) and the rows of a list of rows that reading a unit reads (`rows_place`,
`row_children`), each with the places that the step to it reads (`Kids`). The places read are leaves,
so a place that is none has them below it. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven

variable {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The places read are leaves -/

theorem planned_of (hS : Setup c c.ann) : ∃ A, Planned (c.widening c.ann).ctx.prog A :=
  ⟨_, hS.planned⟩

/-- The instance at a key is good and well typed. -/
theorem reach_good (hS : Setup c c.ann) {P : Key} {I : Instance} {rs : List Place}
    (hi : AInstanceAt (c.widening c.ann) P I rs) :
    GoodI (c.widening c.ann) c.ann I ∧ InstTyW c.prog c.ann I := by
  have H : RHyp (c.widening c.ann) c.ann := rhyp_widening hS _
  exact ⟨(aInstR H hi P _ (Walk.ainst_matches (planned_of hS) hS.intake hi)
    (Walk.ainst_site (planned_of hS) hS.intake hi)).1, (TS.aInst_ok H.toHyp hi).1⟩

/-- An instance reached at a key is made of what every check of the world keeps, whatever place
reads it. -/
theorem reach_within (hS : Setup c c.ann) {P : Key} {I : Instance} {rs : List Place}
    (hi : AInstanceAt (c.widening c.ann) P I rs) (l : Option Nat) (e : Expr) (π : Place) :
    Late.Within (wide c) c.ann π ⟨I.frameOf l, e⟩ := fun _ H _ =>
  (Late.Hold.hold_aInst H (Late.ranked_whole (ranked_widening hS _)) (Late.AInstanceAt.whole (w := wide c) (fun h => h) hi)
    fun r hr => Late.goodP_whole.mpr ((aInstR (rhyp_widening hS _) hi P _
      (Walk.ainst_matches (planned_of hS) hS.intake hi)
      (Walk.ainst_site (planned_of hS) hS.intake hi)).2.2 r hr).1).1.frameOf l

/-- The place of an application of an instance at a key is a good leaf. -/
theorem app_leaf (hS : Setup c c.ann) {P : Key} {I : Instance} {rs : List Place}
    (hi : AInstanceAt (c.widening c.ann) P I rs) {n : Nat} {l : Option Nat} {e : Expr}
    (he : c.evidence.application I.definition n = some (l, e)) :
    GoodP (c.widening c.ann) c.ann ⟨I.frameOf l, e⟩ ∧ LeafW (c.widening c.ann) ⟨I.frameOf l, e⟩ :=
  RKP.app_good (rhyp_widening hS _).toHyp (reach_good hS hi).1 (reach_good hS hi).2 he

/-- The list of rows of a member that reading a unit reads is the `given` of the member; its rows
are given or it has no fallback. -/
theorem rowsRead_given (hS : Setup c c.ann) {P : Key} {I : Instance} {rs : List Place}
    (hi : AInstanceAt (c.widening c.ann) P I rs) {l : Nat} {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[I.definition]? = some D) (hm : D.member l = some m)
    (hr : (c.widening c.ann).RowsRead I l m) : ∃ fb, m.expr = .given l fb ∧
      ((∃ n, (c.widening c.ann).ctx.req ((I.frame l).keyOf l) = some (.rows n)) ∨ fb = none) :=
  p8_member_given (planned_of hS) hS.intake (fun _ => by
    rw [hi.path_eq]; exact Walk.ainst_site (planned_of hS) hS.intake hi) hD hm hr

/-- The place of a list of rows that reading a unit reads is a good leaf. -/
theorem list_leaf (hS : Setup c c.ann) {P : Key} {I : Instance} {rs : List Place}
    (hi : AInstanceAt (c.widening c.ann) P I rs) {l dd : Nat} {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[I.definition]? = some D) (hm : D.member l = some m)
    (hr : (c.widening c.ann).RowsRead I l m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) :
    GoodP (c.widening c.ann) c.ann ⟨I.frame l, m.expr⟩ ∧
      LeafW (c.widening c.ann) ⟨I.frame l, m.expr⟩ := by
  obtain ⟨fb, hfb, hrq⟩ := rowsRead_given hS hi hD hm hr
  exact ⟨(member_good (rhyp_widening hS _).toHyp (reach_good hS hi).1 (reach_good hS hi).2 hD hm).1,
    Or.inr ⟨l, fb, D, m, dd, hfb, hr.1, hD, hm, hT, hrq⟩⟩

/-! ## The instances of a step -/

/-- The instance `J` at the application `n` of the instance `I` at the key `P`, and the place read
there. -/
def AppChild (w : World) (P : Key) (I : Instance) (n : Nat) (J : Instance) (ρ : Place) : Prop :=
  ∃ l e, w.ctx.evidence.application I.definition n = some (l, e) ∧
    MayOut w ⟨I.frameOf l, e⟩ (.val (.inst J)) ∧ J.path = P ++ [.application n] ∧
    ρ = ⟨I.frameOf l, e⟩

/-- The instance `J` at a row of the member `l` of the instance `I` at the key `P`, at the position
`k` or at any position, and the list read there. -/
def RowChild (w : World) (P : Key) (I : Instance) (l : Nat) (k : Option Nat) (J : Instance)
    (ρ : Place) : Prop :=
  ∃ D m j, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
    w.RowsRead I l m ∧ ElemFrom w ⟨I.frame l, m.expr⟩ (.ready (.inst J)) ∧
    J.path = P ++ [.label l, .position j] ∧ (∀ y, k = some y → j = y) ∧ ρ = ⟨I.frame l, m.expr⟩

/-- What a step of a walk gives: an entry for every instance of `C` and no other, with the reads
`S0` and the place that the step reads. -/
def Kids (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (S0 : Place → Prop) (C : Instance → Place → Prop) (out : List eval.query.world.Reached) :
    Prop :=
  (∀ x ∈ out, ∃ J ρ, C J ρ ∧ InstanceRep nodes heap x.«instance».val J ∧
    PlacesOf ps x.reads fun σ => S0 σ ∨ σ = ρ) ∧
  ∀ J ρ, C J ρ → ∃ x ∈ out, InstanceRep nodes heap x.«instance».val J

theorem Kids.none {S0 : Place → Prop} {C : Instance → Place → Prop} (h : ∀ J ρ, ¬ C J ρ) :
    Kids nodes heap ps S0 C [] := ⟨by simp, fun J ρ hC => absurd hC (h J ρ)⟩

/-! ## `app_children` -/

/-- `IdSet::copy` of a set of places. -/
theorem PlacesOf.copy {s : eval.query.table.IdSet} {S : Place → Prop} (h : PlacesOf ps s S)
    (hroom : ps.length ≤ heapRoom + 1) :
    eval.query.table.IdSet.copy s ⦃ s' => PlacesOf ps s' S ⦄ := by
  have hlen := h.length
  have hbig := usize_big
  obtain ⟨xs, hs, hl, hS⟩ := h
  rw [idSetRep_length hs] at hlen
  exact spec_mono (idSet_copy_spec hs (by omega)) fun s' h' => ⟨xs, h', hl, hS⟩

/-- `Ctx::application` against the evidence. -/
theorem application_at_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (d n : Usize) :
    eval.context.Ctx.application W.ctx d n ⦃ r => match r with
      | none => ∀ l x, c.evidence.application d.val n.val ≠ some (l, x)
      | some (o, e) => ∃ l x, OptNatRep o l ∧ ExprRep nodes e.val x ∧
          c.evidence.application d.val n.val = some (l, x) ⦄ := by
  have hca := (A.env (stage_wide hS)).agree
  refine spec_mono (Encode.application_agree W.ctx d n hca.prog hca.tables hca.shaped hca.wf) ?_
  intro r ⟨hn, hs⟩
  cases r with
  | none => exact hn rfl
  | some p =>
    obtain ⟨o, e⟩ := p
    obtain ⟨l, x, hx, hev, hl⟩ := hs o e rfl
    refine ⟨l, x, ?_, A.known.core.nodesEq ▸ hx, hev⟩
    cases o with
    | none => simp only [Option.map_none] at hl; subst hl; trivial
    | some u =>
      simp only [Option.map_some] at hl
      subst hl
      refine ⟨rfl, ?_⟩
      obtain ⟨D, hD, r, hr, hrl, _⟩ :=
        (Evidence.ofPlan_application hca.shaped hca.nodup _ _ _ _).mp hev
      exact gvOwner_name hrep.1.2 hD hr hrl

/-- The world rebuilt by a loop that does not change it, with the vector of the loop. -/
abbrev tup (W : eval.query.world.World) {α : Type} (out : α) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.table,
    W.finished, W.waiting, W.prev, W.changed, W.later, W.made, W.asked, W.wanted, W.runs,
    W.gives, W.stack, W.paths, W.named, W.met, W.ways, W.walk_index, W.walks, W.globals, W.global_sets, out)

/-- The loop of `app_children`: an entry for every instance at the key. -/
theorem app_loop_spec (hw : WfHeap nodes heap) (hroom : ps.length ≤ heapRoom + 1)
    {src : eval.query.world.Reached} {S0 : Place → Prop} (his : PlacesOf ps src.reads S0)
    {path : Usize} {K : Key} (hP : PathRep heap path.val K) {js : alloc.vec.Vec Usize}
    {Js : List Instance} (hjs : List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) js.val Js)
    {pid : Usize} {ρ : Place} (hpid : ps[pid.val]? = some ρ) :
    eval.query.world.matching_applications QueryTable.directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) heap src path
      (alloc.vec.Vec.deref js) pid (alloc.vec.Vec.new _) ()
      ⦃ r => ∃ out : alloc.vec.Vec eval.query.world.Reached, r = (.Ok (), out, ()) ∧
        Kids nodes heap ps S0 (fun J σ => J ∈ Js ∧ J.path = K ∧ σ = ρ) out.val ∧
        out.val.length ≤ js.val.length ⦄ := by
  have hmax := alloc.vec.Vec.len_ineq js
  unfold eval.query.world.matching_applications eval.query.world.matching_applications_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.world.Reached × plan.occurrences.Direct × Usize =>
      js.val.length + 1 - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ js.val.length ∧ q.1.val.length ≤ q.2.2.val ∧
      Kids nodes heap ps S0 (fun J σ => J ∈ Js.take q.2.2.val ∧ J.path = K ∧ σ = ρ) q.1.val)
  · rintro ⟨out, ⟨⟩, i⟩ ⟨hi, hlen, hk⟩
    dsimp only at hi hlen hk ⊢
    unfold eval.query.world.matching_applications_loop.body
    by_cases hlt : i < Slice.len (alloc.vec.Vec.deref js)
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < js.val.length := by simpa using hlt
      have hj : js.val[i.val]? = some js.val[i.val] := List.getElem?_eq_getElem hlt'
      obtain ⟨J, hJ, hjJ⟩ := Lemma.Ir.forall₂_getElem? hjs hj
      have access := HeapSpec.slice_index_ok (v := alloc.vec.Vec.deref js) (u := i)
        (x := js.val[i.val]) (by rw [deref_val]; exact hj)
      rw [access, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      refine spec_bind (gv_instance_path hjJ) ?_
      intro p hp
      have hiff : p = path ↔ J.path = K := by
        constructor
        · rintro rfl; exact Lists.pathFun hp _ hP
        · intro e; rw [e] at hp; exact UScalar.eq_of_val_eq (given_pathRep_inj hw hp hP)
      have htake : Js.take i2.val = Js.take i.val ++ [J] := by
        rw [hi2', List.take_add_one, hJ]; rfl
      by_cases hpp : p = path
      · simp only [hpp, ↓reduceIte]
        simp only [WorldStorage.try_copy_eq, direct_insert_id,

          plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store, Std.bind_assoc,uncurry,
          bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
        refine spec_bind (his.copy hroom) ?_
        intro rd hrd
        refine spec_bind (hrd.insert hroom hpid) ?_
        rintro ⟨_, rd1⟩ hrd1
        dsimp only at hrd1 ⊢
        refine spec_bind (alloc.vec.Vec.push_spec out _ (by omega)) ?_
        intro out1 ho1
        rw [hi2, bind_ok, spec_ok]
        refine ⟨⟨by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega⟩
        · simp only [ho1,List.length_append,List.length_cons,List.length_nil]; omega
        · rw [ho1]
          refine ⟨fun x hx => ?_, fun J' σ ⟨hm, hp', he⟩ => ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨J', σ, ⟨hm, h1⟩, h2⟩ := hk.1 x hx
              exact ⟨J', σ, ⟨by rw [htake]; exact List.mem_append_left _ hm, h1⟩, h2⟩
            · rw [List.mem_singleton] at hx
              subst hx
              exact ⟨J, ρ, ⟨by rw [htake]; simp, hiff.mp hpp, rfl⟩, hjJ, hrd1⟩
          · rw [htake] at hm
            rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨x, hx, hr⟩ := hk.2 J' σ ⟨hm, hp', he⟩
              exact ⟨x, List.mem_append_left _ hx, hr⟩
            · rw [List.mem_singleton] at hm
              subst hm
              exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hjJ⟩
      · simp only [hpp, ↓reduceIte, bind_ok, hi2, spec_ok]
        refine ⟨⟨by omega, by omega, fun x hx => ?_,
          fun J' σ ⟨hm, hp', he⟩ => ?_⟩, by omega⟩
        · obtain ⟨J', σ, ⟨hm, h1⟩, h2⟩ := hk.1 x hx
          exact ⟨J', σ, ⟨by rw [htake]; exact List.mem_append_left _ hm, h1⟩, h2⟩
        · rw [htake] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hk.2 J' σ ⟨hm, hp', he⟩
          · rw [List.mem_singleton] at hm
            subst hm
            exact absurd (hiff.mpr hp') hpp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : Js.length ≤ i.val := by
        have : ¬ i.val < js.val.length := by simpa using hlt
        rw [← hjs.length_eq]; omega
      rw [List.take_of_length_le hie] at hk
      exact ⟨out, rfl, hk, hlen.trans hi⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], Kids.none (by simp)⟩

/-- **`World::app_children`**: the instances at the application `n` of an instance at a key
(`AInstanceAt.app`). -/
theorem app_children_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hfit : Fit heap 64)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance} {rs : List Place}
    (hi : AInstanceAt (c.widening c.ann) P I rs) {s : eval.query.world.Reached}
    (hs : InstanceRep nodes heap s.«instance».val I) {S0 : Place → Prop}
    (hr : PlacesOf ps s.reads S0) {n : Usize} {nl : Nat} (hn : NatRep n nl) :
    Lemma.Link.WorldStorage.directApps W heap s n ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2 fun t ps' => Grew nodes heap r.2.2 2 ∧
        SameWalks W r.2.1 ∧ Kids nodes r.2.2 ps' S0 (AppChild (c.widening c.ann) P I nl) t.val ∧
        t.val.length ≤ heapRoom + 2 ^ 20 ⦄ := by
  have hw := A.known.wf
  have hI := Machine.gvInternAt_of A.exprs
  have hg0 : Grew nodes heap heap 2 := (Grew.refl hw).mono (by omega)
  unfold Lemma.Link.WorldStorage.directApps eval.query.world.try_app_children
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.extend,
    WorldStorage.try_recall_eq, Std.bind_assoc, uncurry, bind_ok,
    eval.query.astep.lists.allocated, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (gv_instance_definition hs) ?_
  intro d hd
  refine spec_bind (application_at_spec hS hrep A d n) ?_
  intro o ho
  rw [hd.1, hn.1] at ho
  cases o with
  | none =>
    simp only [bind_ok,uncurry,spec_ok]
    refine A.ok ⟨hg0, .refl W, Kids.none ?_, by simp [alloc.vec.Vec.new]⟩
    rintro J ρ ⟨l, e, he, -⟩
    exact ho l e he
  | some p =>
    obtain ⟨o, e⟩ := p
    obtain ⟨l, x, hol, hex, hev⟩ := ho
    have hpath := hi.path_eq
    simp only [Std.bind_assoc]
    refine spec_bind (kd_make_frame_spec heap _ o I l hw (hfit.room (by omega)) hs hol) ?_
    rintro ⟨f, heap1⟩ ⟨hg1, hf⟩
    dsimp only at hg1 hf ⊢
    obtain ⟨M1, A1⟩ := A.grew hg1
    have hs1 := heapExtends_instance hg1.1 hs
    have hfit1 := (hfit.grew hg1)
    have hp1 : PlaceRep nodes heap1 { frame := f, expr := e } ⟨I.frameOf l, x⟩ := ⟨hf, hex⟩
    have hleaf := app_leaf hS hi hev
    refine spec_bind ((recall_same _ _).spec
      (recall_spec A1 hp1 (below_leaf hnl (Late.goodP_whole.mpr hleaf.1) hleaf.2
        (reach_within hS hi _ _ _)))) ?_
    rintro ⟨r, W1⟩ ⟨hr1, hsame1⟩
    cases r with
    | Err h =>
      simp only [bind_ok,uncurry, from_halt, spec_ok]
      exact hr1.err.after M1
    | Ok val =>
    simp only [bind_ok,Std.bind_assoc,uncurry]
    obtain ⟨ps1, k1, M2, K2, hrecord⟩ := hr1
    have hval := hrecord.1.1
    have hrec := hrecord.2.1
    dsimp only at M2 K2 hval hrec
    have A2 := A1.next M2 K2
    refine spec_bind (gv_instance_path hs1) ?_
    intro base hbase
    refine spec_bind (Apply.path_push_grew hI (s := .Application n) (g := .application nl)
      hg1.2.1 (hfit1.room (by omega)) hbase hn) ?_
    rintro ⟨path, heap2⟩ ⟨hg2, hkey⟩
    dsimp only at hg2 hkey
    obtain ⟨M3, A3⟩ := A2.grew hg2
    refine spec_bind (insts_checked _ (WorldMono.repRep_mono hg2.1 hval) _ _ ()
      trivial (QueryLists.direct_store _)) ?_
    rintro ⟨res,⟨⟩⟩ (⟨js,rfl,-,hjs,hjl⟩ | ⟨reason,-,bad⟩)
    case inr => contradiction
    simp only [WorldStorage.try_rule_eq,uncurry,bind_ok,Std.bind_assoc]
    refine spec_bind ((rule_id_same _ _).spec
      (rule_id_spec A3 (heapExtends_place hg2.1 hp1))) ?_
    rintro ⟨r, W2⟩ ⟨hr2, hsame2⟩
    have M13 := (M1.trans M2).trans M3
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt,uncurry,spec_ok]
      exact hr2.err.after M13
    | Ok pid =>
    simp only [bind_ok, Std.bind_assoc]
    obtain ⟨ps2, k2, M4, K4, hpid⟩ := hr2
    dsimp only at M4 K4 hpid
    have hr' : PlacesOf ps2 s.reads S0 := (hr.mono M2.step.places).mono M4.step.places
    refine spec_bind (app_loop_spec (src := s) hg2.2.1 K4.core.placesRoom hr' hkey hjs hpid) ?_
    rintro _ ⟨out, rfl, hk, hol⟩
    simp only [uncurry, spec_ok,bind_ok]
    have hfit2 : heap2.cells.val.length ≤ heapRoom + 66 := (hfit1.grew hg2).mono (by omega)
    refine ⟨ps2, _, M13.trans M4, K4, hg1.trans hg2, hsame1.trans hsame2, ?_,
      by omega⟩
    have hiff : ∀ J ρ, (J ∈ (R ⟨I.frameOf l, x⟩).rep.parts.insts ∧
        J.path = I.path ++ [.application nl] ∧ ρ = ⟨I.frameOf l, x⟩) ↔
        AppChild (c.widening c.ann) P I nl J ρ := by
      intro J ρ
      rw [← hrec.insts, hpath]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨l, x, hev, (Late.mayOut_whole _).mp h1, h2, h3⟩
      · rintro ⟨l', x', he', h1, h2, h3⟩
        have : some (l, x) = some (l', x') := hev.symm.trans he'
        cases this
        exact ⟨(Late.mayOut_whole _).mpr h1, h2, h3⟩
    refine ⟨fun y hy => ?_, fun J ρ hC => hk.2 J ρ ((hiff J ρ).mpr hC)⟩
    obtain ⟨J, ρ, h1, h2⟩ := hk.1 y hy
    exact ⟨J, ρ, (hiff J ρ).mp h1, h2⟩

end Lemma.Link.WorldEnsure
