module

public import Proofs.Query.WorldHeap
public import Proofs.Query.WorldStage
public import Proofs.Query.WorldSupplies
public import Proofs.Query.GraphGivens

/-! **`World::unsettled`** and **`World::supplies`** (`world.rs`) at the place of a rule of
`compute`: whether a request may yet supply the member of a `given`, and whether what the `given`
reads may still change. `known_paths` gives the class of every path that the supplied value names
(`Ctx.PathPending` for `PathClass::Pending`). Only the facts of the paths and the heap change. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Link.Lists
open Lemma.Link.PathsSpec (PEnv PathsInv)

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The world of a rule -/

theorem At.ctxRep (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps) : CtxRep W.ctx heap c := by
  have h := A.known.core.ctx
  rw [hS.ctx] at h
  exact h

theorem At.penv (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps) :
    PEnv nodes W.ctx heap c :=
  QueryGraph.pEnv_of A.known.wf (A.ctxRep hS) A.known.core.wfCtx hS.setup

theorem At.facts (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps) :
    ∃ pps, PathsInv W.ctx heap c W.paths pps := by
  have h := A.known.core.paths
  rw [hS.ctx] at h
  exact h

/-- A rule that adds cells to the heap and facts of paths to the world. -/
theorem At.paths (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps) {p1 : eval.paths.Paths}
    (hp : ∃ pps, PathsInv W.ctx heap c p1 pps) {heap' : eval.heap.Heap} {k : Nat}
    (hg : Grew nodes heap heap' k) :
    Move nodes c w id.val W heap ps { W with paths := p1 } heap' ps 0 ∧
      At nodes c w R E id.val π pi { W with paths := p1 } heap' ps := by
  have hC : WorldCore nodes c w { W with paths := p1 } heap ps := by
    refine { A.known.core with paths := ?_ }
    show ∃ pps, PathsInv W.ctx heap w.ctx p1 pps
    rw [hS.ctx]
    exact hp
  have M : Move nodes c w id.val W heap ps { W with paths := p1 } heap' ps 0 :=
    ⟨⟨hg.1, hg.2.1, rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, rfl, rfl, rfl, by simp, by simp,
      List.prefix_refl _, WorldMono.worldCore_mono hC hg.1 hg.2.1 (hg.2.2.2 A.known.core.small)⟩, by simp,
      fun _ _ => rfl, fun _ _ _ h => Or.inl h,
      fun _ h => Or.inl h, fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩
  exact ⟨M, A.next M (A.known.move M A.known.wanted fun _ h => Or.inl h)⟩

/-! ## `supplies` -/

/-- **`World::supplies`** at a frame: whether a request of the world may yet supply the member. -/
theorem supplies_at (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hf : FrameRep nodes heap frame.val Φ) {l : Usize} (hl : NatRep l l.val) :
    eval.query.world.World.supplies W heap frame l ⦃ r =>
      (r.1 = true ↔ w.Supplies Φ l.val) ∧ Grew nodes heap r.2.2 1 ∧
      ∃ p1, r.2.1 = { W with paths := p1 } ∧ ∃ pps, PathsInv W.ctx heap c p1 pps ⦄ := by
  have E := A.penv hS
  obtain ⟨pps, I⟩ := A.facts hS
  have hfin := WorldSupplies.req_finite E.req
  unfold eval.query.world.World.supplies
  refine spec_bind (gv_frame_instance hf) ?_
  intro inst hinst
  by_cases hc : w.cut
  · have hk : W.kind = .Accepting := A.known.core.kind.mpr hc
    split
    case h_1 h => rw [hk] at h; cases h
    refine spec_bind (gv_instance_argument hinst l) ?_
    intro o ho
    have hiff := hS.supplies hc Φ l.val
    cases o with
    | some t =>
      obtain ⟨T, hT, -⟩ := ho
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok,
        false_iff]
      refine ⟨fun h => ?_, (Grew.refl A.known.wf).mono (by omega), W.paths, rfl, pps, I⟩
      rw [(hiff.mp h).1] at hT
      cases hT
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hinst
      rw [hdef, bind_ok]
      refine spec_bind (PathsSpec.may_supply_agree E.agree d l) ?_
      intro b hb
      rw [spec_ok]
      refine ⟨hb.trans (Iff.trans ?_ hiff.symm), (Grew.refl A.known.wf).mono (by omega), W.paths,
        rfl, pps, I⟩
      rw [hd.1]
      exact ⟨fun h => ⟨ho, h⟩, fun h => h.2⟩
  · have hk : W.kind = .Widening := by
      cases hk : W.kind with
      | Widening => rfl
      | Accepting => exact absurd (A.known.core.kind.mp hk) hc
    split
    case h_2 h => rw [hk] at h; cases h
    refine spec_mono (WorldSupplies.key_open_spec E A.exprs I hinst hl hroom) ?_
    rintro ⟨b, W', heap'⟩ ⟨hb, hg, p1, pps', hW', I'⟩
    refine ⟨hb.trans ?_, hg, p1, hW', pps', I'⟩
    rw [hS.wide hc]
    exact (WorldSupplies.supplies_iff hfin Φ l.val).symm

/-! ## The paths that a value names -/

theorem names_amount {d l : Nat} {M : Meas} {rv : ReqVal}
    (hs : Shape c d l (.elem (.measure M)) rv) {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    f.1 ∈ amountPaths rv := by
  cases hs with
  | amount => cases hf with | amount h => exact List.mem_map_of_mem h
  | ratio => cases hf

theorem names_scalar {d l : Nat} {E : Elem} {rv : ReqVal} (hs : Shape c d l (.elem E) rv)
    (hr : ∀ r, E ≠ .range r) {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    f.1 ∈ amountPaths rv := by
  cases hs with
  | amount => cases hf with | amount h => exact List.mem_map_of_mem h
  | range => exact absurd rfl (hr _)
  | _ => cases hf

theorem names_item {d l : Nat} {E : Elem} {rv : ReqVal} (hs : Shape c d l (.elem E) rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) : f.1 ∈ itemPaths rv := by
  cases hs with
  | @range r a b ha hb =>
    have hr : ∀ r', r.elem ≠ .range r' := by cases r <;> simp [RangeOf.elem]
    cases hf with
    | rangeLo h => exact List.mem_append_left _ (names_scalar ha hr h)
    | rangeHi h => exact List.mem_append_right _ (names_scalar hb hr h)
  | amount => cases hf with | amount h => exact List.mem_map_of_mem h
  | _ => cases hf

/-- Reading a value of the shape of a member reads the path of every unit that it names. -/
theorem names_read {d l : Nat} {T : Ty} {rv : ReqVal} (hs : Shape c d l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) : f.1 ∈ rv.pathsRead := by
  cases hs with
  | list he hi =>
    cases hf with
    | item hx h => exact List.mem_flatMap.mpr ⟨_, hx, names_item (hi _ hx) h⟩
  | rowsInst => cases hf
  | rowsRow => cases hf
  | boolean => cases hf
  | number => cases hf
  | text => cases hf
  | ratio => cases hf
  | amount h1 h2 h3 h4 => exact names_item (.amount h1 h2 h3 h4) hf
  | range ha hb => exact names_item (.range ha hb) hf

/-- **`World::known_paths`**: every path that the value names and only those, each with its facts,
or a stop for the indices; the world gets path facts only. -/
theorem known_paths_at (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hcells : heap.cells.val.length < Usize.max) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV) :
    eval.query.world.World.known_paths W heap rv ⦃ r =>
      (match r.1 with
        | .Ok kn => Machine.KnownNamed c heap kn RV ∧
            (∀ kp ∈ kn.paths.val, ∃ k ∈ RV.pathsRead, PathRep heap kp.path.val k ∧
              ClassRep c heap kp.class k) ∧ ReqStepRoom RV
        | .Err s => s = .Index) ∧
      ∃ p1, r.2 = { W with paths := p1 } ∧ ∃ pps, PathsInv W.ctx heap c p1 pps ⦄ := by
  have E := A.penv hS
  obtain ⟨pps, I⟩ := A.facts hS
  unfold eval.query.world.World.known_paths
  refine spec_bind (Machine.tree_room_spec hRV) ?_
  rintro (u | s) hr
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      QueryHnf.res_err, spec_ok]
    exact ⟨hr.1, W.paths, rfl, pps, I⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨kn0, hnew, B0⟩ := Machine.KnownBase.new (c := c) (heap := heap)
  rw [hnew, bind_ok]
  unfold eval.paths.Paths.know_value
  obtain ⟨am, hame, ys, ham, hys⟩ := spec_imp_exists (Machine.amounts_spec hRV hr)
  rw [hame, bind_ok]
  refine spec_bind (Machine.know_value_loop_spec E I B0 hcells am ys ham) ?_
  rintro ⟨p, kn1⟩ ⟨ps', hI', -, hkn⟩
  show (ok (core.result.Result.Ok kn1, { W with paths := p }) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  obtain ⟨qk, B1, -, hin, hof⟩ := hkn.base hcells B0
  have hids := Machine.amountIds_flat ham
  rw [hys] at hids
  refine ⟨⟨B1.named fun k hk => ?_, fun kp hmem => ?_, hr⟩, p, rfl, ps', hI'⟩
  · obtain ⟨q, hq, hp⟩ := Lists.lc_forall₂_mem_right hids hk
    exact ⟨q, hin q hq, hp⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have hlt : i < qk.length := by
      rw [← B1.len]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨hpath, -, -, key, f, hkey, hf, hc, -⟩ :=
      B1.ent i _ kp (List.getElem?_eq_getElem hlt) hi
    have hq : qk[i] ∈ am.val.flatMap (Machine.amountIds W.ctx.request.values.val) := by
      rcases hof _ (List.getElem_mem hlt) with h | h
      · cases h
      · exact h
    obtain ⟨k, hk, hp⟩ := kd_forall₂_mem_left hids hq
    obtain rfl := Lists.pathFun hkey _ hp
    exact ⟨key, hk, by rw [hpath]; exact hkey, by rw [hc]; exact hf.cls⟩

/-! ## `unsettled` -/

/-- A path that the request makes passes through no row that it does not give. -/
theorem pathMade_not_pending {k : Key} (h : c.PathMade k) : ¬ c.PathPending k := by
  rintro ⟨q', l, j, rest, d, D, m, rfl, -, hnone, -⟩
  obtain ⟨n, hn, -⟩ := h q' l j rest rfl
  rw [hnone] at hn
  cases hn

/-- Whether a class is that of a path that may yet be made. -/
def IsPending : eval.given.PathClass → Prop
  | .Pending _ _ => True
  | _ => False

theorem isPending_iff {cl : eval.given.PathClass} {k : Key} (h : ClassRep c heap cl k) :
    IsPending cl ↔ c.PathPending k := by
  cases cl with
  | Made => exact iff_of_false id (pathMade_not_pending h)
  | Pending b lb =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hp⟩ := h
    exact iff_of_true trivial hp
  | Wrong => exact iff_of_false id fun hp => h (Or.inr hp)

/-- The loop of `unsettled`: whether a known path may yet be made. -/
theorem unsettled_loop_spec (W : eval.query.world.World) (kn : eval.given.KnownPaths) :
    eval.query.world.World.unsettled_loop W kn false 0#usize ⦃ r =>
      ∃ b : Bool, r = (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind,
          W.table, W.finished, W.waiting, W.prev, W.changed, W.later, W.made, W.asked, W.wanted, W.runs,
          W.gives, W.stack, W.paths, W.named, W.met, W.ways, W.walk_index, W.walks, W.globals,
          W.global_sets, b) ∧
        (b = true ↔ ∃ kp ∈ kn.paths.val, IsPending kp.class) ⦄ := by
  unfold eval.query.world.World.unsettled_loop
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => kn.paths.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ kn.paths.val.length ∧
      (q.1 = true ↔ ∃ kp ∈ kn.paths.val.take q.2.val, IsPending kp.class))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb ⊢
    unfold eval.query.world.World.unsettled_loop.body
    cases b with
    | true =>
      simp only [↓reduceIte, spec_ok]
      obtain ⟨kp, hk, hp⟩ := hb.mp rfl
      exact ⟨true, rfl, iff_of_true rfl ⟨kp, List.mem_of_mem_take hk, hp⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hno : ¬ ∃ kp ∈ kn.paths.val.take i.val, IsPending kp.class :=
        fun h => by simpa using hb.mpr h
      by_cases hlt : i < alloc.vec.Vec.len kn.paths
      · have hil : i.val < kn.paths.val.length := by simpa using hlt
        simp only [hlt, ↓reduceIte]
        rw [vec_index_ok (List.getElem?_eq_getElem hil), bind_ok]
        obtain ⟨i', hi', hi'v⟩ := usize_add_ok (x := i) (y := 1#usize)
          (by have := alloc.vec.Vec.len_ineq kn.paths; simp; omega)
        have hi'' : i'.val = i.val + 1 := by simpa using hi'v
        have htake := List.take_succ_eq_append_getElem hil
        have hnew : ∀ b1 : Bool, (b1 = true ↔ IsPending kn.paths.val[i.val].class) →
            (b1 = true ↔ ∃ kp ∈ kn.paths.val.take i'.val, IsPending kp.class) := by
          intro b1 h1
          rw [h1, hi'', htake]
          constructor
          · intro h
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩
          · rintro ⟨kp, hk, hp⟩
            rcases List.mem_append.mp hk with hk | hk
            · exact absurd ⟨kp, hk, hp⟩ hno
            · rw [List.mem_singleton] at hk
              subst hk
              exact hp
        generalize hcl : kn.paths.val[i.val].class = cl at hnew
        cases cl <;>
          · simp only [bind_ok]
            rw [hi', bind_ok, spec_ok]
            exact ⟨⟨by dsimp only; omega, hnew _ (by simp [IsPending])⟩, by dsimp only; omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hie : i.val = kn.paths.val.length := by
          have : ¬ i.val < kn.paths.val.length := by simpa using hlt
          omega
        rw [hie, List.take_length] at hb
        exact ⟨false, rfl, hb⟩
  · exact ⟨by simp, by simp⟩

/-- **`World::unsettled`** at a `given` whose member is `m` (`World.Unsettled`), or a stop for the
indices. Only the facts of the paths and the heap change. -/
theorem unsettled_spec (hS : Stage c w) (hrep : c.Representable) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0) {frame : Usize} {Φ : Frame}
    (hf : FrameRep nodes heap frame.val Φ) {l : Usize} (hl : NatRep l l.val) {D : Definition}
    {m : MemberDecl} (hD : c.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l.val = some m) :
    eval.query.world.World.unsettled W heap frame l ⦃ r =>
      (match r.1 with
        | .Ok b => (b = true ↔ w.Unsettled Φ l.val m.ty)
        | .Err s => s = .Index) ∧
      Grew nodes heap r.2.2 2 ∧ Move nodes c w id.val W heap ps r.2.1 r.2.2 ps 0 ∧
        At nodes c w R E id.val π pi r.2.1 r.2.2 ps ⦄ := by
  have hbig := usize_big
  unfold eval.query.world.World.unsettled
  refine spec_bind (supplies_at hS A (hfit.room (by omega)) hf hl) ?_
  rintro ⟨b, W1, heap1⟩ ⟨hb, hg1, p1, hW1, hI1⟩
  dsimp only at hb hg1 hW1
  subst hW1
  obtain ⟨M1, A1⟩ := A.paths hS hI1 hg1
  simp only [uncurry]
  cases b with
  | true =>
    simp only [↓reduceIte, spec_ok]
    exact ⟨iff_of_true trivial (Or.inl (hb.mp rfl)), hg1.mono (by omega), M1, A1⟩
  | false =>
    have hns : ¬ w.Supplies Φ l.val := fun h => by simpa using hb.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfit1 := hfit.grew hg1
    have hf1 := heapExtends_frame hg1.1 hf
    refine spec_bind (gv_frame_instance hf1) ?_
    intro i hi
    refine spec_bind (gv_instance_path hi) ?_
    intro path hpath
    refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of A1.exprs) (s := .Label l)
      (g := .label l.val) hg1.2.1 (hfit1.room (by omega)) hpath hl) ?_
    rintro ⟨key, heap2⟩ ⟨hg2, hkey⟩
    dsimp only at hg2 hkey
    simp only [uncurry]
    obtain ⟨M2, A2⟩ := A1.grew hg2
    have M := M1.trans M2
    have hg : Grew nodes heap heap2 2 := hg1.trans hg2
    have hfit2 : Fit heap2 2 := (hfit.grew hg).mono (by omega)
    refine spec_bind (given_request_lookup hg2.2.1 (A2.penv hS).req hkey) ?_
    have hun : w.Unsettled Φ l.val m.ty ↔ ∃ rv f, c.req (Φ.keyOf l.val) = some rv ∧
        Shape c Φ.instance.definition l.val m.ty rv ∧ rv.Names f ∧ c.PathPending f.1 :=
      ⟨fun h => by have := h.resolve_left hns; rwa [hS.ctx] at this,
        fun h => Or.inr (by rwa [hS.ctx])⟩
    rintro o (⟨rfl, hnone⟩ | ⟨v, rv, rfl, hrv, hsome⟩)
    · simp only [spec_ok]
      refine ⟨?_, hg, M, A2⟩
      rw [hun]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨rv, f, h, -⟩
      rw [show Φ.keyOf l.val = Φ.instance.path ++ [.label l.val] from rfl, hnone] at h
      cases h
    · simp only
      refine spec_bind (known_paths_at hS A2 (by unfold Fit at hfit2; omega) hrv) ?_
      rintro ⟨r, W2⟩ ⟨hr, p2, hW2, hI2⟩
      dsimp only at hr hW2
      obtain ⟨M3, A3⟩ := A2.paths hS hI2 ((Grew.refl hg2.2.1 : Grew nodes heap2 heap2 0))
      rw [← hW2] at M3 A3
      have M' := M.trans M3
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, QueryHnf.res_err, spec_ok]
        exact ⟨hr, hg, M', A3⟩
      | Ok kn =>
        obtain ⟨hkn, hof, -⟩ := hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨memo, -, hm0, hmi⟩ := spec_imp_exists MemoSpec.new_spec
        have hE : StepEnvCore ({ W with paths := p1 } : eval.query.world.World).ctx heap2 c memo [] :=
          ⟨A2.ctxRep hS, A2.known.core.wfCtx, .of_representable hrep, hδ, hS.setup,
            ⟨by rw [hm0]; exact .nil, hmi⟩, by simp [MemoOk]⟩
        have hN : ({ W with paths := p1 } : eval.query.world.World).ctx.program.exprs.nodes.val =
            nodes := A2.known.core.nodesEq
        obtain ⟨b, hbe, hiff⟩ := Machine.shape_of_member_ok hE
          (by rw [hN]; exact heapExtends_frame hg2.1 hf1) rfl hD hm hrv
          (hrep.2.2.2 _ rv hsome).2
          (hkn.rep (nodes := ({ W with paths := p1 } : eval.query.world.World).ctx.program.exprs.nodes.val)
            (M := Memo.ofEntries []) (F := False) _root_.id)
        rw [hbe, bind_ok]
        have hsome' : c.req (Φ.keyOf l.val) = some rv := hsome
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨?_, hg, M', A3⟩
          rw [hun]
          simp only [false_iff]
          rintro ⟨rv', f, h, hsh, -⟩
          rw [hsome'] at h
          cases h
          simpa using hiff.mpr hsh
        | true =>
          have hsh := hiff.mp rfl
          simp only [↓reduceIte]
          refine spec_bind (unsettled_loop_spec W2 kn) ?_
          rintro _ ⟨b, rfl, hb⟩
          simp only [uncurry, spec_ok]
          refine ⟨?_, hg, M', A3⟩
          rw [hun, hb]
          constructor
          · rintro ⟨kp, hk, hp⟩
            obtain ⟨k, hk', -, hc⟩ := hof kp hk
            obtain ⟨f, hf, rfl⟩ := Follow.read_names hk'
            exact ⟨rv, f, hsome', hsh, hf, (isPending_iff hc).mp hp⟩
          · rintro ⟨rv', f, h, -, hf, hp⟩
            rw [hsome'] at h
            cases h
            obtain ⟨_, _, kp, _, _, hk, _, _, hc, _⟩ := hkn f.1 (names_read hsh hf)
            exact ⟨kp, List.mem_of_getElem? hk, (isPending_iff hc).mpr hp⟩

end Lemma.Link.WorldEnsure
