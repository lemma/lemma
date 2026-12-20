module

public import Proofs.Query.RustLists1EwAbs
public import Proofs.Query.RustLists1Elem
public import Proofs.Query.RustSearchAt
public import Proofs.Query.AStepErrRead

/-! The parts of `elementwise` of `astep/lists.rs`.

- `final_flag_spec`, `no_values_spec`: the flags of a rep.
- `ew_loop0_spec`: the loop over the element places gives the four flags `foldFlags` of their
  reps, when every element place is given.
- `ew_loop1_eq`: the loop that reads the element places is the one of `strict_fold`.
- `ew_result`: a value that an operator of `EwX` gives is rigid or a list.
- `ListAt`: the rule of a list operator over the one list of its list place; `OverPost`: what the
  rule gives. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- `final_flag` is `ARep.isFin`. -/
theorem final_flag_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.astep.lists.final_flag r ⦃ b => b = A.isFin ⦄ := by
  unfold eval.query.astep.lists.final_flag
  cases r with
  | Top p =>
    obtain ⟨P, rfl, -⟩ := repRep_top h
    simp [ARep.isFin]
  | Single v =>
    obtain ⟨V, rfl, -⟩ := repRep_single h
    simp [ARep.isFin]
  | Plain f p =>
    obtain ⟨P, rfl, -⟩ := repRep_plain h
    simp [ARep.isFin]

/-- `no_values` is the negation of `ARep.foldValues`. -/
theorem no_values_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.astep.lists.no_values r ⦃ b => b = !A.foldValues ⦄ := by
  unfold eval.query.astep.lists.no_values
  cases r with
  | Top p =>
    obtain ⟨P, rfl, -⟩ := repRep_top h
    simp [ARep.foldValues]
  | Single v =>
    obtain ⟨V, rfl, -⟩ := repRep_single h
    simp [ARep.foldValues]
  | Plain f p =>
    obtain ⟨P, rfl, hP⟩ := repRep_plain h
    refine spec_mono (parts_is_empty_spec hP) ?_
    intro b hb
    simp [ARep.foldValues, hb]

/-- **The loop of the flags of `elementwise`**: over element places that are all given, the four
flags of their reps. -/
theorem ew_loop0_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (p : ir.program.Program) (a : ir.annotations.Annotations) (t : eval.context.Tables)
    (rq : eval.request.Request) {rr : eval.query.astep.ReadReps}
    {gv : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr gv R)
    {ops : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (ho : List.Forall₂ (PlaceRep nodes heap) ops.val πs) (hin : ∀ π ∈ πs, π ∈ gv) :
    eval.query.astep.lists.elementwise_loop0 p a t rq rr ops false false false true 0#usize
      ⦃ x => x = foldFlags (πs.map fun π => (R π).rep) ⦄ := by
  have hlen : ops.val.length = πs.length := ho.length_eq
  let cx : eval.context.Ctx := ⟨p, a, t, rq⟩
  let lk : eval.query.astep.Look := ⟨cx, rr⟩
  unfold eval.query.astep.lists.elementwise_loop0
  apply loop.spec_decr_nat
    (measure := fun x : Bool × Bool × Bool × Bool × Usize => πs.length + 1 - x.2.2.2.2.val)
    (inv := fun x => x.2.2.2.2.val ≤ πs.length ∧
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1) =
        foldFlags ((πs.take x.2.2.2.2.val).map fun π => (R π).rep))
  · rintro ⟨e, tp, f, v, k⟩ ⟨hk, hfl⟩
    dsimp only at hk hfl ⊢
    unfold eval.query.astep.lists.elementwise_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len ops
    · have hlt' : k.val < πs.length := by
        have := alloc.vec.Vec.len_val ops
        rw [← hlen]; scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[k.val]? = some π := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨q, hq, hqr⟩ := Lemma.Link.forall₂_getElem?' ho hπ
      simp only [hlt, ↓reduceIte, vec_index_ok hq, bind_ok]
      obtain ⟨r1, hr1, hr1v⟩ := spec_imp_exists
        (given_spec (look := lk) hn hw h hqr (hin π (List.mem_of_getElem? hπ)))
      rw [hr1, bind_ok]
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [π] := by
        rw [List.take_add_one, hπ]; rfl
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      refine spec_bind (Pₘ := fun x => x = (e || (R π).rep.isEmptyB)) ?_ ?_
      · cases e
        · exact spec_mono (rep_isEmptyB_spec hr1v) (fun b hb => by simpa using hb)
        · exact (spec_ok _).mpr rfl
      rintro x1 rfl
      refine spec_bind (Pₘ := fun x => x = (tp || (R π).rep.isTop)) ?_ ?_
      · cases tp
        · refine spec_mono (rep_is_top_spec hr1v) (fun b hb => ?_)
          simp only [Bool.false_or]
          cases b
          · cases hA : (R π).rep <;> simp_all [ARep.isTop]
          · obtain ⟨P, hP⟩ := hb.mp rfl
            simp [hP, ARep.isTop]
        · exact (spec_ok _).mpr rfl
      rintro x2 rfl
      refine spec_bind (Pₘ := fun x => x = (f || (R π).rep.isFin)) ?_ ?_
      · cases f
        · exact spec_mono (final_flag_spec hr1v) (fun b hb => by simpa using hb)
        · exact (spec_ok _).mpr rfl
      rintro x3 rfl
      refine spec_bind (Pₘ := fun x => x = (v && (R π).rep.foldValues)) ?_ ?_
      · cases v
        · exact (spec_ok _).mpr rfl
        · refine spec_bind (no_values_spec hr1v) ?_
          rintro b rfl
          rw [spec_ok]
          cases (R π).rep.foldValues <;> simp
      rintro x4 rfl
      rw [hk1, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hk1', htake]
      simp only [foldFlags, Prod.mk.injEq] at hfl ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hfl
      simp [List.any_append, List.all_append]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ k.val := by
        have := alloc.vec.Vec.len_val ops
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hfl
      exact hfl
  · exact ⟨by simp, by simp [foldFlags]⟩

/-- The loops that read the element places are the loop of `strict_fold`. -/
theorem ew_loop1_eq (g : eval.query.astep.Gathered) (ps : alloc.vec.Vec eval.outcome.Place)
    (k : Usize) :
    eval.query.astep.lists.elementwise_loop1 g ps k = eval.query.astep.strict_fold_loop1 ps g k := by
  unfold eval.query.astep.lists.elementwise_loop1 eval.query.astep.strict_fold_loop1
  rfl

theorem ew_loop2_eq (g : eval.query.astep.Gathered) (ps : alloc.vec.Vec eval.outcome.Place)
    (k : Usize) :
    eval.query.astep.lists.elementwise_loop2 g ps k = eval.query.astep.strict_fold_loop1 ps g k := by
  unfold eval.query.astep.lists.elementwise_loop2 eval.query.astep.strict_fold_loop1
  rfl

theorem ew_loop3_eq (g : eval.query.astep.Gathered) (ps : alloc.vec.Vec eval.outcome.Place)
    (k : Usize) :
    eval.query.astep.lists.elementwise_loop3 g ps k = eval.query.astep.strict_fold_loop1 ps g k := by
  unfold eval.query.astep.lists.elementwise_loop3 eval.query.astep.strict_fold_loop1
  rfl

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

/-- A value that `filter`, `sort`, `sum` or `product` gives is rigid or a list. -/
theorem ew_result {w : Late.World} {A : Annotations} {Φ : Ir.Frame} {x l e : Expr} (F : FamWorld w A)
    (hx : EwX x l e) (good : Late.GoodP w A ⟨Φ, x⟩) (u : Value) (out : StepOut w ⟨Φ, x⟩ (.val u)) :
    u.Rigid ∨ u.IsListLike := by
  by_cases rigid : u.Rigid
  · exact .inl rigid
  obtain ⟨d, Γ, a, site⟩ := good_placeTyW good
  obtain ⟨T, ty⟩ := TS.typedP_of F.hyp site (by
    rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [Expr.IsSizeOf])
  obtain ⟨M, rs, step, valid⟩ := out
  have val := TS.mayOut_ok F.hyp ((Late.MayOut.step step valid).sound F.sound) u rfl rigid d Γ a site
  rcases hx with rfl | ⟨dir, rfl⟩ | ⟨ty', rfl⟩ | rfl
  · cases ty with
    | filter hl hb => cases val _ (.filter hl hb) <;> exact .inr ⟨_, rfl⟩
  · cases ty with
    | sort hl hb hk => cases val _ (.sort hl hb hk) <;> exact .inr ⟨_, rfl⟩
  · cases ty with
    | sum hl hb ht hw =>
      exact .inl (TS.GivenP.rigid_of_scalar (val _ (.sum hl hb ht hw))
        (by rcases ht with rfl | ⟨_, rfl⟩ <;> rfl))
  · cases ty with
    | product hl hb ht =>
      exact .inl (TS.GivenP.rigid_of_scalar (val _ (.product hl hb ht))
        (by rcases ht with rfl | rfl <;> rfl))

/-- **The rule of a list operator over one list** `v` (at `vI`) of its list place, which is given
and may be nothing but `v`. -/
structure ListAt (w : Late.World) (A : Annotations) («at» : eval.query.astep.lists.At)
    (heap : eval.heap.Heap) (gv : List Place) (R : Place → ARec) (Φ : Ir.Frame) (x l : Expr)
    (vI : Usize) (v : Value) (ts : List Thunk) : Prop where
  reps : RepsAt w A «at».look heap gv R
  ctx : «at».ctx = «at».look.ctx
  place : PlaceAt w A «at».look.ctx.program.exprs.nodes.val heap «at».place ⟨Φ, x⟩
  room : ListRoom heap
  rho : PlaceRep «at».look.ctx.program.exprs.nodes.val heap «at».rho ⟨Φ, l⟩
  list : (⟨Φ, l⟩ : Place) ∈ gv
  wit : Outcome.val v ∈ witnesses w.ctx ⟨Φ, l⟩ (R ⟨Φ, l⟩).rep .values
  val : ValueRep «at».look.ctx.program.exprs.nodes.val heap vI.val v
  elems : v.asList? = some ts
  pin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v
  fix : ¬ w.Changes ⟨Φ, l⟩

/-- What the rule of a list operator over one list gives when no place is missing: the rep is exact
for the closure of what it had joined with the outcomes of the abstract step, and the reads are
those it had and the reads of the abstract step. -/
def OverOk (nodes : List ir.program.Node) (w : Late.World) (π : Place) (rs : List Place)
    (T : Outcome → Prop) (heap' : eval.heap.Heap) (g' : eval.query.astep.Gathered) : Prop :=
  ∃ C rs', GatheredRep nodes heap' g' C rs' g'.any ∧
    Exact (Clo (Union T (StepOut w π))) C ∧ (rs.Nodup → rs'.Nodup) ∧
    ∀ ρ, ρ ∈ rs' ↔ ρ ∈ rs ∨ ∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs

/-- The post of the rule of a list operator over one list. -/
def OverPost (nodes : List ir.program.Node) (w : Late.World) (A : Annotations) (heap : eval.heap.Heap)
    (gv : List Place) (π : Place) (rs : List Place) (T : Outcome → Prop)
    (more : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place) : Prop :=
  Kept nodes heap r.2.1 ∧
  (∀ e, r.1 = .Err e → AskErr nodes w A gv π r.2.1 more r.2.2.2 e) ∧
  (∀ u, r.1 = .Ok u → r.2.2.2.val = more.val ∧ OverOk nodes w π rs T r.2.1 r.2.2.1)

end Lemma.Link.QueryLists
