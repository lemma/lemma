module

public import Proofs.Query.RustLists1EwAbs
public import Proofs.Query.RustLists1Elem
public import Proofs.Query.RustSearchOk

/-! Part C7b of goal 5 (proof plan 2.5), run 5: the parts of `elementwise` of `astep/lists.rs`.

- `final_flag_spec`, `no_values_spec`: the flags of a rep.
- `ew_loop0_spec`: the loop over the element places gives the four flags `foldFlags` of their
  reps, when every element place is given.
- `ew_loop1_eq`: the loop that reads the element places is the one of `strict_fold`.
- `loopHyp_heap`: the premises of the loop of `search` hold over a heap that extends the first,
  when it has the room. -/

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
    (rq : eval.request.Request) {rr : eval.query.astep.ReadReps} (i : Usize)
    {gv : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr gv R)
    {ops : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (ho : List.Forall₂ (PlaceRep nodes heap) ops.val πs) (hin : ∀ π ∈ πs, π ∈ gv) :
    eval.query.astep.lists.elementwise_loop0 p a t rq rr i ops false false false true 0#usize
      ⦃ x => x = foldFlags (πs.map fun π => (R π).rep) ⦄ := by
  have hlen : ops.val.length = πs.length := ho.length_eq
  let cx : eval.context.Ctx := ⟨p, a, t, rq⟩
  let lk : eval.query.astep.Look := ⟨cx, rr, i⟩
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
      obtain ⟨q, hq, hqr⟩ := Lists.forall₂_getElem?_right ho hπ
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

/-- The loop that reads the element places is the loop of `strict_fold`. -/
theorem ew_loop1_eq (g : eval.query.astep.Gathered) (ps : alloc.vec.Vec eval.outcome.Place)
    (k : Usize) :
    eval.query.astep.lists.elementwise_loop1 g ps k = eval.query.astep.strict_fold_loop1 ps g k := by
  unfold eval.query.astep.lists.elementwise_loop1 eval.query.astep.strict_fold_loop1
  rfl

/-- **The premises of the loop of `search` over a heap that extends the first**, with the room of
the loop. -/
theorem loopHyp_heap {L : LoopEnv} {Lim : Nat} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    {limit : Usize} (H : LoopHyp L Lim p a t r place mode reps limit) {heap1 : eval.heap.Heap}
    (hx : HeapExtends L.heap0 heap1)
    (hlim : heap1.cells.val.length + L.T * (L.Cost + 5) + unheld L.nodes heap1 L.Ob ≤ Lim) :
    LoopHyp { L with heap0 := heap1 } Lim p a t r place mode reps limit where
  nodes := H.nodes
  wfe := H.wfe
  raise := H.raise
  modeEq := H.modeEq
  values := H.values
  repsRep := readRepsRep_mono hx H.repsRep
  lim := H.lim
  wit := H.wit
  reads := H.reads
  room := ⟨hlim, H.room.lim8, H.room.rep, H.room.reads, H.room.fixed, H.room.repLen⟩
  node := fun fs heap memo hr hx' => H.node fs heap memo hr (heapExtends_trans hx hx')

end Lemma.Link.QueryLists
