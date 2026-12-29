module
public import Proofs.Query.TopRead

public import Proofs.Query.RuleSources
public import Proofs.Query.DirectRows
public import Proofs.QueryRankStepIterBase

/-! **The elements of the picked elements** (`picked_elements`) and of the first or last element of a
list (`end_elements`) of `world.rs`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists
open plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- The places of the pending elements of a list that the list operand of `π` may be are below it. -/
theorem below_listed {w : Late.World} {A : Annotations} (H : Late.RankedWorld w A) {Φ : Frame} {x l : Expr}
    (hg : Late.GoodP w A ⟨Φ, x⟩) (hx : x.picksFrom? = some l) {v : Value} {ts : List Thunk}
    (hT : w.Tight ⟨Φ, l⟩) (hv : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hts : v.asList? = some ts) {e : Expr}
    {Ψ : Frame} (h : Thunk.pending e Ψ ∈ ts) : Below w A ⟨Φ, x⟩ ⟨Ψ, e⟩ := by
  refine below_elem H ?_ (H.operand hg (Or.inr (Or.inl hx))) .same hT (Late.ElemFrom.list hv hts h hT)
  refine not_leaf_of ?_ ?_ <;> intros <;> rintro (rfl : x = _) <;> simp [Expr.picksFrom?] at hx

/-! ## `picked_elements` -/

/-- **`World::picked_elements`**: the pending elements of a list that may be present which the place
picks from. -/
theorem picked_elements_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 1024)
    (hpick : ¬ w.cut → ∀ l, π.expr.picksFrom? = some l → Late.MayBePresent w ⟨π.frame, l⟩ →
      ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame, l⟩).elems →
        Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.picked_elements Lemma_irEvalQueryWorldRecordBuffer directIds W heap pi el () ⦃ r => r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        Added nodes R heap ps' r.2.2.2.1 T0 F (· ∈ pickedSrc w R π) ⦄ := by
  have H := hS.fam.ranked
  have hgood := A.good
  have hp := A.rep
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.World.picked_elements
  rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
  by_cases hc : w.cut
  · simp only [A.known.core.kind.mpr hc, decide_true, ↓reduceIte, spec_ok]
    refine ⟨trivial, A.ok (Added.none hel fun ρ => ?_)⟩
    simp only [pickedSrc, pickReads, hc, not_true_eq_false, false_and, ↓reduceIte]
    split <;> simp
  have hk : W.kind ≠ .Accepting := fun h => hc (A.known.core.kind.mp h)
  simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index W.ctx pi n (A.known.core.nodesEq ▸ hn), bind_ok]
  refine spec_bind hpk ?_
  intro o ho
  rcases ho with ⟨rfl, hnone⟩ | ⟨u, l, rfl, hsome, hl⟩
  · simp only [spec_ok]
    exact ⟨trivial, A.ok (Added.none hel fun ρ => by simp [pickedSrc, pickReads, hnone])⟩
  dsimp only at hsome ⊢
  simp only [top_read A (p := { pi with expr := u }) (ρ := ⟨Φ, l⟩) ⟨hp.1,hl⟩,Std.bind_assoc]
  refine spec_bind (recall_spec A (p := { pi with expr := u }) (ρ := ⟨Φ, l⟩) ⟨hp.1, hl⟩
    (below_operand H hgood (Or.inr (Or.inl hsome)))) ?_
  rintro ⟨r, W1⟩ hr1
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact ⟨trivial, hr1.err⟩
  | Ok lr =>
  simp only [uncurry, Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, n, M, K, hlr⟩ := hr1
  dsimp only at M K hlr
  have A1 := A.next M K
  have hrec := hlr.2.1
  have hel1 := hel.mono (heapExtends_refl heap) M.step.places
  refine spec_bind (rep_is_top_spec hlr.1.1) ?_
  intro b hbt
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hnt : (R ⟨Φ, l⟩).rep.isTop = false := by
      cases e : (R ⟨Φ, l⟩).rep with
      | top P => cases hbt.mpr ⟨P, e⟩
      | _ => rfl
    exact ⟨trivial, ps1, n, M, K, Added.none hel1 fun ρ => by
      simp [pickedSrc, pickReads, hsome, hnt]⟩
  | true =>
  obtain ⟨P, hP⟩ := hbt.mp rfl
  have htop : (R ⟨Φ, l⟩).rep.isTop = true := by rw [hP]; rfl
  have hpres := (Lemma.Ir.AbsStep.rep_isTop hrec).mp htop
  have hnl : ¬ LeafW w ⟨Φ, x⟩ := by
    refine not_leaf_of ?_ ?_ <;> intros <;> rintro (rfl : x = _) <;>
      simp [Expr.picksFrom?] at hsome
  have hsrc : ∀ ρ : Place, ρ ∈ pickedSrc w R ⟨Φ, x⟩ ↔
      Thunk.pending ρ.expr ρ.frame ∈ (R ⟨Φ, l⟩).elems := fun ρ => by
    simp only [pickedSrc, pickReads, hsome, htop, hc, not_false_eq_true, and_self, ↓reduceIte, mem_pendingPlaces]
  obtain ⟨⟨-, ⟨ts, hts, htf⟩, -⟩, -⟩ := hlr
  have hts1 := hts.1
  have hlts : ts.length = lr.elems.items.val.length := by rw [← hts1]; simp
  have hlel : (R ⟨Φ, l⟩).elems.length = lr.elems.items.val.length := by rw [← hlts, htf.length_eq]
  simp only [↓reduceIte]
  refine spec_bind (Pₘ := fun r => Post nodes c w R E id.val ⟨Φ, x⟩ W1 heap ps1 r.1 r.2.1 heap
    fun _ ps' => Added nodes R heap ps' r.2.2.1 T0 F fun ρ =>
      Thunk.pending ρ.expr ρ.frame ∈ (R ⟨Φ, l⟩).elems) ?_ ?_
  swap
  · rintro ⟨r, W2, el2, ⟨⟩⟩ h
    simp only [uncurry, spec_ok]
    exact ⟨trivial, (h.after M).mono fun _ _ h => h.congr hsrc⟩
  unfold eval.query.world.World.picked_elements_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.query.world.Elems × Unit × Usize =>
      lr.elems.items.val.length - x.2.2.2.val)
    (inv := fun x => ∃ ps2 n, x.2.2.2.val ≤ lr.elems.items.val.length ∧
      Move nodes c w id.val W1 heap ps1 x.1 heap ps2 n ∧ Known nodes c w R E id.val x.1 heap ps2 ∧
      Added nodes R heap ps2 x.2.1 T0 F fun ρ =>
        Thunk.pending ρ.expr ρ.frame ∈ (R ⟨Φ, l⟩).elems.take x.2.2.2.val)
  · rintro ⟨W2, el2, ⟨⟩, k⟩ ⟨ps2, m, hk, M2, K2, hel2⟩
    dsimp only at hk M2 K2 hel2 ⊢
    have A2 := A1.next M2 K2
    unfold eval.query.world.World.picked_elements_loop.body
    dsimp only
    by_cases hlt : k < alloc.vec.Vec.len lr.elems.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < lr.elems.items.val.length := by simpa using hlt
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨k', hk', hk'v⟩ := usize_add_ok (x := k) (y := 1#usize)
        (by have := alloc.vec.Vec.len_ineq lr.elems.items; simp; omega)
      have hk'' : k'.val = k.val + 1 := by simpa using hk'v
      have hti : ts[k.val]? = some lr.elems.items.val[k.val].val := by
        rw [← hts1, List.getElem?_map, List.getElem?_eq_getElem hlt']; rfl
      generalize lr.elems.items.val[k.val] = ti at hti ⊢
      obtain ⟨τ, hτe, hτ⟩ := Lemma.Ir.forall₂_getElem? htf hti
      have hkel : k.val < (R ⟨Φ, l⟩).elems.length := by omega
      have hτe' : (R ⟨Φ, l⟩).elems[k.val] = τ := by
        rw [List.getElem?_eq_getElem hkel] at hτe; exact Option.some.inj hτe
      have htake : (R ⟨Φ, l⟩).elems.take k'.val = (R ⟨Φ, l⟩).elems.take k.val ++ [τ] := by
        rw [hk'', List.take_succ_eq_append_getElem hkel, hτe']
      have hmem : τ ∈ (R ⟨Φ, l⟩).elems := List.mem_of_getElem? hτe
      refine spec_bind (pending_place_spec hτ) ?_
      rintro o ⟨ho1, ho2⟩
      cases τ with
      | ready v =>
        rw [ho1 v rfl]
        simp only [hk', bind_ok, spec_ok]
        exact ⟨⟨ps2, m, by omega, M2, K2, hel2.congr fun ρ => by simp [htake]⟩, by omega⟩
      | pending e Ψ =>
        obtain ⟨q, rfl, hq⟩ := ho2 e Ψ rfl
        simp only
        simp only [eval.query.world.World.add_from,WorldStorage.try_recall_eq,Std.bind_assoc]
        refine spec_bind (recall_spec A2 hq (below_elem H hnl
          (H.operand hgood (Or.inr (Or.inl hsome))) .same (Late.tight_of_not_cut hc _) ((hrec.elems _).mpr (Or.inl hmem)))) ?_
        rintro ⟨r1, W3⟩ hr1
        simp only [uncurry,bind_ok]
        cases r1 with
        | Err h =>
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact hr1.err.after M2
        | Ok t =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,Std.bind_assoc]
          obtain ⟨ps3, j, M3, K3, hrec3⟩ := hr1
          dsimp only at M3 K3 hrec3
          refine spec_bind (added_one (hel2.mono (heapExtends_refl _) M3.step.places) hrec3 hfit
            K3.core.placesRoom) ?_
          rintro ⟨res,el3,⟨⟩⟩ ⟨rfl,hel3⟩
          simp only [hk', uncurry,eval.query.astep.lists.allocated,bind_ok, spec_ok]
          refine ⟨⟨ps3, _, by omega, M2.trans M3, K3, hel3.trans.congr fun ρ => ?_⟩, by omega⟩
          rw [htake, List.mem_append, List.mem_singleton, Thunk.pending.injEq]
          obtain ⟨Φ', e'⟩ := ρ
          simp [and_comm]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = lr.elems.items.val.length := by
        have : ¬ k.val < lr.elems.items.val.length := by simpa using hlt
        omega
      rw [hke, ← hlel, List.take_length] at hel2
      exact ⟨ps2, m, M2, K2, hel2⟩
  · exact ⟨ps1, 0, by simp, A1.refl, A1.known, Added.none hel1 (by simp)⟩

/-! ## `end_elements` -/

/-- `end_element` after the thunk of the element. -/
theorem end_tail_spec (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 1024) {t : Usize}
    {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ, e⟩)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    (do
      let o1 ← eval.query.world.pending_place heap t
      match o1 with
      | none => ok (core.result.Result.Ok (), W, heap, el, ())
      | some p =>
        let (r3, self1, host2) ←
          eval.query.world.World.try_recall Lemma_irEvalQueryWorldRecordBuffer W p ()
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b ← eval.query.table.Rep.is_empty val1.rep
          if b
          then ok (core.result.Result.Ok (), self1, heap, el, host2)
          else
            let (r4, el1, host3) ←
              eval.query.world.Elems.try_add directIds el val1
                host2
            let r5 ← eval.query.astep.lists.allocated r4
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), self1, heap, el1, host3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame eval.query.table.Halt)
                  residual
              ok (r6, self1, heap, el1, host3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame eval.query.table.Halt) residual
          ok (r4, self1, heap, el, host2) : Result (core.result.Result Unit eval.query.table.Halt ×
            eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Unit)) ⦃ r =>
      r.2.2.1 = heap ∧ Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        Added nodes R heap ps' r.2.2.2.1 T0 F
          (fun ρ => pendingPlace τ = some ρ ∧ (R ρ).rep.isEmptyB = false) ∧
        ∀ e Ψ, τ = .pending e Ψ → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  refine spec_bind (pending_place_spec ht) ?_
  rintro o ⟨ho1, ho2⟩
  cases τ with
  | ready v =>
    rw [ho1 v rfl]
    simp only [spec_ok]
    exact ⟨trivial, A.ok ⟨Added.none hel fun ρ h => (by cases h.1), fun _ _ h => (by cases h)⟩⟩
  | pending e Ψ =>
    obtain ⟨q, rfl, hq⟩ := ho2 e Ψ rfl
    simp only
    simp only [WorldStorage.try_recall_eq,Std.bind_assoc]
    refine spec_bind (recall_spec A hq (hb e Ψ rfl)) ?_
    rintro ⟨r1, W1⟩ hr1
    simp only [uncurry,bind_ok]
    cases r1 with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact ⟨trivial, hr1.err⟩
    | Ok x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨ps1, n, M, K, hrec⟩ := hr1
      dsimp only at M K hrec
      have hex : ∀ e' Ψ', Thunk.pending e Ψ = .pending e' Ψ' →
          Late.ARec.Rep w ⟨Ψ', e'⟩ (R ⟨Ψ', e'⟩) := fun e' Ψ' h => by
        cases h; exact hrec.2.1
      have hel1 := hel.mono (heapExtends_refl heap) M.step.places
      refine spec_bind (Lemma.Link.QuerySearch.rep_isEmptyB_spec hrec.1.1) ?_
      rintro b hb
      cases b with
      | true =>
        simp only [↓reduceIte, spec_ok]
        refine ⟨trivial, ps1, n, M, K, Added.none hel1 ?_, hex⟩
        rintro ρ ⟨h, hne⟩
        cases h
        rw [← hb] at hne
        cases hne
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spec_bind (added_one hel1 hrec hfit K.core.placesRoom) ?_
        rintro ⟨res,el1,⟨⟩⟩ ⟨rfl,hel2⟩
        simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,spec_ok]
        refine ⟨trivial, ps1, n, M, K, hel2.congr fun ρ => ?_, hex⟩
        simp only [pendingPlace, Option.some.injEq]
        constructor
        · rintro ⟨rfl, -⟩; rfl
        · rintro rfl; exact ⟨rfl, hb.symm⟩

/-- The length of a list. -/
theorem list_len_some {heap : eval.heap.Heap} {i : Usize} {v : Value} {ts : List Thunk}
    (hv : ValueRep nodes heap i.val v) (hts : v.asList? = some ts) :
    ∃ n : Usize, eval.cells.list_len heap i = ok (some n) ∧ n.val = ts.length := by
  obtain ⟨o, ho, h⟩ := spec_imp_exists (list_len_spec heap i v hv)
  rw [hts] at h
  cases o with
  | none => exact h.elim
  | some n => exact ⟨n, ho, h⟩

/-- **`World::end_element`**: the first or last element of one list, when it is pending and its place
has an outcome. -/
theorem end_element_spec (A : At nodes c w R E id.val π pi W heap ps) {i : Usize} {v : Value}
    {ts : List Thunk} (hv : ValueRep nodes heap i.val v) (hts : v.asList? = some ts)
    (hb : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Below w c.ann π ⟨Ψ, e⟩) (first : Bool)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.end_element Lemma_irEvalQueryWorldRecordBuffer directIds directRows W heap i first el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F
          (fun ρ => (endOf first ts).bind pendingPlace = some ρ ∧ (R ρ).rep.isEmptyB = false) ∧
        ∀ e Ψ, endOf first ts = some (.pending e Ψ) →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  have hbig := usize_big
  unfold eval.query.world.World.end_element
  dsimp only
  refine spec_bind (table_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    subst hr0
    rfl
  | Ok _ =>
  have hfit : Fit heap 0 := by unfold Fit; simpa using hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨n, hn, hnl⟩ := list_len_some hv hts
  simp only [hn, bind_ok, core.option.Option.expect, ofOption]
  by_cases h0 : n > 0#usize
  swap
  · simp only [h0, ↓reduceIte, spec_ok]
    have hnil : ts = [] := by
      apply List.eq_nil_of_length_eq_zero
      have : ¬ 0 < n.val := by simpa using h0
      omega
    subst hnil
    have he : endOf first ([] : List Thunk) = none := by cases first <;> rfl
    exact A.ok ⟨hfit.mono (by omega), Added.none hel (by simp [he]), by simp [he]⟩
  have hpos : 0 < ts.length := by
    have : 0 < n.val := by simpa using h0
    omega
  have hroom : heap.cells.val.length + 2 < Usize.max := by unfold Fit at hfit; omega
  simp only [gt_iff_lt] at h0
  -- the element at `k`
  have key : ∀ (k : Usize) (hk : k.val < ts.length), endOf first ts = some ts[k.val] →
      ∀ r : Usize × eval.heap.Heap, Lists.Grew nodes heap r.2 2 ∧
        ThunkRep nodes r.2 r.1.val ts[k.val] →
      ∃ M : Move nodes c w id.val W heap ps W r.2 ps 0, At nodes c w R E id.val π pi W r.2 ps ∧
        Fit r.2 64 ∧ ElemsOf nodes r.2 ps el T0 F := by
    rintro k hk - r ⟨hg, -⟩
    obtain ⟨M, A1⟩ := A.grow hg.1 hg.2.1 (hg.2.2.2 A.known.core.small)
    have := hg.2.2.1
    exact ⟨M, A1, by unfold Fit at hfit ⊢; omega, hel.mono hg.1 (List.prefix_refl _)⟩
  cases first with
  | true =>
    simp only [h0, ↓reduceIte]
    rw [direct_row]
    simp only [Std.bind_assoc]
    refine spec_bind (element_spec heap i 0#usize v ts A.known.wf hroom hv hts (by simpa using hpos)) ?_
    rintro ⟨t, heap1⟩ hr
    have hend : endOf true ts = some ts[(0#usize).val] := by
      simp [endOf, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    obtain ⟨M, A1, hf1, hel1⟩ := key 0#usize (by simpa using hpos) hend _ hr
    have hth := hr.2
    generalize ts[(0#usize).val]'(by simpa using hpos) = τ at hend hth
    have hmem : τ ∈ ts := List.mem_of_mem_head? hend
    simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
    refine spec_mono (end_tail_spec A1 (hf1.mono (by omega)) hth (fun e Ψ h => hb e Ψ (h ▸ hmem))
      hel1) ?_
    rintro r ⟨hh, hp⟩
    rw [hh, hend]
    refine (hp.after M).mono fun _ ps' ⟨h1, h2⟩ => ⟨hf1, h1, fun e Ψ h => h2 e Ψ ?_⟩
    simpa using h
  | false =>
    obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := 1#usize)
      (by simp; omega))
    have hi1' : i1.val = n.val - 1 := by simp at hi1v; omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
    have hk : i1.val < ts.length := by omega
    rw [direct_row]
    simp only [Std.bind_assoc]
    refine spec_bind (element_spec heap i i1 v ts A.known.wf hroom hv hts hk) ?_
    rintro ⟨t, heap1⟩ hr
    have hend : endOf false ts = some ts[i1.val] := by
      simp only [endOf, Bool.false_eq_true, ↓reduceIte, List.getLast?_eq_getElem?]
      rw [← List.getElem?_eq_getElem hk, hi1', hnl]
    obtain ⟨M, A1, hf1, hel1⟩ := key i1 hk hend _ hr
    have hth := hr.2
    have hmem : ts[i1.val] ∈ ts := List.getElem_mem hk
    generalize ts[i1.val] = τ at hend hth hmem
    simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
    refine spec_mono (end_tail_spec A1 (hf1.mono (by omega)) hth (fun e Ψ h => hb e Ψ (h ▸ hmem))
      hel1) ?_
    rintro r ⟨hh, hp⟩
    rw [hh, hend]
    refine (hp.after M).mono fun _ ps' ⟨h1, h2⟩ => ⟨hf1, h1, fun e Ψ h => h2 e Ψ ?_⟩
    simpa using h

/-- `end_elements` over the lists of the operand `l`. -/
theorem end_lists_spec (hS : Stage c w) {Φ : Frame} {x l : Expr}
    (A : At nodes c w R E id.val ⟨Φ, x⟩ pi W heap ps) (hfit : Fit heap 64)
    (hx : x.picksFrom? = some l) (first : Bool) {u : Usize} (hu : ExprRep nodes u.val l)
    {f : eval.query.world.World → eval.heap.Heap → eval.query.world.Elems → Unit → Slice Usize →
      Result (core.result.Result Unit eval.query.table.Halt × eval.query.world.World ×
        eval.heap.Heap × eval.query.world.Elems × Unit)}
    (hf : ∀ W heap el ls, f W heap el () ls =
      loop (fun (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Unit × Usize) =>
        eachBody ⟨ls⟩ (fun W h i el => eval.query.world.World.end_element Lemma_irEvalQueryWorldRecordBuffer directIds directRows W h i first el) x.1 x.2.1
          x.2.2.1 x.2.2.2.1 x.2.2.2.2) (W, heap, el, (), 0#usize))
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    (do
      let (r, self1, host) ← eval.query.world.World.rep Lemma_irEvalQueryWorldRecordBuffer W { pi with expr := u } ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let ls ← eval.query.table.Rep.lists val
        f self1 heap el host ls
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame eval.query.table.Halt) residual
        ok (r1, self1, heap, el, host) : Result (core.result.Result Unit eval.query.table.Halt ×
            eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Unit)) ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F
          (· ∈ ((listsOf (R ⟨Φ, l⟩).rep).filterMap fun v =>
            ((v.asList?).bind (endOf first)).bind pendingPlace).filter
              fun p => (R p).rep.isEmptyB = false) ∧
        ∀ v ts e Ψ, ¬ Late.MayBePresent w ⟨Φ, l⟩ →
          Late.MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
          endOf first ts = some (.pending e Ψ) →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  have H := hS.fam.ranked
  simp only [WorldStorage.rep_eq,Std.bind_assoc]
  refine spec_bind (rep_spec A (p := { pi with expr := u }) (ρ := ⟨Φ, l⟩) ⟨A.rep.1, hu⟩
    (below_operand H A.good (Or.inr (Or.inl hx)))) ?_
  rintro ⟨r1, W1⟩ hr1
  simp only [uncurry,bind_ok]
  cases r1 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr1.err
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, n, M, K, hrep, hrec⟩ := hr1
    dsimp only at M K hrep hrec
    have A1 := A.next M K
    refine spec_bind (lists_of_spec hrep) ?_
    intro ls hls
    have hlen : (alloc.vec.Vec.mk ls).val.length = _ := hls.length_eq
    rw [hf]
    refine spec_mono (each_spec A1 hfit (items := ⟨ls⟩)
      (src := fun k ρ => ∃ v, (listsOf (R ⟨Φ, l⟩).rep)[k]? = some v ∧
        ((v.asList?).bind (endOf first)).bind pendingPlace = some ρ ∧ (R ρ).rep.isEmptyB = false)
      (Q := fun k => ∀ v, (listsOf (R ⟨Φ, l⟩).rep)[k]? = some v → ∀ ts e Ψ, v.asList? = some ts →
        endOf first ts = some (.pending e Ψ) → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) ?_
      (hel.mono (heapExtends_refl _) M.step.places)) ?_
    · intro k i hi W2 heap2 ps2 n2 M2 K2 hfit2 el1 E1 F1 hel1
      obtain ⟨v, hv, hvr⟩ := Lemma.Ir.forall₂_getElem? hls hi
      obtain ⟨hmv, ⟨ts, hts⟩, hn⟩ := (listsOf_rep hrec).mp (List.mem_of_getElem? hv)
      refine spec_mono (end_element_spec (A1.next M2 K2) (heapExtends_value M2.step.heap hvr) hts
        (fun e Ψ h => below_listed H A.good hx (fun _ hc => hn (hS.fam.changes _ hc)) hmv hts h) first hel1) fun r h => h.mono ?_
      rintro _ ps' ⟨h1, h2, h3⟩
      refine ⟨h1, h2.congr fun ρ => ?_, fun v' hv' ts' e Ψ hts' he => ?_⟩
      · simp [hv, hts]
      · rw [hv] at hv'; cases hv'
        rw [hts] at hts'; cases hts'
        exact h3 e Ψ he
    · rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ hr2
      refine (hr2.after M).mono fun _ ps' ⟨h1, h2, h3⟩ => ⟨h1, h2.congr fun ρ => ?_, ?_⟩
      · simp only [List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨v, hv, hp⟩, hρ⟩
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hv
          exact ⟨k, by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1, v, hk, hp, hρ⟩
        · rintro ⟨k, -, v, hk, hp, hρ⟩
          exact ⟨⟨v, List.mem_of_getElem? hk, hp⟩, hρ⟩
      · intro v ts e Ψ hn hv hts he
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ((listsOf_rep hrec).mpr ⟨hv, ⟨ts, hts⟩, hn⟩)
        exact h3 k (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1) v hk ts e Ψ hts he

/-- The node of `first` or `last`, or of anything else. -/
theorem end_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    (∃ l L, nodes[i]? = some (.First l) ∧ x = .first L ∧ ExprRep nodes l.val L) ∨
    (∃ l L, nodes[i]? = some (.Last l) ∧ x = .last L ∧ ExprRep nodes l.val L) ∨
    (∃ n, nodes[i]? = some n ∧ (∀ l, n ≠ .First l) ∧ (∀ l, n ≠ .Last l) ∧
      (∀ l, x ≠ .first l) ∧ ∀ l, x ≠ .last l) := by
  cases hx with
  | first h hl => exact Or.inl ⟨_, _, h, rfl, hl⟩
  | last h hl => exact Or.inr (Or.inl ⟨_, _, h, rfl, hl⟩)
  | _ =>
    refine Or.inr (Or.inr ⟨_, by assumption, ?_, ?_, ?_, ?_⟩) <;> intro _ h <;> cases h

/-- **`World::end_elements`**: the first or last element of each list that the operand of `first` or
`last` may be. -/
theorem end_elements_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 64) {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.end_elements Lemma_irEvalQueryWorldRecordBuffer directIds directRows W heap pi el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F (· ∈ endSrc R π) ∧
        ∀ l first v ts e Ψ,
          (π.expr = .first l ∧ first = true ∨ π.expr = .last l ∧ first = false) →
          ¬ Late.MayBePresent w ⟨π.frame, l⟩ →
          Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts →
          endOf first ts = some (.pending e Ψ) →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  have hN := A.known.core.nodesEq
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.World.end_elements
  rcases end_node A.rep.2 with ⟨u, l, hnode, rfl, hu⟩ | ⟨u, l, hnode, rfl, hu⟩ |
    ⟨n, hn, hG1, hG2, hx1, hx2⟩
  · rw [s1_node_index W.ctx pi _ (hN ▸ hnode), bind_ok]
    refine spec_mono (end_lists_spec hS A hfit (l := l) rfl true hu
      (f := fun W h el host ls => eval.query.world.World.end_elements_loop0 Lemma_irEvalQueryWorldRecordBuffer directIds directRows W h el host ls 0#usize)
      (fun _ _ _ _ => rfl) hel) fun r h => h.mono ?_
    rintro _ ps' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rintro l' first v ts e Ψ (⟨h, rfl⟩ | ⟨h, -⟩)
    · cases h; exact h3 v ts e Ψ
    · cases h
  · rw [s1_node_index W.ctx pi _ (hN ▸ hnode), bind_ok]
    refine spec_mono (end_lists_spec hS A hfit (l := l) rfl false hu
      (f := fun W h el host ls => eval.query.world.World.end_elements_loop1 Lemma_irEvalQueryWorldRecordBuffer directIds directRows W h el host ls 0#usize)
      (fun _ _ _ _ => rfl) hel) fun r h => h.mono ?_
    rintro _ ps' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rintro l' first v ts e Ψ (⟨h, -⟩ | ⟨h, rfl⟩)
    · cases h
    · cases h; exact h3 v ts e Ψ
  · rw [s1_node_index W.ctx pi n (hN ▸ hn), bind_ok]
    have hdone : (ok (core.result.Result.Ok (), W, heap, el, ()) : Result (core.result.Result Unit
        eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.world.Elems × Unit)) ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes R r.2.2.1 ps' r.2.2.2.1 T0 F (· ∈ endSrc R ⟨Φ, x⟩) ∧
        ∀ l first v ts e Ψ,
          (x = .first l ∧ first = true ∨ x = .last l ∧ first = false) →
          ¬ Late.MayBePresent w ⟨Φ, l⟩ →
          Late.MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
          endOf first ts = some (.pending e Ψ) →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
      rw [spec_ok]
      refine A.ok ⟨hfit, Added.none hel fun ρ => ?_, ?_⟩
      · cases x <;> first | exact absurd rfl (hx1 _) | exact absurd rfl (hx2 _) | simp [endSrc]
      · rintro l first v ts e Ψ (⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd h (hx1 _)
        · exact absurd h (hx2 _)
    cases n <;> first | exact hdone | exact absurd rfl (hG1 _) | exact absurd rfl (hG2 _)

end Lemma.Link.WorldEnsure
