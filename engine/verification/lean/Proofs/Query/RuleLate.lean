module
public import Proofs.Query.DirectRun

public import Proofs.Query.RuleFind
public import Proofs.Query.RulePick

/-! **What a computation reads of the round before** (`world.rs`, the accepting world):
`World::late_operand`, which finds a projection of an operand that may still change, and
`World::late_elements`, the elements that the round before found of the places read late
(`lateSrc`, `lateEls`). Every place read late is then in `World::later`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists
open plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-! ## The elements of one place -/

/-- What a late read of a place adds to the elements: those of its record when it has an outcome. -/
noncomputable def lateRec (E : Place → ARec) (ρ : Place) : ARec :=
  { E ρ with
    elems := if (E ρ).rep.isEmptyB then [] else (E ρ).elems
    families := [] }

theorem mem_lateRec {ρ : Place} {t : Thunk} :
    t ∈ (lateRec E ρ).elems ↔ (E ρ).rep.isEmptyB = false ∧ t ∈ (E ρ).elems := by
  unfold lateRec
  cases (E ρ).rep.isEmptyB <;> simp

/-- `IdSet::insert_all` of thunks. -/
theorem thunksOf_insert_all {s s' : eval.query.table.IdSet} {T0 T1 : Thunk → Prop}
    (h : ThunksOf nodes heap s T0) (h' : ThunksOf nodes heap s' T1) (hfit : Fit heap 1024) :
    eval.query.table.IdSet.try_insert_all directIds s s' () ⦃ r =>
      (∃ b, r.1 = .Ok b) ∧
      ThunksOf nodes heap r.2.1 fun t => T0 t ∨ T1 t ⦄ := by
  have hbig := usize_big
  unfold Fit at hfit
  have hl1 := h.length
  have hl2 := h'.length
  obtain ⟨ts, hts, htt, hE⟩ := h
  obtain ⟨us, hus, hut, hF⟩ := h'
  rw [idSetRep_length hts] at hl1
  rw [idSetRep_length hus] at hl2
  unfold eval.query.table.IdSet.try_insert_all
  refine spec_mono (idSet_insert_all_loop_spec (self := s) (xs := ts) (i := 0#usize)
    (by simpa [idUnion] using hts) hus (by omega) (by simp) false (by simp)) ?_
  rintro ⟨b, is, ⟨⟩⟩ ⟨eq, his⟩
  refine ⟨⟨_,eq⟩,?_⟩
  dsimp only at his ⊢
  refine ⟨_, his, fun i hi => ?_, fun t => ?_⟩
  · rcases mem_idUnion.mp hi with hi | hi
    · exact htt i hi
    · exact hut i hi
  · show T0 t ∨ T1 t ↔ _
    rw [hE t, hF t]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, mem_idUnion.mpr (Or.inl hi), h⟩
      · exact ⟨i, mem_idUnion.mpr (Or.inr hi), h⟩
    · rintro ⟨i, hi, h⟩
      rcases mem_idUnion.mp hi with hi | hi
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr ⟨i, hi, h⟩

/-- **`World::late_add`**: the elements that the round before found of a place. -/
theorem late_add_spec (A : At nodes c w R E id.val π pi W heap ps) (hc : w.cut) (hfit : Fit heap 1024)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ) (hg : Near w c.ann π ρ)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.late_add Lemma_irEvalQueryWorldRecordBuffer directIds
      W p el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        Added nodes (lateRec E) heap ps' r.2.2.1 T0 F (· = ρ) ∧ InLater r.2.1 ps' ρ ⦄ := by
  unfold eval.query.world.World.late_add
  simp only [WorldStorage.try_late_eq,Std.bind_assoc]
  refine spec_bind (late_spec A hc hp hg) ?_
  rintro ⟨r, W1⟩ hr
  simp only [uncurry,bind_ok]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr.err
  | Ok r =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, n, M, K, h1, hl⟩ := hr
  dsimp only at M K h1 hl
  have hel1 := hel.mono (heapExtends_refl heap) M.step.places
  refine spec_bind (Lemma.Link.QuerySearch.rep_isEmptyB_spec h1.1.1) ?_
  intro b hb
  cases b with
  | true =>
    simp only [↓reduceIte, spec_ok]
    refine ⟨ps1, n, M, K, ⟨hel1.1.congr fun t => ?_, hel1.2.congr fun σ => by simp [lateRec]⟩, hl⟩
    simp only [exists_eq_left, mem_lateRec, ← hb, Bool.true_eq_false, false_and, or_false]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨-, ⟨us, hus, huf⟩, -⟩ := h1.1
    refine spec_bind (thunksOf_insert_all hel1.1 (thunksOf_list hus huf) hfit) ?_
    rintro ⟨r, is, ⟨⟩⟩ ⟨⟨b,rfl⟩,his⟩
    dsimp only at his
    simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,spec_ok]
    refine ⟨ps1, n, M, K, ⟨his.congr fun t => ?_, hel1.2.congr fun σ => by simp [lateRec]⟩, hl⟩
    simp only [exists_eq_left, mem_lateRec, ← hb, true_and]

/-- **`World::late_pending`**: the elements that the round before found of the pending elements of a
list. -/
theorem late_pending_spec (A : At nodes c w R E id.val π pi W heap ps) (hc : w.cut)
    (hfit : Fit heap 1024) {s : eval.query.table.IdSet} {xs : List Nat} {els : List Thunk}
    (hts : IdSetRep s xs) (htf : List.Forall₂ (fun i t => ThunkRep nodes heap i t) xs els)
    (hg : ∀ e Ψ, Thunk.pending e Ψ ∈ els → Near w c.ann π ⟨Ψ, e⟩)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.late_pending Lemma_irEvalQueryWorldRecordBuffer directIds
      W heap s el () ⦃ r => r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        Added nodes (lateRec E) heap ps' r.2.2.2.1 T0 F (· ∈ pendingPlaces els) ∧
        ∀ ρ ∈ pendingPlaces els, InLater r.2.1 ps' ρ ⦄ := by
  have hlen := (thunksOf_list hts htf).length
  have hbig := usize_big
  have hcells := hfit
  unfold Fit at hcells
  have hels : els.length = s.items.val.length := by
    rw [← htf.length_eq, ← hts.1]; simp
  unfold eval.query.world.World.late_pending
  refine spec_bind (Pₘ := fun r => Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap
    fun _ ps' => Added nodes (lateRec E) heap ps' r.2.2.1 T0 F (· ∈ pendingPlaces els) ∧
      ∀ ρ ∈ pendingPlaces els, InLater r.2.1 ps' ρ) ?_ ?_
  swap
  · rintro ⟨r, W1, el1, ⟨⟩⟩ h
    simp only [uncurry, spec_ok]
    exact ⟨trivial, h⟩
  unfold eval.query.world.World.late_pending_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.query.world.Elems × Unit × Usize =>
      s.items.val.length - x.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.val ≤ s.items.val.length ∧
      Move nodes c w id.val W heap ps x.1 heap ps1 n ∧ Known nodes c w R E id.val x.1 heap ps1 ∧
      Added nodes (lateRec E) heap ps1 x.2.1 T0 F (· ∈ pendingPlaces (els.take x.2.2.2.val)) ∧
      ∀ ρ ∈ pendingPlaces (els.take x.2.2.2.val), InLater x.1 ps1 ρ)
  · rintro ⟨W1, el1, ⟨⟩, i⟩ ⟨ps1, n, hi, M, K, hel1, hin⟩
    dsimp only at hi M K hel1 hin ⊢
    have A1 := A.next M K
    unfold eval.query.world.World.late_pending_loop.body
    dsimp only
    by_cases hlt : i < alloc.vec.Vec.len s.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < s.items.val.length := by simpa using hlt
      have hiel : i.val < els.length := by omega
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by simp; omega))
      have hi3' : i3.val = i.val + 1 := by simpa using hi3v
      have hti : xs[i.val]? = some s.items.val[i.val].val := by
        rw [← hts.1, List.getElem?_map, List.getElem?_eq_getElem hlt']; rfl
      obtain ⟨τ, hτe, hτ⟩ := Lemma.Ir.forall₂_getElem? htf hti
      have hτe' : els[i.val] = τ := by
        rw [List.getElem?_eq_getElem hiel] at hτe; exact Option.some.inj hτe
      have htake : els.take i3.val = els.take i.val ++ [τ] := by
        rw [hi3', List.take_succ_eq_append_getElem hiel, hτe']
      refine spec_bind (pending_place_spec hτ) ?_
      rintro o ⟨ho1, ho2⟩
      cases τ with
      | ready v =>
        rw [ho1 v rfl]
        simp only [hi3, bind_ok, spec_ok]
        have he : pendingPlaces (els.take i3.val) = pendingPlaces (els.take i.val) := by
          rw [htake, pendingPlaces_snoc]; simp [pendingPlace]
        exact ⟨⟨ps1, n, by omega, M, K, he ▸ hel1, he ▸ hin⟩, by omega⟩
      | pending e Ψ =>
        obtain ⟨q, rfl, hq⟩ := ho2 e Ψ rfl
        have he : ∀ ρ, ρ ∈ pendingPlaces (els.take i3.val) ↔
            ρ ∈ pendingPlaces (els.take i.val) ∨ ρ = ⟨Ψ, e⟩ := fun ρ => by
          rw [htake, pendingPlaces_snoc]; simp [pendingPlace]
        simp only
        refine spec_bind (late_add_spec A1 hc hfit hq (hg e Ψ (List.mem_of_getElem? hτe)) hel1) ?_
        rintro ⟨r, W2, el2, ⟨⟩⟩ hr
        simp only [uncurry]
        cases r with
        | Err h =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact hr.err.after M
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hi3, spec_ok]
          obtain ⟨ps2, m, M2, K2, hel2, hl⟩ := hr
          refine ⟨⟨ps2, _, by omega, M.trans M2, K2, hel2.trans.congr he, fun ρ hρ => ?_⟩,
            by omega⟩
          rcases (he ρ).mp hρ with h | rfl
          · exact (hin ρ h).move M2
          · exact hl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : els.length ≤ i.val := by
        have : ¬ i.val < s.items.val.length := by simpa using hlt
        omega
      rw [List.take_of_length_le hge] at hel1 hin
      exact ⟨ps1, n, M, K, hel1, hin⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, Added.none hel (by simp [pendingPlaces]),
      by simp [pendingPlaces]⟩

/-! ## The operand of a projection that may still change -/

/-- `World::late_operand` finds the operand `op` of the projection of the label `l` at `π`, with its
set of outcomes `r`. -/
def LateOp (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World)
    (R : Place → ARec) (π : Place) (op : eval.outcome.Place) (l : Usize) (r : eval.query.table.Rep) :
    Prop :=
  w.cut ∧ ∃ e ln ds ty, π.expr = .project e ln ds ty ∧ PlaceRep nodes heap op ⟨π.frame, e⟩ ∧
    NatRep l ln ∧ RepRep nodes heap r (R ⟨π.frame, e⟩).rep ∧
    (R ⟨π.frame, e⟩).rep.isTop = true ∧ Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩)

/-- **`World::late_operand`**: the operand of a projection in the accepting world, when it may be
present. -/
theorem late_operand_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps) :
    WorldStorage.directOperand W pi ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2 heap fun o _ => match o with
        | none => w.cut → ∀ e l ds ty, π.expr = .project e l ds ty →
            (R ⟨π.frame, e⟩).rep.isTop = false ∧ Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩)
        | some (op, l, t) => LateOp nodes heap w R π op l t ⦄ := by
  have H := hS.fam.ranked
  have hN := A.known.core.nodesEq
  rw [Lemma.Link.WorldStorage.operand_eq]
  rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
  by_cases hc : w.cut
  swap
  · have hk : W.kind = .Widening := by
      cases h : W.kind with
      | Widening => rfl
      | Accepting => exact absurd (A.known.core.kind.mp h) hc
    simp only [hk, decide_true, ↓reduceIte, spec_ok]
    exact A.ok fun h => absurd h hc
  have hk : W.kind ≠ .Widening := fun h => by
    rw [A.known.core.kind.mpr hc] at h; cases h
  simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Φ, x⟩ := π
  rcases project_node A.rep.2 with ⟨e, l, a, b, E0, ln, ds, ty, hnode, rfl, he, hl⟩ | ⟨n, hn, hG, hx⟩
  swap
  · rw [s1_node_index W.ctx pi n (hN ▸ hn), bind_ok]
    have hdone : (ok (core.result.Result.Ok none, W) : Result (core.result.Result (Option
        (eval.outcome.Place × Std.Usize × eval.query.table.Rep)) eval.query.table.Halt ×
        eval.query.world.World)) ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2 heap fun o _ => match o with
        | none => w.cut → ∀ e l ds ty, x = .project e l ds ty →
            (R ⟨Φ, e⟩).rep.isTop = false ∧ Late.ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩)
        | some (op, l, t) => LateOp nodes heap w R ⟨Φ, x⟩ op l t ⦄ := by
      rw [spec_ok]
      exact A.ok fun _ e l ds ty h => absurd h (hx _ _ _ _)
    cases n <;> first | exact hdone | exact absurd rfl (hG _ _ _ _)
  rw [s1_node_index W.ctx pi _ (hN ▸ hnode), bind_ok]
  dsimp only
  have hop : PlaceRep nodes heap { pi with expr := e } ⟨Φ, E0⟩ := ⟨A.rep.1, he⟩
  refine spec_bind (rep_spec A hop (below_project H A.good)) ?_
  rintro ⟨r1, W1⟩ hr1
  simp only [uncurry]
  cases r1 with
  | Err h =>
    simp only [spec_ok]
    exact hr1.err
  | Ok t =>
  obtain ⟨ps1, n, M, K, hrep, hrec⟩ := hr1
  dsimp only at M K hrep hrec
  refine spec_bind (rep_is_top_spec hrep) ?_
  intro b hbt
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨ps1, n, M, K, fun _ e' l' ds' ty' h => ?_⟩
    cases h
    refine ⟨?_, hrec⟩
    cases e : (R ⟨Φ, E0⟩).rep with
    | top P => cases hbt.mpr ⟨P, e⟩
    | _ => rfl
  | true =>
    obtain ⟨P, hP⟩ := hbt.mp rfl
    simp only [↓reduceIte, spec_ok]
    exact ⟨ps1, n, M, K, hc, E0, ln, ds, ty, rfl, hop, hl, hrep, by rw [hP]; rfl, hrec⟩

/-! ## The list of an unknown element, and the list picked from -/

/-- The places of the first part of `lateSrc`. -/
def lateElemSrc (R : Place → ARec) (π : Place) : List Place :=
  match elemList? π with
  | some lp => pendingPlaces (R lp).elems
  | none => []

/-- The places of the second part of `lateSrc`. -/
def latePickSrc (R : Place → ARec) (π : Place) : List Place :=
  match π.expr.picksFrom? with
  | some l => if (R ⟨π.frame, l⟩).rep.isTop then pendingPlaces (R ⟨π.frame, l⟩).elems else []
  | none => []

/-- The places of the third part of `lateSrc`. -/
noncomputable def lateMemberSrc (w : Late.World) (R : Place → ARec) (π : Place) : List Place :=
  match π.expr with
  | .project e l _ _ =>
    if (R ⟨π.frame, e⟩).rep.isTop then
      ((R ⟨π.frame, e⟩).rep.parts.insts.filter fun j => decide (j.path = rowPath)).filterMap
        (memberPlace? w l)
    else []
  | _ => []

theorem lateSrc_parts : lateSrc w R π = lateElemSrc R π ++ latePickSrc R π ++ lateMemberSrc w R π :=
  rfl

/-- What a part of `World::late_elements` gives: the elements that the round before found of the
places `L`, and that these are read late. -/
def LateAdded (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Nat) (π : Place) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (T0 : Thunk → Prop) (F : Place → Prop) (L : List Place)
    (r : core.result.Result Unit eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Unit) : Prop :=
  Post nodes c w R E id π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
    Added nodes (lateRec E) r.2.2.1 ps' r.2.2.2.1 T0 F (· ∈ L) ∧ ∀ ρ ∈ L, InLater r.2.1 ps' ρ

theorem LateAdded.nil (A : At nodes c w R E id.val π pi W heap ps)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) {L : List Place} (hL : L = []) :
    LateAdded nodes c w R E id.val π W heap ps T0 F L (.Ok (), W, heap, el, ()) := by
  subst hL
  exact A.ok ⟨Added.none hel (by simp), by simp⟩

/-- **`World::late_of_element`**: the elements of the pending elements of the list of an unknown
element. -/
theorem late_of_element_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hc : w.cut) (hfit : Fit heap 1024)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.late_of_element Lemma_irEvalQueryWorldRecordBuffer directIds
      W heap pi el () ⦃ r => r.2.2.1 = heap ∧
      LateAdded nodes c w R E id.val π W heap ps T0 F (lateElemSrc R π) r ⦄ := by
  have hbig := usize_big
  have hw := A.known.wf
  have hN := A.known.core.nodesEq
  have H := hS.fam.ranked
  have hp := A.rep
  have hgood := A.good
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.World.late_of_element
  refine spec_bind (is_element_spec hN hw hp) ?_
  intro b hbi
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hne : ¬ (⟨Φ, x⟩ : Place).IsElement := fun h' => by cases hbi.mpr h'
    have hnone : elemList? ⟨Φ, x⟩ = none := by
      cases e : elemList? ⟨Φ, x⟩ with
      | none => rfl
      | some lp => exact absurd (Lemma.Ir.RecordJoin.elemList?_isElement e) hne
    exact ⟨trivial, .nil A hel (by simp [lateElemSrc, hnone])⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨k, hk, hpos⟩ := hbi.mp rfl
    dsimp only at hk hpos
    subst hk
    obtain ⟨u, hu, hku⟩ := exprRep_binder_node hp.2
    rw [s1_node_index W.ctx pi _ (hN ▸ hu), bind_ok]
    dsimp only
    have hkl : u.val < Φ.binders.length := by
      have := (List.getElem?_eq_some_iff.mp hpos).1
      simp only [Frame.positions, List.length_map] at this
      simp only [Frame.binders, List.length_map]
      rw [hku.1]; exact this
    obtain ⟨t, ht, τ, hτ, htτ⟩ := s1_frame_binder_some heap hw hp.1 u hkl
    rw [ht, bind_ok]
    dsimp only
    rw [hku.1] at hτ
    refine spec_bind (pending_place_spec htτ) ?_
    rintro o ⟨ho1, ho2⟩
    cases τ with
    | ready v =>
      rw [ho1 v rfl]
      simp only [spec_ok]
      exact ⟨trivial, .nil A hel (by simp [lateElemSrc, elemList_ready hτ])⟩
    | pending l Ψ =>
      obtain ⟨lp, rfl, hlp⟩ := ho2 l Ψ rfl
      dsimp only
      have hsome := elemList_of hpos hτ
      obtain ⟨op, hop⟩ : ∃ op, Φ.bound[k]? = some ((.pending l Ψ, 0), op) := by
        simp only [Frame.positions, Frame.binders, List.getElem?_map] at hpos hτ
        cases e : Φ.bound[k]? with
        | none => rw [e] at hpos; cases hpos
        | some y =>
          rw [e] at hpos hτ
          obtain ⟨⟨t, n⟩, x⟩ := y
          simp only [Option.map_some, Option.some.injEq] at hpos hτ
          subst hpos hτ
          exact ⟨x, rfl⟩
      simp only [WorldStorage.try_recall_eq,Std.bind_assoc]
      refine spec_bind (recall_spec A hlp (below_element H hgood hop)) ?_
      rintro ⟨r, W1⟩ hr1
      simp only [uncurry,bind_ok]
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact ⟨trivial, hr1.err⟩
      | Ok lr =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨ps1, n, M, K, hlr⟩ := hr1
        dsimp only at M K hlr
        obtain ⟨⟨-, ⟨ts, hts, htf⟩, -⟩, hrec, -⟩ := hlr
        refine spec_mono (late_pending_spec (A.next M K) hc hfit hts htf
          (fun e Ψ' h => have he := (hrec.elems _).mpr (Or.inl h)
            ⟨(H.elem (H.element hgood hop).1 he).1,
              (Late.within_element hop).trans (Late.within_elem H (H.element hgood hop).1 he)⟩)
          (hel.mono (heapExtends_refl heap) M.step.places)) ?_
        rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ ⟨hh, h2⟩
        dsimp only at hh h2
        subst hh
        have e : lateElemSrc R ⟨Φ, .binder k⟩ = pendingPlaces (R ⟨Ψ, l⟩).elems := by
          simp [lateElemSrc, hsome]
        rw [e]
        exact ⟨rfl, h2.after M⟩

/-- **`World::late_of_pick`**: the elements of the pending elements of a list that may be present which
the place picks from. -/
theorem late_of_pick_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hc : w.cut) (hfit : Fit heap 1024)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.late_of_pick Lemma_irEvalQueryWorldRecordBuffer directIds
      W heap pi el () ⦃ r => r.2.2.1 = heap ∧
      LateAdded nodes c w R E id.val π W heap ps T0 F (latePickSrc R π) r ⦄ := by
  have H := hS.fam.ranked
  have hp := A.rep
  have hgood := A.good
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.World.late_of_pick
  rw [s1_node_index W.ctx pi n (A.known.core.nodesEq ▸ hn), bind_ok]
  refine spec_bind hpk ?_
  intro o ho
  rcases ho with ⟨rfl, hnone⟩ | ⟨u, l, rfl, hsome, hl⟩
  · simp only [spec_ok]
    exact ⟨trivial, .nil A hel (by simp [latePickSrc, hnone])⟩
  dsimp only at hsome ⊢
  simp only [WorldStorage.try_recall_eq,Std.bind_assoc]
  refine spec_bind (recall_spec A (p := { pi with expr := u }) (ρ := ⟨Φ, l⟩) ⟨hp.1, hl⟩
    (below_operand H hgood (Or.inr (Or.inl hsome)))) ?_
  rintro ⟨r, W1⟩ hr1
  simp only [uncurry,bind_ok]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact ⟨trivial, hr1.err⟩
  | Ok lr =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, n, M, K, hlr⟩ := hr1
  dsimp only at M K hlr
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
    exact ⟨trivial, (LateAdded.nil (A.next M K) hel1 (by simp [latePickSrc, hsome, hnt])).after M⟩
  | true =>
    obtain ⟨P, hP⟩ := hbt.mp rfl
    have htop : (R ⟨Φ, l⟩).rep.isTop = true := by rw [hP]; rfl
    simp only [↓reduceIte]
    obtain ⟨⟨-, ⟨ts, hts, htf⟩, -⟩, hrec, -⟩ := hlr
    refine spec_mono (late_pending_spec (A.next M K) hc hfit hts htf
      (fun e Ψ' h => have he := (hrec.elems _).mpr (Or.inl h)
        have hl := (H.operand hgood (Or.inr (Or.inl hsome))).1
        ⟨(H.elem hl he).1, Late.Within.same.trans (Late.within_elem H hl he)⟩) hel1) ?_
    rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ ⟨hh, h2⟩
    dsimp only at hh h2
    subst hh
    have e : latePickSrc R ⟨Φ, x⟩ = pendingPlaces (R ⟨Φ, l⟩).elems := by
      simp [latePickSrc, hsome, htop]
    rw [e]
    exact ⟨rfl, h2.after M⟩

/-! ## The members read late -/

theorem memberPlace?_iff {l : Nat} {J : Instance} {ρ : Place} :
    memberPlace? w l J = some ρ ↔ ∃ D m, w.ctx.prog.definitions[J.definition]? = some D ∧
      D.member l = some m ∧ ρ = ⟨J.frame l, m.expr⟩ := by
  unfold memberPlace? memberOf?
  cases hD : w.ctx.prog.definitions[J.definition]? with
  | none => simp
  | some D => cases hm : D.member l <;> simp [hm, eq_comm]

/-- The path `rowPath`. -/
theorem row_path_spec (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 64) :
    eval.query.astep.row_path heap ⦃ r =>
      Grew nodes heap r.2 1 ∧ PathRep r.2 r.1.val rowPath ⦄ := by
  unfold eval.query.astep.row_path
  exact Apply.path_push_grew (Machine.gvInternAt_of A.exprs) A.known.wf (hfit.room (by omega))
    (p := 0#usize) (k := []) (s := .Position 0#usize) (g := .position 0) (.nil A.known.wf.1)
    (by simpa [SegRep] using WordRep.of_val 0#usize)

/-- The member `l` of the instance `J` is read late: `J` stands for the rows that a request may yet
give. -/
def LateMember (w : Late.World) (l : Nat) (J : Instance) (ρ : Place) : Prop :=
  J.path = rowPath ∧ memberPlace? w l J = some ρ

/-- **`World::late_of_member`**: the elements that the round before found of the member `l` of one
instance at `rowPath`. -/
theorem late_of_member_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hcut : w.cut) {j l row : Usize} {J : Instance} {ln : Nat} (hJ : InstanceRep nodes heap j.val J)
    (hl : NatRep l ln) (hrow : PathRep heap row.val rowPath)
    (hg : ∀ ρ, memberPlace? w ln J = some ρ → Near w c.ann π ρ)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.late_of_member Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer
      W heap j l row el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes (lateRec E) r.2.2.1 ps' r.2.2.2.1 T0 F (LateMember w ln J) ∧
        ∀ ρ, LateMember w ln J ρ → InLater r.2.1 ps' ρ ⦄ := by
  have hca := (A.env hS).agree
  have hcx := hS.ctx
  subst hcx
  unfold eval.query.world.World.late_of_member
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
  have hnone : (∀ ρ, ¬ LateMember w ln J ρ) →
      (ok (core.result.Result.Ok (), W, heap, el, ()) : Result (core.result.Result Unit
        eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.world.Elems × Unit)) ⦃ r =>
      Post nodes w.ctx w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        Added nodes (lateRec E) r.2.2.1 ps' r.2.2.2.1 T0 F (LateMember w ln J) ∧
        ∀ ρ, LateMember w ln J ρ → InLater r.2.1 ps' ρ ⦄ := by
    intro hm
    rw [spec_ok]
    exact A.ok ⟨hfit.mono (by omega), Added.none hel hm, fun ρ h => absurd h (hm ρ)⟩
  refine spec_bind (gv_instance_path hJ) ?_
  intro p hp
  have hiff : p = row ↔ J.path = rowPath := by
    constructor
    · rintro rfl; exact Lists.pathFun hp _ hrow
    · intro e; rw [e] at hp; exact UScalar.eq_of_val_eq (given_pathRep_inj A.known.wf hp hrow)
  by_cases hpr : p = row
  swap
  · simp only [bne_iff_ne, ne_eq, hpr, not_false_eq_true, ↓reduceIte]
    exact hnone fun ρ h => hpr (hiff.mpr h.1)
  have hpath := hiff.mp hpr
  simp only [bne_iff_ne, ne_eq, hpr, not_true_eq_false, ↓reduceIte]
  refine spec_bind (gv_instance_definition hJ) ?_
  intro d hd
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rw [hd.1, hl.1] at ho
  cases hD : w.ctx.prog.definitions[J.definition]? with
  | none =>
    rw [hD] at ho
    dsimp only at ho
    subst ho
    exact hnone fun ρ h => by simpa [memberPlace?, memberOf?, hD] using h.2
  | some D =>
  rw [hD] at ho
  dsimp only at ho
  cases hm : D.member ln with
  | none =>
    rw [hm] at ho
    dsimp only at ho
    subst ho
    exact hnone fun ρ h => by simpa [memberPlace?, memberOf?, hD, hm] using h.2
  | some m =>
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  have hmp : ∀ ρ, LateMember w ln J ρ ↔ ρ = ⟨J.frame ln, m.expr⟩ := fun ρ => by
    simp [LateMember, hpath, memberPlace?, memberOf?, hD, hm, eq_comm]
  have hN := A.known.core.nodesEq
  have frame := Machine.member_place_spec (Machine.gvInternAt_of A.exprs) A.known.wf
    (hfit.room (by omega)) A.known.core.small hJ hl (by rw [← hN]; exact hmr.2.2.2.1)
  unfold eval.cells.member_place at frame
  obtain ⟨⟨q,heap1⟩,call,hext,hcl,hwf1,hsm1,hq⟩ := spec_imp_exists frame
  simp only [Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc]
  obtain ⟨⟨i,h⟩,eq,hcall⟩ := Lemma.Link.s1_bind_ok_inv call
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at hcall
  obtain ⟨eqP,eqH⟩ := hcall
  subst q h
  simp only [eq,bind_ok,uncurry,eval.query.astep.lists.allocated]
  dsimp only at hext hcl hwf1 hsm1 hq
  obtain ⟨M1, A1⟩ := A.grow hext hwf1 hsm1
  have hfit1 : Fit heap1 64 := by unfold Fit at hfit ⊢; omega
  refine spec_bind (late_add_spec A1 hcut (hfit1.mono (by omega)) hq (hg _ ((hmp _).mpr rfl).2)
    (hel.mono hext (List.prefix_refl ps))) ?_
  rintro ⟨r1, W1, el1, ⟨⟩⟩ hr1
  simp only [uncurry, spec_ok]
  refine (hr1.after M1).mono fun _ ps' ⟨h1, h2⟩ => ⟨hfit1, h1.congr hmp, fun ρ h => ?_⟩
  rw [(hmp ρ).mp h]
  exact h2

theorem mem_lateMemberSrc {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (ht : (R ⟨Φ, e⟩).rep.isTop = true) (ρ : Place) :
    ρ ∈ lateMemberSrc w R ⟨Φ, .project e l ds ty⟩ ↔
      ∃ J ∈ (R ⟨Φ, e⟩).rep.parts.insts, LateMember w l J ρ := by
  simp only [lateMemberSrc, ht, ↓reduceIte, List.mem_filterMap, List.mem_filter, decide_eq_true_eq,
    LateMember, and_assoc]

/-- **`World::late_of_members`**: the elements that the round before found of the member of every
instance at `rowPath` that the operand of a projection may be, when it may be present. -/
theorem late_of_members_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hcut : w.cut) (hfit : Fit heap 0)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.late_of_members Lemma_irEvalQueryWorldProjectionBuffer (Lemma_irPlanTypingSlot _)
      W heap pi el () ⦃ r =>
      LateAdded nodes c w R E id.val π W heap ps T0 F (lateMemberSrc w R π) r ∧
        (∀ u, r.1 = .Ok u → Fit r.2.2.1 64) ⦄ := by
  unfold eval.query.world.World.late_of_members
  simp only [WorldStorage.direct_operand_call,Std.bind_assoc]
  refine spec_bind (late_operand_spec hS A) ?_
  rintro ⟨r, W1⟩ hr
  simp only [uncurry,bind_ok]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact ⟨hr.err, by simp⟩
  | Ok o =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, n, M, K, ho⟩ := hr
  dsimp only at M K ho
  have A1 := A.next M K
  have hel1 := hel.mono (heapExtends_refl heap) M.step.places
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨(LateAdded.nil A1 hel1 ?_).after M, fun _ _ => hfit.mono (by omega)⟩
    obtain ⟨Φ, x⟩ := π
    cases x <;> try rfl
    simp only [lateMemberSrc, (ho hcut _ _ _ _ rfl).1, Bool.false_eq_true, ↓reduceIte]
  | some t =>
  obtain ⟨op, l, orep⟩ := t
  obtain ⟨-, e, ln, ds, ty, hx, -, hl, hrep, htop, hrec⟩ := ho
  obtain ⟨Φ, x⟩ := π
  dsimp only at hx hrep htop hrec ⊢
  subst hx
  simp only [Lemma_irEvalQueryWorldProjectionBuffer.possible_row,Std.bind_assoc]
  refine spec_bind (row_path_spec A1 (hfit.mono (by omega))) ?_
  rintro ⟨row, heap1⟩ ⟨hg, hrow⟩
  dsimp only at hg hrow
  simp only [uncurry]
  obtain ⟨M2, A2⟩ := A1.grew hg
  have hfit1 : Fit heap1 64 := (hfit.grew hg).mono (by omega)
  simp only [uncurry,bind_ok,eval.query.astep.lists.allocated]
  refine spec_bind (insts_checked _ (WorldMono.repRep_mono hg.1 hrep) _ _ () trivial
    (QueryLists.direct_store _)) ?_
  rintro ⟨res,⟨⟩⟩ (⟨js,rfl,-,hjs,-⟩ | ⟨reason,-,bad⟩)
  case inr => contradiction
  simp only [uncurry,bind_ok]
  have hlen := hjs.length_eq
  unfold eval.query.world.World.late_of_members_loop
  have hloop := each_move_spec A2 hfit1 (items := js) (R' := lateRec E)
    (f := fun W h j el => eval.query.world.World.late_of_member Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalCellsFrameBuffer W h j l row el)
    (src := fun k ρ => ∃ J, (R ⟨Φ, e⟩).rep.parts.insts[k]? = some J ∧ LateMember w ln J ρ)
    (Q := fun k W' ps' => ∀ J, (R ⟨Φ, e⟩).rep.parts.insts[k]? = some J →
      ∀ ρ, LateMember w ln J ρ → InLater W' ps' ρ)
    (fun k _ _ _ _ _ _ _ M h J hJ ρ hρ => (h J hJ ρ hρ).move M) ?_
    (hel1.mono hg.1 (List.prefix_refl _))
  · refine spec_mono (show _ ⦃ _ ⦄ from hloop) ?_
    rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ hr2
    have hmem : ∀ ρ, ρ ∈ lateMemberSrc w R ⟨Φ, .project e ln ds ty⟩ ↔
        ∃ k < js.val.length, ∃ J, (R ⟨Φ, e⟩).rep.parts.insts[k]? = some J ∧
          LateMember w ln J ρ := fun ρ => by
      rw [mem_lateMemberSrc htop]
      constructor
      · rintro ⟨J, hJ, h⟩
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hJ
        exact ⟨k, by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1, J, hk, h⟩
      · rintro ⟨k, -, J, hk, h⟩
        exact ⟨J, List.mem_of_getElem? hk, h⟩
    refine ⟨(hr2.after (M.trans M2)).mono fun _ ps' ⟨_, h2, h3⟩ => ⟨h2.congr hmem, fun ρ hρ => ?_⟩, ?_⟩
    · obtain ⟨k, hk, J, hJ, h⟩ := (hmem ρ).mp hρ
      exact h3 k hk J hJ ρ h
    · rintro u rfl
      obtain ⟨_, _, _, _, h, -⟩ := hr2
      exact h
  · intro k j hj W2 heap2 ps2 n2 M3 K3 hfit2 el1 E1 F1 hel2
    obtain ⟨J, hJ, hJr⟩ := Lemma.Ir.forall₂_getElem? hjs hj
    refine spec_mono (late_of_member_spec hS (A2.next M3 K3) hcut
      (heapExtends_instance M3.step.heap hJr) hl (Lemma.Link.HeapSpec.pathRep_mono M3.step.heap hrow)
      (fun ρ hρ => by
        obtain ⟨D, m, hD, hm, rfl⟩ := memberPlace?_iff.mp hρ
        exact member_near hS.fam A.good ((hrec.insts J).mpr (List.mem_of_getElem? hJ)) hD hm) hel2)
      fun r h => h.mono ?_
    rintro _ ps' ⟨h1, h2, h3⟩
    refine ⟨h1, h2.congr fun ρ => by simp [hJ], fun J' hJ' => ?_⟩
    rw [hJ] at hJ'; cases hJ'
    exact h3

/-! ## `late_elements` -/

theorem mem_lateEls_iff {t : Thunk} :
    t ∈ lateEls w R E π ↔ w.cut ∧ ∃ p ∈ lateSrc w R π, t ∈ (lateRec E p).elems := by
  simp only [mem_lateEls, mem_lateRec]

/-- **`World::late_elements`**: the elements that the round before found of the places read late, every
one of which is then in `World::later`. -/
theorem late_elements_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 64)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes heap ps el T0 F) :
    eval.query.world.World.late_elements Lemma_irEvalQueryWorldProjectionBuffer (Lemma_irPlanTypingSlot _)
      W heap pi el () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' => Fit r.2.2.1 64 ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.1 (fun t => T0 t ∨ t ∈ lateEls w R E π) F ∧
        (w.cut → ∀ ρ ∈ lateSrc w R π, InLater r.2.1 ps' ρ) ⦄ := by
  unfold eval.query.world.World.late_elements
  rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
  by_cases hc : w.cut
  swap
  · have hk : W.kind = .Widening := by
      cases h : W.kind with
      | Widening => rfl
      | Accepting => exact absurd (A.known.core.kind.mp h) hc
    simp only [hk, decide_true, ↓reduceIte, spec_ok]
    exact A.ok ⟨hfit, ⟨hel.1.congr fun t => by simp [mem_lateEls_iff, hc], hel.2⟩,
      fun h => absurd h hc⟩
  have hk : W.kind ≠ .Widening := fun h => by
    rw [A.known.core.kind.mpr hc] at h; cases h
  simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine spec_bind (late_of_element_spec hS A hc (hfit.mono (by omega)) hel) ?_
  rintro ⟨r1, W1, heap1, el1, ⟨⟩⟩ ⟨hh, hr1⟩
  dsimp only at hh hr1
  subst hh
  simp only [uncurry]
  cases r1 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr1.err
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, n1, M1, K1, hel1, hin1⟩ := hr1
  dsimp only at M1 K1 hel1 hin1
  have A1 := A.next M1 K1
  refine spec_bind (late_of_pick_spec hS A1 hc (hfit.mono (by omega)) hel1) ?_
  rintro ⟨r2, W2, heap2, el2, ⟨⟩⟩ ⟨hh, hr2⟩
  dsimp only at hh hr2
  subst hh
  simp only [uncurry]
  cases r2 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr2.err.after M1
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps2, n2, M2, K2, hel2, hin2⟩ := hr2
  dsimp only at M2 K2 hel2 hin2
  have A2 := A1.next M2 K2
  have M12 := M1.trans M2
  refine spec_bind (world_room_spec K2.core) ?_
  intro r3 hr3
  cases r3 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    subst hr3
    rfl
  | Ok _ =>
  simp only [bind_ok]
  refine spec_mono (late_of_members_spec hS A2 hc hr3.1 hel2) ?_
  rintro ⟨r4, W4, heap4, el4, ⟨⟩⟩ ⟨hr4, hf4⟩
  dsimp only at hr4 hf4 ⊢
  cases r4 with
  | Err h => exact hr4.err.after M12
  | Ok u =>
  obtain ⟨ps4, n4, M4, K4, hel4, hin4⟩ := hr4
  dsimp only at M4 K4 hel4 hin4
  refine ⟨ps4, _, M12.trans M4, K4, hf4 u rfl, ?_, fun _ ρ hρ => ?_⟩
  · have h := hel4.trans.trans
    refine ⟨h.1.congr fun t => or_congr Iff.rfl ?_, h.2.congr fun σ => by simp [lateRec]⟩
    simp only [mem_lateEls_iff, hc, true_and, lateSrc_parts, List.mem_append, or_assoc]
  · simp only [lateSrc_parts, List.mem_append] at hρ
    rcases hρ with (h | h) | h
    · exact ((hin1 ρ h).move M2).move M4
    · exact (hin2 ρ h).move M4
    · exact hin4 ρ h

end Lemma.Link.WorldEnsure
