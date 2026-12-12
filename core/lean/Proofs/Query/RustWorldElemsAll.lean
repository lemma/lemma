module
public import Proofs.Query.RustWorldElemsFindAll
public import Proofs.Query.RustWorldElemsMember

/-! Part C9c of goal 5, run 2: **`elements`** (`world.rs`) composed of `add_list_elements`,
`pass_elements`, `member_elements`, `picked_elements`, `end_elements` and `find_elements`, against
`srcs` (QueryRecord.lean) without `fallbackSrc` (which `compute` adds itself).

Each part after the first starts in the world the one before left. The places a part finished stay
finished with the same record (`fin_stable`), so what a part reads of the map (`FinSrcOk`) is the
same in the map of the end. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## What a part reads of the map -/

/-- The places a part finishes (`Fin`) are all it reads of the map: with the same records there,
the same places and the same places added (`Src`), which it finishes. -/
structure FinSrcOk (Fin Src : (Place → ARec) → List Place) : Prop where
  congr : ∀ R R' : Place → ARec, (∀ σ ∈ Fin R, R' σ = R σ) → Fin R' = Fin R ∧ Src R' = Src R
  sub : ∀ R, ∀ σ ∈ Src R, σ ∈ Fin R

theorem finSrcOk_pass (π : Place) (rd : List Place) :
    FinSrcOk (fun _ => passSrc π rd) (fun _ => passSrc π rd) :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => h⟩

theorem finSrcOk_member (π : Place) (rd : List Place) :
    FinSrcOk (fun R => memberFin w R π rd) (fun R => memberSrc w R π rd) := by
  refine ⟨fun R R' h => ?_, fun R σ hσ => ?_⟩
  · rcases hk : projKind π.expr with _ | ⟨e, l⟩
    · simp [memberFin_of_none hk, memberSrc_of_none hk]
    · have he : R' ⟨π.frame, e⟩ = R ⟨π.frame, e⟩ := by
        apply h
        rw [memberFin_of_kind hk]
        exact List.mem_cons_self
      have hs : memberSrc w R' π rd = memberSrc w R π rd := by
        rw [memberSrc_of_kind hk, memberSrc_of_kind hk, he]
      rw [memberFin_of_kind hk, memberFin_of_kind hk, hs]
      exact ⟨rfl, rfl⟩
  · rcases hk : projKind π.expr with _ | ⟨e, l⟩
    · rw [memberSrc_of_none hk] at hσ
      simp at hσ
    · rw [memberFin_of_kind hk]
      exact List.mem_cons_of_mem _ hσ

theorem finSrcOk_picked (π : Place) :
    FinSrcOk (fun R => pickFin R π) (fun R => pickedSrc R π) := by
  refine ⟨fun R R' h => ?_, fun R σ hσ => ?_⟩
  · rcases hk : π.expr.picksFrom? with _ | l
    · simp [pickFin, pickedSrc, pickReads, hk]
    · have he : R' ⟨π.frame, l⟩ = R ⟨π.frame, l⟩ := by
        apply h
        simp [pickFin, hk]
      simp [pickFin, pickedSrc, pickReads, hk, he]
  · rcases hk : π.expr.picksFrom? with _ | l
    · simp [pickedSrc, pickReads, hk] at hσ
    · simp only [pickedSrc] at hσ
      simp [pickFin, hk, hσ]

theorem finSrcOk_end (π : Place) : FinSrcOk (fun R => endFin R π) (fun R => endSrc R π) := by
  refine ⟨fun R R' h => ?_, fun R σ hσ => ?_⟩
  · rcases hk : endKind π.expr with _ | ⟨l, first⟩
    · simp [endFin_of_none hk, endSrc_of_none hk]
    · have hf : endFin R π = ⟨π.frame, l⟩ :: endPends first (listsOf (R ⟨π.frame, l⟩).rep) := by
        simp [endFin, hk]
      have he : R' ⟨π.frame, l⟩ = R ⟨π.frame, l⟩ := h _ (by rw [hf]; exact List.mem_cons_self)
      have hp : ∀ ρ ∈ endPends first (listsOf (R ⟨π.frame, l⟩).rep), R' ρ = R ρ :=
        fun ρ hρ => h ρ (by rw [hf]; exact List.mem_cons_of_mem _ hρ)
      refine ⟨by simp [endFin, hk, he], ?_⟩
      rw [endSrc_of_kind hk, endSrc_of_kind hk, he]
      unfold endAdded
      exact List.filter_congr fun ρ hρ => by rw [hp ρ hρ]
  · rcases hk : endKind π.expr with _ | ⟨l, first⟩
    · rw [endSrc_of_none hk] at hσ
      simp at hσ
    · rw [endSrc_of_kind hk] at hσ
      simp only [endFin, hk]
      exact List.mem_cons_of_mem _ (List.mem_filter.mp hσ).1

theorem finSrcOk_find (π : Place) : FinSrcOk (fun R => findFin R π) (fun R => foundSrc R π) := by
  refine ⟨fun R R' h => ?_, fun R σ hσ => ?_⟩
  · rcases hk : findKind π.expr with _ | ⟨l, c⟩
    · simp [findFin, hk, foundSrc_of_none hk]
    · have hf : findFin R π = ⟨π.frame, l⟩ :: findFinL R π c (listsOf (R ⟨π.frame, l⟩).rep) := by
        simp [findFin, hk]
      have he : R' ⟨π.frame, l⟩ = R ⟨π.frame, l⟩ := h _ (by rw [hf]; exact List.mem_cons_self)
      have hL := findL_congr (R1 := R) (R2 := R') (π := π) (c := c)
        (vs := listsOf (R ⟨π.frame, l⟩).rep)
        fun σ hσ => h σ (by rw [hf]; exact List.mem_cons_of_mem _ hσ)
      refine ⟨?_, ?_⟩
      · simp only [findFin, hk, he, hL.1]
      · rw [foundSrc_of_kind hk, foundSrc_of_kind hk, he, hL.2]
  · rcases hk : findKind π.expr with _ | ⟨l, c⟩
    · rw [foundSrc_of_none hk] at hσ
      simp at hσ
    · rw [foundSrc_of_kind hk] at hσ
      simp only [findFin, hk]
      exact List.mem_cons_of_mem _ (findSrcL_sub hσ)

/-! ## The post of one part, then the next -/

/-- The same post with fewer places finished, the same places added (as members), a weaker `Er`,
a larger bound. -/
theorem elemsPost_congr {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {B B' : Nat} {Fin Src Fin' Src' : (Place → ARec) → List Place}
    {E0 : Thunk → Prop} {F0 : Place → Prop} {Er Er' : (Place → ARec) → Place → Prop}
    (hB : B ≤ B') (hFin : ∀ R σ, σ ∈ Fin' R → σ ∈ Fin R) (hSrc : ∀ R σ, σ ∈ Src R ↔ σ ∈ Src' R)
    (hEr : ∀ R σ, Er R σ → Er' R σ) {q}
    (h : ElemsPost nodes w wid T W0 heap0 ps0 B Fin Src E0 F0 Er q) :
    ElemsPost nodes w wid T W0 heap0 ps0 B' Fin' Src' E0 F0 Er' q := by
  obtain ⟨ps', hS, hl, hcs, hok, herr⟩ := h
  refine ⟨ps', hS, hl.trans hB, hcs, fun hq => ?_, fun e he => ?_⟩
  · obtain ⟨hF, hE, hP⟩ := hok hq
    refine ⟨fun σ hσ => ?_, thunksOf_iff hE fun t => ?_, placesOf_iff hP fun σ => ?_⟩
    · exact hF σ (hFin _ σ hσ)
    · simp only [hSrc]
    · simp only [hSrc]
  · obtain ⟨σ, h1, h2, h3⟩ := herr e he
    exact ⟨σ, h1, h2, hEr _ _ h3⟩

/-- **One part, then the post of the next from where the first left**: the places of both
finished, the records of both added. -/
theorem elemsPost_seq {T : List Key} {W0 W1 : eval.query.world.World} {heap0 heap1 : eval.heap.Heap}
    {ps0 ps1 : List Place} {B : Nat} {FinA SrcA FinB SrcB : (Place → ARec) → List Place}
    (oA : FinSrcOk FinA SrcA) {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hS1 : StpR nodes w wid T W0 heap0 ps0 W1 heap1 ps1) (hc1 : CellsSmall heap0 → CellsSmall heap1)
    (hfin : ∀ σ ∈ FinA (recOf nodes W1 heap1 ps1), ∃ a, FinRec nodes W1 heap1 ps1 σ a) {q}
    (hB : ElemsPost nodes w wid T W1 heap1 ps1 B FinB SrcB
      (fun t => E0 t ∨ ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), t ∈ (recOf nodes W1 heap1 ps1 ρ).elems)
      (fun σ => F0 σ ∨
        ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), σ ∈ (recOf nodes W1 heap1 ps1 ρ).families)
      (fun R σ => σ ∈ FinB R) q) :
    ElemsPost nodes w wid T W0 heap0 ps0 B (fun R => FinA R ++ FinB R) (fun R => SrcA R ++ SrcB R)
      E0 F0 (fun R σ => σ ∈ FinA R ++ FinB R) q := by
  obtain ⟨ps', hS, hl, hcs, hok, herr⟩ := hB
  obtain ⟨hfin2, heq⟩ := fin_stable hS1.1.rep hS (L := (· ∈ FinA (recOf nodes W1 heap1 ps1))) hfin
  obtain ⟨hFA, hSA⟩ := oA.congr (recOf nodes W1 heap1 ps1) (recOf nodes q.2.1 q.2.2.1 ps') heq
  have hsrc : ∀ ρ ∈ SrcA (recOf nodes W1 heap1 ps1),
      recOf nodes q.2.1 q.2.2.1 ps' ρ = recOf nodes W1 heap1 ps1 ρ :=
    fun ρ hρ => heq ρ (oA.sub _ ρ hρ)
  refine ⟨ps', hS1.trans hS, hl, fun x => hcs (hc1 x), fun hq => ?_, fun e he => ?_⟩
  · obtain ⟨hFB, hE, hF⟩ := hok hq
    refine ⟨fun σ hσ => ?_, thunksOf_iff hE fun t => ?_, placesOf_iff hF fun σ => ?_⟩
    · rcases List.mem_append.mp hσ with hσ | hσ
      · rw [hFA] at hσ
        exact hfin2 σ hσ
      · exact hFB σ hσ
    · dsimp only
      rw [hSA]
      constructor
      · rintro ((h | ⟨ρ, hρ, ht⟩) | ⟨ρ, hρ, ht⟩)
        · exact Or.inl h
        · exact Or.inr ⟨ρ, List.mem_append_left _ hρ, by rw [hsrc ρ hρ]; exact ht⟩
        · exact Or.inr ⟨ρ, List.mem_append_right _ hρ, ht⟩
      · rintro (h | ⟨ρ, hρ, ht⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_append.mp hρ with hρ | hρ
          · exact Or.inl (Or.inr ⟨ρ, hρ, by rw [← hsrc ρ hρ]; exact ht⟩)
          · exact Or.inr ⟨ρ, hρ, ht⟩
    · dsimp only
      rw [hSA]
      constructor
      · rintro ((h | ⟨ρ, hρ, ht⟩) | ⟨ρ, hρ, ht⟩)
        · exact Or.inl h
        · exact Or.inr ⟨ρ, List.mem_append_left _ hρ, by rw [hsrc ρ hρ]; exact ht⟩
        · exact Or.inr ⟨ρ, List.mem_append_right _ hρ, ht⟩
      · rintro (h | ⟨ρ, hρ, ht⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_append.mp hρ with hρ | hρ
          · exact Or.inl (Or.inr ⟨ρ, hρ, by rw [← hsrc ρ hρ]; exact ht⟩)
          · exact Or.inr ⟨ρ, hρ, ht⟩
  · obtain ⟨σ, h1, h2, h3⟩ := herr e he
    exact ⟨σ, h1, h2, List.mem_append_right _ h3⟩

/-- A part that ends in `Err` (or not): its post is the post of it and the parts after. -/
theorem elemsPost_first {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {BA B : Nat} {FinA SrcA FinB SrcB : (Place → ARec) → List Place}
    {E0 : Thunk → Prop} {F0 : Place → Prop} {q} (hBA : BA ≤ B) (e : eval.outcome.Place)
    (he : q.1 = .Err e)
    (h : ElemsPost nodes w wid T W0 heap0 ps0 BA FinA SrcA E0 F0 (fun R σ => σ ∈ FinA R) q) :
    ElemsPost nodes w wid T W0 heap0 ps0 B (fun R => FinA R ++ FinB R) (fun R => SrcA R ++ SrcB R)
      E0 F0 (fun R σ => σ ∈ FinA R ++ FinB R) q := by
  obtain ⟨ps', hS, hl, hcs, -, herr⟩ := h
  refine ⟨ps', hS, hl.trans hBA, hcs, fun hq => (by rw [he] at hq; cases hq), fun e he => ?_⟩
  obtain ⟨σ, h1, h2, h3⟩ := herr e he
  exact ⟨σ, h1, h2, List.mem_append_left _ h3⟩

/-! ## A part, then the rest -/

/-- The shape of `elements`: a part, then on `Ok` the rest, on `Err` the place. -/
def thenE (m : Result (core.result.Result Unit eval.outcome.Place × eval.query.world.World ×
      eval.heap.Heap × eval.query.world.Elems))
    (k : eval.query.world.World → eval.heap.Heap → eval.query.world.Elems →
      Result (core.result.Result Unit eval.outcome.Place × eval.query.world.World ×
        eval.heap.Heap × eval.query.world.Elems)) :
    Result (core.result.Result Unit eval.outcome.Place × eval.query.world.World ×
      eval.heap.Heap × eval.query.world.Elems) := do
  let (r, self1, heap2, el2) ← m
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ => k self1 heap2 el2
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.outcome.Place) residual
    ok (r1, self1, heap2, el2)

theorem elements_eq (W : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (rep : eval.query.table.Rep) (reads : eval.query.table.IdSet) (el : eval.query.world.Elems) :
    eval.query.world.World.elements W heap pi rep reads el = (do
      let (heap1, el1) ← eval.query.world.add_list_elements heap rep el
      (thenE (eval.query.world.World.pass_elements W heap1 pi reads el1) fun W2 heap2 el2 =>
        thenE (eval.query.world.World.member_elements W2 heap2 pi reads el2) fun W3 heap3 el3 =>
          thenE (eval.query.world.World.picked_elements W3 heap3 pi el3) fun W4 heap4 el4 =>
            thenE (eval.query.world.World.end_elements W4 heap4 pi el4) fun W5 heap5 el5 =>
              eval.query.world.World.find_elements W5 heap5 pi el5)) := by
  unfold eval.query.world.World.elements thenE
  rfl

/-- **A part, then the rest from where it left.** -/
theorem thenE_spec {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {BA B : Nat} {FinA SrcA FinB SrcB : (Place → ARec) → List Place}
    (oA : FinSrcOk FinA SrcA) {E0 : Thunk → Prop} {F0 : Place → Prop} {m} {k}
    (hm : m ⦃ ElemsPost nodes w wid T W0 heap0 ps0 BA FinA SrcA E0 F0 (fun R σ => σ ∈ FinA R) ⦄)
    (hBA : BA ≤ B)
    (hk : ∀ W1 heap1 ps1 el1, StpR nodes w wid T W0 heap0 ps0 W1 heap1 ps1 →
      load W1 heap1 ps1 ≤ BA → (CellsSmall heap0 → CellsSmall heap1) →
      ThunksOf nodes heap1 el1.elems (fun t => E0 t ∨
        ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), t ∈ (recOf nodes W1 heap1 ps1 ρ).elems) →
      PlacesOf ps1 el1.families (fun σ => F0 σ ∨
        ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), σ ∈ (recOf nodes W1 heap1 ps1 ρ).families) →
      k W1 heap1 el1 ⦃ ElemsPost nodes w wid T W1 heap1 ps1 B FinB SrcB
        (fun t => E0 t ∨
          ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), t ∈ (recOf nodes W1 heap1 ps1 ρ).elems)
        (fun σ => F0 σ ∨
          ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), σ ∈ (recOf nodes W1 heap1 ps1 ρ).families)
        (fun R σ => σ ∈ FinB R) ⦄) :
    thenE m k ⦃ ElemsPost nodes w wid T W0 heap0 ps0 B (fun R => FinA R ++ FinB R)
      (fun R => SrcA R ++ SrcB R) E0 F0 (fun R σ => σ ∈ FinA R ++ FinB R) ⦄ := by
  unfold thenE
  refine spec_bind hm ?_
  rintro ⟨r, W1, heap1, el1⟩ hq
  rcases r with v | e
  · obtain ⟨ps1, hS1, hl1, hc1, hok, -⟩ := hq
    obtain ⟨hfin, hE, hF⟩ := hok rfl
    simp only [Std.uncurry_apply_pair, branch_ok', bind_ok]
    exact spec_mono (hk W1 heap1 ps1 el1 hS1 hl1 hc1 hE hF)
      fun q hq => elemsPost_seq oA hS1 hc1 hfin hq
  · simp only [Std.uncurry_apply_pair, branch_err', bind_ok, from_residual_err', spec_ok]
    exact elemsPost_first hBA e rfl hq

/-- A step that finishes nothing first: the post from where it left is the post from the start. -/
theorem elemsPost_pre {T : List Key} {W0 W1 : eval.query.world.World} {heap0 heap1 : eval.heap.Heap}
    {ps0 ps1 : List Place} {B : Nat} {Fin Src : (Place → ARec) → List Place} {E0 : Thunk → Prop}
    {F0 : Place → Prop} {Er : (Place → ARec) → Place → Prop}
    (hS1 : StpR nodes w wid T W0 heap0 ps0 W1 heap1 ps1) (hc1 : CellsSmall heap0 → CellsSmall heap1)
    {q} (h : ElemsPost nodes w wid T W1 heap1 ps1 B Fin Src E0 F0 Er q) :
    ElemsPost nodes w wid T W0 heap0 ps0 B Fin Src E0 F0 Er q := by
  obtain ⟨ps', hS, hl, hcs, hok, herr⟩ := h
  exact ⟨ps', hS1.trans hS, hl, fun x => hcs (hc1 x), hok, herr⟩

/-! ## The bound -/

/-- The elements of the lists of a set: at most the cells times the cells they hold, so at most
the square of the load. -/
theorem elemsOfVals_listsOf_le {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {rep : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap rep A) :
    (elemsOfVals (listsOf A)).length ≤ load W heap ps * load W heap ps := by
  have hls : ∃ ls : List Nat, List.Forall₂ (fun i x => ValueRep nodes heap i x) ls (listsOf A) := by
    rcases rep with p | v | ⟨f, p⟩ <;> rcases A with q | r | ⟨g, q⟩ <;>
      first
      | exact hA.elim
      | (obtain ⟨-, ⟨ls, -, hl⟩, -⟩ := hA
         exact ⟨ls, hl⟩)
      | exact ⟨[], List.Forall₂.nil⟩
  obtain ⟨ls, hl⟩ := hls
  have hk : ∀ {ls : List Nat} {vs : List Value},
      List.Forall₂ (fun i x => ValueRep nodes heap i x) ls vs →
      (elemsOfVals vs).length ≤ vs.length * kidsSum heap heap.cells.val.length := by
    intro ls vs h
    induction h with
    | nil => simp [elemsOfVals]
    | cons hx _ ih =>
      rw [elemsOfVals_eq] at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := valEls_length_le_kids hx
      omega
  have h1 := hk hl
  have h2 := listsOf_length_le hA
  have h3 : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  have h4 : kidsSum heap heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  exact h1.trans (Nat.mul_le_mul (h2.trans h3) h4)

/-- The bound of `elements`: the elements of the lists added (four cells each), then four parts
that recall places one by one (`elsF`), then `find_elements` (`findF`). -/
def elemsF (g : Nat → Nat) (n : Nat) : Nat :=
  findF g (elsF g (elsF g (elsF g (elsF g (n + 4 * (n * n))))))

/-! ## `elements` -/

/-- The places `elements` finishes. -/
noncomputable def elemsFin (w : World) (R : Place → ARec) (π : Place) (rd : List Place) :
    List Place :=
  passSrc π rd ++ memberFin w R π rd ++ pickFin R π ++ endFin R π ++ findFin R π

/-- **`elements`** (`world.rs`): the elements of the lists of the rep added, then the elements and
families of the records of `srcs` without `fallbackSrc` (`passSrc`, `memberSrc`, `pickedSrc`,
`endSrc`, `foundSrc`), the places of `elemsFin` finished; on `Err`, one of these, not finished. -/
theorem elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    {reads : eval.query.table.IdSet} {rd : List Place} (hrd : PlacesOf ps reads (· ∈ rd))
    {rep : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap rep A)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * elemsF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.elements W heap p rep reads el ⦃ ElemsPost nodes w wid T W heap ps
      (elemsF g (load W heap ps)) (fun R => elemsFin w R π rd)
      (fun R => passSrc π rd ++ memberSrc w R π rd ++ pickedSrc R π ++ endSrc R π ++ foundSrc R π)
      (fun t => E0 t ∨ t ∈ elemsOfVals (listsOf A)) F0 (fun R σ => σ ∈ elemsFin w R π rd) ⦄ := by
  have hGe := grows_elsF hg
  have hGf := grows_findF hg
  set L0 := load W heap ps with hL0
  set b1 := elsF g (L0 + 4 * (L0 * L0)) with hb1
  set b2 := elsF g b1 with hb2
  set b3 := elsF g b2 with hb3
  set b4 := elsF g b3 with hb4
  set B := elemsF g L0 with hB
  have hB4 : findF g b4 = B := rfl
  have h01 : L0 + 4 * (L0 * L0) ≤ b1 := hGe.2 _
  have h12 : b1 ≤ b2 := hGe.2 _
  have h23 : b2 ≤ b3 := hGe.2 _
  have h34 : b3 ≤ b4 := hGe.2 _
  have h4B : b4 ≤ B := hGf.2 _
  have hN0 : (elemsOfVals (listsOf A)).length ≤ L0 * L0 := elemsOfVals_listsOf_le hA
  have hcl : heap.cells.val.length ≤ L0 := by rw [hL0]; unfold load; omega
  rw [elements_eq]
  have hks := keyedSum_le (listsOf A)
  refine spec_bind (add_list_elements_spec hw hA hE (by omega)) ?_
  rintro ⟨heap1, el1⟩ ⟨hGrew, hG, hfam, hE1⟩
  simp only at hGrew hG hfam hE1
  obtain ⟨hS1, hl1⟩ := stpR_heap h hG
  have hl1' : load W heap1 ps ≤ L0 + 4 * (L0 * L0) := by omega
  have hw1 : WfHeap nodes heap1 := hS1.1.wf
  have hp1 := heapExtends_place hS1.1.ext hp
  have hF1 : PlacesOf ps el1.families F0 := hfam ▸ hF
  have hcs1 : CellsSmall heap1 := hGrew.2.2.2 hcs
  have hN : W.ctx.program.exprs.nodes.val = nodes := hc.nodes.symm
  refine spec_mono (P₀ := ElemsPost nodes w wid T W heap1 ps B
    (fun R => passSrc π rd ++ (memberFin w R π rd ++ (pickFin R π ++ (endFin R π ++ findFin R π))))
    (fun R => passSrc π rd ++ (memberSrc w R π rd ++ (pickedSrc R π ++ (endSrc R π ++
      foundSrc R π))))
    (fun t => E0 t ∨ t ∈ elemsOfVals (listsOf A)) F0
    (fun R σ => σ ∈ passSrc π rd ++ (memberFin w R π rd ++ (pickFin R π ++ (endFin R π ++
      findFin R π))))) ?_ fun q hq => elemsPost_congr (le_refl _)
      (fun R σ hσ => by simpa [elemsFin, or_assoc] using hσ)
      (fun R σ => by simp)
      (fun R σ hσ => by simpa [elemsFin, or_assoc] using hσ)
      (elemsPost_pre hS1 hGrew.2.2.2 hq)
  -- pass
  have hpa : elsF g (load W heap1 ps) ≤ b1 := hGe.1 hl1'
  refine thenE_spec (finSrcOk_pass π rd) (pass_elements_R hR hg hwe hN hw1 hS1.1.rep hp1 hrd hE1
    hF1 (by omega)) (by omega) ?_
  intro W2 heap2 ps2 el2 hS2 hl2 hc2 hE2 hF2
  have hc' : WCtx nodes W2.ctx w := hS2.1.ctx ▸ hc
  -- member
  have hme : elsF g (load W2 heap2 ps2) ≤ b2 := hGe.1 (hl2.trans hpa)
  refine thenE_spec (finSrcOk_member π rd) (member_elements_R hR hg hwe hc' hS2.1.wf hS2.1.rep
    (heapExtends_place hS2.1.ext hp1) (placesOf_mono hS2.1.pre hrd) hE2 hF2 (by omega))
    (by omega) ?_
  intro W3 heap3 ps3 el3 hS3 hl3 hc3 hE3 hF3
  have hc'' : WCtx nodes W3.ctx w := hS3.1.ctx ▸ hc'
  have hp3 := heapExtends_place hS3.1.ext (heapExtends_place hS2.1.ext hp1)
  -- picked
  have hpi : elsF g (load W3 heap3 ps3) ≤ b3 := hGe.1 (hl3.trans hme)
  refine thenE_spec (finSrcOk_picked π) (picked_elements_R hR hg hc''.nodes.symm hS3.1.wf
    hS3.1.rep hp3 hE3 hF3 (by omega)) (by omega) ?_
  intro W4 heap4 ps4 el4 hS4 hl4 hc4 hE4 hF4
  have hc4' : WCtx nodes W4.ctx w := hS4.1.ctx ▸ hc''
  have hp4 := heapExtends_place hS4.1.ext hp3
  -- end
  have hen : elsF g (load W4 heap4 ps4) ≤ b4 := hGe.1 (hl4.trans hpi)
  refine thenE_spec (finSrcOk_end π) (end_elements_R hR hg hc4'.nodes.symm hS4.1.wf
    hS4.1.rep hp4 hE4 hF4 (by omega)) (by omega) ?_
  intro W5 heap5 ps5 el5 hS5 hl5 hc5 hE5 hF5
  have hc5' : WCtx nodes W5.ctx w := hS5.1.ctx ▸ hc4'
  -- find
  have hfi : findF g (load W5 heap5 ps5) ≤ B := hB4 ▸ hGf.1 (hl5.trans hen)
  refine spec_mono (find_elements_R hR hg hwe hc5'.nodes.symm hS5.1.wf hS5.1.rep
    (hc5 (hc4 (hc3 (hc2 hcs1)))) (heapExtends_place hS5.1.ext hp4) hE5 hF5 (by omega))
    fun q hq => elemsPost_congr hfi (fun _ _ h => h) (fun _ _ => Iff.rfl) (fun _ _ h => h) hq

end Lemma.Link.QueryWorld
