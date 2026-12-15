module
public import Proofs.Query.RoomLedgerGiven
public import Proofs.Query.ElementsBuffers

/-! The room of `compute`, route B, layer 4 (rd-run-13): **the parts of `elements` in the ledger**,
part A: the post of a part in the ledger (`ElemsPostL`), a part then the rest (`thenE_L`), and
`pass_elements` (`pass_elements_L`), which interns no cell of its own: it reads the place table and
the frames (`flows` takes the heap by reference), recalls the places read that the place passes on
(`recall_L`, the renamer's cells) and adds sets (`Elems::add` takes no heap). The open run at `π`
is the last entry of the runs, `u` its cells so far; a part may add `D` more (`u' ≤ u + D`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## The post of a part in the ledger -/

/-- **What an element function of `compute` gives in the ledger**: `ElemsPost` with the world
ledger in place of the bound on the load, the open run at `π` grown from `u` cells by at most `D`,
and the heap small. -/
def ElemsPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs) (π : Place)
    (u D : Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (Fin Src : (Place → ARec) → List Place) (E0 : Thunk → Prop) (F0 : Place → Prop)
    (Er : (Place → ARec) → Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ u + D ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T (rs ++ [(π, u')]) q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () →
      (∀ σ ∈ Fin (recOf nodes q.2.1 q.2.2.1 ps'), ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => E0 t ∨
        ∃ ρ ∈ Src (recOf nodes q.2.1 q.2.2.1 ps'), t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => F0 σ ∨
        ∃ ρ ∈ Src (recOf nodes q.2.1 q.2.2.1 ps'), σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e →
      (∃ E F, ThunksOf nodes q.2.2.1 q.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      Er (recOf nodes q.2.1 q.2.2.1 ps') σ)

/-- The same post with fewer places finished, the same places added, a weaker `Er`, a larger
charge. -/
theorem elemsPostL_congr {T : List Key} {π : Place} {u D D' : Nat} {W0 : eval.query.world.World}
    {heap0 : eval.heap.Heap} {ps0 : List Place} {Fin Src Fin' Src' : (Place → ARec) → List Place}
    {E0 : Thunk → Prop} {F0 : Place → Prop} {Er Er' : (Place → ARec) → Place → Prop}
    (hD : D ≤ D') (hFin : ∀ R σ, σ ∈ Fin' R → σ ∈ Fin R) (hSrc : ∀ R σ, σ ∈ Src R ↔ σ ∈ Src' R)
    (hEr : ∀ R σ, Er R σ → Er' R σ) {q}
    (h : ElemsPostL nodes P A N U heapB w wid T rs π u D W0 heap0 ps0 Fin Src E0 F0 Er q) :
    ElemsPostL nodes P A N U heapB w wid T rs π u D' W0 heap0 ps0 Fin' Src' E0 F0 Er' q := by
  obtain ⟨hcs, ps', u', hu', hS, hl, hok, herr⟩ := h
  refine ⟨hcs, ps', u', by omega, hS, hl, fun hq => ?_, fun e he => ?_⟩
  · obtain ⟨hF, hE, hP⟩ := hok hq
    refine ⟨fun σ hσ => ?_, thunksOf_iff hE fun t => ?_, placesOf_iff hP fun σ => ?_⟩
    · exact hF σ (hFin _ σ hσ)
    · simp only [hSrc]
    · simp only [hSrc]
  · obtain ⟨buffers,σ, h1, h2, h3⟩ := herr e he
    exact ⟨buffers,σ, h1, h2, hEr _ _ h3⟩

/-- A step that finishes nothing and keeps the runs first: the post from where it left is the post
from the start. -/
theorem elemsPostL_pre {T : List Key} {π : Place} {u D : Nat} {W0 W1 : eval.query.world.World}
    {heap0 heap1 : eval.heap.Heap} {ps0 ps1 : List Place} {Fin Src : (Place → ARec) → List Place}
    {E0 : Thunk → Prop} {F0 : Place → Prop} {Er : (Place → ARec) → Place → Prop}
    (hS1 : ReadStep P A N nodes w wid T W0 heap0 ps0 W1 heap1 ps1) {q}
    (h : ElemsPostL nodes P A N U heapB w wid T rs π u D W1 heap1 ps1 Fin Src E0 F0 Er q) :
    ElemsPostL nodes P A N U heapB w wid T rs π u D W0 heap0 ps0 Fin Src E0 F0 Er q := by
  obtain ⟨hcs, ps', u', hu', hS, hl, hok, herr⟩ := h
  exact ⟨hcs, ps', u', hu', hS1.trans hS, hl, hok, herr⟩

/-- **One part, then the post of the next from where the first left** (`elemsPost_seq`). -/
theorem elemsPostL_seq {T : List Key} {π : Place} {u D : Nat} {W0 W1 : eval.query.world.World}
    {heap0 heap1 : eval.heap.Heap} {ps0 ps1 : List Place}
    {FinA SrcA FinB SrcB : (Place → ARec) → List Place}
    (oA : FinSrcOk FinA SrcA) {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hS1 : ReadStep P A N nodes w wid T W0 heap0 ps0 W1 heap1 ps1)
    (hfin : ∀ σ ∈ FinA (recOf nodes W1 heap1 ps1), ∃ a, FinRec nodes W1 heap1 ps1 σ a) {q}
    (hB : ElemsPostL nodes P A N U heapB w wid T rs π u D W1 heap1 ps1 FinB SrcB
      (fun t => E0 t ∨ ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), t ∈ (recOf nodes W1 heap1 ps1 ρ).elems)
      (fun σ => F0 σ ∨
        ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), σ ∈ (recOf nodes W1 heap1 ps1 ρ).families)
      (fun R σ => σ ∈ FinB R) q) :
    ElemsPostL nodes P A N U heapB w wid T rs π u D W0 heap0 ps0 (fun R => FinA R ++ FinB R)
      (fun R => SrcA R ++ SrcB R) E0 F0 (fun R σ => σ ∈ FinA R ++ FinB R) q := by
  obtain ⟨hcs, ps', u', hu', hS, hl, hok, herr⟩ := hB
  obtain ⟨hfin2, heq⟩ := fin_stable hS1.1.rep hS.toR (L := (· ∈ FinA (recOf nodes W1 heap1 ps1))) hfin
  obtain ⟨hFA, hSA⟩ := oA.congr (recOf nodes W1 heap1 ps1) (recOf nodes q.2.1 q.2.2.1 ps') heq
  have hsrc : ∀ ρ ∈ SrcA (recOf nodes W1 heap1 ps1),
      recOf nodes q.2.1 q.2.2.1 ps' ρ = recOf nodes W1 heap1 ps1 ρ :=
    fun ρ hρ => heq ρ (oA.sub _ ρ hρ)
  refine ⟨hcs, ps', u', hu', hS1.trans hS, hl, fun hq => ?_, fun e he => ?_⟩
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
  · obtain ⟨buffers,σ, h1, h2, h3⟩ := herr e he
    exact ⟨buffers,σ, h1, h2, List.mem_append_right _ h3⟩

theorem sizedPair {Dr T W heap ps E F} {el : RawElems} (hf : UnivFits P A N U Dr heapB)
    (h : WL nodes P A N U heapB w wid T rs W heap ps) (wf : WfHeap nodes heap)
    (he : ThunksOf nodes heap el.elems E) (hfam : PlacesOf ps el.families F)
    (plan : P.queryRoom A N ≤ roomCap) : SizedPair el := by
  obtain ⟨cells,count⟩ := givenCounts hf h wf plan
  obtain ⟨xs,rep,bound,-⟩ := hfam
  exact ⟨⟨nodes,heap,E,he,cells⟩,ps,count,xs,rep,bound⟩

theorem ElemsPostL.sized {Dr T π u D W heap ps Fin Src E F Er q}
    (post : ElemsPostL nodes P A N U heapB w wid T rs π u D W heap ps Fin Src E F Er q)
    (hf : UnivFits P A N U Dr heapB) (plan : P.queryRoom A N ≤ roomCap) : SizedPair q.2.2.2 := by
  obtain ⟨-,out,v,-,step,h,ok,err⟩ := post
  cases eq : q.1 with
  | Ok x =>
    cases x
    exact sizedPair hf h step.wf (ok eq).2.1 (ok eq).2.2 plan
  | Err x =>
    obtain ⟨_,_,he,hfam⟩ := (err x eq).1
    exact sizedPair hf h step.wf he hfam plan

/-- **A part, then the rest from where it left, in the ledger** (`thenE_spec`): the first part
charges at most `DA`, the rest from any charge `u'` within it at most `DB`. -/
theorem thenE_L {T : List Key} {π : Place} {u DA DB : Nat} {W0 : eval.query.world.World}
    {heap0 : eval.heap.Heap} {ps0 : List Place} {FinA SrcA FinB SrcB : (Place → ARec) → List Place}
    {Dr p d el stage rest} (hf : UnivFits P A N U Dr heapB)
    (oA : FinSrcOk FinA SrcA) {E0 : Thunk → Prop} {F0 : Place → Prop} {m} {k}
    {history : eval.query.world.World → eval.heap.Heap → Prop}
    (hm : m ⦃ q => ElemsPostL nodes P A N U heapB w wid T rs π u DA W0 heap0 ps0 FinA SrcA E0 F0
      (fun R σ => σ ∈ FinA R) q ∧ history q.2.1 q.2.2.1 ∧
        ElemBudget P A N (fun C => ElemProducer C p d W0 heap0 el q stage) ⦄)
    (hk : ∀ W1 heap1 ps1 el1 u1, u1 ≤ u + DA → ReadStep P A N nodes w wid T W0 heap0 ps0 W1 heap1 ps1 →
      CellsSmall heap1 → WL nodes P A N U heapB w wid T (rs ++ [(π, u1)]) W1 heap1 ps1 →
      ThunksOf nodes heap1 el1.elems (fun t => E0 t ∨
        ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), t ∈ (recOf nodes W1 heap1 ps1 ρ).elems) →
      PlacesOf ps1 el1.families (fun σ => F0 σ ∨
        ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), σ ∈ (recOf nodes W1 heap1 ps1 ρ).families) →
      history W1 heap1 → k W1 heap1 el1 ⦃ q => ElemsPostL nodes P A N U heapB w wid T rs π u1 DB W1 heap1 ps1 FinB SrcB
        (fun t => E0 t ∨
          ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), t ∈ (recOf nodes W1 heap1 ps1 ρ).elems)
        (fun σ => F0 σ ∨
          ∃ ρ ∈ SrcA (recOf nodes W1 heap1 ps1), σ ∈ (recOf nodes W1 heap1 ps1 ρ).families)
        (fun R σ => σ ∈ FinB R) q ∧ history q.2.1 q.2.2.1 ∧
          ElemBudget P A N (fun C => ElemChain C SizedPair p d rest W1 heap1 el1 q) ⦄) :
    thenE m k ⦃ q => ElemsPostL nodes P A N U heapB w wid T rs π u (DA + DB) W0 heap0 ps0
      (fun R => FinA R ++ FinB R) (fun R => SrcA R ++ SrcB R) E0 F0
      (fun R σ => σ ∈ FinA R ++ FinB R) q ∧ history q.2.1 q.2.2.1 ∧
        ElemBudget P A N (fun C => ElemChain C SizedPair p d (stage :: rest) W0 heap0 el q) ⦄ := by
  unfold thenE
  refine spec_bind hm ?_
  rintro ⟨r, W1, heap1, el1⟩ ⟨hq,prior,work⟩
  have sized := hq.sized hf
  rcases r with v | e
  · cases v
    obtain ⟨hcs1, ps1, u1, hu1, hS1, hl1, hok, -⟩ := hq
    obtain ⟨hfin, hE, hF⟩ := hok rfl
    simp only [Std.uncurry_apply_pair, branch_ok', bind_ok]
    refine spec_mono (hk W1 heap1 ps1 el1 u1 hu1 hS1 hcs1 hl1 hE hF prior) fun q ⟨hq,hist,tail⟩ => ?_
    refine ⟨?_,hist,fun plan B fund => .next (work plan B fund) (sized plan) (tail plan B fund)⟩
    have h2 := elemsPostL_seq oA hS1 hfin hq
    exact elemsPostL_congr (by omega) (fun _ _ h => h) (fun _ _ => Iff.rfl) (fun _ _ h => h)
      (show ElemsPostL nodes P A N U heapB w wid T rs π u (DA + DB) W0 heap0 ps0 _ _ E0 F0 _ q from by
        obtain ⟨hcs, ps', u', hu', hS, hl, hok, herr⟩ := h2
        exact ⟨hcs, ps', u', by omega, hS, hl, hok, herr⟩)
  · simp only [Std.uncurry_apply_pair, branch_err', bind_ok, from_residual_err', spec_ok]
    obtain ⟨hcs, ps', u', hu', hS, hl, -, herr⟩ := hq
    refine ⟨?_,prior,fun plan B fund => .stop (work plan B fund) (sized plan)⟩
    refine ⟨hcs, ps', u', by omega, hS, hl, fun hq => (by simp at hq), fun e' he => ?_⟩
    obtain ⟨buffers,σ, h1, h2, h3⟩ := herr e' he
    exact ⟨buffers,σ, h1, h2, List.mem_append_left _ h3⟩

/-! ## `pass_elements` -/

/-- The invariant of the loop of `pass_elements` in the ledger after `k` ids (`PassInv` with the
world ledger, the runs `rs` kept, in place of the bound on the load). -/
def PassInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : PassCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  ReadStep P A N nodes w wid c.T c.W0 c.heap0 c.ps0 Wk hk ps ∧ k ≤ c.xs.length ∧ CellsSmall hk ∧
    WL nodes P A N U heapB w wid c.T rs Wk hk ps ∧
    ReadSlots nodes c.W0.ctx w wid c.T (PassAt c.ps0 c.xs c.π c.xs.length) c.ps0 ps ∧
    (∀ ρ, PassAt c.ps0 c.xs c.π k ρ → ∃ a, FinRec nodes Wk hk ps ρ a) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `pass_elements` in the ledger. -/
def PassPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : PassCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps', ReadStep P A N nodes w wid c.T c.W0 c.heap0 c.ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid c.T rs q.2.1 q.2.2.1 ps' ∧
    ReadSlots nodes c.W0.ctx w wid c.T (PassAt c.ps0 c.xs c.π c.xs.length) c.ps0 ps' ∧
    (q.1 = .Ok () →
      (∀ ρ, PassAt c.ps0 c.xs c.π c.xs.length ρ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ρ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨ ∃ ρ,
        PassAt c.ps0 c.xs c.π c.xs.length ρ ∧ t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨ ∃ ρ,
        PassAt c.ps0 c.xs c.π c.xs.length ρ ∧ σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e →
      (∃ E F, ThunksOf nodes q.2.2.1 q.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      PassAt c.ps0 c.xs c.π c.xs.length σ)

/-- The post of a turn of the loop of `pass_elements` in the ledger from `k` ids. -/
def PassTurnL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (c : PassCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => PassPostL nodes P A N U heapB w wid rs c y
  | .cont x' => (∃ ps, PassInvL nodes P A N U heapB w wid rs c ps x'.1 x'.2.1 x'.2.2.1
      x'.2.2.2.val) ∧ c.xs.length - x'.2.2.2.val < c.xs.length - k

/-- The invariant after `k` ids at a world after it, but the ledger. -/
theorem passInvL_stable {c : PassCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : PassInvL nodes P A N U heapB w wid rs c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : ReadStep P A N nodes w wid c.T Wk hk ps W' h' ps') :
    ReadStep P A N nodes w wid c.T c.W0 c.heap0 c.ps0 W' h' ps' ∧
    (∀ ρ, PassAt c.ps0 c.xs c.π k ρ → ∃ a, FinRec nodes W' h' ps' ρ a) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, -, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS.toR (L := PassAt c.ps0 c.xs c.π k) hFin
  refine ⟨hSk.trans hS, hFin', ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => t ∈ x.elems) hrec').symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => σ ∈ x.families) hrec').symm

theorem passTurnL_cont_of {c : PassCtx} {k : Nat} {W : eval.query.world.World}
    {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1)
    (hlt : k + 1 ≤ c.xs.length)
    (hi : ∃ ps, PassInvL nodes P A N U heapB w wid rs c ps W h e (k + 1)) :
    PassTurnL nodes P A N U heapB w wid rs c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, PassInvL nodes P A N U heapB w wid rs c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.xs.length - k'.val < c.xs.length - k
    omega

/-- A turn of the loop of `pass_elements` in the ledger. -/
theorem pass_body_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : PassCtx} (hN : c.W0.ctx.program.exprs.nodes.val = nodes) {pi : eval.outcome.Place}
    (hpi : PlaceRep nodes c.heap0 pi c.π) {reads : eval.query.table.IdSet}
    (hxs : IdSetRep reads c.xs) (hxl : ∀ x ∈ c.xs, x < c.ps0.length)
    (hU : ∀ ρ, PassAt c.ps0 c.xs c.π c.xs.length ρ → ρ ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : PassInvL nodes P A N U heapB w wid rs c ps Wk hk ek k.val) :
    eval.query.world.World.pass_elements_loop.body pi reads c.W0.ctx.program c.W0.ctx.annotations
      c.W0.ctx.tables c.W0.ctx.request Wk hk ek k ⦃
        PassTurnL nodes P A N U heapB w wid rs c k.val ⦄ := by
  have hSk := h.1
  have hkv := h.2.1
  have hcsk := h.2.2.1
  have hlk := h.2.2.2.1
  have hrk := hSk.1.rep
  have hwk := hSk.1.wf
  have hlen := idSetRep_length hxs
  unfold eval.query.world.World.pass_elements_loop.body
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.xs.length := by scalar_tac
    obtain ⟨u, hu⟩ : ∃ u, reads.items.val[k.val]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hux : u.val = c.xs[k.val] := by
      have := congrArg (·[k.val]?) hxs.1
      simp only [List.getElem?_map, hu, Option.map_some, List.getElem?_eq_getElem hkl,
        Option.some.injEq] at this
      exact this
    rw [vec_index_ok hu, bind_ok]
    obtain ⟨ρ, hρ0⟩ : ∃ ρ, c.ps0[c.xs[k.val]]? = some ρ :=
      ⟨_, List.getElem?_eq_getElem (hxl _ (List.getElem_mem hkl))⟩
    have hρ : ps[u.val]? = some ρ := by rw [hux]; exact getElem?_of_prefix hSk.1.pre hρ0
    step with placeTable_place_spec hrk.table hρ as ⟨rho, hrho, hrho2⟩
    have hpik : PlaceRep nodes hk pi c.π := heapExtends_place hSk.1.ext hpi
    have hctx : (⟨c.W0.ctx.program, c.W0.ctx.annotations, c.W0.ctx.tables, c.W0.ctx.request⟩ :
        eval.context.Ctx) = c.W0.ctx := rfl
    rw [hctx]
    step with flows_spec hwe hN hwk hpik hrho as ⟨b, hb⟩
    by_cases hfl : Place.Flows c.π ρ
    · have hbt : b = true := by rw [hb]; exact decide_eq_true hfl
      simp only [hbt, ↓reduceIte]
      have hmem : PassAt c.ps0 c.xs c.π c.xs.length ρ := by
        refine ⟨c.xs[k.val], ?_, hρ0, hfl⟩
        rw [List.take_length]
        exact List.getElem_mem hkl
      step with recall_slots_L E h64 hf hwe hwk hcsk hlk hrho (hU ρ hmem) hroom
        as ⟨r, W2, h2, hcs2, ps2, recalled, hS2, hm2, hl2, hok2, herr2, hfo2⟩
      have growth := h.2.2.2.2.1.trans (hSk.1.ctx ▸
        recalled.readSlots hmem hS2.ctx hS2.wf hl2.rep hl2.choose_spec.fams)
      have hS02 := hSk.trans hS2
      cases r with
      | Err e =>
        obtain ⟨rfl, hu2⟩ := herr2 _ rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨hcs2, ps2, hS02, hl2, growth, fun hc => by simp at hc, ?_⟩
        intro e' he'
        have he : e = e' := by simpa using he'
        subst he
        obtain ⟨-, -, els, fams⟩ := passInvL_stable h hS2
        exact ⟨⟨_,_,els,fams⟩,ρ, heapExtends_place hS2.1.ext hrho, hu2, hmem⟩
      | Ok val =>
        obtain ⟨a2, hra2, -, hF2⟩ := hok2 val rfl
        rw [branch_ok', bind_ok]
        obtain ⟨-, hFin2, hE2, hFm2⟩ := passInvL_stable h hS2
        have hR2 : recOf nodes W2 h2 ps2 ρ = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
        have hL2 := wl_load hl2 hS2.1.wf hf
        unfold wlR at hL2
        step with elems_add_spec hE2 hFm2 hra2 (by omega) (by omega) as ⟨el2, hE3, hF3⟩
        step as ⟨k', hk'⟩
        refine passTurnL_cont_of hk' hkl ⟨ps2, hS02, hkl, hcs2, hl2, growth, fun σ hσ => ?_, ?_, ?_⟩
        · rcases (passAt_succ hkl σ).mp hσ with hσ | ⟨hσ, -⟩
          · exact hFin2 σ hσ
          · rw [hρ0] at hσ
            cases hσ
            exact ⟨a2, hF2⟩
        · refine thunksOf_iff hE3 fun t => ?_
          rw [or_assoc]
          refine or_congr Iff.rfl ?_
          constructor
          · rintro (⟨σ, hσ, ht⟩ | ht)
            · exact ⟨σ, (passAt_succ hkl σ).mpr (Or.inl hσ), ht⟩
            · exact ⟨ρ, (passAt_succ hkl ρ).mpr (Or.inr ⟨hρ0, hfl⟩), by rw [hR2]; exact ht⟩
          · rintro ⟨σ, hσ, ht⟩
            rcases (passAt_succ hkl σ).mp hσ with hσ | ⟨hσ, -⟩
            · exact Or.inl ⟨σ, hσ, ht⟩
            · rw [hρ0] at hσ
              cases hσ
              rw [hR2] at ht
              exact Or.inr ht
        · refine placesOf_iff hF3 fun τ => ?_
          rw [or_assoc]
          refine or_congr Iff.rfl ?_
          constructor
          · rintro (⟨σ, hσ, ht⟩ | ht)
            · exact ⟨σ, (passAt_succ hkl σ).mpr (Or.inl hσ), ht⟩
            · exact ⟨ρ, (passAt_succ hkl ρ).mpr (Or.inr ⟨hρ0, hfl⟩), by rw [hR2]; exact ht⟩
          · rintro ⟨σ, hσ, ht⟩
            rcases (passAt_succ hkl σ).mp hσ with hσ | ⟨hσ, -⟩
            · exact Or.inl ⟨σ, hσ, ht⟩
            · rw [hρ0] at hσ
              cases hσ
              rw [hR2] at ht
              exact Or.inr ht
    · have hbf : b = false := by rw [hb]; exact decide_eq_false hfl
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      step as ⟨k', hk'⟩
      obtain ⟨hSk', hFin, hE, hF⟩ := passInvL_stable h (ReadStep.refl hwk hrk)
      have hiff : ∀ σ, PassAt c.ps0 c.xs c.π (k.val + 1) σ ↔ PassAt c.ps0 c.xs c.π k.val σ :=
        fun σ => by
          rw [passAt_succ hkl σ]
          constructor
          · rintro (hσ | ⟨hσ, hf⟩)
            · exact hσ
            · rw [hρ0] at hσ
              cases hσ
              exact absurd hf hfl
          · exact Or.inl
      refine passTurnL_cont_of hk' hkl ⟨ps, hSk, hkl, hcsk, hlk, h.2.2.2.2.1, fun σ hσ => hFin σ
        ((hiff σ).mp hσ), ?_, ?_⟩
      · exact thunksOf_iff hE fun t => or_congr Iff.rfl
          (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)
      · exact placesOf_iff hF fun τ => or_congr Iff.rfl
          (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)
  · simp only [spec_ok]
    have hke : k.val = c.xs.length := by scalar_tac
    obtain ⟨-, -, -, -, slots, hFin, hE, hF⟩ := h
    rw [hke] at hFin hE hF
    exact ⟨hcsk, ps, hSk, hlk, slots, fun _ => ⟨hFin, hE, hF⟩, fun e he => nomatch he⟩

/-- **The loop of `pass_elements` in the ledger.** -/
theorem pass_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {c : PassCtx} (hN : c.W0.ctx.program.exprs.nodes.val = nodes) {pi : eval.outcome.Place}
    (hpi : PlaceRep nodes c.heap0 pi c.π) {reads : eval.query.table.IdSet}
    (hxs : IdSetRep reads c.xs) (hxl : ∀ x ∈ c.xs, x < c.ps0.length)
    (hU : ∀ ρ, PassAt c.ps0 c.xs c.π c.xs.length ρ → ρ ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, PassInvL nodes P A N U heapB w wid rs c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) => eval.query.world.World.pass_elements_loop.body pi reads
      c.W0.ctx.program c.W0.ctx.annotations c.W0.ctx.tables c.W0.ctx.request s1 h1 e1 k1) x ⦃
      PassPostL nodes P A N U heapB w wid rs c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.xs.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, PassInvL nodes P A N U heapB w wid rs c ps q.1 q.2.1 q.2.2.1
      q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (pass_body_L E h64 hf hwe hN hpi hxs hxl hU hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-- **`pass_elements` in the ledger** (`pass_elements_R` without a bound on the load): the places
read that `π` passes on recalled and finished, the elements and families of their records added
(`passSrc`); on `Err`, one of these, not finished. The open run is kept (no cell of its own); the
places recalled are places of the universe. -/
theorem pass_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) {π0 : Place} {u : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π0, u)]) W heap ps) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) {reads : eval.query.table.IdSet} {rd : List Place}
    (hrd : PlacesOf ps reads (· ∈ rd)) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hU : ∀ σ ∈ passSrc π rd, σ ∈ U.places) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.pass_elements W heap p reads el ⦃ q => ElemsPostL nodes P A N U heapB w wid
      T rs π0 u 0 W heap ps (fun _ => passSrc π rd) (fun _ => passSrc π rd) E0 F0
      (fun _ σ => σ ∈ passSrc π rd) q ∧
      ∀ out, WorldRep nodes q.2.2.1 q.2.1 w wid out T →
        ReadSlots nodes W.ctx w wid T (· ∈ passSrc π rd) ps out ⦄ := by
  obtain ⟨xs, hxs, hxl, hrdi⟩ := hrd
  have hiff := passAt_iff (π := π) (fun σ => hrdi σ)
  unfold eval.query.world.World.pass_elements eval.query.world.World.pass_elements_loop
  refine spec_mono (pass_loop_L (rs := rs ++ [(π0, u)])
    (c := ⟨T, W, heap, ps, 0, xs, π, E0, F0⟩) E h64 hf hwe hN hp hxs hxl
    (fun ρ hρ => hU ρ ((hiff ρ).mp hρ)) hroom (W, heap, el, 0#usize)
    ⟨ps, ReadStep.refl hw h.rep, Nat.zero_le _, hcs, h, ReadSlots.refl _ _ _ _ _ _ _, fun ρ hρ => ?_, ?_, ?_⟩) ?_
  · obtain ⟨x, hx, -⟩ := hρ
    simp at hx
  · refine thunksOf_iff hE fun t => ?_
    simp [PassAt]
  · refine placesOf_iff hF fun σ => ?_
    simp [PassAt]
  · rintro q ⟨hcs', ps', hS, hl, slots, hok, herr⟩
    refine ⟨?_,fun out rep => ?_⟩
    swap
    · obtain rfl := forall₂_placeRep_fun hS.1.rep.table.1 rep.table.1
      exact slots.map fun q atQ => (hiff q).mp atQ
    refine ⟨hcs', ps', u, by omega, hS, hl, fun hq1 => ?_, fun e he => ?_⟩
    · obtain ⟨hFin, hE', hF'⟩ := hok hq1
      refine ⟨fun σ hσ => hFin σ ((hiff σ).mpr hσ), thunksOf_iff hE' fun t => ?_,
        placesOf_iff hF' fun σ => ?_⟩
      · exact or_congr Iff.rfl (exists_congr fun ρ => and_congr (hiff ρ) Iff.rfl)
      · exact or_congr Iff.rfl (exists_congr fun ρ => and_congr (hiff ρ) Iff.rfl)
    · obtain ⟨buffers,σ, h1, h2, h3⟩ := herr e he
      exact ⟨buffers,σ, h1, h2, (hiff σ).mp h3⟩

end Lemma.Link.QueryWorld
