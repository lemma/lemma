module
public import Proofs.Query.QueryAStepEwTree
public import Proofs.Query.RustAStepGrow

/-! Cumulative accounting for unary searches with a possible initial scan.
Every visit can spend sixteen step cells and five witness cells. Only the
last visit can materialize the reads and result. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.HeapSpec

def unaryPaid (T extra i : Nat) := 21 * i + if T ≤ i then extra else 0

theorem unary_charge {L : LoopEnv} {ctx : eval.context.Ctx} {p : eval.outcome.Place}
    {extra Lim scan : Nat} {π : Place}
    (cost : L.Cost = 16 + extra) (ob : L.Ob = [])
    (one : ∀ fs q ws, Reach L.K fs → L.K fs = .branch q ws → ws.length ≤ 1)
    (room : L.heap0.cells.val.length + scan + L.T * (L.Cost + 5) ≤ Lim)
    (node : NodeOk L ctx p Lim)
    (zero : suppliedCost L.c π + shapeCost π = 0)
    (body : ∀ fs heap memo, Reach L.K fs → HeapExtends L.heap0 heap → WfHeap L.nodes heap →
      CellsSmall heap → heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      Lists.StepBody L.nodes L.c (nodeEntries L.fixedL fs) π
        (eval.steps.step ctx heap memo p 0#usize) heap)
    (heap1 : eval.heap.Heap) (ext : HeapExtends L.heap0 heap1)
    (len : heap1.cells.val.length ≤ L.heap0.cells.val.length + scan) :
    SearchCharge { L with heap0 := heap1 } ctx p (unaryPaid L.T extra) := by
  have bound (i : Nat) : unaryPaid L.T extra i ≤ uniformCharge L i := by
    have pos : 0 < L.T := tsize_pos ..
    unfold unaryPaid uniformCharge
    rw [cost, Nat.add_right_comm 16, Nat.mul_add i]
    split
    · have := Nat.le_mul_of_pos_left extra (show 0 < i by omega)
      omega
    · omega
  refine ⟨?_,fun i _ => bound i,?_⟩
  · intro i j h
    unfold unaryPaid
    split_ifs <;> omega
  intro fs heap memo s heap' hr hw hm hx small nd spent lt hs grow
  let i := rankR L.K [] L.D fs
  change i < L.T at lt
  change ∃ delta, Grow L.nodes L.Ob delta heap heap' ∧
    unaryPaid L.T extra i + delta + 5 ≤ unaryPaid L.T extra (i+1)
  by_cases last : L.T ≤ i+1
  · refine ⟨L.Cost,grow,?_⟩
    simp only [unaryPaid,ite_eq_right (Nat.not_le.mpr lt),ite_eq_left last]
    omega
  have hlim : heap.cells.val.length ≤ Lim := by
    change Grow L.nodes L.Ob (unaryPaid L.T extra i) heap1 heap at spent
    rw [ob,grow_nil] at spent
    have hb : unaryPaid L.T extra i ≤ L.T * (L.Cost + 5) :=
      (bound i).trans (Nat.mul_le_mul_right _ lt.le)
    omega
  have hx0 := heapExtends_trans ext hx
  obtain ⟨s',heap2,eq,_,_,_,_,kind⟩ := node fs heap memo hr hx0 hw small hlim hm nd
  rw [hs] at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  cases s with
  | Done rs o =>
    obtain ⟨rs',o',_,done⟩ := kind
    have leaf : (L.K fs).IsLeaf := by simp only [LoopEnv.K,kindOf,done,TNode.IsLeaf]
    exact (last (unary_leaf_last one (.nil []) hr (by simpa using leaf) L.D)).elim
  | Need q more =>
    have sound := (body fs heap memo hr hx0 hw small hlim hm nd).1 _ _ hs
    have le := sound.2.2.2.2
    refine ⟨16,grow_of_len sound.1 (by omega),?_⟩
    simp only [unaryPaid,ite_eq_right (Nat.not_le.mpr lt),ite_eq_right last]
    omega

def ewPaid (T n : Nat) := unaryPaid T (4 * (n + 1))

theorem ew_charge {L : LoopEnv} {ctx : eval.context.Ctx} {p : eval.outcome.Place}
    {n Lim scan : Nat} {π : Place}
    (cost : L.Cost = 16 + 4 * (n + 1)) (ob : L.Ob = [])
    (one : ∀ fs q ws, Reach L.K fs → L.K fs = .branch q ws → ws.length ≤ 1)
    (room : L.heap0.cells.val.length + scan + L.T * (L.Cost + 5) ≤ Lim)
    (node : NodeOk L ctx p Lim)
    (zero : suppliedCost L.c π + shapeCost π = 0)
    (body : ∀ fs heap memo, Reach L.K fs → HeapExtends L.heap0 heap → WfHeap L.nodes heap →
      CellsSmall heap → heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      Lists.StepBody L.nodes L.c (nodeEntries L.fixedL fs) π
        (eval.steps.step ctx heap memo p 0#usize) heap)
    (heap1 : eval.heap.Heap) (ext : HeapExtends L.heap0 heap1)
    (len : heap1.cells.val.length ≤ L.heap0.cells.val.length + scan) :
    SearchCharge { L with heap0 := heap1 } ctx p (ewPaid L.T n) :=
  unary_charge cost ob one room node zero body heap1 ext len

/-- A table that can change is processed without entering the search.
Behind the gate only the table and key expressions can supply records. -/
theorem lookup_given {w : World} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {gs : List Place} {R : Place → ARec}
    (exactR : ∀ q ∈ gs, ARec.Rep w q (R q)) (nd : gs.Nodup)
    (dem : ∀ q ∈ gs, Demands w ⟨Φ,.lookup t ks⟩ q)
    (gate : LookGate w gs R Φ t ks) : gs.length ≤ ks.length + 1 := by
  have closed : ¬ MayBePresent w ⟨Φ,t⟩ := by
    intro h
    have top := (rep_isTop (exactR _ gate.1)).mpr h
    rw [gate.2.1] at top
    cases top
  rw [show ks.length + 1 = (lookupPs Φ t ks).length by simp [lookupPs]]
  apply nd.length_le_of_subset
  intro q hq
  cases dem q hq with
  | unit u =>
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := u
    cases eq
  | read h =>
    cases h with
    | step hs _ mem => rwa [((lookup_astep_iff ..).mp hs).1] at mem
    | pick hx out present =>
      cases hx
      exact (closed ⟨_,out,present⟩).elim
    | listOf hb | body hb => cases hb
    | keyElem hk | keyPlace hk => rcases hk with h | h <;> cases h

def lookupBill (ks : List Expr) := 21 * (ks.length + 2) + 4 * (ks.length + 1)

/-- Keep the uniform temporary room of lookupMapPrem_of. Charge actual
growth only for visited nodes and one completed set of reads. -/
theorem lookup_charged {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ,.lookup t ks⟩)
    (good : GoodP w A ⟨Φ,.lookup t ks⟩)
    (dem : ∀ q ∈ gs, Demands w ⟨Φ,.lookup t ks⟩ q)
    (cells : heap.cells.val.length ≤ 2 ^ 55)
    (moreRoom : more.val.length + lookupBill ks ≤ Usize.max)
    (width : Usize.max = 2 ^ 64 - 1) (gate : LookGate w gs R Φ t ks) :
    let L := lookupEnv ctx heap w R gs Φ t ks
    MapPrem L (heap.cells.val.length + lookupHb L) {ctx,reps := rr,limit} place w A LL
      ctx.program.exprs.nodes.val heap gs R ⟨Φ,.lookup t ks⟩ more (lookupBill ks) L.T := by
  intro L
  have len := lookup_given E.hA E.hrr.1.2.1 dem gate
  have keys := lookup_keys_le E.H good
  have tree : L.TB = gs.length + 1 := lookupEnv_TB ..
  have cost : L.Cost = 16 + 4 * (ks.length + 1) := by change 4 * ks.length + 20 = _; omega
  have tmp : L.TB * (L.Cost + 5) ≤ (2^20 + 2) * (16 + 4 * (2^20 + 1) + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold lookupBill at moreRoom
  have room : LookupRoom L heap more rr gs := by
    refine ⟨by omega,by omega,by omega,fun x hx => ?_⟩
    obtain ⟨q,-,rep⟩ := QuerySearch.forall₂_mem_left E.hrr.2 hx
    have := repLen_le rep
    omega
  obtain ⟨H,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,_,r⟩ := lookupMapPrem_of E hp good room gate
  have visits : L.T ≤ L.TB := LoopEnv.T_le_TB H.wit
  have bound : L.T ≤ ks.length + 2 := by omega
  refine ⟨H,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,⟨by unfold lookupBill; omega,ewPaid L.T ks.length,?_,?_⟩,r⟩
  · have st : TS.SearchStep L.m ⟨Φ,.lookup t ks⟩ :=
      ⟨fun le => ⟨by simp,by simp⟩,fun h => by cases h⟩
    have env := node_env E.H E.hann (L := L) (ctx := ctx) rfl rfl rfl E.hC E.hWf (.of_representable E.hR) E.hδ
      (.of_wide room.cells) E.hA E.hg good st (fun _ _ => lookup_sideCost keys)
    refine ew_charge (L := L) (π := ⟨Φ,.lookup t ks⟩) (scan := 0) cost rfl H.wit
      (by rw [Nat.add_zero]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ visits) _)
      H.node rfl ?_ heap (heapExtends_refl _) le_rfl
    intro fs heap' memo hr ext hw hcs hlen hm nd
    obtain ⟨ready,side⟩ := env fs heap' memo hr ext hw hcs hlen hm nd
    exact stepAtAll ctx heap' w.ctx LL memo _ place _ ready (Lists.placeMono ext hp) trivial
      (fun q h => by cases h) (Or.inl (lookup_hasExpr good)) side
  · simp only [ewPaid,unaryPaid,lookupBill,le_refl,↓reduceIte]
    omega

end Lemma.Link.QueryAStep
