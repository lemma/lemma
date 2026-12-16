module
public import Proofs.Query.RenameTrace
public import Proofs.Query.RustWorldRulesRec
public import Proofs.Query.RoomLedgerIdPrefix
public import Proofs.Query.RoomLedgerPaths
public import Proofs.Query.RoomLedgerMatCanon

/-! The room of the world swaps: `World::swap_ids`,
`swap_places`, `swap_parts`, `swap_rep`, `materialize`, `recall` and `World::id` in the ledger form.
Each takes the ledger of the world (`WorldLedger`: `WorldRep` and `LedgerInv`), the static count of
its universes (`UnivFits`) and `S + 1 ≤ Usize.max`, and gives the ledger back, with the same runs
`rs` and objects `G` (these functions add no run and no hash-consed object: the renamer's cells are
counted by its memo, `Bren` a memo entry). Nothing composes numerically.

The renamer needs, at each `Renamer::cell` and `Renamer::place`, that the cells it renames reach
only cells whose keys are at most `Kq` long (`PathsLe`) and whose objects, with the pair of roots of
the swap, are in the universe of the memo (`RenCover`). These are facts of the objects of the
model, not of a heap (`ObjCover`, quantified over every well formed heap): the records that the
swaps rename (`RecCover`), the roots of the swaps (`Kq` long at most) and the final images of the
places of a record that `materialize` gives ids (`MatCover`) are premises, which the canonical
places give and the static bound counts. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-! ## The objects of the renamer -/

/-- **The cells a renamed cell reaches are in the universe of the memo**: every cell that the cell
`id` reaches stands for an object whose pair with the roots `Ra`, `Rb` of the swap is in
`U.memo`. -/
def RenCover (nodes : List ir.program.Node) (U : Univ) (heap : eval.heap.Heap) (Ra Rb : Key)
    (id : Nat) : Prop :=
  ∀ j, Reach heap id j → ∃ o, ObjRep nodes heap j o ∧ (s(Ra, Rb), o) ∈ U.memo

/-- **An object the swap of `Ra` and `Rb` may rename**: in every well formed heap, a cell that
stands for it reaches only cells in the universe of the memo (`RenCover`) whose keys are at most
`Kp` long (`PathsLe`). A fact of the object and of the universe, not of a heap. -/
def ObjCover (nodes : List ir.program.Node) (U : Univ) (Kp : Nat) (Ra Rb : Key) (x : SObj) : Prop :=
  ∀ heap i, WfHeap nodes heap → ObjRep nodes heap i x →
    RenCover nodes U heap Ra Rb i ∧ PathsLe heap i Kp

/-- The objects of the parts of a rep that a swap renames. -/
def AParts.objs (q : AParts) : List SObj :=
  q.lists.map .val ++ q.insts.map (fun I => .val (.inst I)) ++ q.other.map .val

/-- The objects of a rep that a swap renames (a rigid value is not renamed). -/
def ARep.objs : ARep → List SObj
  | .top p => AParts.objs p
  | .single _ => []
  | .plain _ p => AParts.objs p

/-- **A record the swap of `Ra` and `Rb` may rename**: every value, instance, thunk and frame of a
place of it is an object the swap may rename (`ObjCover`). -/
def RecCover (nodes : List ir.program.Node) (U : Univ) (Kp : Nat) (Ra Rb : Key) (a : ARec) :
    Prop :=
  (∀ x ∈ ARep.objs a.rep, ObjCover nodes U Kp Ra Rb x) ∧
  (∀ t ∈ a.elems, ObjCover nodes U Kp Ra Rb (.thunk t)) ∧
  (∀ π ∈ a.families ++ a.reads, ObjCover nodes U Kp Ra Rb (.frame π.frame))

/-! ## The relations grow with the heap -/

section Mono

variable {nodes : List ir.program.Node} {h h' : eval.heap.Heap}

theorem objRep_mono (he : HeapExtends h h') {i : Nat} {o : SObj} (hr : ObjRep nodes h i o) :
    ObjRep nodes h' i o := by
  cases o with
  | key k => exact heapExtends_path he hr
  | val v => exact heapExtends_value he hr
  | thunk t => exact heapExtends_thunk he hr
  | inst I => exact heapExtends_instance he hr
  | frame Φ => exact heapExtends_frame he hr
  | subj s => exact heapExtends_subject he hr
  | src s => exact heapExtends_source he hr
  | srcs ss => exact heapExtends_sources he hr

/-- The objects a heap holds only grow with it. -/
theorem ledger_held_mono (he : HeapExtends h h') (S : List SObj) :
    held nodes h S ≤ held nodes h' S := by
  unfold held
  refine List.countP_mono_left fun x _ hp => ?_
  simp only [decide_eq_true_eq] at hp ⊢
  obtain ⟨j, hj⟩ := hp
  exact ⟨j, objRep_mono he hj⟩

/-- **The held objects of the request not in `G` only grow** when the heap grows and `G` gains
objects no cell of the heap before held. -/
theorem held_reqOut_grow (he : HeapExtends h h') {U : Univ} {G os : List SObj}
    (hnew : ∀ o ∈ os, ∀ i, ¬ ObjRep nodes h i o) :
    held nodes h (reqOut U G) ≤ held nodes h' (reqOut U (G ++ os)) := by
  unfold held reqOut
  rw [List.countP_filter, List.countP_filter]
  refine List.countP_mono_left fun x _ hp => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  obtain ⟨⟨j, hj⟩, hx⟩ := hp
  refine ⟨⟨j, objRep_mono he hj⟩, ?_⟩
  simp only [List.mem_append, not_or]
  exact ⟨hx, fun ho => hnew x ho j hj⟩

theorem memoRel_mono (he : HeapExtends h h') {x : Nat × Nat × Nat} {o : Sym2 Key × SObj}
    (hr : MemoRel nodes h x o) : MemoRel nodes h' x o := by
  obtain ⟨hab, Ra, Rb, ha, hb, hp, hj⟩ := hr
  exact ⟨hab, Ra, Rb, heapExtends_path he ha, heapExtends_path he hb, hp, objRep_mono he hj⟩

theorem reachRel_mono (he : HeapExtends h h') {x : Nat × Nat × Nat} {R : Key}
    (hr : ReachRel h x R) : ReachRel h' x R :=
  ⟨heapExtends_path he hr.1, hr.2⟩

end Mono

/-! ## The keys of the memo -/

/-- The key of the memo of a swap and a cell stands for the pair of the roots and the object of
the cell. -/
theorem memoRel_key {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) {j : Nat} {o : SObj} (hj : ObjRep nodes heap j o) :
    MemoRel nodes heap (memoKey s j) (s(Ra, Rb), o) := by
  unfold memoKey
  split
  · rename_i hle
    exact ⟨hle, Ra, Rb, ha, hb, rfl, hj⟩
  · rename_i hle
    exact ⟨show s.b.val ≤ s.a.val by omega, Rb, Ra, hb, ha, Sym2.eq_swap, hj⟩

theorem memoKey_inj {s : eval.query.canon.Swap} {j j' : Nat} (h : memoKey s j = memoKey s j') :
    j = j' := by
  unfold memoKey at h
  split at h <;> simp_all

/-- A key of the memo is not the key of a cell the memo has not. -/
theorem memoKey_not_mem {r : eval.query.canon.Renamer} {s : eval.query.canon.Swap} {j : Nat}
    (hn : memoGet r s j = none) : memoKey s j ∉ tableKeys r.memo := by
  intro hm
  obtain ⟨e, he, hx⟩ := List.mem_map.mp hm
  apply keyGet_of_mem he
  unfold memoGet at hn
  rw [← hx] at hn
  exact hn

/-- **The memo and the cells it may add are at most the universe of the memo**: the keys it has and
those of the cells that the cell `id` reaches and the memo has not are distinct, and each stands for
an object of `U.memo`. -/
theorem memo_missing_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {r : eval.query.canon.Renamer} {U : Univ}
    (hm : ∀ x ∈ tableKeys r.memo, ∃ o ∈ U.memo, MemoRel nodes heap x o)
    (hnd : (tableKeys r.memo).Nodup) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) {id : Nat}
    (hcov : RenCover nodes U heap Ra Rb id) :
    r.memo.entries.val.length + missingR r s heap id ≤ U.memo.card := by
  let F := (List.range (id + 1)).filter
    fun j => decide (Reach heap id j) && (memoGet r s j).isNone
  have hF : ∀ j ∈ F, Reach heap id j ∧ memoGet r s j = none := by
    intro j hj
    simp only [F, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
      at hj
    exact hj.2
  have hl : (tableKeys r.memo ++ F.map (memoKey s)).length =
      r.memo.entries.val.length + missingR r s heap id := by
    simp [tableKeys, missingR, F]
  rw [← hl]
  refine length_le_card_rel (R := MemoRel nodes heap) ?_ ?_
    fun _ _ _ _ _ a b => memoRel_inj hw a b
  · refine List.nodup_append.mpr ⟨hnd, ?_, ?_⟩
    · exact (List.nodup_range.filter _).map_on fun _ _ _ _ h => memoKey_inj h
    · intro x hx y hy hxy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact memoKey_not_mem (hF j hj).2 (hxy ▸ hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hm x hx
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o, ho, hu⟩ := hcov j (hF j hj).1
      exact ⟨_, hu, memoRel_key ha hb ho⟩

/-! ## The world with its ledger -/

/-- **The swaps of a place undone on a record are renamings the ledger covers**: each swap
`ks[k]` has roots at most `Kp` long and the record it renames, the record with the swaps after it
undone, may be renamed by it (`RecCover`); the families and the reads of the record with every swap
undone, the places `materialize` gives ids, satisfy the caller's image predicate.
For a physical call this may be `Set.univ`. Its finite charge comes from the
actual canonical record before executing the lookup. -/
def MatCover (nodes : List ir.program.Node) (U : Univ) (Kp : Nat) (ks : List (Key × Key))
    (a0 : ARec) (images : Set Place := ↑U.places) : Prop :=
  (∀ k (hk : k < ks.length), ks[k].1.length ≤ Kp ∧ ks[k].2.length ≤ Kp ∧
    RecCover nodes U Kp ks[k].1 ks[k].2 (Ren.materialize (ks.drop (k + 1)) a0)) ∧
  ∀ π ∈ (Ren.materialize ks a0).families ++ (Ren.materialize ks a0).reads, π ∈ images

/-- The families of a finished record are reached from its canonical place. -/
def ReachableFamilies (w : World) (π : Place) (a : ARec) : Prop :=
  ∀ {A L}, QueryDepthW.TS.Hyp w A L → GoodP w A π → RoomCount.CntS.ReachRec w π a

/-- The record at one reverse turn. The remaining suffix has already been
undone on a finished canonical slot of the represented table. No intermediate
destination needs to be allocated in that table. -/
def InverseSource (w : World) (π : Place) (a : ARec) : Prop :=
  ∃ nodes heap W wid ps T, WorldRep nodes heap W w wid ps T ∧
    FamInv nodes w W heap ps ∧ MatOfC nodes w W heap ps π a

theorem inverseSource_finished {nodes heap W w wid ps T π a} {c : Usize}
    (rep : WorldRep nodes heap W w wid ps T) (fam : FamInv nodes w W heap ps)
    (slot : ps[c.val]? = some π) (canonical : W.canon.val[c.val]? = some (some c))
    (fin : FinRec nodes W heap ps π a) : InverseSource w π a :=
  ⟨nodes,heap,W,wid,ps,T,rep,fam,[],π,a,trivial,rfl,fin,rfl,c.val,c,slot,canonical,rfl⟩

/-- Prepending the next inverse keeps the very same finished slot. -/
theorem InverseSource.undo {w π a R S} (swap : SwapsOk w [(R,S)] π)
    (src : InverseSource w (rP (swapK R S) π) a) :
    InverseSource w π (Ren.materialize [(R,S)] a) := by
  obtain ⟨nodes,heap,W,wid,ps,T,rep,fam,ks,p,b,ok,eq,fin,rfl,slot⟩ := src
  exact ⟨nodes,heap,W,wid,ps,T,rep,fam,(R,S)::ks,p,b,⟨swap.1,swap.2.1,swap.2.2.1,ok⟩,
    eq,fin,rfl,slot⟩

theorem InverseSource.reach {w π a} (src : InverseSource w π a) : ReachableFamilies w π a := by
  obtain ⟨nodes,heap,W,wid,ps,T,rep,fam,ks,p,b,ok,rfl,fin,rfl,slot⟩ := src
  intro A L H good
  exact materialize_reach ks π ok (reachRec_finRec H rep fam
    (matCanon_of fam rep.table.2.1) _ (canonOf_good ks π ok good).1 b fin)

/-- **The decided places of a world are covered by the ledger**: every place
decided for another canonical place has swaps whose undoing on the finished record of the canonical
place the ledger covers (`MatCover`). A fact of the decisions and of the model, not of the records
of the table, so finishing the canonical place later keeps it. -/
def DecCover (nodes : List ir.program.Node) (U : Univ) (Kp : Nat) (w : World)
    (heap : eval.heap.Heap) (W : eval.query.world.World) (ps : List Place)
    (images : Set Place := ↑U.places) : Prop :=
  ∀ (i : Nat) (c : Usize), W.canon.val[i]? = some (some c) → c.val ≠ i →
    ∃ (v : alloc.vec.Vec eval.query.canon.Swap) (ks : List (Key × Key)) (π' : Place),
      W.swaps.val[i]? = some v ∧ SwapsRep heap v.val ks ∧ ps[c.val]? = some π' ∧
      ∀ a0, ARec.Rep w π' a0 → InverseSource w π' a0 → MatCover nodes U Kp ks a0 images

/-- **The ledger of a world of the model**: `WorldRep` and `LedgerInv` of one world, heap,
places and roots met, the decided places covered (`DecCover`), and the families of the finished
records as the Rust keeps them (`FamInv`). -/
structure WorldLedger (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heap1 : eval.heap.Heap) (heap : eval.heap.Heap)
    (W : eval.query.world.World) (w : World) (wid : Bool) (ps : List Place) (T : List Key)
    (rs : Runs) (G : List SObj) (eligible : Finset Place := U.places)
    (images : Set Place := ↑U.places) : Prop where
  rep : WorldRep nodes heap W w wid ps T
  ledger : LedgerInv nodes P A N {U with places := eligible} heap1 W heap ps T rs G
  mat : DecCover nodes (U.atMemo T) (Kq P A N) w heap W ps images
  fams : FamInv nodes w W heap ps

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {Dr : Place → Nat} {heap1 : eval.heap.Heap}

theorem Hcells_le_S : Hcells P A N ≤ S P A N := by unfold S; omega

theorem swapsRep_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {ss : List eval.query.canon.Swap} {ks : List (Key × Key)} (h : SwapsRep heap ss ks) :
    SwapsRep heap' ss ks :=
  h.imp fun _ _ hp => ⟨heapExtends_path he hp.1, heapExtends_path he hp.2⟩

/-- On one heap the swaps of the Rust stand for one list of pairs of keys. -/
theorem swapsRep_fun {heap : eval.heap.Heap} {ss : List eval.query.canon.Swap}
    {ks ks' : List (Key × Key)} (h : SwapsRep heap ss ks) (h' : SwapsRep heap ss ks') : ks = ks' :=
  forall₂_fun (fun _ _ _ hk hk' => Prod.ext (Lists.pathFun hk.1 _ hk'.1)
    (Lists.pathFun hk.2 _ hk'.2)) h h'

/-- `DecCover` is kept by a world that grows (`Grown`: no new decision, the swaps kept), a heap that
grows and more places. -/
theorem decCover_grown {images : Set Place} {Kp : Nat} {w : World} {heap heap' : eval.heap.Heap}
    {W W' : eval.query.world.World} {ps ps' : List Place} (h : DecCover nodes U Kp w heap W ps images)
    (he : HeapExtends heap heap') (hp : ps <+: ps') (hg : Grown W W') :
    DecCover nodes U Kp w heap' W' ps' images := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, -, hs, -, -, -, -, hc⟩ := hg
  intro i j hij hne
  obtain ⟨v, ks, π', hv, hks, hπ', hm⟩ := h i j (hc i j hij) hne
  exact ⟨v, ks, π', getElem?_of_prefix hs hv, swapsRep_mono he hks, getElem?_of_prefix hp hπ', hm⟩

theorem Hren_le_S : Hren P A N ≤ S P A N := by unfold S; omega

/-- The ledger with a grown heap and another renamer whose memo keeps its keys or adds keys of
objects of the universe, counted by the cells of the heap. -/
theorem ledger_renamer {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (he : HeapExtends heap heap')
    (r' : eval.query.canon.Renamer)
    (hc : heap'.cells.val.length ≤ heap1.cells.val.length + runCells rs +
      r'.memo.entries.val.length * Bren P A N + G.length + held nodes heap' (reqOut U G))
    (hm : ∀ x ∈ tableKeys r'.memo, ∃ o ∈ U.memoAt T, MemoRel nodes heap' x o)
    (hnd : (tableKeys r'.memo).Nodup) :
    LedgerInv nodes P A N U heap1 { W with renamer := r' } heap' ps T rs G :=
  { cells := hc, reqSub := hl.reqSub, obj := hl.obj, robj := hl.robj, objNodup := hl.objNodup,
    objHeld := fun o ho => by
      obtain ⟨i, hi⟩ := hl.objHeld o ho
      exact ⟨i, objRep_mono he hi⟩,
    runs := hl.runs, runCount := hl.runCount,
    memo := hm, memoNodup := hnd, places := hl.places,
    psNodup := hl.psNodup, roots := hl.roots,
    reached := fun x hx => by
      obtain ⟨R, hR, hr⟩ := hl.reached x hx
      exact ⟨R, hR, reachRel_mono he hr⟩,
    reachedNodup := hl.reachedNodup, reachedCard := hl.reachedCard }

/-- The cells after a call of the renamer, from those before: `Bren` per memo entry added. -/
theorem cells_after {c c' e e' F B base : Nat} (hc : c ≤ base + e * B)
    (hpost : c' + e * F ≤ c + e' * F) (hcc : c ≤ c') (hF : 1 ≤ F) (hFB : F ≤ B) :
    c' ≤ base + e' * B := by
  have hee : e ≤ e' := by
    by_contra hlt
    have := Nat.mul_le_mul_right F (show e' + 1 ≤ e by omega)
    rw [Nat.add_mul] at this
    omega
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  have h1 := Nat.mul_le_mul_left d hFB
  rw [Nat.add_mul] at hpost ⊢
  omega

/-- **`Renamer::cell` in the ledger**: the cell renamed by the swap; the ledger of the world with
the new renamer and heap. The room is `S + 1`: the memo with the cells it may add is at most its
universe (`memo_missing_le`), and each entry adds at most `Bren` cells. -/
theorem cell_ledger_step (hf : StaticFits P A N U Dr heap1)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {G : List SObj} (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hr : RenamerRep nodes heap W.renamer)
    (hcs : CellsSmall heap) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N) {id : Usize}
    (hs : Stands nodes heap id.val) (kids : KidsFit heap (id.val + 1) 2) (hKp : PathsLe heap id.val (Kq P A N))
    (hcov : RenCover nodes (U.atMemo T) heap Ra Rb id.val) (hroom : S P A N + 1 ≤ Usize.max) :
    eval.query.canon.Renamer.cell W.renamer heap s id ⦃ q =>
      RenameRun P A N W.renamer heap s id q.2.1 q.2.2 ∧
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ CellsSmall q.2.2 ∧
      RenamerRep nodes q.2.2 q.2.1 ∧ CellRenamed nodes q.2.2 (swapK Ra Rb) id.val q.1.val ∧
      LedgerInv nodes P A N U heap1 { W with renamer := q.2.1 } q.2.2 ps T rs G ⦄ := by
  have hcount := memo_missing_le (U := U.atMemo T) hw hl.memo hl.memoNodup ha hb hcov
  have hFB : Kq P A N + max Ra.length Rb.length + 1 ≤ Bren P A N := by unfold Bren; omega
  have hcb := ledger_cells_le hl hf hcount
  have hm1 := Nat.mul_le_mul_left (missingR W.renamer s heap id.val) hFB
  have hS1 := Hcells_le_S (P := P) (A := A) (N := N)
  have hS2 := Hren_le_S (P := P) (A := A) (N := N)
  have hU : (U.atMemo T).memo.card ≤ Hren P A N := hf.memo T
  refine spec_mono (cell_ledger_spec hw hwe hr ha hb hinc id hs kids hKp
    (by omega) (by omega)) ?_
  rintro ⟨x, r', h'⟩ ⟨⟨path,next,run⟩, he, hw', hr', -, hcr, hpost, -, hkeys, -, hcs'⟩
  dsimp only at he hw' hr' hcr hpost hkeys hcs' ⊢
  refine ⟨⟨nodes,Ra,Rb,Kq P A N + max Ra.length Rb.length + 1,path,next,hw,hcs,hs,
    ha,hb,by omega,hcount.trans hU,run⟩, he, hw', hcs' hcs, hr', hcr, ledger_renamer hl he r' ?_ ?_ hr'.1.1⟩
  · have hc := hl.cells
    have hcc := he.1.length_le
    have := ledger_held_mono (nodes := nodes) he (reqOut U G)
    have := cells_after (base := heap1.cells.val.length + runCells rs + G.length +
        held nodes heap (reqOut U G))
      (c := heap.cells.val.length) (e := W.renamer.memo.entries.val.length) (B := Bren P A N)
      (by omega) hpost hcc (by omega) hFB
    omega
  · intro y hy
    rcases hkeys y hy with hy | ⟨j, hj, rfl⟩
    · obtain ⟨o, ho, hro⟩ := hl.memo y hy
      exact ⟨o, ho, memoRel_mono he hro⟩
    · obtain ⟨o, ho, hu⟩ := hcov j hj
      exact ⟨_, hu, memoRel_mono he (memoRel_key ha hb ho)⟩

/-- **`Renamer::place` in the ledger**: the place renamed by the swap (`rP`); the ledger of the
world with the new renamer and heap. -/
theorem place_ledger_step (hf : StaticFits P A N U Dr heap1)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {G : List SObj} (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hr : RenamerRep nodes heap W.renamer)
    (hcs : CellsSmall heap) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) (kids : KidsFit heap (p.frame.val + 1) 2) (hKp : PathsLe heap p.frame.val (Kq P A N))
    (hcov : RenCover nodes (U.atMemo T) heap Ra Rb p.frame.val) (hroom : S P A N + 1 ≤ Usize.max) :
    eval.query.canon.Renamer.place W.renamer heap s p ⦃ q =>
      RenameRun P A N W.renamer heap s p.frame q.2.1 q.2.2 ∧
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ CellsSmall q.2.2 ∧
      RenamerRep nodes q.2.2 q.2.1 ∧ PlaceRep nodes q.2.2 q.1 (rP (swapK Ra Rb) π) ∧
      LedgerInv nodes P A N U heap1 { W with renamer := q.2.1 } q.2.2 ps T rs G ⦄ := by
  unfold eval.query.canon.Renamer.place
  have hs : Stands nodes heap p.frame.val := Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp.1⟩)))
  refine spec_bind (cell_ledger_step hf hl hw hwe hr hcs ha hb hinc hRa hRb hs kids hKp hcov
    hroom) ?_
  rintro ⟨i, r1, h1⟩ ⟨run,he, hw1, hcs1, hr1, hcr, hl1⟩
  exact (spec_ok _).mpr ⟨run,he, hw1, hcs1, hr1,
    ⟨renamed_frame hcr (heapExtends_frame he hp.1), hp.2⟩, hl1⟩

theorem two_le_S_sub : Hcells P A N + 2 ≤ S P A N := by unfold S; omega

/-- The state of the loop of `swap_ids` in the ledger after `i` ids. -/
def IdsLedger {α : Type} (K : IdKind nodes α) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heap1 : eval.heap.Heap) (W : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps : List Place) (T : List Key) (rs : Runs) (G : List SObj)
    (ts : List Nat) (xs : List α) (fk : Key → Key)
    (q : eval.query.canon.Renamer × eval.heap.Heap × eval.query.table.IdSet × Usize) : Prop :=
  q.2.2.2.val ≤ ts.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ CellsSmall q.2.1 ∧
    RenamerRep nodes q.2.1 q.1 ∧
    LedgerInv nodes P A N U heap1 { W with renamer := q.1 } q.2.1 ps T rs G ∧
    ∃ js, IdSetRep q.2.2.1 js ∧
      List.Forall₂ (K.rel q.2.1) js ((xs.take q.2.2.2.val).map (K.ren fk))

/-- **The loop of `swap_ids` in the ledger**. -/
theorem swap_ids_ledger_loop_spec {α : Type} (K : IdKind nodes α) (obj : α → SObj)
    (hobj : ∀ {h : eval.heap.Heap} {i : Nat} {x : α}, K.rel h i x → ObjRep nodes h i (obj x))
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heap1) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap0 : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {G : List SObj} (hw0 : WfHeap nodes heap0)
    (hl0 : LedgerInv nodes P A N U heap1 W heap0 ps T rs G) {s : eval.query.canon.Swap}
    {Ra Rb : Key} (ha : PathRep heap0 s.a.val Ra) (hb : PathRep heap0 s.b.val Rb)
    (hinc : Incomparable Ra Rb) (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N)
    {set : eval.query.table.IdSet} {ts : List Nat} {xs : List α} (hset : IdSetRep set ts)
    (hrel : List.Forall₂ (K.rel heap0) ts xs)
    (hcov : ∀ x ∈ xs, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb (obj x))
    (hroom : S P A N + 1 ≤ Usize.max)
    (r : eval.query.canon.Renamer) (heap : eval.heap.Heap) (out : eval.query.table.IdSet)
    (i : Usize)
    (hI : IdsLedger K P A N U heap1 W heap0 ps T rs G ts xs (swapK Ra Rb) (r, heap, out, i)) :
    eval.query.world.World.swap_ids_loop r heap s set out i ⦃ q =>
      IdMoves (RenameRun P A N) s set (r,heap,out,i) q ∧
      HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ CellsSmall q.2.1 ∧
      RenamerRep nodes q.2.1 q.1 ∧
      LedgerInv nodes P A N U heap1 { W with renamer := q.1 } q.2.1 ps T rs G ∧
      ∃ js, IdSetRep q.2.2 js ∧ List.Forall₂ (K.rel q.2.1) js (xs.map (K.ren (swapK Ra Rb))) ⦄ := by
  have hlen : set.items.val.length = ts.length := by rw [← hset.1, List.length_map]
  have hxl : xs.length = ts.length := hrel.length_eq.symm
  have hinv := swapK_invol hinc
  have hts0 : ts.length ≤ heap0.cells.val.length := nodup_length_le hset.2.1 (fun t ht => by
    obtain ⟨_, _, h1, h2, h3⟩ := forall₂_mem_left' hrel ht
    exact K.lt h3)
  have hc0 := ledger_cells hl0 hw0 hf
  have hS := two_le_S_sub (P := P) (A := A) (N := N)
  unfold eval.query.world.World.swap_ids_loop
  apply Lemma.Machine.history
    (measure := fun q : eval.query.canon.Renamer × eval.heap.Heap × eval.query.table.IdSet ×
      Usize => ts.length - q.2.2.2.val)
    (inv := IdsLedger K P A N U heap1 W heap0 ps T rs G ts xs (swapK Ra Rb))
  · rintro ⟨r, heap, out, i⟩ ⟨hi, hext, hw, hcs, hr, hl, js, hjs, hjf⟩
    dsimp only at hi hext hw hcs hr hl hjs hjf ⊢
    unfold eval.query.world.World.swap_ids_loop.body
    by_cases hlt : i < alloc.vec.Vec.len set.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < ts.length := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        omega
      obtain ⟨t, x, hts, hxs, htx⟩ := forall₂_getElem?_both hrel hlt'
      have hil : i.val < set.items.val.length := by omega
      have hu : set.items.val[i.val]? = some (set.items.val[i.val]) := List.getElem?_eq_getElem hil
      have hut : (set.items.val[i.val]).val = t := by
        have : ts[i.val]? = some (set.items.val[i.val]).val := by
          rw [← hset.1, List.getElem?_map, hu]; rfl
        rw [hts] at this
        exact (Option.some.inj this).symm
      rw [vec_index_ok hu, bind_ok]
      have hrt : K.rel heap (set.items.val[i.val]).val x := by rw [hut]; exact K.mono hext htx
      obtain ⟨hcv, hKp⟩ := hcov x (List.mem_of_getElem? hxs) heap _ hw (hobj hrt)
      refine spec_bind (with_call (cell_ledger_step (W := { W with renamer := r }) hf hl hw hwe hr hcs
        (heapExtends_path hext ha) (heapExtends_path hext hb) hinc hRa hRb (K.stands hrt) (kidsFit_of_small h64 hcs _) hKp hcv
        hroom)) ?_
      rintro ⟨j, r1, h1'⟩ ⟨cellCall,run, he1, hw1, hcs1, hr1, hcr, hl1⟩
      dsimp only at he1 hw1 hcs1 hr1 hcr hl1
      have hjrel : K.rel h1' j.val (K.ren (swapK Ra Rb) x) := K.renamed hcr (K.mono he1 hrt)
      have hjsl : js.length = i.val := by
        rw [hjf.length_eq, List.length_map, List.length_take]; omega
      have hnot : j.val ∉ js := by
        intro hm
        obtain ⟨m, y, hjm, hym, hry⟩ := forall₂_mem_left' hjf hm
        have hml : m < i.val := by
          have := (List.getElem?_eq_some_iff.mp hym).1
          simp at this; omega
        obtain ⟨t', x', hts', hxs', htx'⟩ := forall₂_getElem?_both hrel (show m < ts.length by omega)
        have hy : y = K.ren (swapK Ra Rb) x' := by
          rw [List.getElem?_map, List.getElem?_take_of_lt hml, hxs'] at hym
          exact (Option.some.inj hym).symm
        have e1 := K.func (K.mono he1 hry) hjrel
        rw [hy] at e1
        have e2 : x' = x := K.ren_inj hinv e1
        rw [e2] at htx'
        have e3 : t' = t := K.inj hw0 htx' htx
        rw [e3] at hts'
        have := (List.Nodup.getElem?_inj (show m < ts.length by omega) hset.2.1).mp
          (hts'.trans hts.symm)
        omega
      have hjroom : js.length + 2 ≤ Usize.max := by omega
      refine spec_bind (with_call (idSet_insert_spec hjs j hjroom)) ?_
      rintro ⟨b, out1⟩ ⟨insert, -, hout⟩
      simp only [hnot, ↓reduceIte] at hout
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [hi4, bind_ok]
      show (ok (cont (r1, h1', out1, i4)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      refine ⟨⟨_,j,b,hu,cellCall,run,insert⟩,⟨show i4.val ≤ ts.length by omega, heapExtends_trans hext he1, hw1, hcs1, hr1, hl1,
        js ++ [j.val], hout, ?_⟩, ?_⟩
      · rw [hi4', List.take_add_one, hxs]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append (hjf.imp fun _ _ h => K.mono he1 h) (.cons hjrel .nil)
      · show ts.length - i4.val < ts.length - i.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = ts.length := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, not_lt] at this
        omega
      rw [hi'] at hjf
      rw [List.take_of_length_le (by omega)] at hjf
      exact ⟨rfl,hext, hw, hcs, hr, hl, js, hjs, hjf⟩
  · exact hI

/-- **`World::swap_ids` in the ledger**: the set of the cells of a set renamed, in order, none
dropped; only the renamer of the world changes, and the ledger is kept. -/
theorem swap_ids_ledger_spec {α : Type} (K : IdKind nodes α) (obj : α → SObj)
    (hobj : ∀ {h : eval.heap.Heap} {i : Nat} {x : α}, K.rel h i x → ObjRep nodes h i (obj x))
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heap1) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {G : List SObj} (hw : WfHeap nodes heap)
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hr : RenamerRep nodes heap W.renamer)
    (hcs : CellsSmall heap) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N)
    {set : eval.query.table.IdSet} {ts : List Nat} {xs : List α}
    (hset : IdSetRep set ts) (hrel : List.Forall₂ (K.rel heap) ts xs)
    (hcov : ∀ x ∈ xs, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb (obj x))
    (hroom : S P A N + 1 ≤ Usize.max) :
    eval.query.world.World.swap_ids W heap s set ⦃ q =>
      IdSwap (RenameRun P A N) s W heap set q.1 q.2.1 q.2.2 ∧
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ CellsSmall q.2.2 ∧
      q.2.1 = { W with renamer := q.2.1.renamer } ∧ RenamerRep nodes q.2.2 q.2.1.renamer ∧
      LedgerInv nodes P A N U heap1 q.2.1 q.2.2 ps T rs G ∧
      ∃ js, IdSetRep q.1 js ∧ List.Forall₂ (K.rel q.2.2) js (xs.map (K.ren (swapK Ra Rb))) ⦄ := by
  unfold eval.query.world.World.swap_ids
  refine spec_bind (with_call idSet_new_spec) ?_
  rintro out ⟨created,hout⟩
  refine spec_bind (swap_ids_ledger_loop_spec K obj hobj h64 hf hwe hw hl ha hb hinc hRa hRb hset
    hrel hcov hroom W.renamer heap out 0#usize
    ⟨by simp, heapExtends_refl _, hw, hcs, hr, hl, [], hout, by simp⟩) ?_
  rintro ⟨r, h1, out1⟩ ⟨moves,he, hw1, hcs1, hr1, hl1, js, hjs, hjf⟩
  exact (spec_ok _).mpr ⟨⟨out,created,moves⟩,he, hw1, hcs1, rfl, hr1, hl1, js, hjs, hjf⟩

/-- The ledger of a world with the same renamer and table `reached`, and more places of the
universe. -/
theorem ledger_world {W W' : eval.query.world.World} {heap : eval.heap.Heap} {ps ps' : List Place}
    {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hr : W'.renamer = W.renamer)
    (hre : W'.reached = W.reached) (hp : ∀ π ∈ ps', π ∈ U.places) (hnd : ps'.Nodup) :
    LedgerInv nodes P A N U heap1 W' heap ps' T rs G :=
  { cells := hr ▸ hl.cells, reqSub := hl.reqSub, obj := hl.obj, robj := hl.robj,
    objNodup := hl.objNodup, objHeld := hl.objHeld,
    runs := hl.runs, runCount := hl.runCount, memo := hr ▸ hl.memo,
    memoNodup := hr ▸ hl.memoNodup, places := hp, psNodup := hnd, roots := hl.roots,
    reached := hre ▸ hl.reached, reachedNodup := hre ▸ hl.reachedNodup,
    reachedCard := hl.reachedCard }

/-- The non-place charges and the inverse images reserved by decided slots survive
a change of physical eligibility. Only occupied slots need to be covered. -/
theorem WorldLedger.withSlots {heap W w wid ps T rs ob} {prior next : Finset Place} {images : Set Place}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob prior images)
    (inside : ∀ p ∈ ps, p ∈ next) :
    WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob next images :=
  ⟨h.rep,{h.ledger with places := inside},h.mat,h.fams⟩

/-- Installing the table returned by an ID lookup preserves the other ledger
charges. Slot membership is taken at the budget used for that lookup. -/
theorem worldLedger_padded {heap : eval.heap.Heap} {W W' : eval.query.world.World} {w : World}
    {wid : Bool} {ps out : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    {prior next : Finset Place} {images : Set Place} (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G prior images)
    (rep : WorldRep nodes heap W' w wid out T) (pad : Padded W W' (out.length - ps.length))
    (pre : ps <+: out) (places : ∀ τ ∈ out, τ ∈ next) :
    WorldLedger nodes P A N U heap1 heap W' w wid out T rs G next images := by
  obtain ⟨t,c,sw,f,wt,a,eq,-⟩ := id pad
  exact ⟨rep,ledger_world (h.withSlots (next := next) (fun p mem => places p (pre.subset mem))).ledger (by rw [eq]) (by rw [eq]) places rep.table.2.1,
    decCover_grown h.mat (heapExtends_refl _) pre (grown_padded pad),
    famInv_grown h.fams h.rep rep (grown_padded pad) (heapExtends_refl _) pre⟩

/-- Enlarge only the set of eligible places. Earlier decisions retain their
materialization cover, including images that do not occupy a slot yet. -/
theorem WorldLedger.extendPlaces {heap W w wid ps T rs ob}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob) {s : Finset Place}
    (sub : U.places ⊆ s) :
    WorldLedger nodes P A N {U with places := s} heap1 heap W w wid ps T rs ob := by
  refine ⟨h.rep,{h.ledger with places := fun p mem => sub (h.ledger.places p mem)},?_,h.fams⟩
  intro i c atId distinct
  obtain ⟨v,ks,p,swaps,rep,slot,cover⟩ := h.mat i c atId distinct
  refine ⟨v,ks,p,swaps,rep,slot,fun a exactRecord reach => ?_⟩
  obtain ⟨objects,images⟩ := cover a exactRecord reach
  exact ⟨objects,fun x mem => sub (images x mem)⟩

/-- Intern at the physical prefix budget. The set used for materialization
eligibility can grow independently of the finite set paying for occupied IDs. -/
theorem world_id_physical_at {heap W w wid ps T rs ob}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {eligible : Finset Place} {images : Set Place} (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob eligible images)
    {p π} (place : PlaceRep nodes heap p π) {G ids budget}
    (slots : PrefixSlots G ids budget ps) (run : G budget)
    (candidate : π ∉ ps → ∀ t, budget <+: t → G t → ids t π)
    {s : Finset Place} (paid : ∀ x, ids budget x → x ∈ s) (room : s.card + 2 ≤ Usize.max) :
    W.id p ⦃ r => ∃ out, (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧
      out[r.1.val]? = some π ∧ WorldLedger nodes P A N U heap1 heap r.2 w wid out T rs ob out.toFinset images ∧ Padded W r.2 (out.length - ps.length) ∧
      ps <+: out ∧ PrefixSlots G ids budget out ⦄ := by
  refine spec_mono (world_id_slots_at hn hw h.rep place slots run candidate paid room) ?_
  rintro r ⟨out,change,atId,rep,pad,pre,origins⟩
  exact ⟨out,change,atId,worldLedger_padded h rep pad pre (fun _ mem => List.mem_toFinset.mpr mem),
    pad,pre,origins⟩

/-- Intern at the physical prefix budget. The set used for materialization
eligibility can grow independently of the finite set paying for occupied IDs. -/
theorem world_id_ledger_at {heap W w wid ps T rs ob}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob)
    {p π} (place : PlaceRep nodes heap p π) {G ids budget}
    (slots : PrefixSlots G ids budget ps) (run : G budget)
    (candidate : π ∉ ps → ∀ t, budget <+: t → G t → ids t π)
    {s : Finset Place} (paid : ∀ x, ids budget x → x ∈ s) (room : s.card + 2 ≤ Usize.max) :
    W.id p ⦃ r => ∃ out, (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧
      out[r.1.val]? = some π ∧ WorldLedger nodes P A N {U with places := insert π U.places}
        heap1 heap r.2 w wid out T rs ob ∧ Padded W r.2 (out.length - ps.length) ∧
      ps <+: out ∧ PrefixSlots G ids budget out ⦄ := by
  have enlarged := h.extendPlaces (Finset.subset_insert π U.places)
  refine spec_mono (world_id_physical_at hn hw enlarged place slots run candidate paid room) ?_
  rintro r ⟨out,change,atId,state,pad,pre,origins⟩
  refine ⟨out,change,atId,state.withSlots ?_,pad,pre,origins⟩
  intro x mem
  rcases change with rfl | ⟨_,rfl⟩
  · exact Finset.mem_insert_of_mem (h.ledger.places x mem)
  · rcases List.mem_append.mp mem with old | newSlot
    · exact Finset.mem_insert_of_mem (h.ledger.places x old)
    · exact List.mem_singleton.mp newSlot ▸ Finset.mem_insert_self ..

/-- The allowance at an ID lookup covers the occupied vector and the candidate
together. A hit therefore consumes no additional slot. -/
def LookupBudget (P : Program) (A : Annotations) (N : Nat) (ps : List Place) (π : Place) : Prop :=
  ∃ s : Finset Place, s.card ≤ Pid P A N ∧ (∀ p ∈ ps, p ∈ s) ∧ π ∈ s

theorem WorldLedger.lookupBudget {heap W w wid ps T rs ob π images}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob U.places images)
    (hf : UnivFits P A N U Dr heap1) (mem : π ∈ U.places) :
    LookupBudget P A N ps π := ⟨U.places,hf.places,h.ledger.places,mem⟩

/-- **`World::id` in the ledger**: the id of a place of the universe of the places; a place that
the table lacks is added after its places; the world keeps its ledger. -/
theorem world_id_ledger_spec (hf : UnivFits P A N U Dr heap1) (hn : WfExprs nodes)
    {heap : eval.heap.Heap} (hw : WfHeap nodes heap) {W : eval.query.world.World} {w : World}
    {wid : Bool} {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    {images} (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G U.places images) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : S P A N + 1 ≤ Usize.max)
    (fund : LookupBudget P A N ps π := h.lookupBudget hf hπ) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', (ps' = ps ∨ (π ∉ ps ∧ ps' = ps ++ [π])) ∧
      ps'[r.1.val]? = some π ∧ WorldLedger nodes P A N U heap1 heap r.2 w wid ps' T rs G U.places images ∧
      Padded W r.2 (ps'.length - ps.length) ∧ ps <+: ps' ⦄ := by
  obtain ⟨s,capacity,old,add⟩ := fund
  have slots : PrefixSlots (fun _ => True) (fun _ τ => τ ∈ s) T ps :=
    fun _ _ _ => old
  unfold S at hroom
  refine spec_mono (world_id_physical_at hn hw h hp slots trivial
    (fun _ _ _ _ => add) (s := s) (fun _ mem => mem) (by omega)) ?_
  rintro r ⟨out,change,atId,state,pad,pre,_⟩
  refine ⟨out,change,atId,state.withSlots ?_,pad,pre⟩
  intro x mem
  rcases change with rfl | ⟨_,rfl⟩
  · exact h.ledger.places x mem
  · rcases List.mem_append.mp mem with was | fresh
    · exact h.ledger.places x was
    · exact List.mem_singleton.mp fresh ▸ hπ

/-- The state of the loop of `swap_places` in the ledger after `i` places: the first `i` renamed,
in order; only the renamer of the world changes. -/
def PlacesLedger (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heap1 : eval.heap.Heap) (W : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps : List Place) (T : List Key) (rs : Runs) (G : List SObj)
    (πs : List Place) (fk : Key → Key)
    (q : eval.query.canon.Renamer × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) :
    Prop :=
  q.2.2.2.val ≤ πs.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ CellsSmall q.2.1 ∧
    RenamerRep nodes q.2.1 q.1 ∧
    LedgerInv nodes P A N U heap1 { W with renamer := q.1 } q.2.1 ps T rs G ∧
    List.Forall₂ (PlaceRep nodes q.2.1) q.2.2.1.val ((πs.take q.2.2.2.val).map (rP fk))

/-- **The loop of `swap_places` in the ledger**. -/
theorem swap_places_ledger_loop_spec (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A N U Dr heap1) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap0 : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {G : List SObj} {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap0 s.a.val Ra) (hb : PathRep heap0 s.b.val Rb) (hinc : Incomparable Ra Rb)
    (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N)
    {pl : Slice eval.outcome.Place} {πs : List Place}
    (hrel : List.Forall₂ (PlaceRep nodes heap0) pl.val πs)
    (hcov : ∀ π ∈ πs, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb (.frame π.frame))
    (hroom : S P A N + 1 ≤ Usize.max)
    (r : eval.query.canon.Renamer) (heap : eval.heap.Heap)
    (out : alloc.vec.Vec eval.outcome.Place) (i : Usize)
    (hI : PlacesLedger nodes P A N U heap1 W heap0 ps T rs G πs (swapK Ra Rb)
      (r, heap, out, i)) :
    eval.query.world.World.swap_places_loop r heap s pl out i ⦃ q =>
      PlaceMoves (RenameRun P A N) s pl (r,heap,out,i) q ∧
      HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ CellsSmall q.2.1 ∧
      RenamerRep nodes q.2.1 q.1 ∧
      LedgerInv nodes P A N U heap1 { W with renamer := q.1 } q.2.1 ps T rs G ∧
      List.Forall₂ (PlaceRep nodes q.2.1) q.2.2.val (πs.map (rP (swapK Ra Rb))) ⦄ := by
  have hxl : pl.val.length = πs.length := hrel.length_eq
  have hpm : pl.val.length ≤ Usize.max := pl.property
  unfold eval.query.world.World.swap_places_loop
  apply Lemma.Machine.history
    (measure := fun q : eval.query.canon.Renamer × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place × Usize => πs.length - q.2.2.2.val)
    (inv := PlacesLedger nodes P A N U heap1 W heap0 ps T rs G πs (swapK Ra Rb))
  · rintro ⟨r, heap, out, i⟩ ⟨hi, hext, hw, hcs, hr, hl, hout⟩
    dsimp only at hi hext hw hcs hr hl hout ⊢
    unfold eval.query.world.World.swap_places_loop.body
    have hlen : (Slice.len pl).val = pl.val.length := Slice.len_val pl
    by_cases hlt : i < Slice.len pl
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < πs.length := by
        have := hlt
        simp only [UScalar.lt_equiv] at this
        omega
      obtain ⟨p, π, hp, hπs, hpπ⟩ := forall₂_getElem?_both hrel (show i.val < pl.val.length by omega)
      rw [slice_index_ok hp, bind_ok]
      have hpπ' := placeRep_mono (nodesMono_refl nodes) hext hpπ
      obtain ⟨hcv, hKp⟩ := hcov π (List.mem_of_getElem? hπs) heap _ hw hpπ'.1
      refine spec_bind (with_call (place_ledger_step hf hl hw hwe hr hcs (heapExtends_path hext ha)
        (heapExtends_path hext hb) hinc hRa hRb hpπ' (kidsFit_of_small h64 hcs _) hKp hcv hroom)) ?_
      rintro ⟨q, r1, h1'⟩ ⟨cellCall,run, he1, hw1, hcs1, hr1, hq, hl1⟩
      dsimp only at he1 hw1 hcs1 hr1 hq hl1
      have hol : out.val.length = i.val := by
        rw [hout.length_eq, List.length_map, List.length_take]; omega
      refine spec_bind (with_call (alloc.vec.Vec.push_spec out q (by omega))) ?_
      rintro out1 ⟨push,hout1⟩
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [hi4, bind_ok]
      show (ok (cont (r1, h1', out1, i4)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      refine ⟨⟨p,q,hp,cellCall,run,push⟩,⟨show i4.val ≤ πs.length by omega, heapExtends_trans hext he1, hw1, hcs1, hr1, hl1,
        ?_⟩, ?_⟩
      · rw [hout1, hi4', List.take_add_one, hπs]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append (hout.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) he1 h)
          (.cons hq .nil)
      · show πs.length - i4.val < πs.length - i.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = πs.length := by
        have := hlt
        simp only [UScalar.lt_equiv, not_lt] at this
        omega
      rw [hi'] at hout
      rw [List.take_of_length_le (by omega)] at hout
      exact ⟨rfl,hext, hw, hcs, hr, hl, hout⟩
  · exact hI

/-- **`World::swap_places` in the ledger**: the places of a list renamed, in order; only the
renamer of the world changes, and the ledger is kept. -/
theorem swap_places_ledger_spec (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heap1)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj} (hw : WfHeap nodes heap)
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hr : RenamerRep nodes heap W.renamer)
    (hcs : CellsSmall heap) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N)
    {pl : Slice eval.outcome.Place} {πs : List Place}
    (hrel : List.Forall₂ (PlaceRep nodes heap) pl.val πs)
    (hcov : ∀ π ∈ πs, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb (.frame π.frame))
    (hroom : S P A N + 1 ≤ Usize.max) :
    eval.query.world.World.swap_places W heap s pl ⦃ q =>
      PlaceMoves (RenameRun P A N) s pl (W.renamer,heap,alloc.vec.Vec.new _,0#usize)
        (q.2.1.renamer,q.2.2,q.1) ∧
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ CellsSmall q.2.2 ∧
      q.2.1 = { W with renamer := q.2.1.renamer } ∧ RenamerRep nodes q.2.2 q.2.1.renamer ∧
      LedgerInv nodes P A N U heap1 q.2.1 q.2.2 ps T rs G ∧
      List.Forall₂ (PlaceRep nodes q.2.2) q.1.val (πs.map (rP (swapK Ra Rb))) ⦄ := by
  unfold eval.query.world.World.swap_places
  refine spec_bind (swap_places_ledger_loop_spec h64 hf hwe ha hb hinc hRa hRb hrel hcov hroom
    W.renamer heap (alloc.vec.Vec.new eval.outcome.Place) 0#usize
    ⟨by simp, heapExtends_refl _, hw, hcs, hr, hl, by simp⟩) ?_
  rintro ⟨r, h1, out1⟩ ⟨moves,he, hw1, hcs1, hr1, hl1, hout⟩
  exact (spec_ok _).mpr ⟨moves,he, hw1, hcs1, rfl, hr1, hl1, hout⟩

/-- **`World::swap_parts` in the ledger**: the three sets of values renamed; only the renamer
changes, and the ledger is kept. -/
theorem swap_parts_ledger_spec (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heap1)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj} (hw : WfHeap nodes heap)
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hr : RenamerRep nodes heap W.renamer)
    (hcs : CellsSmall heap) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N)
    {p : eval.query.table.Parts} {q : AParts} (hp : PartsRep nodes heap p q)
    (hcov : ∀ x ∈ AParts.objs q, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb x)
    (hroom : S P A N + 1 ≤ Usize.max) :
    eval.query.world.World.swap_parts W heap s p ⦃ y =>
      PartMoves (RenameRun P A N) s W heap p y.1 y.2.1 y.2.2 ∧
      HeapExtends heap y.2.2 ∧ WfHeap nodes y.2.2 ∧ CellsSmall y.2.2 ∧
      ∃ r, y.2.1 = { W with renamer := r } ∧ RenamerRep nodes y.2.2 r ∧
        LedgerInv nodes P A N U heap1 y.2.1 y.2.2 ps T rs G ∧
        PartsRep nodes y.2.2 y.1 (renParts (swapK Ra Rb) q) ⦄ := by
  obtain ⟨⟨ls, h1, h2⟩, ⟨is, h3, h4⟩, ⟨os, h5, h6⟩⟩ := hp
  have c1 : ∀ v ∈ q.lists, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb (.val v) := fun v hv =>
    hcov _ (by simp only [AParts.objs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨v, hv, rfl⟩))
  have c2 : ∀ I ∈ q.insts, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb (.val (.inst I)) := fun I hI =>
    hcov _ (by simp only [AParts.objs, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨I, hI, rfl⟩))
  have c3 : ∀ v ∈ q.other, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb (.val v) := fun v hv =>
    hcov _ (by simp only [AParts.objs, List.mem_append, List.mem_map]; exact Or.inr ⟨v, hv, rfl⟩)
  unfold eval.query.world.World.swap_parts
  refine spec_bind (with_call (swap_ids_ledger_spec (valK nodes) SObj.val (fun h => h) h64 hf hwe hw hl hr
    hcs ha hb hinc hRa hRb h1 h2 c1 hroom)) ?_
  rintro ⟨is1, W1, heap1'⟩ ⟨call1,run1, he1, hw1, hcs1, hW1, hr1, hl1, js1, hjs1, hjf1⟩
  dsimp only at he1 hw1 hcs1 hW1 hr1 hl1 hjs1 hjf1
  obtain ⟨r1, rfl⟩ : ∃ r, W1 = { W with renamer := r } := ⟨_, hW1⟩
  refine spec_bind (with_call (swap_ids_ledger_spec (instK nodes) (fun I => SObj.val (.inst I)) (fun h => h)
    h64 hf hwe hw1 hl1 hr1 hcs1 (heapExtends_path he1 ha) (heapExtends_path he1 hb) hinc hRa hRb h3
    (h4.imp fun _ _ h => (instK nodes).mono he1 h) c2 hroom)) ?_
  rintro ⟨is2, W2, heap2⟩ ⟨call2,run2, he2, hw2, hcs2, hW2, hr2, hl2, js2, hjs2, hjf2⟩
  dsimp only at he2 hw2 hcs2 hW2 hr2 hl2 hjs2 hjf2
  obtain ⟨r2, rfl⟩ : ∃ r, W2 = { W with renamer := r } := ⟨_, hW2⟩
  have he12 := heapExtends_trans he1 he2
  refine spec_bind (with_call (swap_ids_ledger_spec (valK nodes) SObj.val (fun h => h) h64 hf hwe hw2 hl2 hr2
    hcs2 (heapExtends_path he12 ha) (heapExtends_path he12 hb) hinc hRa hRb h5
    (h6.imp fun _ _ h => (valK nodes).mono he12 h) c3 hroom)) ?_
  rintro ⟨is3, W3, heap3⟩ ⟨call3,run3, he3, hw3, hcs3, hW3, hr3, hl3, js3, hjs3, hjf3⟩
  dsimp only at he3 hw3 hcs3 hW3 hr3 hl3 hjs3 hjf3
  obtain ⟨r3, rfl⟩ : ∃ r, W3 = { W with renamer := r } := ⟨_, hW3⟩
  refine (spec_ok _).mpr ⟨⟨_,_,_,_,call1,run1,call2,run2,call3,run3⟩,
    heapExtends_trans he12 he3, hw3, hcs3, r3, rfl, hr3, hl3, ?_⟩
  exact ⟨⟨js1, hjs1, hjf1.imp fun _ _ h => (valK nodes).mono (heapExtends_trans he2 he3) h⟩,
    ⟨js2, hjs2, hjf2.imp fun _ _ h => (instK nodes).mono he3 h⟩, ⟨js3, hjs3, hjf3⟩⟩

/-- **`World::swap_rep` in the ledger**: the parts of a rep renamed; a rigid value stays. -/
theorem swap_rep_ledger_spec (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heap1)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj} (hw : WfHeap nodes heap)
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hr : RenamerRep nodes heap W.renamer)
    (hcs : CellsSmall heap) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    (hRa : Ra.length ≤ Kq P A N) (hRb : Rb.length ≤ Kq P A N)
    {rp : eval.query.table.Rep} {a : ARep} (hp : RepRep nodes heap rp a)
    (hcov : ∀ x ∈ ARep.objs a, ObjCover nodes (U.atMemo T) (Kq P A N) Ra Rb x)
    (hroom : S P A N + 1 ≤ Usize.max) :
    eval.query.world.World.swap_rep W heap s rp ⦃ y =>
      RepMoves (RenameRun P A N) s W heap rp y.1 y.2.1 y.2.2 ∧
      HeapExtends heap y.2.2 ∧ WfHeap nodes y.2.2 ∧ CellsSmall y.2.2 ∧
      ∃ r, y.2.1 = { W with renamer := r } ∧ RenamerRep nodes y.2.2 r ∧
        LedgerInv nodes P A N U heap1 y.2.1 y.2.2 ps T rs G ∧
        RepRep nodes y.2.2 y.1 (renRep (swapK Ra Rb) a) ⦄ := by
  unfold eval.query.world.World.swap_rep
  cases rp <;> cases a <;> simp only [RepRep] at hp
  · refine spec_bind (swap_parts_ledger_spec h64 hf hwe hw hl hr hcs ha hb hinc hRa hRb hp hcov
      hroom) ?_
    rintro ⟨p1, W1, heap1'⟩ ⟨run,he, hw1, hcs1, r, hW, hr1, hl1, hp1⟩
    exact (spec_ok _).mpr ⟨run,he, hw1, hcs1, r, hW, hr1, hl1, hp1⟩
  · exact (spec_ok _).mpr ⟨⟨rfl,rfl,rfl⟩,heapExtends_refl _, hw, hcs, W.renamer, rfl, hr, hl, hp⟩
  · obtain ⟨rfl, hp⟩ := hp
    refine spec_bind (swap_parts_ledger_spec h64 hf hwe hw hl hr hcs ha hb hinc hRa hRb hp hcov
      hroom) ?_
    rintro ⟨p1, W1, heap1'⟩ ⟨run,he, hw1, hcs1, r, hW, hr1, hl1, hp1⟩
    exact (spec_ok _).mpr ⟨run,he, hw1, hcs1, r, hW, hr1, hl1, rfl, hp1⟩

/-- The state of the loop of `materialize` in the ledger with `k` swaps left: the parts of the
record of the canonical place with the swaps from `k` on undone; only the renamer changes. -/
def MatLedger (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heap1 : eval.heap.Heap) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps : List Place) (T : List Key) (rs : Runs) (G : List SObj)
    (ks : List (Key × Key)) (a0 : ARec)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep × eval.query.table.IdSet ×
      alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec eval.outcome.Place × Usize) : Prop :=
  q.2.2.2.2.2.2.val ≤ ks.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧
    CellsSmall q.2.1 ∧ q.1 = { W0 with renamer := q.1.renamer } ∧
    RenamerRep nodes q.2.1 q.1.renamer ∧ LedgerInv nodes P A N U heap1 q.1 q.2.1 ps T rs G ∧
    MatRep nodes q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      (Ren.materialize (ks.drop q.2.2.2.2.2.2.val) a0)

/-- **The loop of `materialize` in the ledger**: the swaps of the place undone on the parts of the
record, last swap first; only the renamer of the world changes. -/
theorem materialize_ledger_loop_spec (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A N U Dr heap1) (hwe : WfExprs nodes)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {G : List SObj}
    {id : Usize} {v : alloc.vec.Vec eval.query.canon.Swap} (hv : W0.swaps.val[id.val]? = some v)
    {ks : List (Key × Key)} (hks : SwapsRep heap0 v.val ks)
    (hinc : ∀ s ∈ ks, Incomparable s.1 s.2) {a0 : ARec} (hcov : MatCover nodes (U.atMemo T) (Kq P A N) ks a0)
    (hroom : S P A N + 1 ≤ Usize.max)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (rep : eval.query.table.Rep)
    (elems : eval.query.table.IdSet) (fam reads : alloc.vec.Vec eval.outcome.Place) (k : Usize)
    (hI : MatLedger nodes P A N U heap1 W0 heap0 ps T rs G ks a0
      (W, heap, rep, elems, fam, reads, k)) :
    eval.query.world.World.materialize_loop W heap id rep elems fam reads k ⦃ y =>
      MatMoves P A N a0 id (W,heap,rep,elems,fam,reads,k) y ∧
      ∃ W' heap' rep' elems' fam' reads', y = tup W' (heap', rep', elems', fam', reads') ∧
        HeapExtends heap0 heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧
        W' = { W0 with renamer := W'.renamer } ∧ RenamerRep nodes heap' W'.renamer ∧
        LedgerInv nodes P A N U heap1 W' heap' ps T rs G ∧
        MatRep nodes heap' rep' elems' fam' reads' (Ren.materialize ks a0) ⦄ := by
  have hvl : v.val.length = ks.length := hks.length_eq
  unfold eval.query.world.World.materialize_loop
  apply Lemma.Machine.history
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.table.IdSet × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Place × Usize => q.2.2.2.2.2.2.val)
    (inv := MatLedger nodes P A N U heap1 W0 heap0 ps T rs G ks a0)
  · rintro ⟨W1, heap1', rep1, el1, fa1, rd1, k1⟩ ⟨hk, hext, hw1, hcs, hW1, hr1, hl1, hmr⟩
    dsimp only at hk hext hw1 hcs hW1 hr1 hl1 hmr ⊢
    have frame : MatFrame P A N a0 (W1,heap1',rep1,el1,fa1,rd1,k1) :=
      ⟨nodes,_,ledger_cells hl1 hw1 hf,hmr,materialize_lengths _ a0⟩
    unfold eval.query.world.World.materialize_loop.body
    by_cases hpos : k1 > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < k1.val := by simpa using hpos
      obtain ⟨k2, hk2, hk2v⟩ := usize_sub_ok (x := k1) (y := 1#usize) (by simp; omega)
      have hk2' : k2.val = k1.val - 1 := by simpa using hk2v
      simp only [hk2, bind_ok]
      have hv1 : W1.swaps.val[id.val]? = some v := by rw [hW1]; exact hv
      rw [vec_index_ok hv1, bind_ok]
      have hkl : k2.val < ks.length := by omega
      obtain ⟨sw, kk, hsw, hkk, hp⟩ := forall₂_getElem?_both hks (show k2.val < v.val.length by omega)
      rw [vec_index_ok hsw, bind_ok]
      have hkk' : kk = ks[k2.val] := by
        rw [List.getElem?_eq_getElem hkl] at hkk
        exact (Option.some.inj hkk).symm
      subst hkk'
      have hc : Incomparable ks[k2.val].1 ks[k2.val].2 := hinc _ (List.getElem_mem hkl)
      obtain ⟨hRa, hRb, hrc⟩ := hcov.1 k2.val hkl
      rw [show k2.val + 1 = k1.val by omega] at hrc
      obtain ⟨cR, cE, cP⟩ := hrc
      set M := Ren.materialize (ks.drop k1.val) a0 with hM
      obtain ⟨hrp, ⟨ts, hts, htf⟩, hfa, hrd⟩ := hmr
      have hpa := heapExtends_path hext hp.1
      have hpb := heapExtends_path hext hp.2
      refine spec_bind (with_call (swap_rep_ledger_spec h64 hf hwe hw1 hl1 hr1 hcs hpa hpb hc hRa hRb hrp cR
        hroom)) ?_
      rintro ⟨rep2, W2, heap2⟩ ⟨call2,run2, he2, hw2, hcs2, r2, hW2, hr2, hl2, hrp2⟩
      dsimp only at he2 hw2 hcs2 hW2 hr2 hl2 hrp2
      subst hW2
      refine spec_bind (with_call (swap_ids_ledger_spec (thunkK nodes) SObj.thunk (fun h => h) h64 hf hwe hw2
        hl2 hr2 hcs2 (heapExtends_path he2 hpa) (heapExtends_path he2 hpb) hc hRa hRb hts
        (htf.imp fun _ _ h => (thunkK nodes).mono he2 h) cE hroom)) ?_
      rintro ⟨el3, W3, heap3⟩ ⟨call3,run3, he3, hw3, hcs3, hW3, hr3, hl3, js3, hjs3, hjf3⟩
      dsimp only at he3 hw3 hcs3 hW3 hr3 hl3 hjs3 hjf3
      obtain ⟨r3, rfl⟩ : ∃ r, W3 = { W1 with renamer := r } := ⟨_, by rw [hW3]⟩
      have he23 := heapExtends_trans he2 he3
      refine spec_bind (with_call (swap_places_ledger_spec h64 hf hwe hw3 hl3 hr3 hcs3
        (heapExtends_path he23 hpa) (heapExtends_path he23 hpb) hc hRa hRb
        (pl := alloc.vec.Vec.deref fa1)
        (by rw [TableSpec.deref_val]; exact hfa.imp fun _ _ h =>
          placeRep_mono (nodesMono_refl nodes) he23 h)
        (fun π hπ => cP π (List.mem_append_left _ hπ)) hroom)) ?_
      rintro ⟨fa4, W4, heap4⟩ ⟨call4,run4, he4, hw4, hcs4, hW4, hr4, hl4, hfa4⟩
      dsimp only at he4 hw4 hcs4 hW4 hr4 hl4 hfa4
      obtain ⟨r4, rfl⟩ : ∃ r, W4 = { W1 with renamer := r } := ⟨_, by rw [hW4]⟩
      have he24 := heapExtends_trans he23 he4
      refine spec_bind (with_call (swap_places_ledger_spec h64 hf hwe hw4 hl4 hr4 hcs4
        (heapExtends_path he24 hpa) (heapExtends_path he24 hpb) hc hRa hRb
        (pl := alloc.vec.Vec.deref rd1)
        (by rw [TableSpec.deref_val]; exact hrd.imp fun _ _ h =>
          placeRep_mono (nodesMono_refl nodes) he24 h)
        (fun π hπ => cP π (List.mem_append_right _ hπ)) hroom)) ?_
      rintro ⟨rd5, W5, heap5⟩ ⟨call5,run5, he5, hw5, hcs5, hW5, hr5, hl5, hrd5⟩
      dsimp only at he5 hw5 hcs5 hW5 hr5 hl5 hrd5
      obtain ⟨r5, rfl⟩ : ∃ r, W5 = { W1 with renamer := r } := ⟨_, by rw [hW5]⟩
      refine (spec_ok _).mpr ⟨⟨frame,v,sw,_,_,_,_,_,_,hv1,hsw,call2,run2,call3,run3,
        call4,run4,call5,run5⟩,⟨show k2.val ≤ ks.length by omega,
        heapExtends_trans hext (heapExtends_trans he24 he5), hw5, hcs5, by rw [hW1], hr5, hl5, ?_⟩,
        ?_⟩
      · rw [materialize_drop hkl, show k2.val + 1 = k1.val by omega]
        have he35 := heapExtends_trans he3 (heapExtends_trans he4 he5)
        show MatRep nodes heap5 rep2 el3 fa4 rd5 (renRec (swapK ks[k2.val].1 ks[k2.val].2) M)
        exact ⟨repRep_mono he35 hrp2,
          ⟨js3, hjs3, hjf3.imp fun _ _ h => (thunkK nodes).mono (heapExtends_trans he4 he5) h⟩,
          hfa4.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) he5 h, hrd5⟩
      · show k2.val < k1.val
        omega
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hk0 : k1.val = 0 := by
        have : ¬ 0 < k1.val := fun h => hpos (by simpa using h)
        omega
      rw [hk0] at hmr
      simp only [List.drop_zero] at hmr
      exact ⟨⟨frame,hk0,rfl⟩,W1, heap1', rep1, el1, fa1, rd1, rfl, hext, hw1, hcs, hW1, hr1, hl1, hmr⟩
  · exact hI

/-- A world that grows keeps its table `reached`. -/
theorem grown_reached {W W' : eval.query.world.World} (h : Grown W W') : W'.reached = W.reached := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, -⟩ := h
  rfl

/-- **`World::materialize` in the ledger**: the record of a decided place, from the finished record
of its canonical place with its swaps undone, last swap first, is exact for the place; only the
final images of its families and reads get ids; the place is finished; the world keeps its ledger.
The swap objects use the stored cover. The union of inherited slots and inverse
images uses the separate bound `hcov` on the actual input record. The room is `4 S + 2`: the record copied holds at most four
sets of cells and two of places (`recSize_le`), and the ids add at most two sets of places. -/
theorem materialize_ledger_physical {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {wid : Bool} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A N U Dr heap1) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {eligible : Finset Place} {images : Set Place}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G eligible images)
    {id c : Usize} (hc : W.canon.val[id.val]? = some (some c))
    (hfid : W.finished.val[id.val]? = some false)
    (hfc : W.finished.val[c.val]? = some true) {v : alloc.vec.Vec eval.query.canon.Swap}
    (hv : W.swaps.val[id.val]? = some v)
    (initial : ps.length ≤ Pid P A N) {limit : Nat} (fits : limit + 2 ≤ Usize.max)
    (hcov : ∀ ks a0 r, SwapsRep heap v.val ks → W.table.records.val[c.val]? = some r →
      RecordRep nodes heap ps r a0 →
        (ps.toFinset ∪ ((Ren.materialize ks a0).families ++ (Ren.materialize ks a0).reads).toFinset).card ≤ limit)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.materialize W heap id c ⦃ q =>
      MaterialRun P A N limit W heap id c q ∧
      HeapExtends heap q.2 ∧ WfHeap nodes q.2 ∧ CellsSmall q.2 ∧
      (∃ W' t, Grown W W' ∧ q.1 = { W' with table := t, finished := W'.finished.set id true } ∧
        t.places = W'.table.places ∧ t.index = W'.table.index ∧
        ∃ r', t.records.val = W'.table.records.val.set id.val r') ∧
      ∃ ps', ps <+: ps' ∧ WorldLedger nodes P A N U heap1 q.2 q.1 w wid ps' T rs G ps'.toFinset images ∧
        q.1.finished.val[id.val]? = some true ∧
        ∃ ks r a0 raw, SwapsRep heap v.val ks ∧ W.table.records.val[c.val]? = some r ∧
          RecordRep nodes heap ps r a0 ∧ ps[id.val]? = some raw ∧
          FinRec nodes q.1 q.2 ps' raw (Ren.materialize ks a0) ∧
          ps'.toFinset = ps.toFinset ∪ ((Ren.materialize ks a0).families ++ (Ren.materialize ks a0).reads).toFinset ⦄ := by
  obtain ⟨π, π', v', ks, hπ, hπ', hv', hks, hcan, hok, hcc, -⟩ := h.rep.canon id.val c hc
  rw [hv] at hv'
  cases hv'
  have hvl : v.val.length = ks.length := hks.length_eq
  have hcl : c.val < ps.length := (List.getElem?_eq_some_iff.mp hπ').1
  have hidl : id.val < ps.length := (List.getElem?_eq_some_iff.mp hπ).1
  have hS1 := Hcells_le_S (P := P) (A := A) (N := N)
  unfold eval.query.world.World.materialize
  refine spec_bind (placeTable_record_spec h.rep.table hcl) ?_
  intro r hr
  obtain ⟨a0, hra, har⟩ := h.rep.finished c.val π' r hπ' hfc hr
  have hFc : FinRec nodes W heap ps π' a0 := ⟨c.val, r, hπ', hfc, hr, hra⟩
  obtain ⟨hsz, -⟩ := recSize_le hra
  let image := Ren.materialize ks a0
  let paid := ps.toFinset ∪ (image.families ++ image.reads).toFinset
  have capacity : paid.card ≤ limit := hcov ks a0 r hks hr hra
  have prior (p : Place) (mem : p ∈ ps) : p ∈ paid := Finset.mem_union_left _ (List.mem_toFinset.mpr mem)
  have destinations (p : Place) (mem : p ∈ image.families ++ image.reads) : p ∈ paid :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr mem)
  have headroom : paid.card + 2 ≤ Usize.max := by omega
  have hL := ledger_load_of_place_count h.ledger hw (Dr := Dr) {hf with}
    initial
  unfold wlR at hL
  have distinct : c.val ≠ id.val := fun eq => by rw [eq,hfid] at hfc; cases hfc
  obtain ⟨v0,keys,endpoint,atSwap,keyRep,atEnd,cover⟩ := h.mat id.val c hc distinct
  rw [hv] at atSwap
  cases atSwap
  rw [hπ'] at atEnd
  cases atEnd
  have eqKeys := swapsRep_fun keyRep hks
  subst keys
  have hmc := cover a0 har (inverseSource_finished h.rep h.fams hπ' hcc hFc)
  let workU : Univ := {U with places := paid}
  have before : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G paid images := h.withSlots prior
  have source := hra
  obtain ⟨hrp, ⟨ts, hts, htf⟩, ⟨fs, hfs, hff⟩, ⟨rs', hrs, hrf⟩, hgl⟩ := hra
  have e1 := htf.length_eq
  have e2 := hff.length_eq
  have e3 := hrf.length_eq
  have hfl0 : a0.families.length ≤ ps.length := by
    rw [← e2]
    exact nodup_length_le hfs.2.1 (fun f hf => by
      obtain ⟨_, _, h1, h2, h3⟩ := forall₂_mem_left' hff hf
      exact (List.getElem?_eq_some_iff.mp h3).1)
  have hrl0 : a0.reads.length ≤ ps.length := by
    rw [← e3]
    exact nodup_length_le hrs.2.1 (fun f hf => by
      obtain ⟨_, _, h1, h2, h3⟩ := forall₂_mem_left' hrf hf
      exact (List.getElem?_eq_some_iff.mp h3).1)
  have hrs0 : recSize a0 = a0.rep.size + a0.elems.length + 2 * a0.families.length +
      2 * a0.reads.length := rfl
  refine spec_bind (with_call (rep_copy_spec hrp (by omega))) ?_
  rintro rep1 ⟨callrep1,hrep1⟩
  refine spec_bind (with_call (idSet_copy_spec hts (by omega))) ?_
  rintro el1 ⟨callel1,hel1⟩
  refine spec_bind (with_call (places_in_spec h.rep.table hfs hff)) ?_
  rintro fa1 ⟨callfa1,hfa1⟩
  refine spec_bind (with_call (places_in_spec h.rep.table hrs hrf)) ?_
  rintro rd1 ⟨callrd1,hrd1⟩
  rw [vec_index_ok hv, bind_ok]
  have hinc : ∀ s ∈ ks, Incomparable s.1 s.2 := fun s hs => by
    obtain ⟨dd, hcl'⟩ := swapsOk_class hok s hs
    exact Ren.incomparable hcl'
  have hn : (alloc.vec.Vec.len v).val = ks.length := by
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; exact hvl
  refine spec_bind (materialize_ledger_loop_spec (U := workU) h64 (Dr := Dr) {hf with} hwe (ps := ps) (T := T) (rs := rs) (G := G)
    (a0 := a0) hv hks hinc ⟨hmc.1,destinations⟩ (by omega) W heap rep1 el1 fa1 rd1 (alloc.vec.Vec.len v)
    ⟨by rw [hn], heapExtends_refl _, hw, hcs, rfl, h.rep.renamer, before.ledger,
      by rw [hn, List.drop_length]; exact ⟨hrep1, ⟨ts, hel1, htf⟩, hfa1, hrd1⟩⟩) ?_
  rintro y ⟨moves,W', heap', rep', el', fa', rd', rfl, he, hw', hcs', hW', hr', hl', hmr⟩
  have h' : WorldRep nodes heap' W' w wid ps T := by
    rw [hW']; exact worldRep_renamer (worldRep_mono he h.rep) hr'
  have hG1 : Grown W W' := by rw [hW']; exact grown_renamer W _
  have hnd0 := h.rep.table.2.1
  obtain ⟨hfnM, hrnM⟩ := materialize_nodup ks hinc a0 (forall₂_places_nodup hnd0 hfs.2.1 hff)
    (forall₂_places_nodup hnd0 hrs.2.1 hrf)
  obtain ⟨hlf, hlr⟩ := materialize_lengths ks a0
  refine spec_bind (with_call (world_ids_of_at hwe hw' h' (pl := alloc.vec.Vec.deref fa')
    (by rw [TableSpec.deref_val]; exact hmr.2.2.1) hfnM prior (fun p mem => destinations p (List.mem_append_left _ mem)) headroom)) ?_
  rintro ⟨is, W2⟩ ⟨familyIds, hG2, hren2, ps2, hps2, hpl2, hin2, h2', js, hjs, hjf⟩
  dsimp only at hG2 hren2 hps2 hpl2 hin2 h2' hjs hjf
  have hl2 : LedgerInv nodes P A N workU heap1 W2 heap' ps2 T rs G :=
    ledger_world hl' hren2 (grown_reached hG2)
      (fun σ hσ => (hin2 σ hσ).elim (hl'.places σ) (fun hm => destinations σ (List.mem_append_left _ hm)))
      h2'.table.2.1
  refine spec_bind (with_call (world_ids_of_at hwe hw' h2' (pl := alloc.vec.Vec.deref rd')
    (by rw [TableSpec.deref_val]; exact hmr.2.2.2) hrnM hl2.places (fun p mem => destinations p (List.mem_append_right _ mem)) headroom)) ?_
  rintro ⟨is1, W3⟩ ⟨readIds, hG3, hren3, ps3, hps3, hpl3, hin3, h3', js1, hjs1, hjf1⟩
  dsimp only at hG3 hren3 hps3 hpl3 hin3 h3' hjs1 hjf1
  have hl3 : LedgerInv nodes P A N workU heap1 W3 heap' ps3 T rs G :=
    ledger_world hl2 hren3 (grown_reached hG3)
      (fun σ hσ => (hin3 σ hσ).elim (hl2.places σ) (fun hm => destinations σ (List.mem_append_right _ hm)))
      h3'.table.2.1
  have hps' : ps <+: ps3 := hps2.trans hps3
  have hG : Grown W W3 := grown_trans hG1 (grown_trans hG2 hG3)
  have hidl' : id.val < ps3.length := by have := hps'.length_le; omega
  have hπ1 : ps3[id.val]? = some π := getElem?_of_prefix hps' hπ
  have hrec' : RecordRep nodes heap' ps3
      { r with rep := rep', elems := el', families := is, reads := is1 } (Ren.materialize ks a0) :=
    mat_recordRep hmr hjs (hjf.imp fun _ _ h => getElem?_of_prefix hps3 h) hjs1 hjf1
      (by rw [materialize_global]; exact hgl)
  refine spec_bind (with_call (placeTable_set_spec h3'.table hidl' _)) ?_
  rintro t ⟨setCall,ht, htp, hti, htr⟩
  have hfl : id.val < W3.finished.val.length := by rw [h3'.finishedLen]; exact hidl'
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hfl), bind_ok]
  refine (spec_ok _).mpr ?_
  have hrl : id.val < W3.table.records.val.length := by rw [h3'.table.2.2.1]; exact hidl'
  have htid : t.records.val[id.val]? = some
      { r with rep := rep', elems := el', families := is, reads := is1 } := by
    rw [htr, List.getElem?_set_self hrl]
  have hfin : (alloc.vec.Vec.set W3.finished id true).val[id.val]? = some true := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hfl]
  have occupied : ps3.toFinset = paid := by
    apply Finset.Subset.antisymm
    · exact fun p mem => hl3.places p (List.mem_toFinset.mp mem)
    · intro p mem
      rcases Finset.mem_union.mp mem with old | added
      · exact List.mem_toFinset.mpr (hps'.subset (List.mem_toFinset.mp old))
      rcases List.mem_append.mp (List.mem_toFinset.mp added) with fam | read
      · obtain ⟨j,_,slot⟩ := forall₂_mem_right_of hjf fam
        exact List.mem_toFinset.mpr (hps3.subset (List.mem_of_getElem? slot))
      · obtain ⟨j,_,slot⟩ := forall₂_mem_right_of hjf1 read
        exact List.mem_toFinset.mpr (List.mem_of_getElem? slot)
  have cells := ledger_cells h.ledger hw (Dr := Dr) {hf with}
  obtain ⟨p,_,hp,_⟩ := spec_imp_exists (placeTable_place_spec h.rep.table hπ)
  have swaps := (h.rep.swapsLe id.val π v hπ hv).trans ((placeRep_path_lt hw hp).le.trans cells)
  have slots : ps3.length ≤ limit := by
    rw [← List.toFinset_card_of_nodup h3'.table.2.1,occupied]
    exact capacity
  refine ⟨⟨nodes,ps,ps3,v,r,a0,rep1,el1,fa1,rd1,W',rep',el',fa',rd',is,W2,is1,W3,_,hv,swaps,
    hr,source,cells,initial,hfl0,hrl0,callrep1,callel1,callfa1,callrd1,moves,familyIds,readIds,
    hren3.trans hren2,by obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := hG; rfl,grown_reached (W' := W3) hG,
    htid,ledger_cells hl' hw' (Dr := Dr) {hf with},slots,by rw [hW'],setCall,htr,hrec'⟩,he, hw', hcs', ⟨W3, t, hG, rfl, htp, hti, ⟨_, htr⟩⟩, ps3, hps', ?_, hfin,
    ks,r,a0,π,hks,hr,?_,hπ,⟨id.val,_,hπ1,hfin,htid,hrec'⟩,occupied⟩
  · rw [occupied]
    refine ⟨?_, ledger_world hl3 rfl rfl hl3.places hl3.psNodup, ?_, ?_⟩
    rotate_left
    · exact fun i j hij hne => decCover_grown h.mat he hps' hG i j hij hne
    · have hF3 := famInv_grown h.fams h.rep h3' hG he hps'
      obtain ⟨t', c', s', f', wt', a', r'', hW3, hcp, -, hfp, -, -, hrp, -⟩ := hG
      have hfid3 : W3.finished.val[id.val]? = some false := by
        rw [hW3]; exact getElem?_of_prefix hfp hfid
      have hc3 : W3.canon.val[id.val]? = some (some c) := by
        rw [hW3]; exact getElem?_of_prefix hcp hc
      have hFc3 : FinRec nodes W3 heap' ps3 π' a0 :=
        finRec_keep (fun i hi => by rw [hW3]; exact getElem?_of_prefix hfp hi)
          (fun i r0 _ hr0 => by rw [hW3]; exact getElem?_of_prefix hrp hr0) he hps' hFc
      refine famInv_finish hF3 hπ1 hfid3 (alloc.vec.Vec.set_val_eq _ _ _) rfl htr hrl hrec'
        fun c0 hc0 => ?_
      rw [hc3] at hc0
      cases hc0
      have hcc3 : W3.canon.val[c.val]? = some (some c) := by
        rw [hW3]; exact getElem?_of_prefix hcp hcc
      refine ⟨fun e => ?_, fun _ => ⟨ks, π', a0, hok, hcan, hFc3, rfl, c.val, c,
        getElem?_of_prefix hps' hπ', hcc3, rfl⟩⟩
      have : c = id := UScalar.eq_of_val_eq e
      subst this
      rw [hfid] at hfc
      cases hfc
    refine ⟨h3'.kind, ht, h3'.canonLen, h3'.swapsLen, ?_, h3'.waitingLen, h3'.askedLen,
      h3'.undecided, h3'.canon, ?_, h3'.classes, h3'.reached, h3'.renamer, h3'.swapsLe,
      h3'.askedDem, ?_, h3'.depths, h3'.rowsLimit, h3'.depthLimit, h3'.askedNodup, h3'.globals,
      ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h3'.finishedLen
    · intro i π0 r0 hπ0 hfi hri
      by_cases hi : i = id.val
      · subst hi
        rw [hπ1] at hπ0
        cases hπ0
        rw [htid] at hri
        cases hri
        refine ⟨(Ren.materialize ks a0), hrec', ?_⟩
        exact Ren.materialize_rep E.hyp E.openKey ks π hok (by rw [hcan]; exact har)
      · have hfi' : W3.finished.val[i]? = some true := by
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
          exact hfi
        have hri' : W3.table.records.val[i]? = some r0 := by
          rw [htr, List.getElem?_set_ne (Ne.symm hi)] at hri
          exact hri
        exact h3'.finished i π0 r0 hπ0 hfi' hri'
    · intro i v hwi hfi hv
      replace hfi : (W3.finished.val.set id.val true)[i]? = some false := by
        rw [← alloc.vec.Vec.set_val_eq]; exact hfi
      have hil : i < W3.finished.val.length := by
        have := (List.getElem?_eq_some_iff.mp hfi).1
        rw [List.length_set] at this; exact this
      have hfi' := of_set_true hfi (List.getElem?_eq_getElem hil)
      exact allFin_mono (heapExtends_refl _) (List.prefix_refl _)
        (fun j hj => by
          show (alloc.vec.Vec.set W3.finished id true).val[j]? = some true
          rw [alloc.vec.Vec.set_val_eq]; exact set_true_of _ hj)
        (h3'.askedFin i v hwi hfi' hv)
    · intro i hfi
      show ∃ j : Usize, W3.canon.val[i]? = some (some j)
      by_cases hi : i = id.val
      · subst hi
        obtain ⟨t', c', s', f', wt', a', r'', hW3, hcp, -⟩ := hG
        subst hW3
        exact ⟨c, getElem?_of_prefix hcp hc⟩
      · have hfi' : W3.finished.val[i]? = some true := by
          change (alloc.vec.Vec.set W3.finished id true).val[i]? = some true at hfi
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
          exact hfi
        exact h3'.finCanon i hfi'
    · intro i j hfi hcj
      change W3.canon.val[i]? = some (some j) at hcj
      show (alloc.vec.Vec.set W3.finished id true).val[j.val]? = some true
      rw [alloc.vec.Vec.set_val_eq]
      by_cases hi : i = id.val
      · subst hi
        obtain ⟨t', c', s', f', wt', a', r'', hW3, hcp, -, hfp, -⟩ := hG
        subst hW3
        rw [getElem?_of_prefix hcp hc] at hcj
        cases hcj
        exact set_true_of _ (getElem?_of_prefix hfp hfc)
      · have hfi' : W3.finished.val[i]? = some true := by
          change (alloc.vec.Vec.set W3.finished id true).val[i]? = some true at hfi
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
          exact hfi
        exact set_true_of _ (h3'.canonFin i j hfi' hcj)


  · exact ⟨hrp,⟨ts,hts,htf⟩,⟨fs,hfs,hff⟩,⟨rs',hrs,hrf⟩,hgl⟩

/-- Pay the union of occupied slots and actual inverse images at the current table. -/
theorem materialize_ledger_slots {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {wid : Bool} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heap1) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G)
    {id c : Usize} (hc : W.canon.val[id.val]? = some (some c))
    (hfid : W.finished.val[id.val]? = some false)
    (hfc : W.finished.val[c.val]? = some true) {v : alloc.vec.Vec eval.query.canon.Swap}
    (hv : W.swaps.val[id.val]? = some v)
    (hcov : ∀ ks a0 r, SwapsRep heap v.val ks → W.table.records.val[c.val]? = some r →
      RecordRep nodes heap ps r a0 → MatCover nodes (U.atMemo T) (Kq P A N) ks a0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.materialize W heap id c ⦃ q =>
      MaterialRun P A N (Pid P A N) W heap id c q ∧ HeapExtends heap q.2 ∧ WfHeap nodes q.2 ∧ CellsSmall q.2 ∧
      (∃ W' t, Grown W W' ∧ q.1 = { W' with table := t, finished := W'.finished.set id true } ∧
        t.places = W'.table.places ∧ t.index = W'.table.index ∧
        ∃ r', t.records.val = W'.table.records.val.set id.val r') ∧
      ∃ ps', ps <+: ps' ∧ WorldLedger nodes P A N U heap1 q.2 q.1 w wid ps' T rs G ∧
        q.1.finished.val[id.val]? = some true ∧
        ∃ raw a, ps[id.val]? = some raw ∧ FinRec nodes q.1 q.2 ps' raw a ∧
          ps'.toFinset = ps.toFinset ∪ (a.families ++ a.reads).toFinset ⦄ := by
  refine spec_mono (materialize_ledger_physical E h64 hf.toStaticFits hwe hw hcs h hc hfid hfc hv
    ((RoomLedger.length_le_card h.rep.table.2.1 h.ledger.places).trans hf.places)
    (limit := Pid P A N) (by unfold S at hroom; omega) (fun ks a0 r sw rec rep => ?_) hroom) ?_
  · have images := (hcov ks a0 r sw rec rep).2
    apply le_trans (Finset.card_le_card (t := U.places) ?_) hf.places
    intro p mem
    exact (Finset.mem_union.mp mem).elim (fun old => h.ledger.places p (List.mem_toFinset.mp old))
      (fun image => images p (List.mem_toFinset.mp image))
  · rintro q ⟨work,ext,wf,small,growth,out,pre,state,fin,ks,r,a0,raw,sw,rec,rep,slot,record,occupied⟩
    refine ⟨work,ext,wf,small,growth,out,pre,state.withSlots ?_,fin,raw,_,slot,record,occupied⟩
    intro p mem
    have inside := List.mem_toFinset.mpr mem
    rw [occupied] at inside
    exact (Finset.mem_union.mp inside).elim (fun old => h.ledger.places p (List.mem_toFinset.mp old))
      (fun image => (hcov ks a0 r sw rec rep).2 p (List.mem_toFinset.mp image))

/-- The ledger and finished flag returned by materialization. -/
theorem materialize_ledger_spec {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {wid : Bool} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heap1) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G)
    {id c : Usize} (hc : W.canon.val[id.val]? = some (some c))
    (hfid : W.finished.val[id.val]? = some false)
    (hfc : W.finished.val[c.val]? = some true) {v : alloc.vec.Vec eval.query.canon.Swap}
    (hv : W.swaps.val[id.val]? = some v)
    (hcov : ∀ ks a0 r, SwapsRep heap v.val ks → W.table.records.val[c.val]? = some r →
      RecordRep nodes heap ps r a0 → MatCover nodes (U.atMemo T) (Kq P A N) ks a0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.materialize W heap id c ⦃ q =>
      HeapExtends heap q.2 ∧ WfHeap nodes q.2 ∧ CellsSmall q.2 ∧
      (∃ W' t, Grown W W' ∧ q.1 = { W' with table := t, finished := W'.finished.set id true } ∧
        t.places = W'.table.places ∧ t.index = W'.table.index ∧
        ∃ r', t.records.val = W'.table.records.val.set id.val r') ∧
      ∃ ps', ps <+: ps' ∧ WorldLedger nodes P A N U heap1 q.2 q.1 w wid ps' T rs G ∧
        q.1.finished.val[id.val]? = some true ⦄ := by
  apply spec_mono (materialize_ledger_slots E h64 hf hwe hw hcs h hc hfid hfc hv hcov hroom)
  rintro q ⟨-,ext,wf,small,growth,out,pre,state,fin,-⟩
  exact ⟨ext,wf,small,growth,out,pre,state,fin⟩

/-- A world padded by no place is the world. -/
theorem padded_zero {W W' : eval.query.world.World} (h : Padded W W' 0) : W' = W := by
  obtain ⟨t, c, sw, f, wt, a, rfl, hc, hs, hf, hwt, ha, ht, -, -⟩ := h
  have e1 : t = W.table := ht rfl
  have e2 : c = W.canon := (alloc.vec.Vec.eq_iff _ _).mpr (by simpa using hc)
  have e3 : sw = W.swaps := (alloc.vec.Vec.eq_iff _ _).mpr (by simpa using hs)
  have e4 : f = W.finished := (alloc.vec.Vec.eq_iff _ _).mpr (by simpa using hf)
  have e5 : wt = W.waiting := (alloc.vec.Vec.eq_iff _ _).mpr (by simpa using hwt)
  have e6 : a = W.asked := (alloc.vec.Vec.eq_iff _ _).mpr (by simpa using ha)
  subst e1 e2 e3 e4 e5 e6
  rfl

/-- Looking up an occupied slot returns its original index and world. -/
theorem world_id_of_slot {w : World} {wid : Bool} (hwe : WfExprs nodes) {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {W : eval.query.world.World} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {i : Nat} (hi : ps[i]? = some π)
    (room : ps.length + 2 ≤ Usize.max) :
    W.id p ⦃ r => r.1.val = i ∧ r.2 = W ⦄ := by
  refine spec_mono (world_id_spec hwe hw h hp room) ?_
  rintro ⟨id,W1⟩ ⟨out,change,atId,_,pad,_⟩
  rcases change with rfl | ⟨absent,_⟩
  · exact ⟨(List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atId).1 h.table.2.1).mp (atId.trans hi.symm),padded_zero (by simpa using pad)⟩
  · exact (absent (List.mem_of_getElem? hi)).elim

/-- The selected finished slot and the exact record copied out of it. -/
def StoredCopy (nodes : List ir.program.Node) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (π : Place) (r : eval.query.table.Record) (a : ARec) : Prop :=
  ∃ i : Nat, ∃ src : eval.query.table.Record, ps[i]? = some π ∧ W.finished.val[i]? = some true ∧
    W.table.records.val[i]? = some src ∧ RecordRep nodes heap ps src a ∧ src.copy = ok r


/-- Recall of a finished slot copies the stored record and preserves every physical slot. -/
theorem recall_finished_slot {w : World} {wid : Bool} (hn : WfExprs nodes)
    {heap W ps T} (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p π} {i : Nat} (place : PlaceRep nodes heap p π) (slot : ps[i]? = some π)
    (finished : W.finished.val[i]? = some true)
    (room : 4 * (heap.cells.val.length + ps.length) + 2 ≤ Usize.max) :
    W.recall heap p ⦃ q => ∃ copy a, q = (.Ok copy,W,heap) ∧
      RecordRep nodes heap ps copy a ∧ ARec.Rep w π a ∧ FinRec nodes W heap ps π a ∧
      StoredCopy nodes W heap ps π copy a ⦄ := by
  unfold eval.query.world.World.recall
  refine spec_bind (world_id_of_slot hn hw world place slot (by omega)) ?_
  rintro ⟨j,W1⟩ ⟨index,rfl⟩
  have fin : W1.finished.val[j.val]? = some true := by simpa only [index] using finished
  simp only [Std.uncurry_apply_pair,vec_index_ok fin,bind_ok,↓reduceIte]
  have atSlot : ps[j.val]? = some π := by simpa only [index] using slot
  refine spec_bind (placeTable_record_spec world.table (List.getElem?_eq_some_iff.mp atSlot).1) ?_
  intro r stored
  obtain ⟨a,rep,exactRecord⟩ := world.finished j.val π r atSlot fin stored
  have size := recSize_le rep
  refine spec_bind (with_call (record_copy_spec rep (by omega))) ?_
  rintro copy ⟨call,copied⟩
  exact (spec_ok _).mpr ⟨copy,a,rfl,copied,exactRecord,⟨j.val,r,atSlot,fin,stored,rep⟩,
    j.val,r,atSlot,fin,stored,rep,call⟩

/-- **The cover that `materialize` needs, from `DecCover`**: a place decided for another canonical
place, finished, has swaps whose undoing on the record of the canonical place is covered. -/
theorem matCover_of_inv {w : World} {wid : Bool} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {rs : Runs}
    {G : List SObj} {eligible : Finset Place} (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G eligible) {id c : Usize}
    (hc : W.canon.val[id.val]? = some (some c)) (hfc : W.finished.val[c.val]? = some true)
    (hne : c.val ≠ id.val) {v : alloc.vec.Vec eval.query.canon.Swap}
    (hv : W.swaps.val[id.val]? = some v) :
    ∀ ks a0 r, SwapsRep heap v.val ks → W.table.records.val[c.val]? = some r →
      RecordRep nodes heap ps r a0 → MatCover nodes (U.atMemo T) (Kq P A N) ks a0 := by
  intro ks a0 r hks hr hra
  obtain ⟨v', ks', π', hv', hks', hπ', hm⟩ := h.mat id.val c hc hne
  rw [hv] at hv'
  cases hv'
  rw [swapsRep_fun hks hks']
  obtain ⟨a, hra', har⟩ := h.rep.finished c.val π' r hπ' hfc hr
  rw [recordRep_fun hra hra']
  obtain ⟨_,_,_,_,_,_,_,_,_,_,canonical,_⟩ := h.rep.canon id.val c hc
  exact hm a har (inverseSource_finished h.rep h.fams hπ' canonical
    ⟨c.val,r,hπ',hfc,hr,hra'⟩)

/-- **`World::recall` in the ledger**: the record of a place of the universe when it is known,
exact for the place: its own when finished, else that of its finished canonical place with its
swaps undone (`materialize`, covered by `MatOk`); the world keeps its ledger. -/
theorem recall_ledger_spec {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {wid : Bool} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heap1)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs G)
    {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.recall W heap p ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ CellsSmall q.2.2 ∧
      ∃ ps', ps <+: ps' ∧ π ∈ ps' ∧ WorldLedger nodes P A N U heap1 q.2.2 q.2.1 w wid ps' T rs G ∧
        (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a) ∧
        (∀ e, q.1 = .Err e → e = p) ⦄ := by
  unfold eval.query.world.World.recall
  step with world_id_ledger_spec hf hwe hw h hp hπ (by omega) as
    ⟨id, W1, ps1, hps1, hid, h1, hpad, hpre⟩
  have hL1 := ledger_load h1.ledger hw hf
  unfold wlR at hL1
  have hidl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid).1
  have hmem : π ∈ ps1 := List.mem_of_getElem? hid
  have hfl : id.val < W1.finished.val.length := by rw [h1.rep.finishedLen]; exact hidl
  obtain ⟨b, hb⟩ : ∃ b, W1.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
  rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl : id.val < W1.canon.val.length := by rw [h1.rep.canonLen]; exact hidl
    obtain ⟨o, ho⟩ : ∃ o, W1.canon.val[id.val]? = some o := ⟨_, List.getElem?_eq_getElem hcl⟩
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr ho, bind_ok]
    cases o with
    | none =>
      refine (spec_ok _).mpr ⟨heapExtends_refl _, hw, hcs, ps1, hpre, hmem, h1,
        fun r e => ?_, fun e he => ?_⟩
      · cases e
      · injection he with he
        exact he.symm
    | some c =>
      dsimp only
      have hsame : ps1 = ps ∧ W1 = W := by
        rcases hps1 with e | ⟨hn, e⟩
        · subst e
          exact ⟨rfl, padded_zero (by simpa using hpad)⟩
        · exfalso
          subst e
          have flags := fresh_id_flags h.rep hn hid (by simpa using hpad)
          rw [flags.2.2] at ho
          cases ho
      obtain ⟨rfl, rfl⟩ := hsame
      obtain ⟨π0, π', v, ks, hπ0, hπ', hv, -, -, -, -, -⟩ := h1.rep.canon id.val c ho
      have hcl2 : c.val < W1.finished.val.length := by
        rw [h1.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp hπ').1
      obtain ⟨b1, hb1⟩ : ∃ b, W1.finished.val[c.val]? = some b :=
        ⟨_, List.getElem?_eq_getElem hcl2⟩
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb1, bind_ok]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (spec_ok _).mpr ⟨heapExtends_refl _, hw, hcs, ps1, hpre, hmem, h1,
          fun r e => ?_, fun e he => ?_⟩
        · cases e
        · injection he with he
          exact he.symm
      · simp only [↓reduceIte]
        refine spec_bind (materialize_ledger_spec E h64 hf hwe hw hcs h1 ho hb hb1 hv
          (matCover_of_inv h1 ho hb1 (fun e => by rw [e, hb] at hb1; cases hb1) hv) hroom) ?_
        rintro ⟨W2, heap2⟩ ⟨he2, hw2, hcs2, -, ps2, hps2, h2, hf2⟩
        dsimp only at he2 hw2 hcs2 hps2 h2 hf2
        have hid2 : ps2[id.val]? = some π := getElem?_of_prefix hps2 hid
        have hidl2 : id.val < ps2.length := (List.getElem?_eq_some_iff.mp hid2).1
        have hL2 := ledger_load h2.ledger hw2 hf
        unfold wlR at hL2
        refine spec_bind (placeTable_record_spec h2.rep.table hidl2) ?_
        intro r hr
        obtain ⟨a, hra, har⟩ := h2.rep.finished id.val π r hid2 hf2 hr
        obtain ⟨hsz, hsz'⟩ := recSize_le hra
        refine spec_bind (record_copy_spec hra (by omega)) ?_
        intro r1 hr1
        refine (spec_ok _).mpr ⟨he2, hw2, hcs2, ps2, hpre.trans hps2, List.mem_of_getElem? hid2,
          h2, fun r' e => ?_, fun e he => ?_⟩
        · injection e with e
          subst e
          exact ⟨a, hr1, har⟩
        · cases he
  · simp only [↓reduceIte]
    refine spec_bind (placeTable_record_spec h1.rep.table hidl) ?_
    intro r hr
    obtain ⟨a, hra, har⟩ := h1.rep.finished id.val π r hid hb hr
    obtain ⟨hsz, hsz'⟩ := recSize_le hra
    refine spec_bind (record_copy_spec hra (by omega)) ?_
    intro r1 hr1
    refine (spec_ok _).mpr ⟨heapExtends_refl _, hw, hcs, ps1, hpre, hmem, h1,
      fun r' e => ?_, fun e he => ?_⟩
    · injection e with e
      subst e
      exact ⟨a, hr1, har⟩
    · cases he

/-! ## New hash-consed objects -/

/-- **New objects in the ledger**: a grown heap whose new cells are as many as a list of distinct
objects of the universe, each held by a cell of the grown heap and by none of the heap before,
keeps the ledger with the objects added to `G`. -/
theorem ledger_growPaid {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (he : HeapExtends heap heap')
    {os : List SObj} (hnd : os.Nodup) (hU : ∀ o ∈ os, o ∈ U.obj ∨ o ∈ U.paidObjs T)
    (hheld : ∀ o ∈ os, ∃ i, ObjRep nodes heap' i o)
    (hnew : ∀ o ∈ os, ∀ i, ¬ ObjRep nodes heap i o)
    (hc : heap'.cells.val.length = heap.cells.val.length + os.length) :
    LedgerInv nodes P A N U heap1 W heap' ps T rs (G ++ os) :=
  { cells := by
      have := hl.cells
      have := held_reqOut_grow (U := U) (G := G) he hnew
      rw [List.length_append]; omega
    reqSub := hl.reqSub
    obj := fun o ho => (List.mem_append.mp ho).elim (hl.obj o) (hU o)
    robj := hl.robj
    objNodup := List.nodup_append.mpr ⟨hl.objNodup, hnd, fun x hx y hy hxy => by
      obtain ⟨i, hi⟩ := hl.objHeld x hx
      exact hnew y hy i (hxy ▸ hi)⟩
    objHeld := fun o ho => (List.mem_append.mp ho).elim
      (fun ho => by obtain ⟨i, hi⟩ := hl.objHeld o ho; exact ⟨i, objRep_mono he hi⟩) (hheld o)
    runs := hl.runs, runCount := hl.runCount
    memo := fun x hx => by
      obtain ⟨o, ho, hr⟩ := hl.memo x hx
      exact ⟨o, ho, memoRel_mono he hr⟩
    memoNodup := hl.memoNodup, places := hl.places, psNodup := hl.psNodup, roots := hl.roots
    reached := fun x hx => by
      obtain ⟨R, hR, hr⟩ := hl.reached x hx
      exact ⟨R, hR, reachRel_mono he hr⟩
    reachedNodup := hl.reachedNodup
    reachedCard := hl.reachedCard }

theorem ledger_growR {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (he : HeapExtends heap heap')
    {os : List SObj} (hnd : os.Nodup) (hU : ∀ o ∈ os, o ∈ U.obj ∨ o ∈ U.robj T)
    (hheld : ∀ o ∈ os, ∃ i, ObjRep nodes heap' i o)
    (hnew : ∀ o ∈ os, ∀ i, ¬ ObjRep nodes heap i o)
    (hc : heap'.cells.val.length = heap.cells.val.length + os.length) :
    LedgerInv nodes P A N U heap1 W heap' ps T rs (G ++ os) :=
  ledger_growPaid hl he hnd (fun o ho => (hU o ho).imp_right (Finset.mem_union_left _))
    hheld hnew hc

/-- **New objects of the universe in the ledger** (`ledger_growR` with objects of `U.obj`). -/
theorem ledger_grow {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (he : HeapExtends heap heap')
    {os : List SObj} (hnd : os.Nodup) (hU : ∀ o ∈ os, o ∈ U.obj)
    (hheld : ∀ o ∈ os, ∃ i, ObjRep nodes heap' i o)
    (hnew : ∀ o ∈ os, ∀ i, ¬ ObjRep nodes heap i o)
    (hc : heap'.cells.val.length = heap.cells.val.length + os.length) :
    LedgerInv nodes P A N U heap1 W heap' ps T rs (G ++ os) :=
  ledger_growR hl he hnd (fun o ho => Or.inl (hU o ho)) hheld hnew hc

/-- **The keys made by `path_of`, `zero_to_one` and `swap_path` in the ledger**: their new cells
(`NewPrefixes`) are new prefixes of the key made, one cell each (`newPrefixes_count`); with every
new prefix of the key in the universe of the objects, the ledger holds with them added to `G`. -/
theorem ledger_newPrefixesPaid {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') {k : Key} (hn : NewPrefixes heap heap' k)
    (hU : ∀ k', k' <+: k → (∀ i, ¬ PathRep heap i k') →
      SObj.key k' ∈ U.obj ∨ SObj.key k' ∈ U.paidObjs T) :
    ∃ ks : List Key, (∀ k' ∈ ks, k' <+: k) ∧
      LedgerInv nodes P A N U heap1 W heap' ps T rs (G ++ ks.map SObj.key) := by
  obtain ⟨ks, hnd, hks, hc⟩ := newPrefixes_count hw' he hn
  refine ⟨ks, fun k' hk' => (hks k' hk').1, ledger_growPaid hl he
    (hnd.map fun _ _ h => by injection h) ?_ ?_ ?_ (by rw [List.length_map]; exact hc)⟩
  · intro o ho
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp ho
    exact hU k' (hks k' hk').1 (hks k' hk').2.1
  · intro o ho
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp ho
    exact (hks k' hk').2.2
  · intro o ho i hi
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp ho
    exact (hks k' hk').2.1 i hi

theorem ledger_newPrefixesR {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') {k : Key} (hn : NewPrefixes heap heap' k)
    (hU : ∀ k', k' <+: k → (∀ i, ¬ PathRep heap i k') →
      SObj.key k' ∈ U.obj ∨ SObj.key k' ∈ U.robj T) :
    ∃ ks : List Key, (∀ k' ∈ ks, k' <+: k) ∧
      LedgerInv nodes P A N U heap1 W heap' ps T rs (G ++ ks.map SObj.key) :=
  ledger_newPrefixesPaid hl hw' he hn fun k' hk' hno =>
    (hU k' hk' hno).imp_right (Finset.mem_union_left _)

/-- `ledger_newPrefixesR` with keys of `U.obj`. -/
theorem ledger_newPrefixes {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs G) (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') {k : Key} (hn : NewPrefixes heap heap' k)
    (hU : ∀ k', k' <+: k → (∀ i, ¬ PathRep heap i k') → SObj.key k' ∈ U.obj) :
    ∃ ks : List Key, (∀ k' ∈ ks, k' <+: k) ∧
      LedgerInv nodes P A N U heap1 W heap' ps T rs (G ++ ks.map SObj.key) :=
  ledger_newPrefixesR hl hw' he hn fun k' hk' hno => Or.inl (hU k' hk' hno)

end Ledger

/-- The actual lookup that appended an ordinary operand at its original
frame. The returned slot is represented in the augmented physical table. -/
def InternAt (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (T : List Key) (p : Place) : Prop :=
  ∃ (W : eval.query.world.World), ∃ heap before raw, ∃ (id : Usize), ∃ W',
    W.ctx = ctx ∧ WorldRep nodes heap W w wid before T ∧ PlaceRep nodes heap raw p ∧
    W.id raw = ok (id,W') ∧ p ∉ before ∧ (before ++ [p])[id.val]? = some p ∧
    WorldRep nodes heap W' w wid (before ++ [p]) T

theorem fresh_slot_index {before out : List Place} {p : Place} (pre : before <+: out)
    (fresh : p ∉ before) (inside : p ∈ out) : ∃ j, before.length ≤ j ∧ out[j]? = some p := by
  obtain ⟨j,atJ⟩ := List.getElem?_of_mem inside
  refine ⟨j,?_,atJ⟩
  by_contra! early
  have held := List.getElem?_eq_getElem early
  exact fresh (List.mem_of_getElem? (held.trans ((getElem?_of_prefix pre held).symm.trans atJ)))

/-- A fresh final image has a concrete materialization call, its raw
input slot, and its position beyond the input table. -/
def InverseAt (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (out : eval.query.world.World) (heapOut : eval.heap.Heap) (slots : List Place) (src p : Place) : Prop :=
  ∃ (W : eval.query.world.World), ∃ heap before, ∃ (id c : Usize), WorldRep nodes heap W w wid before T ∧
    before[id.val]? = some src ∧ W.materialize heap id c = ok (out,heapOut) ∧ before <+: slots ∧ p ∉ before ∧
    W.canon.val[id.val]? = some (some c) ∧ c.val ≠ id.val ∧
    ∃ j, before.length ≤ j ∧ slots[j]? = some p

end Lemma.Link.QueryWorld
