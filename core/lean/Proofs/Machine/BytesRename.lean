module
public import Proofs.Machine.BytesBuildStores
public import Proofs.Machine.BytesRebuild
public import Proofs.Machine.BytesCanon

/-! The two paired DFS stacks retain their high water through pops.
The local seen table starts empty. The shared memo extends its incoming
insertion history, including on an immediate hit. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.eval.query.canon Lemma.eval.table
open Lemma.Ir Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def Stacks (id : Nat) (path next : alloc.vec.Vec Usize) : Prop :=
  path.val.length = next.val.length ∧ path.val.length ≤ id + 1 ∧ GraphRoom (id+1) 8

theorem stackRoom {id : Nat} {p n : alloc.vec.Vec Usize} (limit : id < 2^55)
    (len : p.val.length = n.val.length) (le : p.val.length ≤ id + 1) : Stacks id p n :=
  ⟨len,le,graphRoom (by unfold VecFits isizeMax; omega) (by decide)⟩

abbrev BelowCursor := KeyTable × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Bool

def BelowSpace (h : eval.heap.Heap) (id root : Usize) : Prop :=
  (∀ path : Usize, ∀ k, PathRep h path.val k → ∃ v, SegmentSpace h path v) ∧
  ∃ pre first added seen p n keep, SegmentSpace h root pre ∧ KeyTable.new = ok first ∧
    first.insert (id,0#usize,0#usize) 0#usize = ok (added,seen) ∧
    History (fun (t,path,next,b) => all_below_loop.body h.cells h.ids h.words h.dims h.rows h.args
      h.enclosings h.types h.index h.lookups h.lookup_of pre t path next b)
      (fun z _ => IndexHistory first z.1 ∧ Stacks id.val z.2.1 z.2.2.1)
      (seen,p,n,keep) true

theorem belowSpace {h id root} (word : Usize.max = 2^64-1) (run : BelowWork h id root) :
    BelowSpace h id root := by
  obtain ⟨nodes,R,wf,hs,hp,cap,_,pre,first,added,seen,p,n,keep,read,new,ins,_,_,trace⟩ := run
  refine ⟨fun path k rep => ?_,pre,first,added,seen,p,n,keep,readSegments wf hp cap read,new,ins,?_⟩
  · obtain ⟨v,-,space,-⟩ := spec_imp_exists (segmentSpace wf rep cap)
    exact ⟨v,space⟩
  have paid (z : BelowCursor) (facts : Inserts first z.1 ∧ BelowInv h R id.val z) :
      IndexHistory first z.1 ∧ Stacks id.val z.2.1 z.2.2.1 := by
    obtain ⟨built,_,_,count,_,⟨fs,left,right,hd,chain,_,_⟩,_,_⟩ := facts
    have l := congrArg List.length left
    have r := congrArg List.length right
    simp only [List.length_map] at l r
    refine ⟨indexHistory word new built (by unfold graphLimit; omega),
      stackRoom (lt_of_lt_of_le (stands_lt hs) cap) (l.trans r.symm) ?_⟩
    rw [l]
    rcases hd with empty | head
    · simp [empty]
    simpa using (head_bound (bchain_lt wf chain) head).2
  clear read ins
  generalize (seen,p,n,keep) = start, true = answer at trace ⊢
  induction trace with
  | stop eq facts => exact .stop eq (paid _ facts)
  | more eq facts _ ih => exact .more eq (paid _ facts) ih

def CellSpace (first : KeyTable) (s : Swap) (id : Nat) (z : CellCursor)
    (step : ControlFlow CellCursor CellEnd) : Prop :=
  Stacks id z.2.2.1 z.2.2.2 ∧ Inserts first z.1 ∧ z.1.entries.val.length ≤ 2^56 ∧
    (∀ t, KeyTable.new = ok t → Inserts t first → IndexHistory t z.1) ∧
    match step with
    | .done t => t = (z.1,z.2.1)
    | .cont u => (u.1 = z.1 ∧ u.2.1 = z.2.1 ∧ z.2.2.1.val.length ≤ u.2.2.1.val.length) ∨
      ∃ top : Usize, ∃ c x key added, z.2.1.cells.val[top.val]? = some c ∧
        Renamer.build {memo := z.1} z.2.1 s top = ok (x,{memo := z.1},u.2.1) ∧
        Rebuild {memo := z.1} z.2.1 s top c ∧
        (∃ op, SelectedBuild {memo := z.1} z.2.1 s top c op ∧
          BuildWrites z.2.1 s top x u.2.1 op) ∧ z.1.insert key x = ok (added,u.1) ∧
        z.2.2.1.val.length = u.2.2.1.val.length + 1

def RenameSpace : RenameCheck := fun r h s id last final =>
  ∃ path next, History (fun (t,H,p,n) => Renamer.cell_loop.body s t H p n)
    (CellSpace r.memo s id.val) (r.memo,h,path,next) (last.memo,final)

theorem renameSpace {P : Program} {A N r h s id last final}
    (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (run : RenameRun P A N r h s id last final) : RenameSpace r h s id last final := by
  obtain ⟨nodes,a,b,B,p,n,wf,small,stands,ha,hb,cells,entries,trace⟩ := run
  have limit := cells_budget plan (show h.cells.val.length ≤ Hcells P A N by omega)
  have memoCap : Hren P A N ≤ 2^56 := by
    have := (RoomCount.queryRoom_terms P A N).2.1.trans plan
    unfold bKeyEntry roomCap at this
    omega
  have funded {z : CellCursor} (ledger : CellLedger h r s id.val B {memo := z.1} z.2.1) :
      z.2.1.cells.val.length ≤ Hcells P A N := by
    obtain ⟨alloc,used,_⟩ := ledger
    dsimp only at alloc used
    have mul := Nat.mul_le_mul_right B (show z.1.entries.val.length ≤
        r.memo.entries.val.length + missingR r s h id.val by omega)
    rw [Nat.add_mul] at mul
    omega
  have pay {z : CellCursor} {step} (pre : Inserts r.memo z.1)
      (grow : CellGrows nodes h r s id.val B {memo := z.1} z.2.1)
      (ledger : CellLedger h r s id.val B {memo := z.1} z.2.1)
      (path : CellPath nodes h s id.val {memo := z.1} z.2.2.1 z.2.2.2)
      (event : CellEvent nodes s z step)
      (post : ∀ u, step = .cont u → WfHeap nodes u.2.1 ∧ CellsSmall u.2.1 ∧
        u.2.1.cells.val.length ≤ Hcells P A N) : CellSpace r.memo s id.val z step := by
    obtain ⟨ext,now,ren,_,_,_,_,sizes⟩ := grow
    have used := ledger.2.1
    dsimp only at used
    have count : z.1.entries.val.length ≤ Hren P A N := by omega
    refine ⟨?_,pre,count.trans memoCap,fun t new built =>
      indexHistory word new (built.trans pre) (by unfold graphLimit; omega),?_⟩
    · apply stackRoom (lt_of_lt_of_le (stands_lt stands) limit)
      all_goals
        rcases path with ⟨l,r,_⟩ | ⟨fs,t,k,l,r,head,chain,_,_⟩
        · simp [l,r]
        have hl := congrArg List.length l
        have hr := congrArg List.length r
        have size := (head_bound (framesTo_lt wf chain) head).2
        simp only [List.length_map,List.length_append,List.length_singleton] at hl hr size
        omega
    cases step with
    | done t => exact event
    | cont u =>
      rcases event with same | ⟨top,c,x,key,added,hc,hs,kids,call,⟨op,choice,run⟩,ins,pop⟩
      · exact .inl same
      have fit := cells_budget plan (funded (z := z) ledger)
      obtain ⟨after,size,cap⟩ := post u rfl
      have bytes := heapBytes_of_cells after size (VecFits.mono (ledgerIndexFits plan) cap le_rfl)
      exact .inr ⟨top,c,x,key,added,hc,call,rebuild word now (sizes small) fit ren
        (heapExtends_path ext ha) (heapExtends_path ext hb) hc hs kids,
        ⟨op,choice,buildWrites word now (sizes small) after bytes (cells_budget plan cap) run⟩,ins,pop⟩
  refine ⟨p,n,?_⟩
  suffices ∀ z t, CellTrace nodes h r s id.val B z t → Inserts r.memo z.1 →
      History (fun (table,H,path,next) => Renamer.cell_loop.body s table H path next)
        (CellSpace r.memo s id.val) z t from this _ _ trace .refl
  intro z t hist
  induction hist with
  | stop eq facts =>
    obtain ⟨grow,ledger,path,event⟩ := facts
    exact fun pre => .stop eq (pay pre grow ledger path event (by intros u eq; cases eq))
  | @more z u t eq facts tail ih =>
    obtain ⟨grow,ledger,path,event⟩ := facts
    intro pre
    have next : CellGrows nodes h r s id.val B {memo := u.1} u.2.1 ∧
        CellLedger h r s id.val B {memo := u.1} u.2.1 := by
      cases tail with
      | stop _ facts | more _ facts _ => exact ⟨facts.1,facts.2.1⟩
    refine .more eq (pay pre grow ledger path event ?_) (ih ?_)
    · rintro v eq
      cases eq
      exact ⟨next.1.2.1,next.1.2.2.2.2.2.2.2 small,funded (z := u) next.2⟩
    rcases event with ⟨same,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,ins,_⟩
    · rw [same]; exact pre
    exact .step pre ins

end Lemma.Machine.GlobalBytes
