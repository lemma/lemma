module
public import Proofs.ExecutionTableCommit

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Merge

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom TableSpec

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {h out : heap.Heap} {id : Usize} {nodes : List ir.program.Node}
    {rows : Slice heap.Row} {values : Slice Usize} {index : keyed.KeyedIndex}

/-- The lookup is published only after the registry, both payloads,
the cell and its mapping have all been granted. -/
theorem TableHost.publish {state : M} {prior : List Event}
    (b : TableHost host m live) (buf : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (wf : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (valid : DraftValid h (.Keyed rows values))
    (parts : ∀ j ∈ draftParts (.Keyed rows values), j < h.cells.val.length)
    (rl : List (Instance × List Value))
    (hrows : RowsRep nodes h (values.val.map (·.val)) rows.val rl)
    (hlast : RowsKeyParts rl)
    (small : rows.val.length + 2 ≤ Usize.max)
    (original : keyed.intern_table h rows values = ok (id,out)) :
    ∃ writes, TableCost h.cells.val.length rows.val.length values.val.length b.word.val writes ∧
      ∃ next, (h.try_table host rows values state = ok (.Ok id,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_table host rows values state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨hit,find,found⟩ := spec_imp_exists (find_spec h (.Keyed rows values) wf.inv.index)
  simp only [heap.Heap.try_table,find,bind_ok]
  cases hit with
  | some k =>
    obtain ⟨c,atId,-⟩ := found
    have old : k ≠ h.cells.len := by
      have := (List.getElem?_eq_some_iff.mp atId).1
      intro eq
      simp [eq] at this
    simp [keyed.intern_table,heap.Heap.intern,find,old,uncurry] at original
    obtain ⟨rfl,rfl⟩ := original
    exact ⟨[],.hit,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | none =>
    obtain ⟨a,build,s1,success | ⟨reason,built,bytes,denied⟩⟩ :=
      b.toConflictHost.index width b.positions b.pairSize here paid rows values rl hrows hlast small
    case inr =>
      refine ⟨a,.lookup build,s1,.inr ⟨reason,?_,?_⟩⟩
      · simp [built,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    obtain ⟨index,built,live1,paid1,-,direct⟩ := success
    obtain ⟨cell,indexes,mapping,intern,push,write,rfl⟩ :=
      table_components wf room valid parts find direct original
    simp only [built,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    have few := wf.inv.few
    obtain ⟨ra,rc,phys⟩ := b.rowChunks h rows.len live1 paid1
    have row : PayloadWrites h.cells.val.length rows.val.length 24
        (rangeWrites ra rc b.chunkHeader b.record h.rows rows.len) :=
      .range b.headerBytes b.recordBytes few.2.2.2.1 (by simp)
    obtain ⟨⟨decision,chunks,s2⟩,reserve,same,status⟩ :=
      spec_imp_exists (try_chunk phys live1 paid1 width (by have := few.2.2.2.1; omega))
    change chunks = h.rows at same
    subst chunks
    simp only [reserve,bind_ok,uncurry]
    cases decision with
    | Err reason =>
      refine ⟨_,.rowData build row,s2,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok rb =>
      obtain ⟨rowData,live2,paid2⟩ := status
      obtain ⟨fa,fc,phys⟩ := b.idChunks h values.len live2 paid2
      have fields : PayloadWrites h.cells.val.length values.val.length 8
          (rangeWrites fa fc b.chunkHeader b.word h.ids values.len) :=
        .range b.headerBytes b.table.wordSize few.1 (by simp)
      obtain ⟨⟨decision,chunks,s3⟩,reserve,same,status⟩ :=
        spec_imp_exists (try_chunk phys live2 paid2 width (by have := few.1; omega))
      change chunks = h.ids at same
      subst chunks
      simp only [reserve,bind_ok,uncurry]
      cases decision with
      | Err reason =>
        refine ⟨_,.fieldData build row fields,s3,.inr ⟨reason,?_,?_⟩⟩
        · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · simpa only [← List.append_assoc] using status
      | Ok fb =>
        obtain ⟨fieldData,live3,paid3⟩ := status
        obtain ⟨g,registry⟩ := b.indexes h.lookups live3
        have fewIndexes := wf.lookups.2.1.1
        obtain ⟨⟨decision,s4,v⟩,reserve,same,status⟩ :=
          spec_imp_exists (Growth.reserve_next registry live3 paid3 width (by omega))
        change v = h.lookups at same
        subst v
        simp only [reserve,bind_ok,uncurry]
        cases decision with
        | Err reason =>
          refine ⟨_,.registrySlot build row fields ⟨g,_,_,fewIndexes,b.registrySize,rfl⟩,
            s4,.inr ⟨reason,?_,?_⟩⟩
          · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          · simpa only [← List.append_assoc,List.append_nil] using growthStop_of status.1 (status.2 [])
        | Ok =>
          obtain ⟨live4,paid4,-⟩ := status
          obtain ⟨growth,cap,physical⟩ :=
            buf.magnitudes.bare (h := h) (.Keyed rows values) live4 paid4 room
          have space := reserve_cell_same (g := growth) (capacity := cap) (cell := buf.cell)
            (word := buf.word) width live4 paid4 intern find
            (by simpa using physical.slots find)
            (by simpa using physical.cells find s4 (by simpa using live4))
          have charge : Collection h.cells.val.length 0 4
              (newCellEvents cap growth buf.cell buf.word h) := by
            have base := Collection.bare (length := 0) (size := 4) (cap := cap) (g := growth)
              (h := h) (d := .Keyed rows values) buf.magnitudes.cellSize buf.magnitudes.wordSize
              (Nat.le_refl _)
            simpa [bareEvents,cellStorage,find,okOpt,newCellEvents] using base
          obtain ⟨s5,success | ⟨reason,refused,stop⟩⟩ := space
          case inr =>
            refine ⟨_,.cellSlot build row fields ⟨g,_,_,fewIndexes,b.registrySize,rfl⟩ charge,
              s5,.inr ⟨reason,?_,?_⟩⟩
            · simp [refused,uncurry,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
            · simpa only [← List.append_assoc] using stop
          obtain ⟨grow,ready,reserved,grew,insert,live5,paid5⟩ := success
          have slots : h.lookup_of.entries.val.length < h.cells.val.length + 1 := by
            have := wf.lookups.2.1.2.1
            omega
          obtain ⟨f,mark,s6,final⟩ := b.table.mark width live5 paid5 slots write
          refine ⟨_,.publish build row fields ⟨g,_,_,fewIndexes,b.registrySize,rfl⟩ charge mark,s6,?_⟩
          simp only [reserved,bind_ok,uncurry,← List.append_assoc]
          rcases final with ⟨stored,alive,grants⟩ | ⟨reason,refused,stop⟩
          · refine .inl ⟨?_,alive,grants⟩
            simp only [stored,bind_ok,massert,ite_true,uncurry]
            exact table_ready s6 mapping few room grew insert push rowData fieldData
          · refine .inr ⟨reason,?_,stop⟩
            simp [refused,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]

end Lemma.Ir.Execution
