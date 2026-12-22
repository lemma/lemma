module
public import Proofs.ExecutionChunk
public import Proofs.ExecutionCells
public import Proofs.Heap.InternIndex

/-! Literal payloads are reserved as one contiguous range. A miss cannot
publish the range until every allocation for the new cell has succeeded. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word count : Usize}
    {g : Growth} {capacity a b : Nat} {h out : heap.Heap} {d : heap.Draft} {id : Usize}

theorem large_count {p : math.rationals.Parts} (valid : Rational.Valid (.Large p)) :
    let a := p.numerator.limbs.deref
    let b := p.denominator.limbs.deref
    ∃ count, a.len.checked_add b.len = some count ∧
      count.val = a.val.length + b.val.length ∧ count.val ≤ 2048 := by
  dsimp only
  have fit := large_limbs valid
  have max := chunk_le_max
  have sum := Usize.checked_add_bv_spec p.numerator.limbs.deref.len p.denominator.limbs.deref.len
  cases eq : p.numerator.limbs.deref.len.checked_add p.denominator.limbs.deref.len
    <;> rw [eq] at sum
  · change Usize.max < _ at sum
    simp only [Slice.len_val,Slice.length,deref_val] at sum
    omega
  · rename_i count
    have length : count.val = p.numerator.limbs.deref.val.length + p.denominator.limbs.deref.val.length := by
      simpa only [Slice.len_val] using sum.2.1
    exact ⟨_,rfl,length,by simpa only [length,deref_val] using fit⟩

inductive WordRange : heap.Draft → Usize → Prop where
  | text (s : Slice U32) : WordRange (.Text s) s.len
  | number (negative : Bool) (n den : Slice U32) {count : Usize}
      (size : count.val = n.val.length + den.val.length) :
      WordRange (.Num (.Large negative n den)) count
  | ratio (negative : Bool) (n den : Slice U32) {count : Usize}
      (size : count.val = n.val.length + den.val.length) :
      WordRange (.Amount (.Large negative n den) .Ratio) count
  | measured (d : Slice (Usize × I64)) (negative : Bool) (n den : Slice U32) {count : Usize}
      (size : count.val = n.val.length + den.val.length) :
      WordRange (.Amount (.Large negative n den) (.Dimension d)) count
  | scale (owner m u : Usize) (negative : Bool) (n den : Slice U32) {count : Usize}
      (size : count.val = n.val.length + den.val.length) :
      WordRange (.Source owner (.ScalePositive m u (.Large negative n den))) count

/-- Publishing the new empty chunk before insertion gives exactly the
same cell, span and heap as the ordinary insertion. -/
theorem add_before_insert {rows : alloc.vec.Vec (alloc.vec.Vec U32)}
    (range : WordRange d count)
    (fresh : ¬ ∃ last, UsesTail h.words count last)
    (room : h.words.val.length < Usize.max)
    (added : h.words.push (alloc.vec.Vec.new U32) = ok rows) :
    heap.Heap.insert_new {h with words := rows} d = h.insert_new d := by
  have same : heap.Heap.place {h with words := rows} d = h.place d := by
    cases range with
    | text s =>
      have put := fresh_same core.marker.CopyU32
        (left := s) (right := Array.to_slice (Std.Array.empty U32))
        (by simp) fresh room added
      simp only [heap.Heap.place,lift_ok,bind_ok,put]
    | number neg n den size | ratio neg n den size | measured _ neg n den size =>
      have put := fresh_same core.marker.CopyU32 (left := n) (right := den) size fresh room added
      simp only [heap.Heap.place,heap.Heap.put_number,put]
    | scale _ _ _ neg n den size =>
      have put := fresh_same core.marker.CopyU32 (left := n) (right := den) size fresh room added
      simp only [heap.Heap.place,heap.Heap.put_req,heap.Heap.put_number,put]
  simp only [heap.Heap.insert_new,same]

/-- Every observation belongs to the allocation history at the call
that makes it. A hit makes no observations. -/
structure CellRoom (capacity : Nat) (g : Growth) (cell word : Usize)
    (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (state : M) (prior : List Event) (h : heap.Heap) (d : heap.Draft) (payload : List Event) : Prop where
  cells : h.find d = ok none → ∀ t, live t (prior ++ payload) →
    g.At host m live cell t (prior ++ payload) h.cells
  slots : h.find d = ok none → IndexCapacity capacity host m live word h
    (prior ++ payload ++ g.push cell.val h.cells.val.length)

/-- The selected chunk table is unchanged by reindexing. Publishing
a reserved empty chunk has the same effect as letting insertion choose
the fresh chunk itself. -/
structure PayloadLaw {T : Type} (ops : heap.Payload T)
    (region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T))
    (d : heap.Draft) (count : Usize) (original : alloc.vec.Vec (alloc.vec.Vec T)) : Prop where
  kept : ∀ h i, region {h with index := i} = region h
  prepare : ∀ {M : Type} {host : storage.Storage M} {h state r next},
    heap.try_chunk host (region h) count state = ok (r,region h,next) →
    ops.prepare host h count state = ok (r,h,next)
  publish : ∀ {h rows}, region h = original → (¬ ∃ last, UsesTail (region h) count last) →
    (region h).val.length < Usize.max → (region h).push (alloc.vec.Vec.new T) = ok rows →
    ∃ out, ops.publish h (alloc.vec.Vec.new T) = ok out ∧ out.insert_new d = h.insert_new d

theorem payload_same {T : Type} {ops : heap.Payload T}
    {region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T)}
    (law : PayloadLaw ops region d count (region h))
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : (region h).val.length < Usize.max)
    (ordinary : h.intern d = ok (id,out))
    (chunks : h.find d = ok none →
      ChunkHost a b header stride host m live state prior (region h) count)
    (physical : CellRoom capacity g cell word host m live state prior h d
      (rangeWrites a b header stride (region h) count)) :
    let payload := rangeWrites a b header stride (region h) count
    let history := prior ++ bareEvents capacity payload g cell word h d
    ∃ next, (h.try_payload ops host d count state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_payload ops host d count state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  have run := ordinary
  unfold heap.Heap.intern at run
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp run
  dsimp only
  unfold heap.Heap.try_payload bareEvents cellStorage
  rw [find,bind_ok,show okOpt (ok hit) = some hit from rfl]
  cases hit with
  | some k =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | none =>
    obtain ⟨⟨decision,v,mid⟩,reserve,same,status⟩ :=
      spec_imp_exists (try_chunk (chunks find) here paid width room)
    change v = region h at same
    subst v
    have prepared := law.prepare reserve
    simp only [prepared,bind_ok,uncurry,(show (some (none : Option Usize)).join = none from rfl),Option.map_none,Option.isSome_none,
      Bool.false_eq_true,ite_false]
    rw [← List.append_assoc]
    cases decision with
    | Err reason =>
      refine ⟨mid,.inr ⟨reason,?_,GrowthStop.extend status _⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok buffer =>
      obtain ⟨ready,alive,pass⟩ := status
      obtain ⟨next,⟨heap',start,grown,done,alive',pass'⟩ | ⟨reason,stop,failure⟩⟩ :=
        cell_space_same width alive pass ordinary find (physical.slots find)
          (physical.cells find mid alive)
      · refine ⟨next,.inl ⟨?_,alive',pass'⟩⟩
        have same : region heap' = region h := by
          rcases grown with rfl | eq
          · rfl
          · obtain ⟨_,rfl⟩ := grow_index_only eq
            exact law.kept ..
        cases ready with
        | keep =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,start,done,uncurry]
        | add fresh =>
          rw [← same] at room fresh
          obtain ⟨rows,insert,_⟩ := spec_imp_exists
            (alloc.vec.Vec.push_spec (region heap') (alloc.vec.Vec.new T) room)
          obtain ⟨out,publish,eq⟩ := law.publish same fresh room insert
          have withHeader := eq.trans done
          simp [core.result.Result.Insts.CoreOpsTry.branch,start,publish,withHeader,uncurry]
      · refine ⟨next,.inr ⟨reason,?_,failure⟩⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,stop,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem word_payload {original : alloc.vec.Vec (alloc.vec.Vec U32)}
    (range : WordRange d count) :
    PayloadLaw U32.Insts.Lemma_irEvalHeapPayload heap.Heap.words d count original := by
  constructor
  · intros; rfl
  · intro M host h state r next prepared
    simp [U32.Insts.Lemma_irEvalHeapPayload.prepare,prepared,uncurry]
  · intro h rows _ fresh fits pushed
    exact ⟨{h with words := rows},by simp [
      U32.Insts.Lemma_irEvalHeapPayload.publish,pushed],add_before_insert range fresh fits pushed⟩

theorem words_same (range : WordRange d count)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : h.words.val.length < Usize.max)
    (ordinary : h.intern d = ok (id,out))
    (chunks : h.find d = ok none →
      ChunkHost a b header stride host m live state prior h.words count)
    (physical : CellRoom capacity g cell word host m live state prior h d
      (rangeWrites a b header stride h.words count)) :
    let payload := rangeWrites a b header stride h.words count
    let history := prior ++ bareEvents capacity payload g cell word h d
    ∃ next, (h.try_payload U32.Insts.Lemma_irEvalHeapPayload host d count state = ok (.Ok id,out,next) ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, h.try_payload U32.Insts.Lemma_irEvalHeapPayload host d count state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  exact payload_same (word_payload range) width here paid room ordinary chunks physical

theorem list_payload {original : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (ts : Slice Usize) :
    PayloadLaw Usize.Insts.Lemma_irEvalHeapPayload heap.Heap.ids (.List ts) ts.len original := by
  constructor
  · intros; rfl
  · intro M host h state r next prepared
    simp [Usize.Insts.Lemma_irEvalHeapPayload.prepare,prepared,uncurry]
  · intro h rows _ fresh room pushed
    refine ⟨{h with ids := rows},by simp [
      Usize.Insts.Lemma_irEvalHeapPayload.publish,pushed],?_⟩
    have put := fresh_same core.marker.CopyUsize (left := ts)
      (right := Array.to_slice (Std.Array.empty Usize)) (by simp) fresh room pushed
    have same : heap.Heap.place {h with ids := rows} (.List ts) = h.place (.List ts) := by
      simp only [heap.Heap.place,lift_ok,bind_ok,put]
    simp only [heap.Heap.insert_new,same]

theorem instance_payload {original : alloc.vec.Vec (alloc.vec.Vec heap.Arg)}
    (defn path : Usize) (ts : Slice heap.Arg) :
    PayloadLaw heap.Arg.Insts.Lemma_irEvalHeapPayload heap.Heap.args (.Instance defn path ts) ts.len original := by
  constructor
  · intros; rfl
  · intro M host h state r next prepared
    simp [heap.Arg.Insts.Lemma_irEvalHeapPayload.prepare,prepared,uncurry]
  · intro h rows _ fresh room pushed
    refine ⟨{h with args := rows},by simp [
      heap.Arg.Insts.Lemma_irEvalHeapPayload.publish,pushed],?_⟩
    have put := fresh_same heap.Arg.Insts.CoreMarkerCopy (left := ts)
      (right := Array.to_slice (Std.Array.empty heap.Arg)) (by simp) fresh room pushed
    have same : heap.Heap.place {h with args := rows} (.Instance defn path ts) = h.place (.Instance defn path ts) := by
      simp only [heap.Heap.place,lift_ok,bind_ok,put]
    simp only [heap.Heap.insert_new,same]

end Lemma.Ir.Execution
