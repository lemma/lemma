module
public import Proofs.Plan.TypeStart
public import Proofs.Plan.IndexStorage

/-! The Core calls used when adding an absent key to a runtime row index. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec TableSpec eval.table

variable {M T : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry stride : Usize} {values entries : Growth}

/-- The first row needs the initial slots. Later additions retain the index. -/
def rowStart (host : eval.storage.Storage M) (state : M) (first : Bool) (t : KeyTable) :=
  if first then KeyTable.try_new host state else ok (.Ok t,state)

private theorem rowStart_checked {first : Bool} {t : KeyTable}
    (slots : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (init : first = true → KeyTable.new = ok t) :
    (CopyTrace.checked m live).Returns (prior ++ if first then typeStart word.val else [])
      (rowStart host state first t) t := by
  cases first
  · simp only [Bool.false_eq_true,ite_false,List.append_nil]
    exact ⟨state,.inl ⟨rfl,here,passed⟩⟩
  · exact checked_new_index slots here passed width (init rfl)

/-- Each lookup returns the insertion position of its value. -/
structure RowAligned (t : KeyTable) (v : alloc.vec.Vec T) : Prop where
  valid : WfKeyTable t
  length : t.entries.val.length = v.val.length
  position : ∀ (i : Nat) (e : KeyEntry), t.entries.val[i]? = some e → e.value.val = i

theorem RowAligned.empty {t : KeyTable} (fresh : KeyTable.new = ok t) :
    RowAligned t (alloc.vec.Vec.new T) := by
  obtain ⟨index,built,empty,valid⟩ := spec_imp_exists TableSpec.new_spec
  cases ok_injective (built.symm.trans fresh)
  refine ⟨valid,by simp [empty],?_⟩
  simp [empty]

/-- A hit needs no insertion or reservation. Reading or replacing its value
uses an existing position. -/
theorem RowAligned.hit {t : KeyTable} {v : alloc.vec.Vec T}
    (h : RowAligned t v) {key : Usize × Usize × Usize} {i : Usize}
    (hit : t.get key = ok (some i)) :
    i.val < v.val.length ∧ ∀ x : T, RowAligned t (v.set i x) := by
  rw [get_eq t key h.valid,ok.injEq,Option.map_eq_some_iff] at hit
  obtain ⟨e,found,rfl⟩ := hit
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  constructor
  · rw [h.position _ _ atJ,← h.length]
    exact (List.getElem?_eq_some_iff.mp atJ).choose
  · intro x
    exact ⟨h.valid,by simp [h.length],h.position⟩

private theorem RowAligned.append {t out : KeyTable} {v row : alloc.vec.Vec T}
    (h : RowAligned t v) (valid : WfKeyTable out)
    {key : Usize × Usize × Usize} (rows : out.entries.val = t.entries.val ++ [⟨key,v.len⟩])
    {x : T} (pushed : row.val = v.val ++ [x]) :
    RowAligned out row := by
  refine ⟨valid,by simp [rows,pushed,h.length],?_⟩
  intro i e found
  rw [rows] at found
  by_cases lt : i < t.entries.val.length
  · rw [List.getElem?_append_left lt] at found
    exact h.position _ _ found
  rw [List.getElem?_append_right (by omega)] at found
  have eq : i = t.entries.val.length := by
    have := (List.getElem?_eq_some_iff.mp found).choose
    simp only [List.length_singleton] at this
    omega
  subst i
  simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at found
  subst e
  exact (alloc.vec.Vec.len_val _).trans h.length.symm

/-- At the word boundary the dense reservation fails before asking the
allocator or touching any slot. -/
theorem rowIndexFull (host : eval.storage.Storage M) (state : M)
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (v : alloc.vec.Vec T) (full : v.val.length = Usize.max) :
    eval.storage.reserve_index host state v v.len = ok (.Err .Index,state,v) ∧
    ResourceFailureAt m (prior ++ [.index (v.val.length + 1)]) (.index (v.val.length + 1)) := by
  have add := passed.checked_add width v.len 1#usize
  cases he : v.len.checked_add 1#usize with
  | none =>
    rw [he] at add
    refine ⟨?_,?_⟩
    · simp [eval.storage.reserve_index,eval.storage.reserve_index_for,he,lift]
    · simpa [alloc.vec.Vec.len_val] using add []
  | some count =>
    rw [he] at add
    have limit : count.val ≤ Usize.max := by scalar_tac
    have eq := add.1
    simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length,full] at eq
    simp at eq
    omega

/-- A miss reserves the dense value before the first slot table, the key
entry and any replacement slots. The push uses the backed slot. A stop at
any earlier operation leaves the old value sequence and key entries intact. -/
theorem checkedRowAdd {first : Bool} {t : KeyTable} {v : alloc.vec.Vec T}
    {key : Usize × Usize × Usize}
    (width : m.bits = Usize.numBits) (slots : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior)
    (init : first = true → KeyTable.new = ok t)
    (aligned : RowAligned t v)
    (miss : t.get key = ok none)
    (room : v.val.length < Usize.max)
    (physical : values.At host m live stride state prior v)
    (index : ∀ s, let seen := prior ++ values.push stride.val v.val.length ++
        (if first then typeStart word.val else [])
      live s seen → Passed m seen → entries.At host m live entry s seen t.entries)
    (value : T) :
    let start := prior ++ values.push stride.val v.val.length
    let indexed := start ++ (if first then typeStart word.val else [])
    let history := indexed ++ keyInsertEvents entries entry word t key
    (∃ next reason, eval.storage.reserve_index host state v v.len = ok (.Err reason,next,v) ∧
      GrowthStop m history reason) ∨
    ∃ held cap, eval.storage.reserve_index host state v v.len = ok (.Ok (),held,v) ∧
      Backed host state held v (v.val.length + 1) cap ∧
      ((∃ next reason, rowStart host held first t = ok (.Err reason,next) ∧ GrowthStop m history reason) ∨
       ∃ openState, rowStart host held first t = ok (.Ok t,openState) ∧
         ((∃ next reason, KeyTable.try_insert host t key v.len openState = ok (.Err reason,t,next) ∧
            GrowthStop m history reason) ∨
          ∃ next out row, KeyTable.try_insert host t key v.len openState = ok (.Ok true,out,next) ∧
            live next history ∧ Passed m history ∧ RowAligned out row ∧
            out.entries.val = t.entries.val ++ [⟨key,v.len⟩] ∧
            alloc.vec.Vec.push v value = ok row ∧ row.val = v.val ++ [value])) := by
  have valid := aligned.valid
  have rowsLen := aligned.length
  have absent : ∀ e ∈ t.entries.val, e.key ≠ key := by
    rw [get_eq t key valid,ok.injEq,Option.map_eq_none_iff,List.find?_eq_none] at miss
    intro e mem eq
    exact miss e mem ((keyIs_iff key e).mpr eq)
  obtain ⟨⟨action,held,cells⟩,reserve,same,decision⟩ := spec_imp_exists
    (Growth.reserve_next physical here passed width room)
  change cells = v at same
  subst cells
  dsimp only
  cases action with
  | Err reason =>
    refine .inl ⟨held,reason,reserve,?_⟩
    exact (growthStop_of decision.1 (decision.2 _)).extend _
  | Ok =>
    obtain ⟨alive,grants,cap,_,backed⟩ := decision
    refine .inr ⟨held,cap,reserve,backed,?_⟩
    obtain ⟨s,⟨opened,liveS,passS⟩ | ⟨reason,denied,bytes,failed⟩⟩ :=
      rowStart_checked slots alive grants width init
    · refine .inr ⟨s,opened,?_⟩
      obtain ⟨⟨added,out⟩,insert,change,validOut⟩ := spec_imp_exists
        (insert_spec' t key v.len valid (by intro; omega))
      rcases change with ⟨rfl,_,rows⟩ | ⟨_,⟨e,mem,eq⟩,_⟩
      · obtain ⟨next,done | ⟨reason,stop,fail⟩⟩ := insert_at width slots liveS passS
          (fun _ => index s liveS passS) insert
        · obtain ⟨row,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v value room)
          exact .inr ⟨next,out,row,done.1,done.2.1,done.2.2,
            aligned.append validOut rows contents,rows,push,contents⟩
        · exact .inl ⟨next,reason,stop,fail⟩
      · exact absurd eq (absent e mem)
    · refine .inl ⟨s,reason,denied,?_⟩
      apply GrowthStop.extend
      rcases failed with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

end Lemma.Link.PlanRoom
