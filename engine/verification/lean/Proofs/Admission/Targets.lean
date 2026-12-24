module
public import Proofs.Plan.RowStorage
public import Proofs.Admission.Storage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec TableSpec PlanRoom plan.admission.evidence

variable {t u : Targets} {key : Usize × Usize × Usize}

theorem complete_from {i j : Usize} {v : alloc.vec.Vec Bool}
    (call : t.complete_loop i = ok (v,j)) (endAt : j.val = v.val.length) :
    ∀ k : Nat, i.val ≤ k → k < t.seen.val.length → t.seen.val[k]? = some true := by
  rw [Targets.complete_loop,loop] at call
  obtain ⟨step,body,rest⟩ := (bind_eq_ok ..).mp call
  unfold Targets.complete_loop.body at body
  by_cases more : i < t.seen.len
  · have lt : i.val < t.seen.val.length := by scalar_tac
    have read := List.getElem?_eq_getElem lt
    simp only [more,ite_true,vec_index_ok read,bind_ok] at body
    cases b : t.seen.val[i.val] with
    | false =>
      simp [b,ok.injEq] at body
      subst step
      cases ok_injective rest
      omega
    | true =>
      simp only [b,ite_true] at body
      obtain ⟨next,add,done⟩ := (bind_eq_ok ..).mp body
      cases ok_injective done
      obtain ⟨j2,inc,hj⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      cases ok_injective (inc.symm.trans add)
      simp at hj
      intro k lo hi
      by_cases eq : k = i.val
      · subst k
        exact read.trans (congrArg some b)
      exact complete_from (i := next) rest endAt k (by omega) hi
  · have le : t.seen.val.length ≤ i.val := by scalar_tac
    omega
termination_by t.seen.val.length - i.val
decreasing_by simp at hj; omega

theorem complete_hits (call : t.complete = ok true) :
    ∀ k : Nat, k < t.seen.val.length → t.seen.val[k]? = some true := by
  unfold Targets.complete at call
  obtain ⟨⟨v,j⟩,looped,done⟩ := (bind_eq_ok ..).mp call
  simp [uncurry,ok.injEq] at done
  subst j
  exact fun k => complete_from looped (by simp) k (by simp)

theorem marked (align : RowAligned t.index t.seen) {i : Option Usize}
    (call : t.mark key = ok (i,u)) :
    t.index.get key = ok i ∧ u.index = t.index ∧ RowAligned u.index u.seen ∧
    u.seen = (match i with | none => t.seen | some j => t.seen.set j true) := by
  unfold Targets.mark at call
  obtain ⟨id,hit,done⟩ := (bind_eq_ok ..).mp call
  cases id with
  | none =>
    cases ok_injective done
    exact ⟨hit,rfl,align,rfl⟩
  | some j =>
    obtain ⟨lt,valid⟩ := align.hit hit
    simp only [vec_index_mut_ok (List.getElem?_eq_getElem lt),bind_ok,uncurry] at done
    cases ok_injective done
    exact ⟨hit,rfl,valid true,rfl⟩

open eval.table
variable {M : Type} {host : eval.storage.Storage M} {s f : M}

theorem freshSlots (n : Usize) :
    eval.storage.clear_slots (alloc.vec.Vec.new Usize) n =
      alloc.vec.from_elem core.clone.CloneUsize 0#usize n := by
  obtain ⟨slots,copy,contents,_⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize n (by rfl))
  obtain ⟨v,clear,_,zeros⟩ := spec_imp_exists (clear_slots n)
  have same : v = slots := by apply alloc.vec.Vec.ext; exact zeros.trans contents.symm
  rw [clear,copy,same]

theorem new_table (law : KeepsCells host) {table : KeyTable}
    (built : KeyTable.try_new host s = ok (.Ok table,f)) :
    KeyTable.new = ok table := by
  unfold KeyTable.try_new at built
  obtain ⟨⟨r,z,slots⟩,grow,after⟩ := (bind_eq_ok ..).mp built
  cases r with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,ok.injEq] at after
  | Ok =>
    cases reserve_keeps law grow
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,freshSlots] at after
    obtain ⟨v,init,res⟩ := (bind_eq_ok ..).mp after
    cases ok_injective res
    simp [KeyTable.new,init]

theorem new_targets (law : KeepsCells host) {count : Usize}
    (call : Targets.new host s count = ok (.Ok t,f)) :
    RowAligned t.index t.seen ∧ t.seen.val = [] := by
  unfold Targets.new at call
  obtain ⟨⟨decision,next,seen⟩,reserve,rest⟩ := (bind_eq_ok ..).mp call
  cases decision with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,ok.injEq] at rest
  | Ok =>
    cases reserve_keeps law reserve
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at rest
    obtain ⟨⟨result,z⟩,built,last⟩ := (bind_eq_ok ..).mp rest
    cases result with
    | Err =>
      simp [uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at last
    | Ok table =>
      simp only [uncurry,bind_ok] at last
      cases ok_injective last
      refine ⟨RowAligned.empty (t := table) ?_,rfl⟩
      exact new_table law built

theorem insert_result (law : KeepsCells host) {a b : KeyTable} {v : Usize} {added : Bool}
    (call : KeyTable.try_insert host a key v s = ok (.Ok added,b,f)) :
    a.insert key v = ok (added,b) := by
  unfold KeyTable.try_insert at call
  obtain ⟨hit,find,run⟩ := (bind_eq_ok ..).mp call
  unfold KeyTable.insert
  rw [find,bind_ok]
  cases hit with
  | some =>
    simp [core.option.Option.is_some,ok.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    rfl
  | none =>
    simp [core.option.Option.is_some,core.option.Option.is_none] at run ⊢
    obtain ⟨⟨decision,next,cells⟩,reserve,body⟩ := (bind_eq_ok ..).mp run
    cases decision with
    | Err =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at body
    | Ok =>
      have same : cells = a.entries := by
        unfold eval.storage.reserve_index eval.storage.reserve_index_for at reserve
        cases add : a.entries.len.checked_add 1#usize with
        | none => simp [add,lift,ok.injEq] at reserve
        | some n =>
          simp only [add,lift,bind_ok] at reserve
          exact reserve_keeps law (count := n) reserve
      subst cells
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
      obtain ⟨n,inc,after⟩ := (bind_eq_ok ..).mp body
      obtain ⟨half,div,resize⟩ := (bind_eq_ok ..).mp after
      rw [inc,bind_ok,div,bind_ok]
      split at resize
      next grow =>
        obtain ⟨count,size,alloc⟩ := (bind_eq_ok ..).mp resize
        obtain ⟨⟨r,z,slots⟩,reserve,rest⟩ := (bind_eq_ok ..).mp alloc
        cases r with
        | Err =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,ok.injEq] at rest
        | Ok =>
          cases reserve_keeps law reserve
          simp only [uncurry,bind_ok,freshSlots] at rest
          obtain ⟨v1,init,second⟩ := (bind_eq_ok ..).mp rest
          obtain ⟨t,reindex,last⟩ := (bind_eq_ok ..).mp second
          obtain ⟨out,insert,res⟩ := (bind_eq_ok ..).mp last
          cases ok_injective res
          simp only [grow,ite_true,KeyTable.grow,size,bind_ok,init,reindex,insert]
      next keep =>
        obtain ⟨out,insert,res⟩ := (bind_eq_ok ..).mp resize
        cases ok_injective res
        simp only [keep,ite_false,bind_ok,insert]

abbrev TargetKey := Usize × Usize × Usize

/-- Registration gives each target its original vector position. A mark
certifies that the declaration at that key has been visited. -/
structure Tracks (t : Targets) (keys : List TargetKey) (hit : TargetKey → Prop) : Prop where
  aligned : RowAligned t.index t.seen
  order : t.index.entries.val.map KeyEntry.key = keys
  visited : ∀ i : Nat, t.seen.val[i]? = some true → ∀ k, keys[i]? = some k → hit k

variable {keys : List TargetKey} {hit : TargetKey → Prop}

theorem Tracks.length (h : Tracks t keys hit) : t.seen.val.length = keys.length := by
  rw [← h.order,List.length_map,h.aligned.length]

theorem Tracks.start (law : KeepsCells host) {count : Usize}
    (call : Targets.new host s count = ok (.Ok t,f)) : Tracks t [] hit := by
  obtain ⟨align,empty⟩ := new_targets law call
  have len := align.length
  rw [empty,List.length_nil,List.length_eq_zero_iff] at len
  exact ⟨align,by simp [len],by simp [empty]⟩

theorem Tracks.register (law : KeepsCells host) (h : Tracks t keys hit)
    (room : keys.length < Usize.max)
    (call : Targets.register host t s key = ok (.Ok true,u,f)) :
    Tracks u (keys ++ [key]) hit := by
  unfold Targets.register at call
  obtain ⟨⟨decision,next,state⟩,ins,rest⟩ := (bind_eq_ok ..).mp call
  cases decision with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,ok.injEq] at rest
  | Ok b =>
    cases b with
    | false => simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,ok.injEq] at rest
    | true =>
      have space : t.seen.val.length < Usize.max := h.length ▸ room
      obtain ⟨v,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec t.seen false space)
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,ite_true,push] at rest
      cases ok_injective rest
      have inserted := insert_result law ins
      obtain ⟨⟨b,out⟩,run,effect,valid⟩ := spec_imp_exists
        (insert_spec' t.index key t.seen.len h.aligned.valid
          (by intro; rw [h.aligned.length]; exact space))
      rw [inserted,ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      simp only [Inserted,Bool.true_eq_false,false_and,or_false] at effect
      have rows := effect.2.2
      refine ⟨h.aligned.append valid rows contents,?_,?_⟩
      · simp [rows,h.order]
      · intro i atI k found
        change v.val[i]? = some true at atI
        rw [contents] at atI
        by_cases small : i < t.seen.val.length
        · rw [List.getElem?_append_left small] at atI
          rw [List.getElem?_append_left (h.length ▸ small)] at found
          exact h.visited _ atI _ found
        rw [List.getElem?_append_right (by omega)] at atI
        cases sub : i - t.seen.val.length <;> simp [sub] at atI

theorem Tracks.complete (h : Tracks t keys hit) (call : t.complete = ok true) :
    ∀ k ∈ keys, hit k := by
  intro k mem
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  exact h.visited i (complete_hits call i (by rwa [h.length])) _ get

theorem Tracks.mark (h : Tracks t keys hit) (yes : hit key) {i : Option Usize}
    (call : t.mark key = ok (i,u)) :
    Tracks u keys hit ∧
    (∀ n : Nat, keys[n]? = some key → i.map (·.val) = some n) ∧
    (∀ j, i = some j → keys[j.val]? = some key) := by
  obtain ⟨lookup,table,aligned,seen⟩ := marked h.aligned call
  rw [get_eq _ _ h.aligned.valid,ok.injEq] at lookup
  have found : ∀ j, i = some j → keys[j.val]? = some key := by
    intro j hsome
    rw [hsome, Option.map_eq_some_iff] at lookup
    obtain ⟨e,get,rfl⟩ := lookup
    obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some get)
    rw [← h.order,h.aligned.position n e atN,List.getElem?_map,atN]
    exact congrArg some ((keyIs_iff key e).mp (List.find?_some get))
  refine ⟨⟨aligned,by rw [table,h.order],?_⟩,?_,found⟩
  · intro n read k atN
    rw [seen] at read
    cases i with
    | none => exact h.visited _ read _ atN
    | some j =>
      by_cases eq : j.val = n
      · subst n
        have same := (found j rfl).symm.trans atN
        rwa [← Option.some.inj same]
      · simp [eq] at read
        exact h.visited _ read _ atN
  · intro n atN
    rw [← h.order,List.getElem?_map,Option.map_eq_some_iff] at atN
    obtain ⟨e,pos,eq⟩ := atN
    rw [← lookup,find?_of_position h.aligned.valid pos eq]
    exact congrArg some (h.aligned.position n e pos)

end Lemma.Link.Admission
