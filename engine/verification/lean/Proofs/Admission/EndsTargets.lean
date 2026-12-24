module
public import Proofs.Admission.Ends
public import Proofs.Admission.Targets

/-! The tables of the targets of the evidence return: their creation, the registration of a key, a
mark and the test that every mark is set. A mark is set exactly for the keys that were visited, and
a registration says whether the key is a new one. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec TableSpec PlanRoom ControlFlow plan.admission.evidence

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

/-- The numbers of a key. -/
def keyNat (k : TargetKey) : Nat × Nat × Nat := (k.1.val,k.2.1.val,k.2.2.val)

theorem keyNat_injective : Function.Injective keyNat := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ eq
  simp only [keyNat,Prod.mk.injEq] at eq
  rw [UScalar.eq_of_val_eq eq.1,UScalar.eq_of_val_eq eq.2.1,UScalar.eq_of_val_eq eq.2.2]

/-- The table holds the keys at their positions, and the mark of a key is set exactly where the key
was visited. -/
structure Marks (t : Targets) (keys : List TargetKey) (seen : List (Nat × Nat × Nat)) : Prop where
  aligned : RowAligned t.index t.seen
  order : t.index.entries.val.map eval.table.KeyEntry.key = keys
  marks : ∀ (i : Nat) (b : Bool) (k : TargetKey), t.seen.val[i]? = some b → keys[i]? = some k → (b = true ↔ keyNat k ∈ seen)

variable {t : Targets} {keys : List TargetKey} {seen : List (Nat × Nat × Nat)}

theorem Marks.length (h : Marks t keys seen) : t.seen.val.length = keys.length := by
  rw [← h.order,List.length_map,h.aligned.length]

theorem targets_new_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (count : Usize) :
    Targets.new host state count ⦃ r => EndsAt m live prior r.1 r.2 (fun t => Marks t [] []) ⦄ := by
  obtain ⟨⟨first,middle,marks⟩,reserve,same,ended⟩ := spec_imp_exists
    (reserve_flags physical here paid count)
  obtain rfl : marks = alloc.vec.Vec.new Bool := same
  unfold Targets.new
  simp only [reserve,bind_ok,uncurry]
  cases first with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended
  | Ok u =>
    obtain ⟨events,alive,passed,_⟩ := EndsAt.opened ended
    dsimp only at alive
    obtain ⟨⟨second,last⟩,create,made⟩ := spec_imp_exists (try_new_ends physical alive passed)
    simp only [branch_ok,create,bind_ok,uncurry]
    cases second with
    | Err reason =>
      simp only [branch_err,residual_err,bind_ok,spec_ok]
      exact EndsAt.extend (EndsAt.stopped made)
    | Ok table =>
      simp only [branch_ok,bind_ok,spec_ok]
      refine EndsAt.extend (EndsAt.kept made fun fresh => ⟨RowAligned.empty fresh,?_,by simp⟩)
      have len := (RowAligned.empty (T := Bool) fresh).length
      simpa using len

/-- The registration of a key says whether the key is a new one. -/
theorem targets_register_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (h : Marks t keys [])
    (room : keys.length < Usize.max) (key : TargetKey) :
    Targets.register host t state key ⦃ r =>
      EndsAt m live prior r.1 r.2.2 (fun added =>
        if added then key ∉ keys ∧ Marks r.2.1 (keys ++ [key]) [] else key ∈ keys) ⦄ := by
  have space : t.seen.val.length < Usize.max := h.length ▸ room
  obtain ⟨⟨r,table,next⟩,insert,ended⟩ := spec_imp_exists (try_insert_ends physical here paid
    h.aligned.valid key t.seen.len (fun _ => by rw [h.aligned.length]; exact space))
  unfold Targets.register
  simp only [insert,bind_ok,uncurry]
  cases r with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact EndsAt.stopped ended
  | Ok added =>
    simp only [branch_ok,bind_ok]
    cases added with
    | false =>
      simp only [Bool.false_eq_true,ite_false,spec_ok]
      refine EndsAt.kept ended fun ⟨effect,_⟩ => ?_
      rcases effect with ⟨no,_⟩ | ⟨_,⟨e,mem,eq⟩,_⟩
      · cases no
      · simp only [Bool.false_eq_true,ite_false]
        rw [← h.order]
        exact List.mem_map.mpr ⟨e,mem,eq⟩
    | true =>
      obtain ⟨v,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec t.seen false space)
      simp only [ite_true,push,bind_ok,spec_ok]
      refine EndsAt.kept ended fun ⟨effect,valid⟩ => ?_
      rcases effect with ⟨_,fresh,rows⟩ | ⟨no,_⟩
      · simp only [ite_true]
        refine ⟨?_,h.aligned.append valid rows contents,?_,?_⟩
        · rw [← h.order]
          intro mem
          obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
          exact fresh e he eq
        · dsimp only at rows ⊢
          rw [rows,List.map_append,h.order]
          rfl
        · intro i b k atI found
          dsimp only at atI
          rw [contents] at atI
          by_cases small : i < t.seen.val.length
          · rw [List.getElem?_append_left small] at atI
            rw [List.getElem?_append_left (h.length ▸ small)] at found
            exact h.marks _ _ _ atI found
          · rw [List.getElem?_append_right (by omega)] at atI
            cases sub : i - t.seen.val.length <;> simp [sub] at atI
            simp [← atI]
      · cases no

/-- A mark returns. It gives the position of the key, or no key is equal to it, and afterwards the
key counts as visited. -/
theorem targets_mark_ends (h : Marks t keys seen) (once : keys.Nodup) (key : TargetKey) :
    t.mark key ⦃ r => Marks r.2 keys (seen ++ [keyNat key]) ∧ match r.1 with
      | none => key ∉ keys
      | some j => keys[j.val]? = some key ⦄ := by
  have lookup := get_eq t.index key h.aligned.valid
  unfold Targets.mark
  rw [lookup,bind_ok]
  cases hit : t.index.entries.val.find? (keyIs key.1.val key.2.1.val key.2.2.val) with
  | none =>
    simp only [Option.map_none,spec_ok]
    have absent : key ∉ keys := by
      rw [← h.order]
      intro mem
      obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
      exact List.find?_eq_none.mp hit e he ((keyIs_iff key e).mpr eq)
    refine ⟨⟨h.aligned,h.order,fun i b k read found => ?_⟩,absent⟩
    rw [h.marks i b k read found,List.mem_append,List.mem_singleton]
    refine ⟨.inl,fun or_ => or_.elim id fun same => ?_⟩
    exact absurd (keyNat_injective same ▸ List.mem_of_getElem? found) absent
  | some e =>
    rw [hit] at lookup
    simp only [Option.map_some] at lookup ⊢
    obtain ⟨lt,valid⟩ := h.aligned.hit lookup
    obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
    have place := h.aligned.position n e atN
    have found : keys[e.value.val]? = some key := by
      rw [← h.order,place,List.getElem?_map,atN]
      exact congrArg some ((keyIs_iff key e).mp (List.find?_some hit))
    simp only [vec_index_mut_ok (List.getElem?_eq_getElem lt),bind_ok,uncurry,spec_ok]
    refine ⟨⟨valid true,h.order,fun i b k read at_ => ?_⟩,found⟩
    dsimp only at read
    rw [alloc.vec.Vec.set_val_eq] at read
    rw [List.mem_append,List.mem_singleton]
    by_cases eq : e.value.val = i
    · subst i
      rw [List.getElem?_set_self lt] at read
      cases read
      rw [at_] at found
      cases found
      simp
    · rw [List.getElem?_set_ne eq] at read
      rw [h.marks i b k read at_]
      refine ⟨.inl,fun or_ => or_.elim id fun same => ?_⟩
      obtain rfl := keyNat_injective same
      obtain ⟨a,ha⟩ := List.getElem?_eq_some_iff.mp at_
      obtain ⟨c,hc⟩ := List.getElem?_eq_some_iff.mp found
      exact absurd ((once.getElem_inj_iff).mp (hc.trans ha.symm)) eq

/-- The test returns `true` exactly where every key was visited. -/
theorem targets_complete_ends (h : Marks t keys seen) :
    t.complete ⦃ b => b = true ↔ ∀ k ∈ keys, keyNat k ∈ seen ⦄ := by
  have scan : t.complete_loop 0#usize ⦃ r => r.1 = t.seen ∧
      (r.2.val = t.seen.val.length ↔ ∀ (i : Nat) (b : Bool), t.seen.val[i]? = some b → b = true) ⦄ := by
    unfold Targets.complete_loop
    apply loop.spec_decr_nat (measure := fun i : Usize => t.seen.val.length - i.val)
      (inv := fun i => i.val ≤ t.seen.val.length ∧
        ∀ (k : Nat) (b : Bool), k < i.val → t.seen.val[k]? = some b → b = true)
    · rintro i ⟨le,prev⟩
      unfold Targets.complete_loop.body
      by_cases more : i < t.seen.len
      · have lt : i.val < t.seen.val.length := by scalar_tac
        have get := List.getElem?_eq_getElem lt
        simp only [more,ite_true,vec_index_ok get,bind_ok]
        cases value : t.seen.val[i.val] with
        | false =>
          simp only [Bool.false_eq_true,ite_false,spec_ok]
          refine ⟨by trivial,iff_of_false (by omega) fun all => ?_⟩
          simpa using all i.val false (by rw [get,value])
        | true =>
          obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
          have hj : j.val = i.val + 1 := by simpa using eq
          simp only [ite_true,inc,bind_ok,spec_ok]
          refine ⟨⟨by omega,fun k b lo read => ?_⟩,by omega⟩
          by_cases same : k = i.val
          · subst k
            rw [get,value] at read
            exact (Option.some.inj read).symm
          · exact prev k b (by omega) read
      · have eq : i.val = t.seen.val.length := by scalar_tac
        simp only [more,ite_false,spec_ok]
        refine ⟨by trivial,iff_of_true eq fun k b read => prev k b ?_ read⟩
        rw [eq]
        exact (List.getElem?_eq_some_iff.mp read).choose
    · simp
  obtain ⟨⟨v,i⟩,run,same,all⟩ := spec_imp_exists scan
  dsimp only at same all
  subst same
  unfold Targets.complete
  simp only [run,bind_ok,uncurry,spec_ok,decide_eq_true_eq]
  have word : i = t.seen.len ↔ i.val = t.seen.val.length := by
    constructor <;> intro eq
    · rw [eq]; simp
    · exact UScalar.eq_of_val_eq (by simpa using eq)
  rw [word,all]
  constructor
  · intro every k mem
    obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp mem
    have lt : n < t.seen.val.length := h.length ▸ (List.getElem?_eq_some_iff.mp atN).choose
    have read := List.getElem?_eq_getElem lt
    exact (h.marks n _ k read atN).mp (every n _ read)
  · intro every n b read
    have lt : n < keys.length := h.length ▸ (List.getElem?_eq_some_iff.mp read).choose
    have atN := List.getElem?_eq_getElem lt
    exact (h.marks n b _ read atN).mpr (every _ (List.getElem_mem lt))

private theorem vec_cap {T : Type} (xs : alloc.vec.Vec T) : xs.val.length ≤ Usize.max := by
  scalar_tac

/-- A scan that registers the key of each entry of a table says whether all keys are different.
`get` and `set` are the table of targets that it fills. -/
theorem register_loop_ends {T : Type} (physical : ValidationHost host m live s entry g)
    (xs : alloc.vec.Vec T) (key : T → TargetKey) (get : Uses → Targets) (set : Uses → Targets → Uses)
    (read : ∀ u t, get (set u t) = t) (twice : ∀ u t t', set (set u t) t' = set u t')
    (kept : ∀ u, set u (get u) = u)
    (body : Uses × M × Usize × Bool → Result (ControlFlow (Uses × M × Usize × Bool)
      (core.result.Result Bool eval.storage.Stop × Uses × M)))
    (halt : ∀ u h i, body (u,h,i,false) = ok (done (.Ok false,u,h)))
    (last : ∀ u h (i : Usize), xs.val.length ≤ i.val → body (u,h,i,true) = ok (done (.Ok true,u,h)))
    (stop : ∀ u h (i : Usize) (lt : i.val < xs.val.length) reason t h',
      Targets.register host (get u) h (key xs.val[i.val]) = ok (.Err reason,t,h') →
      body (u,h,i,true) = ok (done (.Err reason,set u t,h')))
    (go : ∀ u h (i : Usize) (lt : i.val < xs.val.length) b t h' j,
      Targets.register host (get u) h (key xs.val[i.val]) = ok (.Ok b,t,h') →
      i + 1#usize = ok j → body (u,h,i,true) = ok (cont (set u t,h',j,b)))
    (u : Uses) (here : live state prior) (paid : Passed m prior) (start : Marks (get u) [] []) :
    loop body (u,state,0#usize,true) ⦃ r =>
      EndsAt m live prior r.1 r.2.2 (fun b => if b then (xs.val.map key).Nodup ∧
        ∃ t, r.2.1 = set u t ∧ Marks t (xs.val.map key) []
        else ¬ (xs.val.map key).Nodup) ⦄ := by
  refine host_loop (S := Uses × M × Usize × Bool)
    (R := core.result.Result Bool eval.storage.Stop × Uses × M) (at_ := (·.2.1))
    (measure := fun q => xs.val.length - q.2.2.1.val)
    (inv := fun q => if q.2.2.2 then q.2.2.1.val ≤ xs.val.length ∧
      ((xs.val.take q.2.2.1.val).map key).Nodup ∧ q.1 = set u (get q.1) ∧
        Marks (get q.1) ((xs.val.take q.2.2.1.val).map key) []
      else ¬ (xs.val.map key).Nodup)
    (answer := (·.1)) (last := (·.2.2))
    (post := fun r b => if b then (xs.val.map key).Nodup ∧
        ∃ t, r.2.1 = set u t ∧ Marks t (xs.val.map key) []
        else ¬ (xs.val.map key).Nodup)
    ?_ here paid ⟨by simp,by simp,(kept u).symm,by simpa using start⟩
  rintro ⟨w,h,i,valid⟩ before alive passed inv
  dsimp only at alive inv ⊢
  cases valid with
  | false =>
    rw [halt,spec_ok]
    exact EndsAt.here alive passed inv
  | true =>
    obtain ⟨le,once,same,marks⟩ := inv
    by_cases more : i.val < xs.val.length
    · have at_ := List.getElem?_eq_getElem more
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by
        have cap := vec_cap xs
        show i.val + 1 ≤ _
        omega)
      have hj : j.val = i.val + 1 := eq
      have next : (xs.val.take j.val).map key =
          (xs.val.take i.val).map key ++ [key xs.val[i.val]] := by
        rw [hj,List.take_add_one,at_,List.map_append]; rfl
      obtain ⟨⟨r,t,h'⟩,run,ended⟩ := spec_imp_exists (targets_register_ends physical alive passed
        marks (by
          have cap := vec_cap xs
          rw [List.length_map,List.length_take]; omega) (key xs.val[i.val]))
      cases r with
      | Err reason =>
        rw [stop w h i more reason t h' run,spec_ok]
        exact EndsAt.stopped ended
      | Ok b =>
        obtain ⟨events,alive',passed',told⟩ := EndsAt.opened ended
        rw [go w h i more b t h' j run inc,spec_ok]
        refine ⟨events,alive',passed',?_,by dsimp only; omega⟩
        cases b with
        | true =>
          obtain ⟨fresh,marks'⟩ := told
          show j.val ≤ _ ∧ _
          dsimp only
          rw [read,next]
          refine ⟨by omega,?_,by rw [same,twice],marks'⟩
          refine List.nodup_append.mpr ⟨once,List.nodup_singleton _,?_⟩
          intro a ha b hb eq
          obtain rfl := List.mem_singleton.mp hb
          exact fresh (eq ▸ ha)
        | false =>
          have twin : key xs.val[i.val] ∈ (xs.val.take i.val).map key := told
          show ¬ _
          intro all
          have sub : ((xs.val.take j.val).map key).Sublist (xs.val.map key) :=
            (List.take_sublist _ _).map key
          have small := all.sublist sub
          rw [next] at small
          exact (List.nodup_append.mp small).2.2 _ twin _ (by simp) rfl
    · rw [last w h i (by omega),spec_ok]
      refine EndsAt.here alive passed ?_
      rw [List.take_of_length_le (by omega)] at once marks
      exact ⟨once,get w,same,marks⟩

end Lemma.Link.Admission
