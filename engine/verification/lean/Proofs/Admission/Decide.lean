module
public import Proofs.ExecutionSuffix
public import Proofs.Heap.Bind
public import Proofs.Heap.Slots
public import Specification.Link.Artifact

/-! The checks of `plan::admission` that make no host call decide the clauses of `Artifact.Valid`:
each returns for every input, and it returns `true` exactly for the inputs that have the clause. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution ControlFlow

/-- The call returns, and it returns `true` exactly where the clause holds. -/
def Decides (call : Result Bool) (clause : Prop) : Prop :=
  ∃ b, call = ok b ∧ (b = true ↔ clause)

theorem Decides.iff {call : Result Bool} {p q : Prop} (h : Decides call p) (same : p ↔ q) :
    Decides call q := by
  obtain ⟨b,run,is⟩ := h
  exact ⟨b,run,is.trans same⟩

theorem Decides.decided (p : Prop) [Decidable p] : Decides (ok (decide p)) p :=
  ⟨_,rfl,decide_eq_true_iff⟩

theorem Decides.yes : Decides (ok true) True := ⟨_,rfl,by simp⟩

theorem Decides.no : Decides (ok false) False := ⟨_,rfl,by simp⟩

theorem Decides.and {first second : Result Bool} {p q : Prop} (hp : Decides first p)
    (hq : p → Decides second q) :
    Decides (do let b ← first; if b then second else ok false) (p ∧ q) := by
  obtain ⟨b,run,is⟩ := hp
  cases b with
  | false =>
    refine ⟨false,by simp [run],?_⟩
    simp only [Bool.false_eq_true,false_iff] at is ⊢
    exact fun h => is h.1
  | true =>
    have yes := is.mp rfl
    obtain ⟨c,next,ic⟩ := hq yes
    exact ⟨c,by simp [run,next],ic.trans ⟨fun h => ⟨yes,h⟩,And.right⟩⟩

theorem Decides.run {call : Result Bool} {p : Prop} (h : Decides call p) (holds : p) :
    call = ok true := by
  obtain ⟨b,run,is⟩ := h
  rw [run,is.mpr holds]

theorem Decides.of_true {call : Result Bool} {p : Prop} (h : Decides call p)
    (run : call = ok true) : p := by
  obtain ⟨b,same,is⟩ := h
  rw [run,ok.injEq] at same
  exact is.mp same.symm

theorem Decides.of_false {call : Result Bool} {p : Prop} (h : Decides call p)
    (run : call = ok false) : ¬ p := by
  obtain ⟨b,same,is⟩ := h
  rw [run,ok.injEq] at same
  subst same
  exact fun holds => Bool.false_ne_true (is.mpr holds)

theorem named_decides (n : Usize) : Decides (eval.request.named n) (n.val < nameLimit) := by
  rw [input_named]
  exact Decides.decided _

theorem exponent_decides (z : I64) : Decides (plan.admission.exponent z) (Exponent z.val) := by
  unfold plan.admission.exponent Exponent exponentLimit
  split
  · refine (Decides.decided _).iff ?_
    constructor <;> intro h
    · constructor <;> scalar_tac
    · scalar_tac
  · refine Decides.no.iff ?_
    simp only [false_iff]
    intro h
    scalar_tac

/-- A loop that checks the elements in order while its flag is set decides that the flag was set
and that every element from the start passes. -/
theorem loop_decides {S : Type} (n : Nat) (state : Usize → Bool → S)
    (body : S → Result (ControlFlow S Bool)) (good : Nat → Prop) (small : n ≤ Usize.max)
    (halt : ∀ i, body (state i false) = ok (done false))
    (last : ∀ i : Usize, n ≤ i.val → body (state i true) = ok (done true))
    (advance : ∀ i : Usize, i.val < n → ∃ check, Decides check (good i.val) ∧
      body (state i true) = (do
        let valid ← check
        let j ← i + 1#usize
        ok (cont (state j valid))))
    (i : Usize) (b : Bool) :
    Decides (loop body (state i b)) (b = true ∧ ∀ k, i.val ≤ k → k < n → good k) := by
  rw [loop]
  cases b with
  | false => exact ⟨false,by simp [halt],by simp⟩
  | true =>
    by_cases more : i.val < n
    · obtain ⟨check,⟨v,run,is⟩,step⟩ := advance i more
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have next : j.val = i.val + 1 := by simpa using eq
      simp only [step,run,inc,bind_ok]
      refine (loop_decides n state body good small halt last advance j v).iff ?_
      constructor
      · rintro ⟨hv,rest⟩
        refine ⟨by trivial,fun k lo hi => ?_⟩
        by_cases same : k = i.val
        · subst k; exact is.mp hv
        · exact rest k (by omega) hi
      · rintro ⟨_,all⟩
        exact ⟨is.mpr (all _ le_rfl more),fun k lo hi => all k (by omega) hi⟩
    · refine ⟨true,by simp [last i (by omega)],?_⟩
      simp only [true_and,true_iff]
      intro k lo hi
      omega
termination_by n - i.val
decreasing_by omega

/-- The same for a clause of each element of a vector, from the first element. -/
theorem elements_decide {T S : Type} (xs : alloc.vec.Vec T) (state : Usize → Bool → S)
    (body : S → Result (ControlFlow S Bool)) (good : T → Prop)
    (halt : ∀ i, body (state i false) = ok (done false))
    (last : ∀ i : Usize, xs.val.length ≤ i.val → body (state i true) = ok (done true))
    (advance : ∀ (i : Usize) (lt : i.val < xs.val.length), ∃ check,
      Decides check (good xs.val[i.val]) ∧
      body (state i true) = (do
        let valid ← check
        let j ← i + 1#usize
        ok (cont (state j valid))))
    (b : Bool) :
    Decides (loop body (state 0#usize b)) (b = true ∧ ∀ x ∈ xs.val, good x) := by
  refine (loop_decides xs.val.length state body (fun k => ∀ h : k < xs.val.length, good xs.val[k])
    (by scalar_tac) halt last ?_ 0#usize b).iff ?_
  · intro i lt
    obtain ⟨check,is,step⟩ := advance i lt
    exact ⟨check,is.iff ⟨fun h _ => h,fun h => h lt⟩,step⟩
  · refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro all x mem
      obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      exact all k (by simp) lt lt
    · intro all k _ lt _
      exact all _ (List.getElem_mem lt)

/-- Each element is above the one before it exactly where the list is in ascending order. -/
theorem ascending_iff (xs : List Nat) :
    (∀ k (h : k < xs.length), k = 0 ∨ xs[k-1] < xs[k]) ↔ xs.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro step i j hi hj lt
    induction j with
    | zero => omega
    | succ j ih =>
      have one := (step (j+1) hj).resolve_left (by omega)
      simp only [Nat.add_sub_cancel] at one
      by_cases eq : i = j
      · subst j; exact one
      · exact lt_trans (ih (by omega) (by omega)) one
  · intro all k h
    by_cases zero : k = 0
    · exact .inl zero
    · exact .inr (all _ _ (by omega) h (by omega))

private theorem before_decides {first : Usize} {read : Usize → Result Usize} {xs : List Nat}
    (get : ∀ j : Usize, (h : j.val < xs.length) → ∃ x, read j = ok x ∧ x.val = xs[j.val])
    (i : Usize) (lt : i.val < xs.length) (here : first.val = xs[i.val]) :
    Decides (if i = 0#usize then ok true else (do
      let p ← i - 1#usize
      let before ← read p
      ok (before < first))) (i.val = 0 ∨ xs[i.val - 1] < xs[i.val]) := by
  split
  · rename_i zero
    exact Decides.yes.iff (by simp [zero])
  · rename_i ne
    have pos : i.val ≠ 0 := by scalar_tac
    obtain ⟨p,sub,hp⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have pred : p.val = i.val - 1 := by simpa using hp
    obtain ⟨x,run,value⟩ := get p (by omega)
    simp only [sub,run,bind_ok]
    refine (Decides.decided _).iff ?_
    simp only [pred] at value
    rw [← value,← here]
    simp only [pos,false_or]
    exact Iff.rfl

theorem ids_decides (set : Slice Usize) :
    Decides (plan.admission.ids set) (IdsOk (set.val.map (·.val))) := by
  unfold plan.admission.ids
  simp only [input_named,bind_ok]
  unfold plan.admission.ids_loop
  refine (loop_decides set.val.length Prod.mk
    (fun (i,b) => plan.admission.ids_loop.body set i b)
    (fun k => ∀ h : k < set.val.length, set.val[k].val < nameLimit ∧
      (k = 0 ∨ (set.val.map (·.val))[k-1]'(by simp; omega) <
        (set.val.map (·.val))[k]'(by simpa using h)))
    (by scalar_tac) (fun _ => rfl) ?_ ?_ 0#usize _).iff ?_
  · intro i le
    have stop : ¬ i < Slice.len set := by scalar_tac
    simp [plan.admission.ids_loop.body,stop]
  · intro i lt
    have more : i < Slice.len set := by scalar_tac
    have read : Slice.index_usize set i = ok set.val[i.val] :=
      slice_index_ok (List.getElem?_eq_getElem lt)
    refine ⟨_,((named_decides set.val[i.val]).and fun _ =>
      before_decides (read := Slice.index_usize set) (xs := set.val.map (·.val)) (i := i)
        (first := set.val[i.val]) ?_ (by simpa using lt) (by rw [List.getElem_map]; rfl)).iff
        ⟨fun h _ => h,fun h => h lt⟩,?_⟩
    · intro j h
      simp only [List.length_map] at h
      exact ⟨_,slice_index_ok (List.getElem?_eq_getElem h),by simp⟩
    · simp only [plan.admission.ids_loop.body,ite_true,more,read,bind_ok,Std.bind_assoc]
  · rw [IdsOk,← ascending_iff]
    simp only [decide_eq_true_eq,List.length_map,Slice.len_val]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro all
      refine ⟨?_,fun k h => (all k (by simp) (by simpa using h) (by simpa using h)).2⟩
      intro d mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp hx
      exact (all k (by simp) lt lt).1
    · rintro ⟨names,step⟩ k _ lt _
      exact ⟨names _ (List.mem_map_of_mem (List.getElem_mem lt)),step k (by simpa using lt)⟩

theorem measure_decides (m : ir.syntax.Meas) :
    Decides (plan.admission.measure m) (storedMeas m).Ok := by
  cases m with
  | Ratio => exact Decides.yes
  | Dimension d =>
    unfold plan.admission.measure
    simp only [input_named,bind_ok]
    unfold plan.admission.measure_loop
    refine (loop_decides d.val.length Prod.mk
      (fun (i,b) => plan.admission.measure_loop.body d i b)
      (fun k => ∀ h : k < d.val.length, d.val[k].1.val < nameLimit ∧ d.val[k].2.val ≠ 0 ∧
        (k = 0 ∨ (d.val.map (·.1.val))[k-1]'(by simp; omega) <
          (d.val.map (·.1.val))[k]'(by simpa using h)))
      (by scalar_tac) (fun _ => rfl) ?_ ?_ 0#usize _).iff ?_
    · intro i le
      have stop : ¬ i < d.len := by scalar_tac
      simp [plan.admission.measure_loop.body,stop]
    · intro i lt
      have more : i < d.len := by scalar_tac
      have read := vec_index_ok (v := d) (u := i) (List.getElem?_eq_getElem lt)
      have nonzero : Decides (ok (d.val[i.val].2 != 0#i64)) (d.val[i.val].2.val ≠ 0) := by
        refine ⟨_,rfl,?_⟩
        simp only [bne_iff_ne,ne_eq]
        exact not_congr ⟨fun h => by simp [h],fun h => by scalar_tac⟩
      refine ⟨_,((named_decides d.val[i.val].1).and fun _ => nonzero.and fun _ =>
        before_decides (read := fun j => do
            let (x,_) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) d j
            ok x)
          (xs := d.val.map (·.1.val)) (i := i)
          (first := d.val[i.val].1) ?_ (by simpa using lt) (by rw [List.getElem_map]; rfl)).iff
          ⟨fun h _ => h,fun h => h lt⟩,?_⟩
      · intro j h
        simp only [List.length_map] at h
        refine ⟨d.val[j.val].1,?_,by simp⟩
        simp [vec_index_ok (List.getElem?_eq_getElem h),uncurry]
      · simp only [plan.admission.measure_loop.body,ite_true,more,read,bind_ok,uncurry,Std.bind_assoc]
        rfl
    · simp only [storedMeas,Stored.Meas.Ok,decide_eq_true_eq,List.length_map,
        alloc.vec.Vec.len_val,List.map_map]
      refine and_congr_right fun _ => ?_
      have same : (d.val.map ((·.1) ∘ fun x : Usize × I64 => (x.1.val,x.2.val))) =
          d.val.map (·.1.val) := rfl
      rw [same,← ascending_iff]
      constructor
      · intro all
        refine ⟨?_,fun k h => (all k (by simp) (by simpa using h) (by simpa using h)).2.2⟩
        intro p mem
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
        obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp hx
        exact ⟨(all k (by simp) lt lt).1,(all k (by simp) lt lt).2.1⟩
      · rintro ⟨names,step⟩ k _ lt _
        have here := names _ (List.mem_map_of_mem (List.getElem_mem lt))
        exact ⟨here.1,here.2,step k (by simpa using lt)⟩

theorem element_decides (e : ir.syntax.Elem) :
    Decides (plan.admission.element e) (storedElem e).Ok := by
  cases e with
  | Boolean => exact Decides.yes
  | Text => exact Decides.yes
  | Number => exact Decides.yes
  | Measure m => exact measure_decides m
  | Range r =>
    cases r with
    | Number => exact Decides.yes
    | Measure m => exact measure_decides m
  | Inst xs =>
    have h := ids_decides (alloc.vec.Vec.deref xs)
    rw [deref_val] at h
    exact h
  | Row d => exact named_decides d

theorem ty_decides (t : ir.syntax.Ty) : Decides (plan.admission.ty t) (storedTy t).Ok := by
  cases t with
  | Elem e => exact element_decides e
  | List e => exact element_decides e
  | Keyed ds ps =>
    obtain ⟨b,run,is⟩ := (ids_decides (alloc.vec.Vec.deref ds)).and
      fun _ => named_decides ps.len
    have looped : Decides (plan.admission.ty_loop ps 0#usize b)
        (b = true ∧ ∀ k ∈ ps.val, (storedKeyPart k).Ok) := by
      unfold plan.admission.ty_loop
      refine elements_decide ps Prod.mk (fun (i,b) => plan.admission.ty_loop.body ps i b) _
        (fun _ => rfl) ?_ ?_ b
      · intro i le
        have stop : ¬ i < ps.len := by scalar_tac
        simp [plan.admission.ty_loop.body,stop]
      · intro i lt
        have more : i < ps.len := by scalar_tac
        have read := vec_index_ok (v := ps) (u := i) (List.getElem?_eq_getElem lt)
        simp only [plan.admission.ty_loop.body,ite_true,more,read,bind_ok]
        cases ps.val[i.val] with
        | Plain p | Range p =>
          cases p with
          | Measure m => exact ⟨_,measure_decides m,rfl⟩
          | _ => exact ⟨_,Decides.yes,rfl⟩
    have call : plan.admission.ty (.Keyed ds ps) = plan.admission.ty_loop ps 0#usize b := by
      obtain ⟨c,first,_⟩ := ids_decides (alloc.vec.Vec.deref ds)
      rw [first,bind_ok] at run
      cases c with
      | false =>
        simp only [Bool.false_eq_true,ite_false] at run
        cases ok_injective run
        simp [plan.admission.ty,first]
      | true =>
        simp only [ite_true] at run
        simp [plan.admission.ty,first,run]
    change Decides (plan.admission.ty (.Keyed ds ps)) _
    rw [call]
    refine looped.iff ?_
    rw [is]
    simp only [storedTy,Stored.Ty.Ok,List.length_map,List.mem_map,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂,and_assoc,alloc.vec.Vec.len_val,deref_val,ids]

end Lemma.Link.Admission
