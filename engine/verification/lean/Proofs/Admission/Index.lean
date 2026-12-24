module
public import Proofs.Encode.Exprs
public import Proofs.Encode.Numbers
public import Proofs.Admission.Size

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Admission
open Encode HeapSpec

/-- Only earlier nodes have slots during validation. An unvalidated suffix
cannot affect a lookup, even when it contains another copy of this node. -/
theorem find_prefix (nodes : alloc.vec.Vec ir.program.Node) (slots : alloc.vec.Vec Usize)
    (i : Nat) (len : i ≤ nodes.val.length) (room : i < slots.val.length)
    (valid : ∀ n ∈ nodes.val.take i, NodeValid n)
    (index : ExprSlotsFor nodes.val slots.val i)
    (node : ir.program.Node) (good : NodeValid node) :
    ir.program.Exprs.find ⟨nodes,slots⟩ node ⦃ r => FindHit (nodes.val.take i) node r ⦄ := by
  let before := mkVec (nodes.val.take i) (by
    rw [List.length_take, min_eq_left len]
    have := alloc.vec.Vec.len_val nodes
    scalar_tac)
  let e : ir.program.Exprs := ⟨before,slots⟩
  have length : before.val.length = i := by simp [before,min_eq_left len]
  have same : ∀ (j : Nat) n, before.val[j]? = some n → nodes.val[j]? = some n := by
    intro j n get
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [length] at lt
    simpa [before, List.getElem?_take, lt] using get
  have agrees : ExprsIndexAgrees e := by
    refine ⟨by change before.val.length < slots.val.length; omega, ?_, index.2.1, ?_⟩
    · intro k x h
      change x.val ≤ before.val.length
      rw [length]
      exact index.1 k x h
    · intro j n get
      have lt : j < before.val.length := (List.getElem?_eq_some_iff.mp get).choose
      exact index.2.2 j (length ▸ lt) n (same j n get)
  unfold ir.program.Exprs.find
  obtain ⟨hash, call⟩ := hash_node_ok node
  rw [call, bind_ok]
  obtain ⟨k, rem, val⟩ := usize_rem_ok (x := hash) (y := alloc.vec.Vec.len slots)
    (by have := alloc.vec.Vec.len_val slots; simp only [alloc.vec.Vec.length] at this; omega)
  rw [rem, bind_ok]
  have valids : ∀ n ∈ e.nodes.val, NodeValid n := by simpa [e,before] using valid
  simpa only [e,before,mkVec_val] using exprs_find_loop_prefix e node nodes same valids good agrees call k 0#usize
    (by simp) (by rw [val]; simp [e]) (fun t ht => absurd ht (by simp))


def nodeLimitWord : Usize := UScalar.cast .Usize core.num.U32.MAX

theorem nodeLimitWord_val : nodeLimitWord.val = Lemma.Ir.nameLimit - 1 := by
  unfold nodeLimitWord
  rw [UScalar.cast_val_eq]
  have h : core.num.U32.MAX.val = 4294967295 := by decide
  rw [h,Nat.mod_eq_of_lt]
  · rfl
  · rcases System.Platform.numBits_eq with w | w <;> simp [UScalarTy.numBits,w]

theorem checked_fields {M : Type} {host : eval.storage.Storage M} {s t : M}
    {n : ir.program.Node}
    (call : plan.admission.unique_representation host s n = ok (.Ok true,t)) :
    plan.admission.valid_node n nodeLimitWord = ok true := by
  unfold plan.admission.unique_representation at call
  simp only [plan.admission.EXPRESSION_LIMIT,bind_ok] at call
  obtain ⟨b,good,rest⟩ := (bind_eq_ok ..).mp call
  cases b with
  | false => simp [ok.injEq] at rest
  | true => exact good

/-- The scan indexes exactly the prefix it has validated. The size vector
uses those same ids, with one count for every occurrence of each child. -/
structure Indexed (nodes : List ir.program.Node) (slots : List Usize)
    (sizes : List U64) (i : Nat) : Prop where
  room : nodes.length < slots.length
  len : sizes.length = i
  table : ExprSlotsFor nodes slots i
  unique : (nodes.take i).Nodup
  valid : ∀ n ∈ nodes.take i, NodeValid n
  fields : ∀ n ∈ nodes.take i, plan.admission.valid_node n nodeLimitWord = ok true
  children : ∀ j < i, ∀ n, nodes[j]? = some n →
    ∃ k, sizes[j]? = some k ∧ expandedSize (sizes.take j) (nodeParts n) = some k.val

theorem Indexed.add {ns : List ir.program.Node} {sl : List Usize} {ss : List U64}
    {i : Nat} (old : Indexed ns sl ss i) {n : ir.program.Node} (get : ns[i]? = some n)
    (good : NodeValid n) (fields : plan.admission.valid_node n nodeLimitWord = ok true) (fresh : FindHit (ns.take i) n none)
    {k : U64} (size : expandedSize ss (nodeParts n) = some k.val)
    {sl' : List Usize} (len : sl'.length = sl.length) (index : ExprSlotsFor ns sl' (i+1)) :
    Indexed ns sl' (ss ++ [k]) (i+1) := by
  have more : ns.take (i+1) = ns.take i ++ [n] := by rw [List.take_add_one, get]; rfl
  refine ⟨len ▸ old.room, by simp [old.len], index, ?_, ?_, ?_, ?_⟩
  · have absent : n ∉ ns.take i := by
      intro h
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
      exact fresh j n hj rfl
    simp [more, List.nodup_append, old.unique]
    rintro a ha rfl
    exact absent ha
  · simpa [more, or_imp, forall_and] using And.intro old.valid good
  · simpa [more, or_imp, forall_and] using And.intro old.fields fields
  · intro j lt m hm
    have length := old.len
    by_cases same : j = i
    · subst j
      rw [get] at hm
      cases hm
      exact ⟨k, by simp [← length], by simpa [← length] using size⟩
    obtain ⟨v,hv,eq⟩ := old.children j (by omega) m hm
    exact ⟨v, by rw [List.getElem?_append_left (by omega), hv],
      by rw [List.take_append_of_le_length (by omega), eq]⟩


theorem valid_parts {M : Type} {host : eval.storage.Storage M} {s t : M}
    {n : ir.program.Node}
    (call : plan.admission.unique_representation host s n = ok (.Ok true,t)) :
    (nodeParts n).length ≤ Usize.max := by
  unfold plan.admission.unique_representation at call
  obtain ⟨limit,_,valid⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,good,rest⟩ := (bind_eq_ok ..).mp valid
  cases b with
  | false => simp [ok.injEq] at rest
  | true =>
    cases n <;> simp only [nodeParts, ids, List.length_cons, List.length_nil, List.length_map]
    all_goals try scalar_tac
    case Given _ fallback => cases fallback <;> simp; scalar_tac
    case Lookup _ keys =>
      simp [plan.admission.valid_node,ok.injEq] at good
      scalar_tac
    case Choose _ branches ty =>
      unfold plan.admission.valid_node at good
      obtain ⟨half,hhalf,hv⟩ := UScalar.div_spec limit (y := 2#usize) (by simp)
      obtain ⟨rem,hrem,rv⟩ := usize_rem_ok (x := limit) (y := 2#usize) (by simp)
      simp only [hhalf,hrem,bind_ok] at good
      obtain ⟨sum,add,sv⟩ := usize_add_ok (x := half) (y := rem) (by scalar_tac)
      rw [add,bind_ok] at good
      have check := good
      split at check
      · have len : ∀ l : List ir.program.Branch,
            (l.flatMap fun b => [b.condition.val,b.value.val]).length = 2 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons b l ih => simp [ih]; omega
        rw [len]
        scalar_tac
      · cases ok_injective check
variable {M : Type} {host : eval.storage.Storage M}

theorem indexed_loop {nodes : alloc.vec.Vec ir.program.Node}
    (numbers : ∀ (s t : M) n, n ∈ nodes.val →
      plan.admission.unique_representation host s n = ok (.Ok true,t) → NodeValid n)

    {start finish : M} {sl slots : alloc.vec.Vec Usize} {ss sizes : alloc.vec.Vec U64}
    {i : Usize} {valid : Bool}
    (init : Indexed nodes.val sl.val ss.val i.val) (le : i.val ≤ nodes.val.length)
    (accepted : plan.admission.expressions_loop host start nodes sl ss i valid =
      ok (.Ok (.Ok sizes),finish,slots)) :
    Indexed nodes.val slots.val sizes.val nodes.val.length := by
  rw [plan.admission.expressions_loop, loop] at accepted
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp accepted
  cases valid with
  | false =>
    simp [plan.admission.expressions_loop.body, ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    simp only [plan.admission.expressions_loop.body, ite_true] at call
    by_cases more : i < alloc.vec.Vec.len nodes
    · have lt : i.val < nodes.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      have mem := List.getElem_mem lt
      simp only [more, ite_true, vec_index_ok get, bind_ok] at call
      obtain ⟨⟨decision,next⟩,check,body⟩ := (bind_eq_ok ..).mp call
      cases decision with
      | Err =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,bind_ok,ok.injEq] at body
        subst step
        simp [ok.injEq] at rest
      | Ok b =>
        obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        have hj : j.val = i.val + 1 := by simpa using eq
        have bad : ∀ (s : M) a b, step ≠ ControlFlow.cont (s,a,b,j,false) := by
          rintro s a b rfl
          change plan.admission.expressions_loop host s nodes a b j false = _ at rest
          rw [plan.admission.expressions_loop, loop] at rest
          simp [plan.admission.expressions_loop.body, bind_ok, ok.injEq] at rest
        cases b with
        | false =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc,bind_ok,ok.injEq] at body
          exact (bad next sl ss body.symm).elim
        | true =>
          have good := numbers _ _ _ mem check
          obtain ⟨o, measured, value⟩ := spec_imp_exists
            (expression_size_spec (alloc.vec.Vec.deref ss) _ (valid_parts check))
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            ite_true,measured] at body
          cases o with
          | none =>
            simp [inc,bind_ok,ok.injEq] at body
            exact (bad next sl ss body.symm).elim
          | some count =>
            obtain ⟨hit,found,verdict⟩ := spec_imp_exists
              (find_prefix nodes sl i.val le (lt_trans lt init.room) init.valid init.table _ good)
            simp only [found,bind_ok] at body
            cases hit with
            | some h =>
              simp [core.option.Option.is_none,inc,bind_ok,ok.injEq] at body
              exact (bad next sl ss body.symm).elim
            | none =>
              obtain ⟨hash,hashOk⟩ := hash_node_ok nodes.val[i.val]
              have zero : ∃ k : Nat, (alloc.vec.Vec.deref sl).val[k]? = some 0#usize := by
                rw [deref_val]
                exact exists_zero_slot sl.val i.val (lt_trans lt init.room) init.table.1 init.table.2.1
              obtain ⟨k,empty,pos⟩ := spec_imp_exists (empty_slot_spec _ hash zero)
              rw [deref_val] at pos
              have small : k.val < sl.val.length := by
                obtain ⟨d, -, e, -, -⟩ := pos
                rw [e]; exact Nat.mod_lt _ (by have := init.room; omega)
              have space : ss.val.length < Usize.max := by rw [init.len]; scalar_tac
              obtain ⟨nextSizes,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ss count space)
              simp only [core.option.Option.is_none,Option.isNone,ite_true,hashOk,empty,inc,bind_ok,
                vec_index_mut_ok (List.getElem?_eq_getElem small),push,uncurry,ok.injEq] at body
              subst step
              have nextInv : Indexed nodes.val (sl.set k j).val nextSizes.val j.val := by
                rw [contents,hj]
                apply init.add get good (checked_fields check) verdict
                · simpa only [deref_val] using value count rfl
                · simp
                · rw [alloc.vec.Vec.set_val_eq]
                  exact exprSlotsFor_insert _ _ _ init.table get hashOk pos j hj
              exact indexed_loop numbers nextInv (by omega) rest
    · simp [more,ok.injEq] at call
      subst step
      cases ok_injective rest
      have eq : i.val = nodes.val.length := by scalar_tac
      exact eq ▸ init
termination_by nodes.val.length - i.val
decreasing_by omega
end Lemma.Link.Admission
