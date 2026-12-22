module
public import Proofs.Steps.ListsBReads
public import Proofs.Steps.CursorBase

/-! A completed read pass witnesses memo entries even for the prefix
skipped by a resume cursor. Thus all row thunks and frames on the
second pass exist before it starts. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lists Cursor

variable {h : heap.Heap} {nodes : List ir.program.Node}
    {v n e : Usize} {x : Value} {ts : List Thunk}
    {p : outcome.Place} {Φ : Frame} {op ce : Expr} {memo : outcome.Memo} {es : List Entry}

theorem visited_rows {k : Usize} {retain : Bool} {thunks places os finalState}
    (valid : WfHeap nodes h) (room : ListRoom h) (program : WfExprs nodes)
    (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h p.frame.val Φ) (oper : ExprRep nodes p.expr.val op)
    (code : ExprRep nodes e.val ce)
    (hx : ValueRep nodes h v.val x) (hts : x.asList? = some ts) (len : n.val ≤ ts.length)
    (run : steps_lists.fill_elements_loop h memo p {v,n} e retain thunks places os k = ok finalState) :
    ∀ j (hj : j < ts.length), k.val ≤ j → j < n.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none := by
  intro j hj low high
  have lt : k.val < ts.length := by omega
  have under : k < n := by scalar_tac
  obtain ⟨t,h₁,i,q,h₂,pick,inc,hi,bound,added,rep,stored₂,same⟩ :=
    lb_elem_place h memo es p v k e Φ op ce x ts stored valid program room frame
      oper code hx hts (room.asList_len hx hts) lt
  obtain ⟨result,read,meaning⟩ := spec_imp_exists (s1_get_spec added.2.1 program stored₂ rep)
  unfold steps_lists.fill_elements_loop at run
  obtain ⟨r,step,more⟩ := cursor_loop_ok _ _ _ run
  simp only [steps_lists.fill_elements_loop.body,under,ite_true,pick,inc,bound,read,
    bind_ok,uncurry] at step
  cases result with
  | none => simp at step
  | some value =>
    have hit : Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ ≠ none := by
      intro miss
      rw [miss] at meaning
      exact meaning.elim
    by_cases atRow : j = k.val
    · subst j; exact hit
    obtain ⟨_,eqHeap,_⟩ := same hit
    subst h₂
    obtain ⟨values,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨nextThunks,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨reads,_,step⟩ := (bind_eq_ok ..).mp step
    cases ok_injective step
    rcases more with ⟨next,eq,rest⟩ | impossible
    · cases eq
      exact visited_rows (k := i) (retain := retain) (thunks := nextThunks) (places := reads) (os := values)
        (finalState := finalState) valid room program stored frame oper code hx hts len rest
        j hj (by omega) high
    · cases impossible
termination_by n.val - k.val
decreasing_by omega

end Lemma.Ir.Execution
