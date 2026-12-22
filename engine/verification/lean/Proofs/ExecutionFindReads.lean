module
public import Proofs.Steps.FindReads
public import Proofs.Steps.CursorBase
public import Proofs.ExecutionBodies
public import Proofs.ExecutionStated

/-! A match reads the list, the predicates through the first match,
and at most one suspended element. Every predicate in the completed
prefix already has a frame, including those before a resume cursor. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lists Cursor PlanRoom

inductive FindWrites (bound limit : Nat) : List Event → Prop where
  | bodies {writes} : BodyWrites bound limit writes → FindWrites bound limit writes
  | forced {n stride} : stride ≤ 16 → n ≤ limit + 2 → FindWrites bound limit (freshEvents n stride)
  | matchFailure {writes} : StrictWrites bound 0 writes → FindWrites bound limit writes
  | append {xs ys} : FindWrites bound limit xs → FindWrites bound limit ys →
      FindWrites bound limit (xs ++ ys)

theorem FindWrites.layout {bits bound limit work writes}
    (c : FindWrites bound limit writes) (start : bound ≤ limit) (le : limit ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 16 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  induction c with
  | bodies body => exact body.layout start le cells (by omega)
  | @forced n stride small len =>
    have fits := lt_of_le_of_lt (Nat.mul_le_mul len small)
      (show (limit + 2) * 16 < 2 ^ (bits - 1) by clear items; omega)
    unfold freshEvents
    split <;> simp [Addressable,fits]
  | matchFailure cost => exact cost.layout (start.trans le) (by omega) (by omega) items
  | append _ _ left right => exact Addressable.append left right

variable {h : heap.Heap} {nodes : List ir.program.Node}
    {v n e : Usize} {x : Value} {ts : List Thunk}
    {p : outcome.Place} {Φ : Frame} {op ce : Expr} {memo : outcome.Memo} {es : List Entry}

theorem find_visited {k : Usize} {places finalState}
    (valid : WfHeap nodes h) (room : ListRoom h) (program : WfExprs nodes)
    (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h p.frame.val Φ) (oper : ExprRep nodes p.expr.val op)
    (code : ExprRep nodes e.val ce)
    (hx : ValueRep nodes h v.val x) (hts : x.asList? = some ts) (len : n.val ≤ ts.length)
    (run : steps_lists.find_reads_loop h memo p n v e places k = ok finalState) :
    ∀ j (hj : j < ts.length), k.val ≤ j → j < n.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none := by
  intro j hj low high
  have lt : k.val < ts.length := by omega
  have under : k < n := by scalar_tac
  obtain ⟨t,h₁,i,q,h₂,pick,inc,hi,bound,added,rep,stored₂,same⟩ :=
    lb_elem_place h memo es p v k e Φ op ce x ts stored valid program room frame
      oper code hx hts (room.asList_len hx hts) lt
  obtain ⟨result,read,meaning⟩ := spec_imp_exists (s1_get_spec added.2.1 program stored₂ rep)
  unfold steps_lists.find_reads_loop at run
  obtain ⟨r,step,more⟩ := cursor_loop_ok _ _ _ run
  simp only [steps_lists.find_reads_loop.body,under,ite_true,pick,inc,bound,read,
    bind_ok,uncurry] at step
  cases result with
  | none => simp [massert,core.option.Option.is_none] at step
  | some value =>
    have hit : Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ ≠ none := by
      intro miss
      rw [miss] at meaning
      exact meaning.elim
    by_cases atRow : j = k.val
    · subst j; exact hit
    obtain ⟨_,eqHeap,_⟩ := same hit
    subst h₂
    simp only [core.option.Option.is_none,Option.isNone,massert,Bool.false_eq_true,
      not_false_eq_true,↓reduceIte,bind_ok] at step
    obtain ⟨reads,_,step⟩ := (bind_eq_ok ..).mp step
    cases ok_injective step
    rcases more with ⟨next,eq,rest⟩ | impossible
    · cases eq
      exact find_visited (k := i) (places := reads)
        (finalState := finalState) valid room program stored frame oper code hx hts len rest
        j hj (by omega) high
    · cases impossible
termination_by n.val - k.val
decreasing_by omega

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {out : heap.Heap} {limit : Nat}

theorem StrictHost.find_reads {src : outcome.Place} {le : Expr} {tail : Option outcome.Place}
    {reads : alloc.vec.Vec outcome.Place}
    (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : ListRoom h) (program : WfExprs nodes)
    (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h p.frame.val Φ) (oper : ExprRep nodes p.expr.val op)
    (code : ExprRep nodes e.val ce) (source : PlaceRep nodes h src ⟨Φ,le⟩)
    (hx : ValueRep nodes h v.val x) (hts : x.asList? = some ts) (len : n.val ≤ ts.length)
    (small : ts.length ≤ limit)
    (run : steps_lists.find_reads directMap.planpremisesTableBufferSelfPlaceInst
        h memo p (src,v) n (e,tail) () = ok (.Ok reads,out,())) :
    out = h ∧ ∃ writes, FindWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.find_reads (plan.premises.TableBuffer.Blanket outcome.Place host)
        h memo p (src,v) n (e,tail) state = ok (.Ok reads,h,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps_lists.find_reads (plan.premises.TableBuffer.Blanket outcome.Place host)
        h memo p (src,v) n (e,tail) state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.find_reads at run ⊢
  obtain ⟨count,inc,run⟩ := (bind_eq_ok ..).mp run
  have count_le : count.val ≤ limit + 2 := by
    have slack := room.slack
    have few := room.asList_len hx hts
    split at inc
    · have eq := Usize.add_spec (x := n) (y := 2#usize) (by scalar_tac)
      rw [inc,spec_ok] at eq
      scalar_tac
    · have eq := Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac)
      rw [inc,spec_ok] at eq
      scalar_tac
  obtain ⟨rv,hrv,hrv'⟩ := spec_imp_exists (lb_one_read src)
  unfold steps_lists.one_read copies.one_place alloc.vec.Vec.with_capacity at hrv
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,hrv] at run
  obtain ⟨⟨dst,rs⟩,loopRun,last⟩ := (bind_eq_ok ..).mp run
  have seen := find_visited valid room program stored frame oper code hx hts len loopRun
  have stated := find_prefix_spec h memo es p src v n e Φ op ce ⟨Φ,le⟩ x ts stored valid
    program room frame oper code hx hts (room.asList_len hx hts) source len
    (fun j hj lt => seen j hj (by simp) lt) rv hrv'
  rw [loopRun,spec_ok] at stated
  have same : dst = h := stated.1
  subst dst
  have equal : out = h := by
    cases tail with
    | none => cases ok_injective last; rfl
    | some q =>
      obtain ⟨_,_,eq⟩ := (bind_eq_ok ..).mp last
      cases ok_injective eq
      rfl
  subst out
  obtain ⟨next,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.places width ⟨here,paid⟩ count
  all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state count = _ at call
  · refine ⟨rfl,_,.forced b.placeSize count_le,next,.inl ⟨?_,active,pass⟩⟩
    simp only [inc,call,hrv,loopRun,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases tail with
    | none => cases ok_injective last; rfl
    | some q =>
      obtain ⟨_,push,eq⟩ := (bind_eq_ok ..).mp last
      cases ok_injective eq
      simp [push]
  · refine ⟨rfl,_,.forced b.placeSize count_le,next,.inr ⟨reason,?_,?_⟩⟩
    · simp only [inc,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

end Lemma.Ir.Execution
