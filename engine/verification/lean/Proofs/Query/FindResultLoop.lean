module

public import Proofs.Query.FindResultWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists QueryDecide

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {place word entry : Usize} {bound : Nat} {nodes : List ir.program.Node} {h : heap.Heap}

theorem matched_rep {a : ARep} {t : Thunk} {o : Candidate} {R : Place → ARec}
    (rel : FoundRel nodes h R a t o) (yes : a.mayBool true = true) (can : forcesB R t = true) :
    ∃ r e B, o = some (r,e) ∧ RepRep nodes h r B ∧
      ∀ p, e = some p → ∃ π, PlaceRep nodes h p π := by
  cases t with
  | ready v =>
    obtain ⟨r,rfl,hr⟩ := (rel.2 yes).1 v rfl
    exact ⟨_,_,_,rfl,hr,by simp⟩
  | pending x Φ =>
    have ne : o ≠ none := by
      intro eq
      have empty := ((rel.2 yes).2 x Φ rfl).1.mp eq
      simp [forcesB_pending,empty] at can
    obtain ⟨⟨r,q⟩,rfl⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨hr,p,rfl,hp⟩ := ((rel.2 yes).2 x Φ rfl).2 r q rfl
    exact ⟨r,some p,_,rfl,hr,by rintro _ eq; cases eq; exact ⟨_,hp⟩⟩

set_option maxHeartbeats 2400000 in
theorem MergeHost.find_results_paid (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place) (width : m.bits = Usize.numBits)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (space : 6 * h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    {ps : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) ps.val paths)
    {reps : Slice query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes h) reps.val As) (enough : As.length ≤ paths.length)
    {forced : Slice Bool} (hfl : forced.val.length = As.length)
    {R : Place → ARec} {ts : List Thunk} {found : Slice Candidate}
    (hdr : ∀ (j : Nat) a t o, As[j]? = some a → ts[j]? = some t → found.val[j]? = some o →
      FoundRel nodes h R a t o)
    (hdl : found.val.length = As.length)
    (hfz : ∀ j, foundAt As forced.val j = true → ∃ a t, As[j]? = some a ∧
      ts[j]? = some t ∧ a.mayBool true = true ∧ forcesB R t = true)
    {n : Usize} (hm : n.val ≤ As.length) (count : n.val = findReads As forced.val)
    {state : M} {prior : List Event} {g : Gathered} {rs : List Place} {C : ARep} {any : Bool}
    (here : live state prior) (paid : Passed m prior)
    (hg : GatheredRep nodes h g C rs any) {k : Usize}
    (few : rs.length + 2 * (n.val - k.val) ≤ bound) :
    FindRun m live prior (fun dst => ∃ A reads has, GatheredRep nodes h dst A reads has)
      (lists.find_results_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) h ps reps n g state forced found k)
      (lists.find_results_loop directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place)
        h ps reps n g () forced found k) := by
  generalize total : n.val - k.val = left
  induction left using Nat.strong_induction_on generalizing state prior g rs C any k
  rename_i left ih
  unfold lists.find_results_loop
  rw [loop.eq_1,loop.eq_1]
  dsimp only
  rw [lists.find_results_loop.body,lists.find_results_loop.body]
  by_cases done : k ≥ n
  · exact ⟨[],by simp [Addressable],state,.inl ⟨g,by simp [done],by simpa using here,
      by simpa using paid,by simp [done],_,_,_,hg⟩⟩
  have lt : k.val < n.val := by scalar_tac
  obtain ⟨π,hπ⟩ : ∃ π, paths[k.val]? = some π := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨p,hp,rep⟩ := Lemma.Link.forall₂_getElem?' positions hπ
  obtain ⟨a,ha⟩ : ∃ a, As[k.val]? = some a := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨r,rr,hrk⟩ := Lemma.Link.forall₂_getElem?' hr ha
  obtain ⟨hit,test,flag⟩ := spec_imp_exists (found_at_spec reps forced hr hfl n k count)
  obtain ⟨veto,check,_⟩ := spec_imp_exists (may_violation_spec hrk)
  obtain ⟨err,onlyErr,valid⟩ := spec_imp_exists (violation_rep_spec hrk)
  obtain ⟨top,testTop,_⟩ := spec_imp_exists (rep_is_top_spec hrk)
  unfold directViolation at onlyErr
  rw [testTop,bind_ok] at onlyErr
  change blankViolation top = ok err at onlyErr
  obtain ⟨k1,inc,e⟩ := Cursor.usize_succ (k := k) (by scalar_tac)
  have lower : n.val - k1.val < left := by omega
  simp only [done,↓reduceIte,typ_slice_index _ _ _ hp,bind_ok,Std.bind_assoc,direct_read,
    direct_join,direct_violation,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  refine b.find_read slots width here paid hn hw hg rep (by omega) room cells start bytes ?_ ?_
  · intros; simp only [bind_ok,WorldEnsure.from_halt]
  intro g1 s xs rs1 active pass h1 len1
  simp only [bind_ok,test]
  cases hit

  case' false => simp only [Bool.false_eq_true,↓reduceIte]
  case' true =>
    obtain ⟨a',t,ha',ht,yes,can⟩ := hfz k.val flag.symm
    obtain ⟨o,ho⟩ : ∃ o, found.val[k.val]? = some o := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨r2,q,B,rfl,hrep,read⟩ := matched_rep (hdr k.val a' t o ha' ht ho) yes can
    simp only [↓reduceIte,typ_slice_index _ _ _ ho,bind_ok,Std.bind_assoc,uncurry]
    refine b.find_join width active pass hw h1 hrep space room cells start ?_ ?_
    · intros; simp only [bind_ok,WorldEnsure.from_halt]
    intro g2 u ys A2 active2 pass2 h2
    simp only [bind_ok]
    cases q
    case' some p2 =>
      obtain ⟨π2,hp2⟩ := read p2 rfl
      simp only [Std.bind_assoc]
      refine b.find_read slots width active2 pass2 hn hw h2 hp2 (by omega) room cells start bytes ?_ ?_
      · intros; simp only [uncurry,bind_ok,WorldEnsure.from_halt]
      intro g3 z zs rs3 active3 pass3 h3 len3
      simp only [uncurry,bind_ok]
  all_goals
    simp only [typ_slice_index _ _ _ rr,check,bind_ok]
    cases veto with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,inc,bind_ok]
      exact ih _ lower (by assumption) (by assumption) (by assumption) (by omega) rfl
    | true =>
      simp only [↓reduceIte,testTop,bind_ok,Std.bind_assoc]
      refine b.find_flag width (by assumption) (by assumption) start top (by first | exact g3 | exact g2 | exact g1) ?_ ?_
      · intros; simp only [uncurry,bind_ok,WorldEnsure.from_halt]
      intro value mid charge liveMid paidMid blank
      cases ok_injective (onlyErr.symm.trans blank)
      simp only [uncurry,bind_ok,Std.bind_assoc]
      refine b.find_join width liveMid paidMid hw (by assumption) valid space room cells start ?_ ?_
      · intros; simp only [bind_ok,WorldEnsure.from_halt]
      intro last t payments B liveEnd paidEnd hgEnd
      simp only [inc,bind_ok]
      exact ih _ lower liveEnd paidEnd hgEnd (by omega) rfl

end Lemma.Ir.Execution
