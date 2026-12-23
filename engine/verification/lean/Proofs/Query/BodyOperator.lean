module
public import Proofs.Query.BodyScanResult
public import Proofs.Query.BodyMap
public import Proofs.Query.BodyRow

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk flag item : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop}

open Lemma.Link.QueryDecide
variable {look : Look} {loc : outcome.Place} {more : MorePlaces} {lI : Usize}

/-- Bounds at the actual pinned list. Top and empty representatives need no rows. -/
def RowSpace (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (stride thunk flag item : Usize) (w : Late.World) (A : Annotations)
    (look : Look) (h : heap.Heap) (seen : List Place) (R : Place → ARec)
    (loc : outcome.Place) (Φ : Ir.Frame) (x l e : Expr) (lI : Usize) (more : MorePlaces) : Prop :=
  ¬ Late.MayBePresent w ⟨Φ,l⟩ → ∀ (id : Usize) (v : Value) (ts : List Thunk),
    ListAt w A ⟨look.ctx,look,loc,{loc with expr := lI}⟩ h seen R Φ x l id v ts →
    more.val.length + ts.length ≤ bound ∧
    6 * (h.cells.val.length + 3 * ts.length + 3) ≤ bound ∧
    ts.length * thunk.val < 2 ^ (m.bits - 1) ∧
    ts.length * stride.val < 2 ^ (m.bits - 1) ∧
    ts.length * flag.val < 2 ^ (m.bits - 1) ∧
    ts.length * item.val < 2 ^ (m.bits - 1) ∧
    (EwX x l e → ∀ i : Usize, ExprRep look.ctx.program.exprs.nodes.val i.val e →
      BodySpace host m live bound w A ⟨look.ctx,look,loc,{loc with expr := lI}⟩
        h seen R Φ x l id v i)

private theorem body_read_room {n B : Nat} (space : 6 * (n + 3 * ts.length + 3) ≤ B) :
    ([] : List Place).length + 1 + 2 * ts.length ≤ B := by simp; omega

set_option maxHeartbeats 650000 in
/-- The entire operator, including the first list read, map and every body row. -/
theorem MergeHost.checked_body (b : MergeHost host m live word entry)
    (strict : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell word header thunk 8)
    (fresh : FreshHost outcome.Place host m live place)
    (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (flags : SlotsAt Bool host m live flag) (candidates : SlotsAt Candidate host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (F : FamWorld w A) (P : RepsAt w A look h seen R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,x⟩)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l) (hb : x.bodyOp? = some (l,e))
    (hc : h.cells.val.length ≤ heapRoom)
    (positive : 0 < bound) (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 bound * 16 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (layout : RowSpace host m live bound stride thunk flag item w A look h seen R
      loc Φ x l e lI more)
    (mapped : x = .map l e → ∀ s xs (src : Slice outcome.Entry), src.val = [] →
      live s (prior ++ xs) → Passed m (prior ++ xs) →
      ∀ S : SearchAt w A look h seen R loc ⟨Φ,x⟩ .Pass [] [],
        try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host) h look loc .Pass src more s
        ⦃ MatchedSearch m live (prior ++ xs) S.loop look loc more .Pass src ⦄) :
    lists.try_body_operator (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        look.ctx h look loc lI more state ⦃ OperatorEnded m live prior
        (fun r => directBody look.ctx h look loc lI more = ok r ∧
          BodyPost look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ more r) ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hw : WfHeap nodes h := P.env.wf.2.2.1
  have hcs : CellsSmall h := P.env.small
  have hrho : PlaceRep nodes h { loc with expr := lI } ⟨Φ, l⟩ := ⟨Q.rep.1, hl⟩
  unfold lists.try_body_operator
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists (rep_of_spec hn hw P.reps hrho)
  rw [hr0, bind_ok]
  generalize normal : directBody look.ctx h look loc lI more = answer
  rw [Lemma.Size.body_dispatch,hr0,bind_ok] at normal
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at normal
    refine OperatorEnded.now here paid ⟨normal.symm,Kept.refl hw hcs, fun e' he => ?_, fun res hres => by cases hres⟩
    cases he
    exact askErr_one hrho ⟨hq, wanted_list F Q.good (bodyOp_listOf hb)⟩
  | Ok val =>
    obtain ⟨hρl, hval⟩ := hok0 val rfl
    have hA := P.recs _ hρl
    have hgl := P.goods _ hρl
    simp only [QueryWorld.branch_ok', bind_ok]
    have start : 16 * 8 < 2 ^ (m.bits - 1) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans (by decide : 16 ≤ 65536)
        (Nat.le_max_left _ bound)) (by decide : 8 ≤ 16)) items
    have copies := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right 96 (Nat.add_le_add_left (by decide : 1 ≤ 4) bound)) cells
    obtain ⟨xs,cost,s,⟨g0,call,active,grants,direct⟩ | ⟨reason,no,stop⟩⟩ :=
      b.gather_start width here paid
    all_goals have ax := cost.layout (bits := m.bits) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right 96 (Nat.add_le_add_right (Nat.zero_le bound) 1)) copies) start
    case inr =>
      simp only [no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',
        QueryWorld.from_residual_err',spec_ok]
      exact OperatorEnded.refused ax paid stop
    have hg0 := gathered_new_spec nodes h
    rw [direct,spec_ok] at hg0
    simp only [call,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok']
    refine spec_mono ?_ (fun _ res => OperatorEnded.prepend res ax paid)
    obtain ⟨t, hte, ht⟩ := spec_imp_exists (rep_is_top_spec hval)
    rw [hte, bind_ok]
    simp only [QueryWorld.branch_ok',bind_ok,direct,hte] at normal
    cases t with
    | true =>
      obtain ⟨p, hp⟩ := ht.mp rfl
      have hm : Late.MayBePresent w ⟨Φ, l⟩ := hA.top.mp ⟨p, hp⟩
      simp only [↓reduceIte]
      obtain ⟨a,into,post⟩ := spec_imp_exists (batch_top (more := more) F P hb hρl hm hg0)
      rw [into,bind_ok,spec_ok]
      simp only [↓reduceIte,into,bind_ok] at normal
      exact OperatorEnded.now active grants ⟨normal.symm,post⟩
    | false =>
      have hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩ := fun hm => by
        obtain ⟨p, hp⟩ := hA.top.mpr hm
        have := ht.mpr ⟨p, hp⟩
        cases this
      have hch : ¬ w.Changes ⟨Φ, l⟩ := fun hc => hnt (F.changes _ hc)
      have hpu : ∀ o o', Late.MayOut w ⟨Φ, l⟩ o → Late.MayOut w ⟨Φ, l⟩ o' → o = o' :=
        fun _ _ => Family.pinned F hgl hnt
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hop := Q.rep.2
      rcases bodyOp_cases hb with rfl | hX
      · -- `map`: the search in the mode `Pass`
        obtain ⟨a', b', hnode⟩ : ∃ a b : Usize, nodes[loc.expr.val]? = some (.Map a b) := by
          cases hop with
          | map h _ _ => exact ⟨_, _, h⟩
        rw [HeapSpec.vec_index_ok hnode, bind_ok]
        simp only [eval.query.astep.lists.is_map, ↓reduceIte, lift, bind_ok]
        refine checked_body_map P Q hρl hnt hch grants _
          (mapped rfl s xs _ rfl active grants (map_searchAt P Q)) ?_ ?_
        · intro reason dst out run
          simp only [↓reduceIte,Bool.false_eq_true,HeapSpec.vec_index_ok hnode,bind_ok,
            lists.is_map,lift,run,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err'] at normal
          exact normal.symm
        · intro g dst out ans run into
          simp only [↓reduceIte,Bool.false_eq_true,HeapSpec.vec_index_ok hnode,bind_ok,
            lists.is_map,lift,run,uncurry,QueryWorld.branch_ok',into] at normal
          exact normal.symm
      · obtain ⟨node,hnod,op⟩ : ∃ n, nodes[loc.expr.val]? = some n ∧ lists.is_map n = ok false := by
          rcases hX with (rfl | ⟨d,rfl⟩ | ⟨ty,rfl⟩ | rfl) | rfl | rfl | rfl <;>
            cases hop <;> rename_i h _ _ <;> exact ⟨_, by first | exact h | assumption,rfl⟩
        rw [HeapSpec.vec_index_ok hnod,bind_ok,op,bind_ok,ite_eq_right (by decide : false ≠ true)]
        obtain ⟨bv,may,rfl⟩ := spec_imp_exists (may_violation_spec hval)
        rw [may,bind_ok]
        simp only [Bool.false_eq_true,↓reduceIte,HeapSpec.vec_index_ok hnod,bind_ok,op,may] at normal
        have ready := batch_ready P Q g0 hl hρl hnt hpu hg0
        have finish := fun dst t ys (on : live t (prior ++ xs ++ ys))
            (pass : Passed m (prior ++ xs ++ ys)) (init : BatchReady nodes w h ⟨Φ,l⟩ dst) =>
          checked_body_finish (answer := answer) (more := more) host P Q hl hX hval hρl hnt hch hpu init hc
            on pass (fun id v ts Ag any LA hg hAg zero => by
              obtain ⟨pending,space,thunks,payload,bf,bi,search⟩ := layout hnt id v ts LA
              exact b.checked_body_row strict rows fresh slots reps flags candidates width on pass
                LA hX hg hAg more pending space (body_read_room space) (zero.le.trans (Nat.zero_le _)) count room cells
                items bytes thunks payload bf bi search)
        split
        next yes =>
          rw [ite_eq_left yes] at ready
          refine b.list_violation slots width active grants hn hw hg0 hrho positive room
            copies start bytes ?_
          intro dst t ys on pass formed
          rw [formed,spec_ok] at ready
          rw [ite_eq_left yes,formed,bind_ok] at normal
          refine finish dst t ys on pass ready ?_ ?_
          · intro vs reason dst out acc found batch
            simp only [found,batch,bind_ok,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err'] at normal
            exact normal.symm
          · intro vs dst out acc a found batch into
            simp only [found,batch,bind_ok,uncurry,QueryWorld.branch_ok',into] at normal
            exact normal.symm
        next no =>
          rw [ite_eq_right no,spec_ok] at ready
          have done := finish g0 s [] (by simpa) (by simpa) ready
          rw [List.append_nil] at done
          rw [ite_eq_right no,bind_ok] at normal
          refine done ?_ ?_
          · intro vs reason dst out acc found batch
            simp only [found,batch,bind_ok,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err'] at normal
            exact normal.symm
          · intro vs dst out acc a found batch into
            simp only [found,batch,bind_ok,uncurry,QueryWorld.branch_ok',into] at normal
            exact normal.symm

end Lemma.Ir.Execution
