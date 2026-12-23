module
public import Proofs.Query.ListElementsChecked
public import Proofs.Query.RuleGiven

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {bound n : Nat} {nodes : List ir.program.Node} {word entry cell item header size : Usize}

/-- Supplied row counts can expose just one list. Other supplied values
and non-row types leave the element set and allocation history unchanged. -/
theorem MergeHost.given_rows (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {h : heap.Heap} {el : query.world.Elems} {E : Thunk → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx}
    (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (thunks : ThunksOf nodes h el.elems E)
    {supplied : Option Usize} {ty : ir.syntax.Ty} {T : Ty} (typed : TyRep ty T)
    (input : ∀ v, supplied = some v → ∃ x, ReqValRep ctx.request.values.val h v.val x)
    {rep : Rep} {a : ARep} (meaning : RepRep nodes h rep a)
    (cap : ∀ v k, supplied = some v → ctx.request.values.val[v.val]? = some (.Rows k) →
      Lemma.Proofs.Post (context.Ctx.row_definition ty) fun o => ∀ d, o = some d →
        ∃ i, RepIn n h.cells.val i 1 rep)
    (space : h.cells.val.length + 2 * n ≤ bound) :
    query.world.given_rows (eval.cells.RowBuffer.Blanket host)
      (table.IndexBuffer.Blanket host) ctx h supplied ty rep el state ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,g,d,_) ← query.world.given_rows Lemma_irEvalCellsRowBuffer
            directIds ctx h supplied ty rep el ()
          ok (out,g,d)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  have keep : WorldEnded m live prior Halt.Stop
      (ok (.Ok (),h,el)) (.Ok (),(h,el),state) :=
    .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  unfold query.world.given_rows
  cases supplied with
  | none =>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte,uncurry,spec_ok]
    exact keep
  | some v =>
  obtain ⟨x,hx⟩ := input v rfl
  obtain ⟨raw,get,-⟩ := reqVal_cell hx
  simp only [vec_index_ok get,bind_ok]
  cases raw
  case Rows k =>
    obtain ⟨o,call,_⟩ := spec_imp_exists (Encode.row_definition_agree ty T typed)
    have limits := post_iff.mp (cap v k rfl get) _ call
    simp only [bind_ok,↓reduceIte,call,core.option.Option.is_some]
    cases o with
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,spec_ok]
      exact keep
    | some d =>
    obtain ⟨i,hi⟩ := limits d rfl
    simp only [Option.isSome_some,↓reduceIte,Std.bind_assoc]
    refine spec_bind (b.add_list_elements rows width room cells items here paid hw thunks
      meaning hi (by simpa using space)) ?_
    rintro ⟨out,h1,el1,s1⟩ ⟨xs,ax,result⟩
    dsimp only at result ⊢
    rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
      exact .stopped paid ax stop rfl
    obtain ⟨⟨r,g,dst,⟨⟩⟩,direct,final⟩ := (bind_eq_ok ..).mp same
    cases ok_injective final
    simp only [direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases out <;> simp only [from_halt,bind_ok,spec_ok] <;> exact .granted ax active pass rfl
  all_goals
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte,uncurry,spec_ok]
    exact keep

end Lemma.Ir.Execution
