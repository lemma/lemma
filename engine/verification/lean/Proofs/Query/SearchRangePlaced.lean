module
public import Proofs.Query.SearchRangeSite
public import Proofs.TotalExists
public import Proofs.SweepInTotal
public import Proofs.QueryOwner
public import Proofs.Determinism
public import Proofs.QueryRank
public import Proofs.TypeSound.Main2
public import Proofs.Steps.RigidStep

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes
namespace Lemma.Link.QuerySearch

open QueryAStep HeapSpec Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep

variable {c : Ctx} {L : Limits} {es E : List Entry} {π : Place}

/-- Every entry of a traversal is also reached in the total answer.
The two answers agree on the outcomes and reads of each shared place. -/
theorem placed_in_total {T : List Entry} {n : Nat}
    (ans : IsAnswer c E) (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (total : TotalLaw c n T) : ∀ e ∈ E, Placed c (Memo.ofEntries T) e.place := by
  have agree := @total_agree c E T n (determinism c) ans total
  have ind : PlacedInd c E (Placed c (Memo.ofEntries T)) (PlacedValue c (Memo.ofEntries T)) := by
    refine ⟨fun _ h => .root h, fun _ _ _ _ p hp => .read p (.part hp), ?_, ?_,
      fun _ _ _ _ _ p h t eq => .list p (agree p h) t eq,
      fun _ _ p h => .place p (agree p h), fun _ _ _ p h t => .ready p h t,
      fun _ _ _ p h => .row p h, fun _ _ _ p d m => .inst p rfl d m,
      fun _ _ _ _ p d t r => .size p rfl d t r⟩
    · intro Φ e l b v ts t j _ placed body get list atIndex
      have left : Placed c (Memo.ofEntries T) ⟨Φ,l⟩ :=
        .read placed (.part (by simp [Expr.framedParts, body]))
      exact .read placed (.element body (agree left get) list atIndex)
    · intro i e atE placed r mem
      obtain ⟨other, atT, eq⟩ := total.2.1 _ placed
      have same := (determinism c E T ans total.1 e (List.mem_of_getElem? atE) other atT eq.symm).2
      obtain ⟨j, idx⟩ := List.mem_iff_getElem?.mp atT
      rw [← eq] at placed
      exact .read placed (.read (step_full total.1 idx) (same ▸ mem))
  exact ind.all ans all

theorem placed_memo (setup : Setup c c.ann L) (ans : IsAnswer c es) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) :
    MemoTyW c.prog c.ann (Memo.ofEntries es) := by
  let w := c.widening c.ann L
  have H : Hyp w c.ann L := ⟨setup,rfl⟩
  have prefixes (i : Nat) : MemoTyW c.prog c.ann (Memo.ofEntries (es.take i)) := by
    induction i with
    | zero => intro ρ v get; simp [Memo.ofEntries] at get
    | succ i ih =>
      by_cases hi : i < es.length
      · have idx := List.getElem?_eq_getElem hi
        have step := ans.2 i es[i] idx
        obtain ⟨other, mem, eq⟩ := sub es[i] (List.getElem_mem hi)
        have ne : ¬ es[i].place.IsElement := eq ▸ entry_not_element setup ref all mem
        intro ρ v get
        rw [List.take_add_one,idx] at get
        rcases Memo.ofEntries_snoc get with earlier | ⟨rfl, outcome⟩
        · exact ih _ _ earlier
        rw [← outcome] at step
        by_cases rigid : v.Rigid
        · exact rigidStepTS H _ _ _ _ step ne rigid ih (lit_take ans i)
        exact (step_ok H step ne (fun r _ o h => memoTyW_outOKP (w := w) ih r o h)).2 v rfl rigid
      · rw [List.take_of_length_le (by omega)] at ih
        rw [List.take_of_length_le (by omega)]
        exact ih
  simpa using prefixes es.length

theorem placed_good (setup : Setup c c.ann L) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (has : HasEntry E π) : GoodP (c.widening c.ann L) c.ann π := by
  obtain ⟨T, total⟩ := totalExists_final _ _ _ setup
  obtain ⟨e, mem, rfl⟩ := has
  obtain ⟨entry, present, eq⟩ := total.2.1 _ (placed_in_total ref all total e mem)
  rw [← eq]
  exact Rank.answer_good_widening setup _ total entry present

theorem placed_lists (setup : Setup c c.ann L) (ans : IsAnswer c es) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) (N : Nat) :
    ∀ ρ v ts, Memo.ofEntries es ρ = some (.val v) → v.asList? = some ts →
      ∃ o ∈ occs c.prog c.ann N, ts.length ≤ o.a.length := by
  intro ρ v ts get list
  obtain ⟨e, mem, eq, -⟩ := Lemma.Ir.ofEntries_exists get
  have good := placed_good setup ref all (eq ▸ sub e mem : HasEntry E ρ)
  have ordinary : ¬ ρ.expr.IsSizeOf := by
    obtain ⟨Φ, x⟩ := ρ
    cases x <;> try exact id
    obtain ⟨q, num⟩ := sizeOf_value ans get
    cases v <;> simp [Value.magnitude, Value.countMagnitude, Value.asList?] at num list
  obtain ⟨o,site,_,d,Γ,ns,typed⟩ := good_site good ordinary N
  obtain ⟨T, ty⟩ := infra.occTyped c c.ann L d Γ ns ρ.expr o.a setup typed.1 ordinary
  exact ⟨o, site, (valTyW_elems (placed_memo setup ans ref all sub ρ v get d Γ ns o.a typed T ty) list).1⟩

theorem rawWork_placed {ctx h m p s hv}
    (env : StepEnv ctx h c L m es) (ans : IsAnswer c es)
    (sizes : SizeInputsOk (Memo.ofEntries es))
    (good : GoodP (c.widening c.ann L) c.ann π)
    (typed : MemoTyW c.prog c.ann (Memo.ofEntries es))
    (rep : PlaceRep ctx.program.exprs.nodes.val h p π)
    (direct : ConcreteVisit π.expr)
    (step : eval.steps.step ctx h m p 0#usize = ok (s,hv))
    (ext : HeapExtends h hv) (wf : WfHeap ctx.program.exprs.nodes.val hv)
    (small : CellsSmall hv) (fit : hv.cells.val.length * (bCell / 2) ≤ AddressWidth.w32.roomLimit) :
    RawWork ctx h m p s hv := by
  obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW good
  have setup := env.2.2.2.2.1
  have hyp : Hyp (c.widening c.ann L) c.ann L := ⟨setup,rfl⟩
  have limit : hv.cells.val.length ≤ 2^54 := by
    have cap : AddressWidth.w32.roomLimit = 2^29 := by decide
    unfold bCell at fit
    omega
  have before := List.IsPrefix.length_le ext.1
  have storage := heapBytes_of_cells wf small (by unfold VecFits keyedIndexBytes isizeMax; omega)
  refine rawWork (rawSite env.2.2.1 (occ_hasExpr site.1) rep.2)
    ⟨c, F1.envParts env.core⟩ rfl env.2.2.2.2.2.2.2.1 env.2.1.2.2.1
    env.2.2.2.2.2.2.2.2 (by omega) wf storage (by omega) step ?_
  have body : BodyInput ctx p h m :=
    ⟨_,_,_,_,π.frame,π.expr,env,rep,hyp,good,typed⟩
  have numbers : ∀ q, π.expr = .number q → Fits q := by
    intro q eq
    obtain ⟨_,ty⟩ := infra.occTyped c c.ann L d Γ ns π.expr a setup site.1 (by rw [eq]; exact id)
    exact typed_number_fits ty q eq
  have found : ∃ k, ctx.program.exprs.nodes.val[p.expr.val]? = some k ∧ VisitInput ctx p h m k := by
    have expr := rep.2
    have frame := rep.1
    generalize π.expr = x at expr direct numbers
    cases expr with
    | number get valid eq sz =>
      exact ⟨_,get,Rational.valid_iff.mpr ⟨valid,numbers _ (by rw [eq])⟩⟩
    | apply get hd hn ha => exact ⟨_,get,env.2.1.1.1,_,_,_,frame,hn,ha⟩
    | givenNone get label | givenSome get label _ =>
      exact ⟨_,get,fun _ => ⟨_,_,_,_,_,env,⟨pendingOk_of_answer ans,sizes⟩,frame,label⟩⟩
    | filter | sort | sum | product => refine ⟨_,by assumption,?_⟩; exact fun _ => body
    | _ => first | exact False.elim direct | (refine ⟨_,by assumption,?_⟩; trivial)
  intro k slot
  obtain ⟨_,get,ready⟩ := found
  cases Option.some.inj (get.symm.trans slot)
  exact ready

/-- The placed evaluator shares the concrete operators with search. Under
admission, its own answer supplies their operand sizes and typed values. -/
theorem step_ranges_placed {ctx h m p s hv N cells}
    (admit : StepBuffers c.prog c.ann N cells) (request : c.RequestCostWithin cells)
    (env : StepEnv ctx h c L m es) (ans : IsAnswer c es) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) (has : HasEntry E π)
    (rep : PlaceRep ctx.program.exprs.nodes.val h p π) (ranges : HeapRanges h)
    (direct : ConcreteVisit π.expr)
    (step : eval.steps.step ctx h m p 0#usize = ok (s,hv))
    (ext : HeapExtends h hv) (wf : WfHeap ctx.program.exprs.nodes.val hv)
    (small : CellsSmall hv) (fit : hv.cells.val.length * (bCell / 2) ≤ AddressWidth.w32.roomLimit) :
    HeapRanges hv := by
  have setup := env.2.2.2.2.1
  have hyp : Hyp (c.widening c.ann L) c.ann L := ⟨setup,rfl⟩
  have good := placed_good setup ref all has
  have typed := placed_memo setup ans ref all sub
  have work := rawWork_placed env ans (F1.answer_size_factor setup ans ref all sub) good typed rep direct step ext wf small fit
  have used := (Nat.mul_le_mul_left _ (show idBytes ≤ bCell / 2 by decide)).trans fit
  have done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤
      AddressWidth.w32.roomLimit := fun _ _ _ => ⟨small,used⟩
  refine RangeWrites.preserve ?_ env.2.1.2.2.1 (Replay.wf_room wf) ranges
  refine step_ranges_using hyp env good rep work ranges small used admit request ?_ ?_
  · intro op args slot cap
    have lit : LitMemo (Memo.ofEntries es) := by simpa using lit_take ans es.length
    exact RangeWrites.primAtTyped hyp admit.dims env rep typed lit good work slot done cap
  · intro a b slot
    exact RangeWrites.appendAtWith admit.lists env rep (placed_lists setup ans ref all sub N) work slot done

end Lemma.Link.QuerySearch
