module
public import Proofs.ExecutionKeyOutput
public import Proofs.ExecutionReadKeys
public import Proofs.ExecutionStrictResult
public import Proofs.Steps.StepKeyedFinal

/-! A keyed step may suspend before gathering values. On completion
the ordered operands bound both the table and every diagnostic. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lemma.Link.Lists

abbrev KeyStepCost (work : Nat) :=
  KeyStepWrites
    (fun a => ∃ base n k, base ≤ 2 * work ∧ k ≤ work ∧ n * (k + 1) ≤ work ∧ KeyScanCost base n k a)
    (fun b => ∃ base n, base ≤ 2 * work ∧ n ≤ work ∧ StrictWrites base n b)
    (fun d => ∃ base n values causes requests word,
      base ≤ 2 * work ∧ n ≤ work ∧ values ≤ work ∧ causes ≤ requests ∧
      requests ≤ work ∧ word ≤ 8 ∧ KeyResultCost base n values causes requests word d)

theorem KeyStepCost.layout {work limit bits events}
    (record : KeyStepCost work events) (le : work ≤ limit)
    (space : (3 * limit + 4) * 96 < 2 ^ (bits - 1))
    (tables : (2 * limit + 1) * 168 < 2 ^ (bits - 1))
    (items : max 65536 (3 * limit + 1) * 24 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  have visit {a} (scan : ∃ base n k, base ≤ 2 * work ∧ k ≤ work ∧ n * (k + 1) ≤ work ∧
      KeyScanCost base n k a) : Addressable bits a := by
    obtain ⟨base,n,k,small,parts,total,cost⟩ := scan
    have := Nat.le_mul_of_pos_right n (by omega : 0 < k + 1)
    exact cost.layout (by omega) (by omega) (by omega) (by omega) (by omega)
  have strict {b} (gather : ∃ base n, base ≤ 2 * work ∧ n ≤ work ∧ StrictWrites base n b) :
      Addressable bits b := by
    obtain ⟨mid,count,cap,fields,charge⟩ := gather
    exact charge.layout (work := 2 * limit) (by omega) (by omega) (by omega) (by omega)
  cases record
  case visit scan => exact visit scan
  case gather scan gather => exact (visit scan).append (strict gather)
  rename_i scan gather finish
  have first := (visit scan).append (strict gather)
  obtain ⟨heap,rows,values,causes,requests,word,few,num,len,uniq,req,width,result⟩ := finish
  exact first.append (key_result_layout (work := 3 * limit + 1) result width (by omega)
    (by omega) (by omega) (by omega) (by omega) space items)

theorem TableHost.step_keyed {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : context.Ctx} {h out : heap.Heap} {memo : outcome.Memo} {p : outcome.Place}
    {c : Ctx} {es : List Entry} {Φ : Frame} {le : Expr} {index : Bool}
    {l cursor : Usize} {work : Nat} {result : outcome.Stepped}
    (b : TableHost host m live) (buf : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnv ctx h c memo es)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,keyedExpr index le⟩)
    (expr : ExprRep ctx.program.exprs.nodes.val l.val le)
    (side : StepSide c (Memo.ofEntries es) ⟨Φ,keyedExpr index le⟩)
    (small : h.cells.val.length ≤ work) (parts : c.prog.maxKey ≤ work)
    (rows : ∀ q o, Memo.ofEntries es q = some o → o.listLen * (c.prog.maxKey + 1) ≤ work)
    (ordinary : steps_lists.step_keyed ctx h memo p l index cursor = ok (result,out)) :
    KeyReturn m live prior ctx.program.exprs.nodes.val h out result (KeyStepCost work)
      (steps_lists.try_step_keyed host ctx h memo p (l,index) cursor state) := by
  have limits := keyed_scan_ok keyedRoom_proof env operand side
  have slack := (listRoom_of_env env).slack
  rw [step_keyed_eq] at ordinary
  obtain ⟨⟨decision,h1,⟨⟩⟩,read,tail⟩ := (bind_eq_ok ..).mp ordinary
  cases decision with
  | Err => simp [finishKeys,uncurry] at tail
  | Ok answer =>
    let bound := h.cells.val.length + min stepRoom work
    obtain ⟨count,short,total,a,scan,s1,attempt⟩ := buf.read_keys (work := work) width here paid
      env (bound := bound) (by unfold bound; omega) (p := p) (Φ := Φ) operand.1 expr
      (by
        intro x ts found asList few
        have cap := rows _ _ found
        have len : (Outcome.val x).listLen = ts.length := by
          cases x <;> simp [Value.asList?] at asList <;> subst ts <;> simp [Outcome.listLen]
        rw [len] at cap
        have := Nat.le_mul_of_pos_right ts.length (by omega : 0 < c.prog.maxKey + 1)
        exact ⟨cap,by unfold bound; omega,fun rs os finished =>
          (limits x ts rs os found asList few finished).1⟩) read
    have scanCost : ∃ base n k, base ≤ 2 * work ∧ k ≤ work ∧ n * (k + 1) ≤ work ∧
        KeyScanCost base n k a := ⟨bound,count,_,by unfold bound; omega,parts,total,scan⟩
    unfold steps_lists.try_step_keyed
    rcases attempt with ⟨call,here1,paid1,ready⟩ | ⟨reason,partialHeap,failed,ext,wf,stop⟩
    case inr =>
      refine ⟨_,.visit scanCost,s1,.inr ⟨reason,partialHeap,?_,ext,wf,stop⟩⟩
      simp [failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    simp only [finishKeys,uncurry] at tail
    cases answer with
    | Return step =>
      cases ok_injective tail
      exact ⟨_,.visit scanCost,s1,.inl ⟨rfl,here1,paid1⟩⟩
    | Ready reads os =>
      obtain ⟨growth,xs,⟨x,ts,rs,found,asList,len,finished⟩,rel⟩ := ready
      have pure := (PureEnv.noRoom (pureEnv_self' env)).grew growth
      have frame := heapExtends_frame growth.1 operand.1
      have countLe := Nat.le_mul_of_pos_right count (by omega : 0 < c.prog.maxKey + 1)
      have cap := growth.2.2.1
      have fields := (keys_scan_lengths (width := c.prog.maxKey)
        (fun defn => QueryLists.key_le_kappa defn) ((listScan_done_iff c _ ts rs xs).mp finished)).2
      rw [len,Nat.add_comm 1] at fields
      have rep : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h1) os.deref.val xs := by
        rwa [deref_val]
      obtain ⟨choice,h2,hsr,hg,hspec⟩ := pure_strict_r ctx h1 c os.deref xs pure (by omega) rep
      obtain ⟨d,charge,s2,strictRun⟩ := buf.result width here1 paid1 growth.2.1 (by omega) rep hsr
      have gathered : ∃ base n, base ≤ 2 * work ∧ n ≤ work ∧ StrictWrites base n d :=
        ⟨_,_,by omega,by rw [rep.length_eq]; omega,charge⟩
      rcases strictRun with ⟨strictCall,here2,paid2⟩ | ⟨reason,failed,stop⟩
      case inr =>
        refine ⟨_,.gather scanCost gathered,s2,.inr ⟨reason,h1,?_,growth.1,growth.2.1,?_⟩⟩
        · simp [failed,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · rwa [← List.append_assoc]
      simp only [strictCall,uncurry,bind_ok]
      simp only [hsr,uncurry,bind_ok] at tail
      cases choice with
      | Violation o =>
        cases ok_injective tail
        exact ⟨_,.gather scanCost gathered,s2,.inl
          ⟨rfl,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
      | Values vs =>
        have same := s1_strict_values_heap hsr
        subst h2
        obtain ⟨vals,hxs,hvs⟩ := hspec
        have related : ValuesRep ctx.program.exprs.nodes.val h1 vs.deref vals := by
          rwa [ValuesRep,deref_val]
        obtain ⟨few,lim,req,space,last⟩ := (limits x ts rs xs found asList (by omega) finished).2 vals hxs
        obtain ⟨⟨o,h3⟩,plain,done⟩ := (bind_eq_ok ..).mp tail
        cases o with
        | none => simp [uncurry] at done
        | some o =>
          cases ok_injective done
          obtain ⟨rl,parse,e,resultCost,s3,run⟩ := b.output buf width here2 paid2 pure (Φ := Φ) frame
            related few lim req (by omega) last plain
          have flat := Lemma.Machine.rows_flat_eq c.prog vals rl parse
          have size := s1_mapM_value_length hxs
          have requests : (KdReqs index rl).length ≤ work := by
            have := conflictKeys_length rl
            have := emptyParts_length rl
            cases index <;> simp [KdReqs] <;> omega
          have distinct : Kd2Srcs c Φ index rl ≤ (KdReqs index rl).length := by
            simpa [Kd2Srcs,KrD,KrSources] using kr_count_le c Φ (KdReqs index rl) _ le_rfl
          refine ⟨_,.finish scanCost gathered
            ⟨_,_,_,_,_,_,by omega,by omega,by omega,distinct,requests,b.table.wordSize,resultCost⟩,s3,?_⟩
          unfold checkedKeyOutput at run
          rw [← List.append_assoc,← List.append_assoc]
          rcases run with ⟨okRun,alive,paid3⟩ | ⟨reason,partialHeap,failed,ext,wf,stop⟩
          · exact .inl ⟨by simp [okRun,uncurry],alive,paid3⟩
          · refine .inr ⟨reason,partialHeap,?_,heapExtends_trans growth.1 ext,wf,stop⟩
            simp [failed,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]

end Lemma.Ir.Execution
