module
public import Proofs.Machine.BytesRawSizes

/-! Factor-by-factor storage, including the path that suspends before
the two accumulated vectors are changed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given

namespace Lemma.Machine.GlobalBytes

abbrev SupplyCursor := eval.heap.Heap × ReadVec × OutcomeVec × Usize
abbrev SupplyResult := eval.outcome.Stepped × eval.heap.Heap

abbrev amountBody (ctx : eval.context.Ctx) (m : eval.outcome.Memo) (sup : Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor) (z : SupplyCursor) :=
  reads_amount_loop0.body ctx.program ctx.annotations ctx.tables ctx.request m sup n fs
    z.1 z.2.1 z.2.2.1 z.2.2.2

def SupplyRoom (z : SupplyCursor) (limit : Nat) :=
  z.2.1.val.length ≤ limit ∧ z.2.2.1.val.length = z.2.2.2.val ∧
  GraphRoom z.2.1.val.length placeBytes ∧ GraphRoom z.2.2.1.val.length outcomeBytes

def AmountEdge (ctx : eval.context.Ctx) (m : eval.outcome.Memo) (sup : Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor)
    (z : SupplyCursor) (r : ControlFlow SupplyCursor SupplyResult) : Prop :=
  let i := z.2.2.2.val
  SupplyRoom z (2^32 - fs.val.length) ∧ i ≤ fs.val.length ∧
  if i < fs.val.length then
    ∃ f x hv k, fs.val[i]? = some f ∧ read_factor ctx z.1 m sup f.path = ok (x,hv) ∧
      k ≤ 2^32 ∧ FactorWork ctx z.1 m sup f.path k x hv ∧
      match x with
      | .Err q => r = .done (.Need q 0#usize,hv)
      | .Ok (v,o) => ∃ w os j, r = .cont (hv,w,os,j) ∧ Appended z.2.1 v w ∧
          z.2.2.1.push o = ok os ∧ j.val = i+1
  else ∃ y, r = .done y ∧ amount_sizes ctx z.1 m sup n fs ⟨z.2.1,z.2.2.1⟩ = ok y ∧
    AmountSizes ctx z.1 m fs z.2.1 z.2.2.1 y.1 sup.frame n y.2

def AmountRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo) (sup : Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor) (y : SupplyResult) :=
  fs.val.length ≤ 2^28 ∧ History (amountBody ctx m sup n fs) (AmountEdge ctx m sup n fs)
    (h,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize) y

theorem amountRaw (H : AmHyps) (A : AmIn) (valid : AmOk A) {y}
    (space : TypeSpace A.s.ty) (cells : A.heap0.cells.val.length + A.cost ≤ visitCells)
    (call : reads_amount A.ctx A.heap0 A.memo A.s A.n A.fs = ok y) :
    AmountRaw A.ctx A.heap0 A.memo A.s A.n A.fs y := by
  have cap : A.cost + 64 ≤ 2^32 := valid.hcost
  rw [A.cost_eq] at cap
  have width := factorLimit valid.hF valid.hcost
  have start : AmState A A.heap0 (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0 [] [] :=
    ⟨by simp,heapExtends_refl _,valid.hE.2.1.2.2.1,valid.hcs,by simp [AmIn.growth],
      .nil,.nil,by simp; exact .nil,fun _ _ => grow_refl _ _ _⟩
  refine ⟨width,(historyOfCall (fun z : SupplyCursor => ∃ rs os,
    AmState A z.1 z.2.1 z.2.2.1 z.2.2.2.val rs os) (fun _ => True) (work := AmountEdge
      A.ctx A.memo A.s A.n A.fs) call ⟨[],[],start⟩ ?_).1⟩
  rintro ⟨h,v,os,i⟩ ⟨rs,outs,st⟩ r body
  dsimp only at st
  have il := st.le
  have count : os.val.length = i.val := by
    rw [st.os.length_eq,st.paths.length_eq,List.length_take,ga_ks_length,min_eq_left il]
  have budget := A.keys_le_fsum
  have bound : v.val.length + 2*A.fl.length ≤ A.fsum := by
    have paths := Lemma.Bytes.pathsReadW_reads_le st.paths
    rw [List.map_take] at paths
    have full := paths.trans (ga_take_sum_le _ _)
    simp only [AmIn.ks,List.map_map,Function.comp_def] at full
    rw [st.reads.length_eq]
    omega
  have eq := valid.len_eq
  have paid : SupplyRoom (h,v,os,i) (2^32 - A.fs.val.length) :=
    ⟨by dsimp only; omega,count,requestRoom (by dsimp only; omega) (by decide),
      rawRoom (by dsimp only; omega) (by decide)⟩
  dsimp only [amountBody] at body
  dsimp only [AmountEdge]
  by_cases lt : i.val < A.fl.length
  · have actual : i.val < A.fs.val.length := by omega
    rw [ite_eq_left actual]
    obtain ⟨next,-⟩ := am_step_sound H A valid st lt body
    obtain ⟨f,fl,slot,-,rep,room,-,funds,-⟩ := am_prep A valid st lt
    rw [am_body_eq _ _ _ _ _ _ _ _ _ _ actual slot] at body
    obtain ⟨⟨x,hv⟩,read,body⟩ := ga_bind_ok body
    change amCont v os i x hv = ok r at body
    have env := ga_stepEnv_ext valid.hE st.ext st.wf
    have short : fl.1.length ≤ 2^32 := by omega
    have limit := st.len
    have growth := A.growth_le i.val
    have cost := A.cost_eq
    have path := factorWork H env (gvr_supRep_ext st.ext valid.hS) st.small rep short room space (by omega) read
    cases x with
    | Err q =>
      rw [amCont_err] at body
      cases Result.ok_injective body
      exact ⟨⟨paid,actual.le,f,_,hv,_,slot,read,short,path,rfl⟩,True.intro⟩
    | Ok pair =>
      obtain ⟨extra,o⟩ := pair
      obtain ⟨w,os1,j,copy,push,-,rfl⟩ := amCont_ok_iff v os i extra o hv body
      obtain ⟨rs1,outs1,after,inc⟩ := next hv w os1 j rfl
      obtain ⟨-,-,-,-,⟨rd,out,rep1⟩,all⟩ :=
        (am_read_factor H env valid.hPd (ga_supRep_ext st.ext valid.hS) st.small rep room).1 _ _ read
      have stepLen := rep1.1.length_eq.trans_le (all rd out rep1).length_le
      have prev : v.val.length ≤ A.growth i.val := by
        have paths := Lemma.Bytes.pathsReadW_reads_le st.paths
        rw [st.reads.length_eq]
        apply paths.trans
        simp only [AmIn.ks,AmIn.growth,← List.map_take,List.map_map,Function.comp_def]
        exact List.sum_le_sum (fun f _ => by omega)
      rw [ga_loop0_eq] at copy
      refine ⟨⟨paid,actual.le,f,_,hv,_,slot,read,short,path,w,os1,j,rfl,
        appended (by omega) copy,push,inc⟩,rs1,outs1,?_⟩
      dsimp only
      rw [inc]
      exact after
  have last : i.val = A.fs.val.length := by omega
  rw [ite_eq_right (by omega)]
  obtain ⟨result,finish,rfl⟩ := (am_end_ok _ _ _ _ _ _ _ _ _ last.ge).2 r body
  obtain ⟨s,hv⟩ := result
  have st' : AmState A h v os A.fl.length rs outs := by rwa [← eq,← last]
  obtain ⟨-,wf,small,len,-⟩ := (am_tail H A valid st').1 _ finish st'.paths
  have word := Encode.usize_max_64 valid.hE.2.2.1.1.1
  exact ⟨⟨paid,last.le,_,rfl,finish,amountSizes ⟨A.c,F1.envParts valid.hE⟩ width (count.trans last)
    (by omega) word st.wf (by have := st.len; have := A.growth_le i.val; have := A.cost_eq; omega)
      wf small (len.trans cells) valid.hn finish⟩,True.intro⟩

end Lemma.Machine.GlobalBytes
