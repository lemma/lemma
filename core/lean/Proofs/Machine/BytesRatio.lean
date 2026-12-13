module
public import Proofs.Machine.BytesPrimitive

/-! A ratio reads two numbers, even when both intern at the same id.
Only a numeric product is read back and interned as an amount. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.given Lemma.Ir

namespace Lemma.Machine.GlobalBytes

def RatioPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (s : Sup)
    (n : math.rationals.Rational) (u : eval.request.RatioUnit)
    (y : eval.outcome.Stepped × eval.heap.Heap) :=
  reads_ratio ctx h s n u = ok y ∧
  ∃ number h1 r size h2 ids o h3,
    math.rationals.Rational.Insts.CoreCloneClone.clone n = ok n ∧ ClonePath n ∧ NumberCall h n number h1 ∧
    eval.request.ratio_unit_size u = ok r ∧ UnitRatioPath u r ∧ NumberCall h1 r size h2 ∧
    eval.copies.two_ids number size = ok ids ∧ ids.val = [number,size] ∧ GraphRoom ids.val.length idBytes ∧
    PrimitivePath ctx h2 s.frame .Mul ids.deref o h3 ∧
    match o with
    | .Violation _ => y = (.Done (alloc.vec.Vec.new _) o,h3)
    | .Val v => ∃ x q d a, h3.cells.val[v.val]? = some (.Num x) ∧ NumberRead h3 x q ∧
        eval.heap.number_draft q = ok d ∧ DraftCall h3 (.Amount d .Ratio) a y.2 ∧
        y.1 = .Done (alloc.vec.Vec.new _) (.Val a)

theorem ratioPath {ctx h c L m es s Φ l T n u y}
    (env : StepEnvCore ctx h c L m es)
    (rep : SupRep ctx.program.exprs.nodes.val h s Φ Φ.instance l T)
    (small : CellsSmall h) (cells : h.cells.val.length + 24 ≤ visitCells)
    (valid : Rational.Valid n) (bytes : HeapBytes (Prod.snd y)) (call : reads_ratio ctx h s n u = ok y) : RatioPath ctx h s n u y := by
  have word := Encode.usize_max_64 env.2.2.1.1.1
  have limit : visitCells ≤ 2^56 := by decide
  obtain ⟨prog,wp,wf,δ,tables⟩ := gvr_env_parts env
  refine ⟨call,?_⟩
  unfold reads_ratio at call
  rw [rational_clone_eq,bind_ok] at call
  obtain ⟨⟨number,h1⟩,one,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨g1,num⟩ := spec_at (Lists.value_num_spec h n _ wf (by omega) valid rfl) one
  have len1 : h1.cells.val.length ≤ h.cells.val.length+1 := g1.2.2.1
  obtain ⟨r,unit,vr,qr⟩ := gvRatioUnitSize_proof u
  simp only [Std.uncurry_apply_pair,unit,bind_ok] at call
  obtain ⟨⟨size,h2⟩,two,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨g2,sz⟩ := spec_at (Lists.value_num_spec h1 r _ g1.2.1 (by omega) vr qr) two
  have len2 : h2.cells.val.length ≤ h1.cells.val.length+1 := g2.2.2.1
  have sm := g2.2.2.2 (g1.2.2.2 small)
  simp only [Std.uncurry_apply_pair] at call
  obtain ⟨ids,pair,call⟩ := (bind_eq_ok ..).mp call
  have both := spec_at (gvr_two_ids number size) pair
  have vals : ValuesRep ctx.program.exprs.nodes.val h2 ids.deref
      [.num (Rational.toQ n),.num (ratioUnitIr u).size] := by
    unfold ValuesRep
    rw [deref_val,both]
    exact .cons (Lists.repMono g2.1 num) (.cons sz .nil)
  obtain ⟨opt,h3,mul,-,len3,sm3,wf3,-⟩ := gvPrimOutSBounded_proof ctx h2 c s.frame Φ .Mul ids.deref _
    ⟨prog,wp,g2.2.1,δ,sm,tables⟩ (Lists.frameMono (heapExtends_trans g1.1 g2.1) rep.1)
    vals (by omega) (gvr_usize_big env) (by simp [Value.DimBounded]) (by
      intro v hit
      change Ir.primOut c Φ .mul _ = some (.val v) at hit
      rw [gvr_mul_nums] at hit
      split at hit
      · simp only [Option.some.injEq,Outcome.val.injEq] at hit
        subst v
        trivial
      · simp [Ctx.raise] at hit)
  rw [mul,bind_ok] at call
  cases opt with
  | none => simp [uncurry] at call
  | some o =>
    refine ⟨number,h1,r,size,h2,ids,o,h3,rational_clone_eq n,clonePath (rationalRoom valid),
      numberCall valid (visitBytes g1.2.1 (g1.2.2.2 small) (by omega)) one,unit,unitRatioPath unit,
      numberCall vr (visitBytes g2.2.1 sm (by omega)) two,pair,both,rawRoom (by simp [both]) (by decide),
      primitivePath word g2.2.1 sm (by simp [both]) wf3 (visitBytes wf3 sm3 (by omega)) (le_trans (by omega : h3.cells.val.length ≤ visitCells) (by decide)) mul,?_⟩
    cases o with
    | Violation => exact (Result.ok_injective call).symm
    | Val v =>
      obtain ⟨cell,idx,call⟩ := (bind_eq_ok ..).mp call
      have pos := QueryCanon.vec_index_eq_ok idx
      cases cell <;> simp at call
      rename_i x
      obtain ⟨q,read,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨d,draft,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨a,h4⟩,put,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ⟨x,q,d,a,pos,numberRead (wf3.inv.valid _ _ pos) read,draft,draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩

end Lemma.Machine.GlobalBytes
