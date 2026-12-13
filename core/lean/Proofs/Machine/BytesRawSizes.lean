module
public import Proofs.Machine.BytesRawFactor

/-! The terminal edge of the supplied factor loop. The outcome gather
can suspend after both name vectors and all the size places were built. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given

namespace Lemma.Machine.GlobalBytes

abbrev NameCursor := alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec I64 × Usize
abbrev nameBody (fs : Slice eval.request.ReqFactor) (z : NameCursor) :=
  amount_sizes_loop0.body fs z.1 z.2.1 z.2.2

def NameRoom (n : Nat) (v : alloc.vec.Vec (Usize × Usize)) (w : alloc.vec.Vec I64) :=
  v.val.length = n ∧ w.val.length = n ∧ GraphRoom v.val.length 16 ∧ GraphRoom w.val.length 8

def NamePath (fs : Slice eval.request.ReqFactor) (v : alloc.vec.Vec (Usize × Usize))
    (w : alloc.vec.Vec I64) :=
  History (nameBody fs) (fun z _ => z.2.2.val ≤ fs.val.length ∧ NameRoom z.2.2.val z.1 z.2.1)
    (alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize) (v,w) ∧ NameRoom fs.val.length v w

theorem namePath {fs : Slice eval.request.ReqFactor} {v w} (le : fs.val.length ≤ 2^28)
    (call : amount_sizes_loop0 fs (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (v,w)) :
    NamePath fs v w := by
  refine historyOfCall (fun z : NameCursor => z.2.2.val ≤ fs.val.length ∧
    z.1.val.length = z.2.2.val ∧ z.2.1.val.length = z.2.2.val)
    (fun y => NameRoom fs.val.length y.1 y.2) call (by simp) ?_
  rintro ⟨ns,x,i⟩ ⟨lt,a,b⟩ r body
  dsimp only at lt a b
  have room : NameRoom i.val ns x :=
    ⟨a,b,rawRoom (by omega) (by decide),rawRoom (by omega) (by decide)⟩
  refine ⟨⟨lt,room⟩,?_⟩
  dsimp only [nameBody,amount_sizes_loop0.body] at body
  split at body
  · obtain ⟨f,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨v,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,exp,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    have more : i.val < fs.val.length := by scalar_tac
    simp only [Replay.vec_push_ok_val push,Replay.vec_push_ok_val exp,List.length_append,
      List.length_singleton]
    omega
  · cases Result.ok_injective body
    have eq : fs.val.length = i.val := by scalar_tac
    rw [eq]
    exact room

abbrev strictBody (os : Slice eval.outcome.Outcome) (z : RawCursor Usize) :=
  eval.outcomes.strict_loop.body os z.1 z.2

def ValuePath (os : Slice eval.outcome.Outcome) (vs : alloc.vec.Vec Usize) :=
  CountedPushPath (strictBody os) os.val.length idBytes (alloc.vec.Vec.new _) vs

theorem valuePath {h os vs hv} (size : (os : Slice eval.outcome.Outcome).val.length ≤ 2^30)
    (call : eval.outcomes.strict h os = ok (.Values vs,hv)) : ValuePath os vs := by
  unfold eval.outcomes.strict at call
  obtain ⟨b,-,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · obtain ⟨xs,run,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    refine pushPathOf (by simpa using size) (by decide) run ?_
    intro u i r body
    dsimp only [strictBody,eval.outcomes.strict_loop.body] at body
    split at body
    · obtain ⟨o,-,body⟩ := (bind_eq_ok ..).mp body
      cases o with
      | Violation => simp at body
      | Val =>
        obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    · cases Result.ok_injective body
      exact ⟨by scalar_tac,rfl⟩
  obtain ⟨⟨opt,h1⟩,-,call⟩ := (bind_eq_ok ..).mp call
  cases opt <;> simp [Std.uncurry_apply_pair] at call

abbrev measureBody (fs : Slice eval.request.ReqFactor) (z : RawCursor (Usize × I64)) :=
  measure_exponents_loop.body fs z.1 z.2

def AmountValues (ctx : eval.context.Ctx) (fs : Slice eval.request.ReqFactor) (os : OutcomeVec)
    (vs : alloc.vec.Vec Usize) :=
  ValuePath os.deref vs ∧ ∃ pairs dim tail,
    measure_exponents fs = ok pairs ∧
    CountedPushPath (measureBody fs) fs.val.length 16 (alloc.vec.Vec.new _) pairs ∧
    ctx.factors_dimension_narrow pairs.deref = ok dim ∧
    eval.copies.copy_tail vs.deref fs.len = ok tail ∧ tail.val = vs.val.drop fs.val.length ∧
    GraphRoom tail.val.length idBytes

def AmountSizes (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (fs : Slice eval.request.ReqFactor) (v : ReadVec) (os : OutcomeVec) (s : eval.outcome.Stepped) :=
  ∃ names exps ps h1 g,
    amount_sizes_loop0 fs (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (names,exps) ∧
    NamePath fs names exps ∧ eval.units.size_places ctx h names.deref os.deref = ok (ps,h1) ∧
    SizePath ctx h names.deref os.deref ps h1 ∧ eval.reads.gather m ps.deref = ok g ∧
    RawGatherPath m ps.deref g ∧
    match g with
    | .Need p => s = .Need p 0#usize
    | .Got extra => ∃ w all strict h2,
      amount_sizes_loop1 v ps 0#usize = ok w ∧ Appended v ps w ∧
      amount_sizes_loop2 extra os 0#usize = ok all ∧
      CountedPushPath (unitOutcomeBody extra) extra.val.length outcomeBytes os all ∧
      eval.outcomes.strict h1 all.deref = ok (strict,h2) ∧
      ∀ vs, strict = .Values vs → AmountValues ctx fs all vs

theorem amountSizes {ctx h m sup n fs v os s hv}
    (size : (fs : Slice eval.request.ReqFactor).val.length ≤ 2^28)
    (len : (os : OutcomeVec).val.length = fs.val.length)
    (total : (v : ReadVec).val.length + fs.val.length ≤ 2^32)
    (call : amount_sizes ctx h m sup n fs ⟨v,os⟩ = ok (s,hv)) :
    AmountSizes ctx h m fs v os s := by
  unfold amount_sizes at call
  obtain ⟨⟨ns,exps⟩,make,call⟩ := (bind_eq_ok ..).mp call
  have names := namePath size make
  have width := names.2.1
  simp only [Std.uncurry_apply_pair] at call
  obtain ⟨⟨ps,h1⟩,build,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
  have path := sizePath (by simpa [width] using size) build
  have le : ps.val.length ≤ fs.val.length := by simpa [width] using path.2.1
  have gather := rawGatherPath (by simpa using (show ps.val.length ≤ 2^30 by omega)) get
  refine ⟨ns,exps,ps,h1,g,make,names,build,path,get,gather,?_⟩
  cases g with
  | Need => cases Result.ok_injective call; rfl
  | Got extra =>
    have eq : extra.val.length = ps.val.length := by simpa using gather.2.1
    obtain ⟨w,one,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨all,two,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨strict,h2⟩,test,call⟩ := (bind_eq_ok ..).mp call
    have pushes := unitOutcomePath (extra := extra) (os := os) (by omega) two
    refine ⟨w,all,strict,h2,one,appended (by omega) (by rwa [← ga_loop3_eq]),two,pushes,test,?_⟩
    rintro vs rfl
    have count := pushes.2.1
    have values := valuePath (by simpa using (show all.val.length ≤ 2^30 by omega)) test
    have full : vs.val.length = all.val.length := by simpa using values.2.1
    simp only [Std.uncurry_apply_pair] at call
    obtain ⟨pairs,measure,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨dim,narrow,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨tail,copy,-⟩ := (bind_eq_ok ..).mp call
    have suffix := spec_at (ga_copy_tail vs.deref fs.len (by simp; omega)) copy
    simp only [deref_val,Slice.len_val] at suffix
    refine ⟨values,pairs,dim,tail,measure,pushPathOf (by simp; omega) (by decide) measure ?_,
      narrow,copy,suffix,rawRoom (by rw [suffix,List.length_drop]; omega) (by decide)⟩
    intro u i r body
    dsimp only [measureBody,measure_exponents_loop.body] at body
    split at body
    · obtain ⟨f,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    · cases Result.ok_injective body
      exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
