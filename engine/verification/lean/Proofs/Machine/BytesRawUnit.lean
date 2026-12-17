module
public import Proofs.Machine.BytesStoreRun
public import Proofs.Machine.BytesSources
public import Proofs.Machine.BytesUnitExit
public import Proofs.Steps.GivenAmountLoops
public import Proofs.Steps.GrowWalk

/-! The two gathers in step_unit. The first can discard four parallel
factor buffers. The second can also discard the whole first gather and
a filtered size-place vector. Only two successful gathers concatenate. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

abbrev FactorBuffers := alloc.vec.Vec Usize × alloc.vec.Vec (Usize × Usize) ×
  alloc.vec.Vec I64 × alloc.vec.Vec (Usize × I64)

def FactorRoom (n : Nat) (v : FactorBuffers) :=
  v.1.val.length = n ∧ v.2.1.val.length = n ∧ v.2.2.1.val.length = n ∧ v.2.2.2.val.length = n ∧
  GraphRoom v.1.val.length idBytes ∧ GraphRoom v.2.1.val.length pairBytes ∧
  GraphRoom v.2.2.1.val.length 8 ∧ GraphRoom v.2.2.2.val.length 16

abbrev FactorCursor := alloc.vec.Vec Usize × alloc.vec.Vec (Usize × Usize) ×
  alloc.vec.Vec I64 × alloc.vec.Vec (Usize × I64) × Usize

abbrev factorBody (fs : Slice ir.program.Factor) (z : FactorCursor) :=
  eval.steps.step_unit_loop0.body fs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def FactorPath (fs : Slice ir.program.Factor) (out : FactorBuffers) :=
  History (factorBody fs) (fun z _ => z.2.2.2.2.val ≤ fs.val.length ∧
    FactorRoom z.2.2.2.2.val (z.1,z.2.1,z.2.2.1,z.2.2.2.1))
    (alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize) out ∧
  FactorRoom fs.val.length out

theorem factorPath {fs : Slice ir.program.Factor} {out} (size : fs.val.length ≤ 2^28)
    (call : eval.steps.step_unit_loop0 fs (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok out) : FactorPath fs out := by
  refine historyOfCall (fun z : FactorCursor => z.2.2.2.2.val ≤ fs.val.length ∧
    z.1.val.length = z.2.2.2.2.val ∧ z.2.1.val.length = z.2.2.2.2.val ∧
    z.2.2.1.val.length = z.2.2.2.2.val ∧ z.2.2.2.1.val.length = z.2.2.2.2.val)
    (FactorRoom fs.val.length) call (by simp) ?_
  rintro ⟨e,n,x,m,i⟩ ⟨le,a,b,c,d⟩ r body
  dsimp only at le a b c d
  have room : FactorRoom i.val (e,n,x,m) :=
    ⟨a,b,c,d,rawRoom (by dsimp only; omega) (by decide),rawRoom (by dsimp only; omega) (by decide),
      rawRoom (by dsimp only; omega) (by decide),rawRoom (by dsimp only; omega) (by decide)⟩
  refine ⟨⟨le,room⟩,?_⟩
  dsimp only [factorBody,eval.steps.step_unit_loop0.body] at body
  split at body
  · obtain ⟨f,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨e',p,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨n',q,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨x',s,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨m',t,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have lt : i.val < fs.val.length := by scalar_tac
    simp only [Replay.vec_push_ok_val p,Replay.vec_push_ok_val q,Replay.vec_push_ok_val s,
      Replay.vec_push_ok_val t,List.length_append,List.length_singleton]
    omega
  · cases Result.ok_injective body
    exact (show i.val = fs.val.length by scalar_tac) ▸ room

abbrev SizeCursor := eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize

abbrev sizeBody (ctx : eval.context.Ctx) (ns : Slice (Usize × Usize))
    (os : Slice eval.outcome.Outcome) (z : SizeCursor) :=
  eval.units.size_places_loop.body ctx.program ctx.annotations ctx.tables ctx.request ns os z.1 z.2.1 z.2.2

def SizeFrame (ctx : eval.context.Ctx) (h : eval.heap.Heap) (nm : Usize × Usize)
    (o : eval.outcome.Outcome) (opt : Option eval.outcome.Place) (hv : eval.heap.Heap) :=
  eval.units.size_place ctx h nm o = ok (opt,hv) ∧
  match opt with
  | none => hv = h
  | some p => ∃ v i, o = .Val v ∧ eval.cells.instance_of_value h v = ok (some i) ∧
      DraftCall h (.FrameRoot i none) p.frame hv ∧ ctx.size_of_expr nm.1 nm.2 = ok p.expr

theorem sizeFrame {ctx h nm o opt hv}
    (limit : h.cells.val.length + 1 ≤ 2^55)
    (call : eval.units.size_place ctx h nm o = ok (opt,hv)) :
    SizeFrame ctx h nm o opt hv ∧ hv.cells.val.length ≤ h.cells.val.length + 1 := by
  have eq := call
  obtain ⟨m,u⟩ := nm
  unfold eval.units.size_place at eq
  cases o with
  | Violation => cases Result.ok_injective eq; exact ⟨⟨call,rfl⟩,Nat.le_succ _⟩
  | Val v =>
    obtain ⟨val,get,eq⟩ := (bind_eq_ok ..).mp eq
    cases val with
    | none => cases Result.ok_injective eq; exact ⟨⟨call,rfl⟩,Nat.le_succ _⟩
    | some i =>
      obtain ⟨⟨f,x⟩,make,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨e,expr,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      have count := rootBound make
      exact ⟨⟨call,v,i,rfl,get,rootWrite make (count.trans limit),expr⟩,count⟩

def SizePath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (ns : Slice (Usize × Usize))
    (os : Slice eval.outcome.Outcome) (ps : alloc.vec.Vec eval.outcome.Place) (hv : eval.heap.Heap) :=
  History (sizeBody ctx ns os) (fun z r => z.2.1.val.length ≤ z.2.2.val ∧
    z.2.2.val ≤ ns.val.length ∧ GraphRoom z.2.1.val.length placeBytes ∧
    match r with
    | .done y => y.2 = z.1
    | .cont y => ∃ nm o opt, ns.index_usize z.2.2 = ok nm ∧ os.index_usize z.2.2 = ok o ∧
        SizeFrame ctx z.1 nm o opt y.1)
    (h,alloc.vec.Vec.new _,0#usize) (ps,hv) ∧
  ps.val.length ≤ ns.val.length ∧ GraphRoom ps.val.length placeBytes

theorem sizePath {ctx h ns os ps hv} (size : (ns : Slice (Usize × Usize)).val.length ≤ 2^28)
    (limit : h.cells.val.length ≤ visitCells)
    (call : eval.units.size_places ctx h ns os = ok (ps,hv)) : SizePath ctx h ns os ps hv := by
  refine historyOfCall (fun z : SizeCursor => z.2.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ ns.val.length ∧
      z.1.cells.val.length ≤ h.cells.val.length + z.2.2.val)
    (fun y => y.1.val.length ≤ ns.val.length ∧ GraphRoom y.1.val.length placeBytes) call (by simp) ?_
  rintro ⟨heap,v,i⟩ ⟨len,le,budget⟩ r body
  dsimp only at len le budget
  have room := rawRoom (show v.val.length ≤ 2^30 by omega) (show placeBytes ≤ 16 by decide)
  dsimp only [sizeBody,eval.units.size_places_loop.body] at body
  split at body
  · have lt : i.val < ns.val.length := by scalar_tac
    split at body
    · obtain ⟨nm,nameAt,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨o,valueAt,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨opt,h'⟩,make,body⟩ := (bind_eq_ok ..).mp body
      simp only [Std.uncurry_apply_pair] at body
      obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
      obtain ⟨write,upper⟩ := sizeFrame (by unfold visitCells at limit; omega) make
      refine ⟨⟨len,le,room,nm,o,opt,nameAt,valueAt,write⟩,?_⟩
      change w.val.length ≤ j.val ∧ j.val ≤ ns.val.length ∧ h'.cells.val.length ≤ h.cells.val.length + j.val
      cases opt with
      | none => cases Result.ok_injective add; omega
      | some q =>
        rw [Replay.vec_push_ok_val add,List.length_append,List.length_singleton]
        omega
    · cases Result.ok_injective body; exact ⟨⟨len,le,room,rfl⟩,len.trans le,room⟩
  · cases Result.ok_injective body; exact ⟨⟨len,le,room,rfl⟩,len.trans le,room⟩

abbrev unitReadBody (sizes : alloc.vec.Vec eval.outcome.Place) (z : RawCursor eval.outcome.Place) :=
  eval.steps.step_unit_loop1.body sizes z.1 z.2

abbrev unitOutcomeBody (extra : alloc.vec.Vec eval.outcome.Outcome) (z : RawCursor eval.outcome.Outcome) :=
  eval.steps.step_unit_loop2.body extra z.1 z.2

theorem unitOutcomePath {extra os all : alloc.vec.Vec eval.outcome.Outcome}
    (size : os.val.length + extra.val.length ≤ 2^30)
    (call : eval.steps.step_unit_loop2 extra os 0#usize = ok all) :
    CountedPushPath (unitOutcomeBody extra) extra.val.length outcomeBytes os all := by
  refine pushPathOf size (by decide) call ?_
  intro u i r body
  dsimp only [unitOutcomeBody,eval.steps.step_unit_loop2.body] at body
  split at body
  · obtain ⟨o,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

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

def UnitFinish (ctx : eval.context.Ctx) (h : eval.heap.Heap) (me : Narrow)
    (all : alloc.vec.Vec eval.outcome.Outcome) (n f : Usize) (exps : Slice I64)
    (reads : alloc.vec.Vec eval.outcome.Place) (s : eval.outcome.Stepped) (finalHeap : eval.heap.Heap) :=
  ∃ result hv, eval.outcomes.strict h all.deref = ok (result,hv) ∧ StrictSources h all.deref result hv ∧
    ∀ vs, result = .Values vs → ValuePath all.deref vs ∧ ∃ dim tail,
      ctx.factors_dimension_narrow me.deref = ok dim ∧ NarrowPath ctx me.deref dim ∧
      eval.copies.copy_tail vs.deref n = ok tail ∧ tail.val = vs.val.drop n.val ∧
      GraphRoom tail.val.length idBytes ∧ ∃ o, s = .Done reads o ∧
        UnitOutPath ctx hv f exps dim.deref tail.deref o finalHeap

def UnitRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (fs : Slice ir.program.Factor) (s : eval.outcome.Stepped)
    (finalHeap : eval.heap.Heap) :=
  ∃ e n x me ps g,
    eval.steps.step_unit_loop0 fs (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (e,n,x,me) ∧
    FactorPath fs (e,n,x,me) ∧ eval.reads.places_of p.frame e.deref = ok ps ∧
    CountedPushPath (placesBody p.frame e.deref) e.deref.val.length placeBytes (alloc.vec.Vec.new _) ps ∧
    eval.reads.gather m ps.deref = ok g ∧ RawGatherPath m ps.deref g ∧
    match g with
    | .Need q => s = .Need q 0#usize
    | .Got os => ∃ sizes hv next,
      eval.units.size_places ctx h n.deref os.deref = ok (sizes,hv) ∧
      SizePath ctx h n.deref os.deref sizes hv ∧ eval.reads.gather m sizes.deref = ok next ∧
      RawGatherPath m sizes.deref next ∧
      match next with
      | .Need q => s = .Need q 0#usize
      | .Got extra => ∃ reads all,
        eval.steps.step_unit_loop1 ps sizes 0#usize = ok reads ∧
        CountedPushPath (unitReadBody sizes) sizes.val.length placeBytes ps reads ∧
        eval.steps.step_unit_loop2 extra os 0#usize = ok all ∧
        CountedPushPath (unitOutcomeBody extra) extra.val.length outcomeBytes os all ∧
        UnitFinish ctx hv me all fs.len p.frame x.deref reads s finalHeap

theorem unitRaw {ctx h m p fs s hv} (env : DimensionEnv ctx)
    (size : (fs : Slice ir.program.Factor).val.length ≤ 2^28)
    {nodes} (wf : WfHeap nodes h)
    (startCells : h.cells.val.length ≤ visitCells)
    (post : ∀ v o, s = eval.outcome.Stepped.Done v o → WfHeap nodes hv ∧ hv.cells.val.length ≤ 2^56 ∧ HeapBytes hv)
    (call : eval.steps.step_unit ctx h m p fs = ok (s,hv)) : UnitRaw ctx h m p fs s hv := by
  unfold eval.steps.step_unit at call
  obtain ⟨⟨e,n,x,me⟩,start,call⟩ := (bind_eq_ok ..).mp call
  have factors := factorPath size start
  obtain ⟨a,b,-,width,-⟩ := factors.2
  dsimp only at a b width
  simp only [Std.uncurry_apply_pair] at call
  obtain ⟨ps,make,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨g,read,call⟩ := (bind_eq_ok ..).mp call
  have places := rawPlaces (by simpa using (show e.val.length ≤ 2^30 by omega)) make
  have len : ps.val.length = e.val.length := by simpa using places.2.1
  have first := rawGatherPath (by simpa using (show ps.val.length ≤ 2^30 by omega)) read
  refine ⟨e,n,x,me,ps,g,start,factors,make,places,read,first,?_⟩
  cases g with
  | Need q => cases Result.ok_injective call; rfl
  | Got os =>
    have osLen : os.val.length = ps.val.length := by simpa using first.2.1
    obtain ⟨⟨sizes,heap⟩,build,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    obtain ⟨next,get,call⟩ := (bind_eq_ok ..).mp call
    have path := sizePath (by simpa using (show n.val.length ≤ 2^28 by omega)) startCells build
    have le : sizes.val.length ≤ n.val.length := by simpa using path.2.1
    have second := rawGatherPath (by simpa using (show sizes.val.length ≤ 2^30 by omega)) get
    refine ⟨sizes,heap,next,build,path,get,second,?_⟩
    cases next with
    | Need q => cases Result.ok_injective call; rfl
    | Got extra =>
      have extraLen : extra.val.length = sizes.val.length := by simpa using second.2.1
      obtain ⟨reads,one,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨all,two,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨result,h2⟩,test,call⟩ := (bind_eq_ok ..).mp call
      have pushes := unitOutcomePath (extra := extra) (os := os) (by omega) two
      refine ⟨reads,all,one,pushPathOf (by omega) (by decide) one ?_,two,
        pushes,result,h2,test,sizeSources wf build test ?_,?_⟩
      · intro u i r body
        dsimp only [unitReadBody,eval.steps.step_unit_loop1.body] at body
        split at body
        · obtain ⟨v,-,body⟩ := (bind_eq_ok ..).mp body
          obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
          obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
          cases Result.ok_injective body
          exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
        · cases Result.ok_injective body
          exact ⟨by scalar_tac,rfl⟩
      · rintro o rfl
        cases Result.ok_injective call
        exact post _ _ rfl
      rintro vs rfl
      have count := pushes.2.1
      have values := valuePath (by simpa using (show all.val.length ≤ 2^30 by omega)) test
      have full : vs.val.length = all.val.length := by simpa using values.2.1
      simp only [Std.uncurry_apply_pair] at call
      obtain ⟨dim,narrow,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨tail,copy,call⟩ := (bind_eq_ok ..).mp call
      have suffix := spec_at (ga_copy_tail vs.deref fs.len (by simp; omega)) copy
      simp only [deref_val,Slice.len_val] at suffix
      have bound : tail.val.length ≤ 2^30 := by rw [suffix,List.length_drop]; omega
      obtain ⟨⟨out,h3⟩,finish,call⟩ := (bind_eq_ok ..).mp call
      obtain _ | o := out
      · simp at call
      cases Result.ok_injective call
      obtain ⟨wf',limit,bytes⟩ := post _ _ rfl
      have eq := s1_strict_values_heap test
      subst h2
      exact ⟨values,dim,tail,narrow,narrowPath env (by simpa [width] using size) narrow,copy,
        suffix,rawRoom bound (by decide),o,rfl,unitOutPath (sizeLight wf build) wf' limit bytes
          (narrowLength (narrowPath env (by simpa [width] using size) narrow))
          (by simpa using bound) finish⟩

end Lemma.Machine.GlobalBytes
