module
public import Proofs.Steps.GrowPrim
public import Proofs.F1.ScaleFactors
public import Proofs.F1.UnitSizes
public import Proofs.ReadsSupExists

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir
open Lemma.Link.RoomLedger (SObj)

/-- For either kind of amount, discard the path operands and use the exact
values returned by the size lookups in their original order. -/
theorem ScaleInputs.of_reads {M : Memo} {names : List (Nat × Nat)}
    {os sizes : List Outcome} {xs : List Value} {count : Nat}
    (small : count ≤ 2 ^ 51) (len : os.length = count)
    (reads : Gets M (sizePlaces names os) sizes)
    (values : (os ++ sizes).mapM Outcome.value? = some xs)
    (valid : ∀ Φ m u v, M ⟨Φ, .sizeOf m u⟩ = some (.val v) → ∃ x, scaleFactor v = some x) :
    ScaleInputs (xs.drop count) count := by
  intro length active
  refine ⟨length.trans_le small,?_⟩
  rw [List.mapM_append] at values
  cases a : os.mapM Outcome.value? with
  | none => simp [a] at values
  | some left =>
    cases b : sizes.mapM Outcome.value? with
    | none => simp [a,b] at values
    | some right =>
      simp [a,b] at values
      subst xs
      rw [List.drop_left' ((mapM_value a).1.trans len)]
      have good : ∀ v ∈ right, ∃ x, scaleFactor v = some x := by
        intro v hv
        obtain ⟨p,hp,get⟩ := reads.mem_out _ ((mapM_value b).2 v hv)
        obtain ⟨⟨⟨m,u⟩,o⟩,_,eq⟩ := List.mem_filterMap.mp hp
        cases o with
        | violation => contradiction
        | val x =>
          cases x <;> try contradiction
          cases eq
          exact valid _ _ _ _ get
      clear length active b
      induction right with
      | nil => exact ⟨[],.nil⟩
      | cons v vs ih =>
        obtain ⟨x,hx⟩ := good v (by simp)
        obtain ⟨ys,hy⟩ := ih (fun w hw => good w (by simp [hw]))
        exact ⟨x :: ys,.cons hx hy⟩

theorem scale_is_numeric {x : primitives.Operand} {s : Sc} (h : ScaleInput x s) :
    x.sc.IsNum := by
  obtain ⟨_,_,rfl,a,ha⟩ := h
  generalize x.sc = sc at *
  cases sc <;> trivial

theorem scale_store {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (room : heap.cells.val.length + 8 ≤ Usize.max)
    {x : primitives.Operand} {s : Sc} (input : ScaleInput x s)
    {dim : alloc.vec.Vec (Usize × I64)} {d : Dimension} (hd : DimListRep dim.val d) :
    eval.units.store_scale heap { x with dimension := dim } ⦃ r =>
      Lists.Grew nodes heap r.2 7 ∧ ValueRep nodes r.2 r.1.val (scaleValue s d) ∧
      ∀ S : List SObj, (∀ o ∈ operandObjs (scaleValue s d), o ∈ S) → Grow nodes S 0 heap r.2 ⦄ := by
  obtain ⟨shape,keys,rfl⟩ := Tt_dimRep_iff.mp hd
  have valid : primitives.Operand.Ok {x with dimension := dim} :=
    ⟨input.valid.1.1,shape,fun bad => absurd (scale_is_numeric input) bad⟩
  rw [← input.scalar]
  have numeric := scale_is_numeric input
  obtain ⟨sc,old⟩ := x
  cases sc with
  | Num q =>
    have meas : HeapSpec.MeasDraftRep (.Dimension (alloc.vec.Vec.deref dim))
        (.dimension (dimOf dim.val)) := by
      rw [show HeapSpec.MeasDraftRep (.Dimension (alloc.vec.Vec.deref dim))
        (.dimension (dimOf dim.val)) = DimListRep (alloc.vec.Vec.deref dim).val (dimOf dim.val) from rfl,
        s1_deref_val]
      exact hd
    have qv : Rational.Valid q := input.valid.1.1
    obtain ⟨⟨id,w⟩,call,g,hv⟩ := s1_spec_exists (Lists.amount_spec heap q
      (.Dimension (alloc.vec.Vec.deref dim)) _ _ hwf (by omega) qv rfl meas)
    simp only [eval.units.store_scale,HeapSpec.number_draft_eq,bind_ok,call,spec_ok]
    obtain ⟨i,w',call',hi,rep⟩ := s1_amount hwf (by omega) q
      (.Dimension (alloc.vec.Vec.deref dim)) _ _ qv rfl meas
    simp [call] at call'
    obtain ⟨rfl,rfl⟩ := call'
    refine ⟨g.mono (by omega),hv,?_⟩
    intro S sub
    exact grow_of_interned hi (o := .val _) rep (sub _ (.head _))
  | Radical | Pair =>
    exact spec_mono (value_of_operand_accounted hwf room valid keys)
      fun _ h => ⟨h.1.mono (operandCells_le _),h.2⟩
  | _ => exact False.elim numeric

private theorem factor_ids {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : List Usize} {xs : List Value} {ss : List Sc}
    (rep : List.Forall₂ (ValueRep nodes heap) (vs.map (·.val)) xs)
    (factors : List.Forall₂ (fun x s => scaleFactor x = some s) xs ss) :
    List.Forall₂ (FactorAt nodes heap) vs ss ∧ xs.mapM scaleFactor = some ss := by
  induction vs generalizing xs ss with
  | nil =>
    simp at rep
    subst xs
    cases factors
    exact ⟨.nil,rfl⟩
  | cons i vs ih =>
    rw [List.map_cons] at rep
    cases rep with
    | cons h hs =>
      cases factors with
      | cons f fs =>
        obtain ⟨r,m⟩ := ih hs fs
        exact ⟨.cons ⟨_,h,f⟩ r,by simp [List.mapM_cons,f,m]⟩

/-- An operation on unit scales can fail on the original list of operands,
even when the failed operation only used a partial product. -/
theorem scale_failure {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hW : WfProgram ctx.program) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (small : CellsSmall heap) (room : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame} (fr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {vs : Slice Usize} {xs : List Value} (rep : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (len : xs.length ≤ 2 ^ 51)
    {op : ir.syntax.Op} {cause : primitives.Cause} {o : Op} {e : Cause}
    (h : ScaleAnswer (.Failed op cause) (.error (o,e))) :
    ∃ req h₁ out h₂, eval.outcomes.cause_requirement heap op vs cause = ok (req,h₁) ∧
      eval.outcomes.raise ctx h₁ frame req = ok (out,h₂) ∧
      Lists.Grew ctx.program.exprs.nodes.val heap h₂ 7 ∧
      OutcomeRep ctx.program.exprs.nodes.val h₂ out (c.raise Φ (e.requirement o xs)) ∧
      ∀ S : List SObj, (∀ x ∈ raiseObjs c Φ (e.requirement o xs), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap h₂ := by
  obtain ⟨rfl,hr,ne⟩ := h
  have notStep : ∀ a, cause ≠ .StepNotPositive a := by
    rintro a rfl
    cases e <;> first | exact hr.elim | exact ne _ rfl
  obtain ⟨⟨req,h₁⟩,call,g,reqRep⟩ := spec_imp_exists
    (cause_requirement_cost hwf room op vs xs rep cause e hr
      (fun v hv => absurd hv (ne v)) (fun a ha => absurd ha (notStep a)))
  rw [opIr_eq] at reqRep
  obtain ⟨out,h₂,raise,ext,wf,bound,sm,answer⟩ := s1_spec_exists_pair
    (s1_raise hp hT rfl g.2.1 hW.1 (by have := g.2.2.1; omega) (g.2.2.2 small)
      (Lists.frameMono g.1 fr) reqRep (cause_req_small _ len))
  have same : h₁ = heap := by
    obtain ⟨v,copy,_⟩ := spec_imp_exists (Lists.copy_ids_spec vs)
    cases cause <;> first | exact (notStep _ rfl).elim
                          | (simp [eval.outcomes.cause_requirement,copy] at call; exact call.2.symm)
  subst h₁
  have hg := s1_raise_grow hp hT rfl hwf hW.1 (by omega) fr reqRep
  rw [raise,spec_ok] at hg
  exact ⟨req,heap,out,h₂,call,raise,
    ⟨HeapSpec.heapExtends_trans g.1 ext,wf,by have := g.2.2.1; omega,fun _ => sm⟩,answer,hg⟩

theorem exact_amount_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hW : WfProgram ctx.program) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (small : CellsSmall heap) (room : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame} (fr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {vs : Slice Usize} {xs : List Value} (rep : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (len : xs.length ≤ 2 ^ 51)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {d : Dimension}
    (hd : DimListRep dim.val d) (lengths : vs.val.length = exps.val.length)
    {n : Option math.rationals.Rational} (valid : ∀ q ∈ n, Rational.Valid q)
    {ss : List Sc}
    (factors : List.Forall₂ (fun x s => scaleFactor x = some s) xs ss)
    (symbolic : ∃ (j : Nat) (r : Radical) (D : Dimension), xs[j]? = some (.radical r D)) :
    eval.units.exact_amount ctx heap frame exps dim vs n ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 7 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1
        (symbolicAmount c Φ (n.map Rational.toQ) (exps.val.map (·.val)) d xs) ∧
      ∀ S : List SObj, (∀ x ∈ optObjs c Φ
        (symbolicAmount c Φ (n.map Rational.toQ) (exps.val.map (·.val)) d xs), x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  obtain ⟨ids,scaled⟩ := factor_ids rep factors
  have xl : vs.val.length = xs.length := by simpa using rep.length_eq
  have sizes : Slice.len vs = Slice.len exps := by apply HeapSpec.usize_ext; simp [lengths]
  have lenEq : xs.length = (exps.val.map (·.val)).length := by simp [← lengths,xl]
  simp only [eval.units.exact_amount,sizes,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    symbolicAmount,lenEq,scaled,Option.map_some]
  obtain ⟨j,r,D,hj⟩ := symbolic
  have bound := (List.getElem?_eq_some_iff.mp hj).1
  unfold eval.units.exact_amount_loop
  apply loop.spec_decr_nat (measure := fun i : Usize => vs.val.length - i.val)
    (inv := fun i => i.val ≤ j)
  · intro i hi
    have vi : i.val < vs.val.length := by omega
    have more : i < Slice.len vs := by scalar_tac
    obtain ⟨v,hv⟩ : ∃ v, vs.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem vi⟩
    obtain ⟨x,hx⟩ : ∃ x, xs[i.val]? = some x :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have hv' : (vs.val.map (·.val))[i.val]? = some v.val := by simp [hv]
    have cell := forall₂_getElem?' rep hv' hx
    have ix : Slice.index_usize vs i = ok v := by simp [Slice.index_usize,hv]
    unfold eval.units.exact_amount_loop.body
    simp only [more,↓reduceIte,ix,bind_ok]
    by_cases sym : ∃ y E, x = .radical y E
    · obtain ⟨y,E,rfl⟩ := sym
      obtain ⟨z,product,answer⟩ := spec_imp_exists (scale_product_spec ids lengths valid)
      cases z with
      | Value u =>
        cases e : scaleAmount (n.map Rational.toQ) ss (exps.val.map (·.val)) with
        | error => rw [e] at answer; exact False.elim answer
        | ok s =>
          rw [e] at answer
          obtain ⟨ds,copy,same⟩ := spec_imp_exists (Lists.copy_dimension_spec dim)
          obtain ⟨⟨id,w⟩,store,g,hv,hgrow⟩ := spec_imp_exists
            (scale_store hwf room (x := u) (s := s) answer (dim := ds) (by rw [same]; exact hd))
          cases cell with
          | radical h | pair h =>
            simp only [given_index_cell heap v _ h,bind_ok,↓reduceIte,product,copy,store,
              uncurry_apply_pair,spec_ok]
            exact ⟨g,OutcomeRep.val hv,hgrow⟩
      | Failed op cause =>
        cases e : scaleAmount (n.map Rational.toQ) ss (exps.val.map (·.val)) with
        | ok => rw [e] at answer; exact False.elim answer
        | error err =>
          obtain ⟨o,f⟩ := err
          rw [e] at answer
          obtain ⟨req,w,out,w',call,raise,g,ho,hgrow⟩ :=
            scale_failure hp hT hW hwf small room fr rep len (op := op) (cause := cause)
              (o := o) (e := f) answer
          cases cell with
          | radical h | pair h =>
            simp only [given_index_cell heap v _ h,bind_ok,↓reduceIte,product,call,raise,
              uncurry_apply_pair,spec_ok]
            refine ⟨g,ho,?_⟩
            intro S sub
            exact hgrow S fun x hx => sub x (by simpa [optObjs,outObjs_raise] using hx)
    · have lt : i.val < j := by
        apply lt_of_le_of_ne hi
        rintro eq
        rw [eq,hj,Option.some.injEq] at hx
        exact sym ⟨r,D,hx.symm⟩
      obtain ⟨u,add,inc⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have iu : u.val = i.val + 1 := by scalar_tac
      cases cell with
      | radical | pair => simp at sym
      | bool h | num h | amt h | text h | range h | list h | inst h | keyed h =>
        simp only [given_index_cell heap v _ h,bind_ok,Bool.false_eq_true,↓reduceIte,add,spec_ok]
        exact ⟨by omega,by omega⟩
  · simp

/-- Both unit literals and supplied amounts enter the exact product on
the first symbolic factor, regardless of preceding rational factors. -/
theorem symbolic_amount_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hW : WfProgram ctx.program) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (small : CellsSmall heap) (room : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame} (fr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {vs : Slice Usize} {xs : List Value} (rep : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (len : xs.length ≤ 2 ^ 51)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {d : Dimension}
    (hd : DimListRep dim.val d) (lengths : vs.val.length = exps.val.length)
    {n : Option math.rationals.Rational} (valid : ∀ q ∈ n, Rational.Valid q)
    {ss : List Sc}
    (factors : List.Forall₂ (fun x s => scaleFactor x = some s) xs ss)
    (symbolic : ∃ (j : Nat) (r : Radical) (D : Dimension), xs[j]? = some (.radical r D)) :
    (match n with
    | none => eval.units.unit_out ctx heap frame exps dim vs
    | some q => eval.units.supplied_out ctx heap frame q exps dim vs) ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 7 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1
        (symbolicAmount c Φ (n.map Rational.toQ) (exps.val.map (·.val)) d xs) ⦄ := by
  obtain ⟨j,r,D,hj⟩ := symbolic
  obtain ⟨o,call,h⟩ := spec_imp_exists (sizes_of_spec rep (Slice.len exps))
  rw [qsOf_none_of_bad hj (.inl rfl)] at h
  have result := spec_mono (exact_amount_spec hp hT hW hwf small room fr rep len hd lengths valid factors
    ⟨j,r,D,hj⟩) (fun _ h => And.intro h.1 h.2.1)
  cases o with
  | some => exact False.elim h
  | none =>
    cases n <;> simp only [eval.units.unit_out,eval.units.supplied_out,call,bind_ok] <;> exact result

/-- Squaring a stored square-root scale recovers the radicand exactly.
The input can carry a derived dimension. The output uses the planned one. -/
theorem squared_root_unit {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hW : WfProgram ctx.program) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (small : CellsSmall heap) (room : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame} (fr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {vs : Slice Usize} {q : ℚ} {D : Dimension}
    (rep : ValuesRep ctx.program.exprs.nodes.val heap vs [.radical (.single q (.root q)) D])
    (hq : 0 < q) (hw : (Quadratic.root q).within)
    {exps : Slice I64} (square : exps.val.map (·.val) = [2])
    {dim : Slice (Usize × I64)} {d : Dimension} (hd : DimListRep dim.val d) :
    ∃ id w, eval.units.unit_out ctx heap frame exps dim vs = ok (some (.Val id),w) ∧
      Lists.Grew ctx.program.exprs.nodes.val heap w 7 ∧
      ValueRep ctx.program.exprs.nodes.val w id.val (.amt q (.dimension d)) := by
  have lengths : vs.val.length = exps.val.length := by
    have a := List.Forall₂.length_eq rep
    have b := congrArg List.length square
    simp only [List.length_map, List.length_cons, List.length_nil] at a b
    exact a.trans b.symm
  have result := symbolic_amount_spec hp hT hW hwf small room fr rep (by simp)
    hd lengths (n := none) (by simp) (ss := [.radical (.single q (.root q))])
    (.cons (by simp [scaleFactor, Radical.within, hw, Radical.value, hq]) .nil)
    ⟨0,_,_,rfl⟩
  simp only [Option.map_none, square, symbolicAmount_square_root c Φ D d q hq hw] at result
  obtain ⟨⟨o,w⟩,call,g,ho⟩ := spec_imp_exists result
  cases o with
  | none => exact False.elim ho
  | some o =>
    change OutcomeRep _ w o (.val (.amt q (.dimension d))) at ho
    cases ho with
    | val v => exact ⟨_,w,call,g,v⟩

/-- For either entry point, a successful product has its exact real magnitude.
A failure records the cause and the original values in factor order. -/
theorem evaluated_scale {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hW : WfProgram ctx.program) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (small : CellsSmall heap) (room : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame} (fr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {vs : Slice Usize} {xs : List Value} (rep : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (len : xs.length ≤ 2 ^ 51)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {d : Dimension}
    (hd : DimListRep dim.val d) (lengths : vs.val.length = exps.val.length)
    {n : Option math.rationals.Rational} (valid : ∀ q ∈ n, Rational.Valid q)
    {ss : List Sc}
    (factors : List.Forall₂ (fun x s => scaleFactor x = some s) xs ss)
    (symbolic : ∃ (j : Nat) (r : Radical) (D : Dimension), xs[j]? = some (.radical r D)) :
    let a := n.map Rational.toQ
    let ks := exps.val.map (·.val)
    ∃ o w out, (match n with
      | none => eval.units.unit_out ctx heap frame exps dim vs
      | some q => eval.units.supplied_out ctx heap frame q exps dim vs) = ok (some o,w) ∧
      Lists.Grew ctx.program.exprs.nodes.val heap w 7 ∧
      OutcomeRep ctx.program.exprs.nodes.val w o out ∧
      match out with
      | .val v => ∃ qs, xs.mapM Value.magnitude = some qs ∧ qs.length = ks.length ∧
          (∀ q ∈ qs, 0 < q) ∧ v.magnitude = some ((a.getD 1 : ℚ) *
            ((qs.zip ks).map fun p => p.1 ^ p.2).prod : ℝ)
      | .violation S _ => ∃ op cause, scaleAmount a ss ks = .error (op,cause) ∧
          S = [⟨c.subject Φ, cause.requirement op xs⟩] := by
  intro a ks
  obtain ⟨⟨o,w⟩,call,g,ho⟩ := spec_imp_exists
    (symbolic_amount_spec hp hT hW hwf small room fr rep len hd lengths valid factors symbolic)
  obtain ⟨_,mapped⟩ := factor_ids rep factors
  have length : xs.length = ks.length := by
    simpa [ks, ← lengths] using rep.length_eq.symm
  have existsOut : ∃ v, symbolicAmount c Φ a ks d xs = some v := by
    simp [symbolicAmount, length, mapped]
  obtain ⟨out,hout⟩ := existsOut
  change OptOutcomeRep _ w o (symbolicAmount c Φ a ks d xs) at ho
  rw [hout] at ho
  cases o with
  | none => exact False.elim ho
  | some o =>
    refine ⟨o,w,out,call,g,ho,?_⟩
    cases out with
    | val v => exact symbolicAmount_value hout
    | violation S h =>
      obtain ⟨ys,op,cause,hys,fail,src⟩ := symbolicAmount_failure hout
      rw [mapped,Option.some.injEq] at hys
      exact ⟨op,cause,hys.symm ▸ fail,src⟩

/-- If the rational check failed for a length mismatch or there is no
radical, the second pass does not attempt arithmetic or change the heap. -/
theorem exact_amount_none {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {vs : Slice Usize} {xs : List Value} (rep : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    {exps : Slice I64} (skip : vs.val.length = exps.val.length →
      ∀ (j : Nat) (r : Radical) (D : Dimension), xs[j]? ≠ some (.radical r D))
    (frame : Usize) (dim : Slice (Usize × I64)) (n : Option math.rationals.Rational) :
    eval.units.exact_amount ctx heap frame exps dim vs n = ok (none,heap) := by
  simp only [eval.units.exact_amount]
  split
  · rfl
  · rename_i same
    have lengths : vs.val.length = exps.val.length := by scalar_tac
    have xl : vs.val.length = xs.length := by simpa using rep.length_eq
    suffices h : eval.units.exact_amount_loop ctx.program ctx.annotations ctx.tables
        ctx.request heap frame exps dim vs n 0#usize ⦃ r => r = (none,heap) ⦄ by
      obtain ⟨r,call,rfl⟩ := spec_imp_exists h
      exact call
    unfold eval.units.exact_amount_loop
    apply loop.spec_decr_nat (measure := fun i : Usize => vs.val.length - i.val)
      (inv := fun i => i.val ≤ vs.val.length)
    · intro i hi
      unfold eval.units.exact_amount_loop.body
      by_cases more : i < Slice.len vs
      · simp only [more,↓reduceIte]
        have vi : i.val < vs.val.length := by scalar_tac
        obtain ⟨v,hv⟩ : ∃ v, vs.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem vi⟩
        obtain ⟨x,hx⟩ : ∃ x, xs[i.val]? = some x :=
          ⟨_,List.getElem?_eq_getElem (by omega)⟩
        have hv' : (vs.val.map (·.val))[i.val]? = some v.val := by simp [hv]
        have cell := forall₂_getElem?' rep hv' hx
        have ix : Slice.index_usize vs i = ok v := by simp [Slice.index_usize,hv]
        obtain ⟨u,add,inc⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        have iu : u.val = i.val + 1 := by scalar_tac
        cases cell with
        | radical | pair => exact (skip lengths i.val _ _ hx).elim
        | bool h | num h | amt h | text h | range h | list h | inst h | keyed h =>
          simp only [ix,bind_ok,given_index_cell heap v _ h,Bool.false_eq_true,↓reduceIte,add,spec_ok]
          exact ⟨by omega,by omega⟩
      · simp [more]
    · simp

private theorem numeric_of_no_radicals {xs : List Value} {ss : List Sc}
    (mapped : xs.mapM scaleFactor = some ss)
    (plain : ∀ (j : Nat) (r : Radical) (D : Dimension), xs[j]? ≠ some (.radical r D)) :
    ∃ qs, xs.mapM numOf = some qs := by
  induction xs generalizing ss with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at mapped
    obtain ⟨s,hs,rest⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨ys,hy,_⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨qs,hqs⟩ := ih hy (fun j => plain (j+1))
    have someNum : ∃ q, numOf x = some q := by
      cases x with
      | num | amt => exact ⟨_,rfl⟩
      | radical => exact (plain 0 _ _ rfl).elim
      | _ => simp [scaleFactor] at hs
    obtain ⟨q,hq⟩ := someNum
    exact ⟨q :: qs, by simp [hq,hqs]⟩

theorem exact_amount_fallback {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hW : WfProgram ctx.program) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (small : CellsSmall heap) (room : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame} (fr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {vs : Slice Usize} {xs : List Value} (rep : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {d : Dimension}
    (hd : DimListRep dim.val d) (inputs : ScaleInputs xs exps.val.length)
    {n : Option math.rationals.Rational} (valid : ∀ q ∈ n, Rational.Valid q) :
    eval.units.exact_amount ctx heap frame exps dim vs n ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 7 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1
        (if xs.mapM numOf = none then
          symbolicAmount c Φ (n.map Rational.toQ) (exps.val.map (·.val)) d xs else none) ∧
      ∀ S : List SObj, (∀ x ∈ optObjs c Φ
        (if xs.mapM numOf = none then
          symbolicAmount c Φ (n.map Rational.toQ) (exps.val.map (·.val)) d xs else none), x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have xl : vs.val.length = xs.length := by simpa using rep.length_eq
  by_cases active : xs.length = exps.val.length ∧
      ∃ (j : Nat) (r : Radical) (D : Dimension), xs[j]? = some (.radical r D)
  · obtain ⟨len,ss,factors⟩ := inputs active.1 active.2
    have nonrat : xs.mapM numOf = none := by
      obtain ⟨j,r,D,hj⟩ := active.2
      cases eq : xs.mapM numOf with
      | none => rfl
      | some qs =>
        have related := mapM_numOf_iff.mp eq
        have lt : j < qs.length := related.length_eq ▸ (List.getElem?_eq_some_iff.mp hj).1
        have bad := forall₂_getElem?' related hj (List.getElem?_eq_getElem lt)
        contradiction
    simp only [nonrat, ↓reduceIte]
    exact exact_amount_spec hp hT hW hwf small room fr rep len hd (xl.trans active.1)
      valid factors active.2
  · have skip : xs.length = exps.val.length →
        ∀ (j : Nat) (r : Radical) (D : Dimension), xs[j]? ≠ some (.radical r D) :=
      fun h j r D eq => active ⟨h,j,r,D,eq⟩
    rw [exact_amount_none rep (fun h => skip (xl.symm.trans h)) frame dim n,spec_ok]
    refine ⟨(Lists.Grew.refl hwf).mono (by omega),?_,fun S _ => grow_refl _ _ _⟩
    split
    · rename_i h
      unfold symbolicAmount
      split
      · rename_i len
        cases eq : xs.mapM scaleFactor with
        | none => trivial
        | some ss =>
          obtain ⟨qs,hq⟩ := numeric_of_no_radicals eq (skip (by simpa using len))
          rw [h] at hq
          contradiction
      · trivial
    · trivial

end Lemma.Link.F1
