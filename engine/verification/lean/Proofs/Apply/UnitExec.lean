module
public import Proofs.Apply.UnitLoops
public import Proofs.Apply.UnitCells
public import Proofs.Apply.SizeRule

/-! What `step_unit` does, after the loop that reads the factors and the places of the
instances. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists

theorem unit_exec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (factors : alloc.vec.Vec ir.program.Factor)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Unit factors))
    (exprs : alloc.vec.Vec Usize) (names : alloc.vec.Vec (Usize × Usize))
    (exps : alloc.vec.Vec I64) (mexps : alloc.vec.Vec (Usize × I64))
    (hl0 : eval.steps.unit_columns_loop (alloc.vec.Vec.deref factors) (alloc.vec.Vec.new Usize)
      (alloc.vec.Vec.new (Usize × Usize)) (alloc.vec.Vec.new I64)
      (alloc.vec.Vec.new (Usize × I64)) 0#usize = ok (exprs, names, exps, mexps))
    (reads : alloc.vec.Vec eval.outcome.Place)
    (hreads : eval.reads.places_of place.frame (alloc.vec.Vec.deref exprs) = ok reads) :
    eval.steps.step ctx heap memo place 0#usize =
      (do
        let g ← eval.reads.gather memo (alloc.vec.Vec.deref reads)
        match g with
        | eval.reads.Gathered.Got os =>
          let (sizes, heap1) ←
            eval.units.size_places ctx heap (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os)
          let g1 ← eval.reads.gather memo (alloc.vec.Vec.deref sizes)
          match g1 with
          | eval.reads.Gathered.Got x =>
            let reads1 ← eval.steps.step_unit_loop0 reads sizes 0#usize
            let all ← eval.steps.step_unit_loop1 x os 0#usize
            let (s6, heap2) ← eval.outcomes.strict heap1 (alloc.vec.Vec.deref all)
            match s6 with
            | eval.outcomes.Strict.Values vs =>
              let dimension ← eval.context.Ctx.factors_dimension_narrow ctx
                (alloc.vec.Vec.deref mexps)
              let sizes_only ← eval.copies.copy_tail (alloc.vec.Vec.deref vs)
                (Slice.len (alloc.vec.Vec.deref factors))
              let (out, heap3) ← eval.units.unit_out ctx heap2 place.frame
                (alloc.vec.Vec.deref exps) (alloc.vec.Vec.deref dimension)
                (alloc.vec.Vec.deref sizes_only)
              match out with
              | none => fail Error.panic
              | some o => ok (eval.outcome.Stepped.Done reads1 o, heap3)
            | eval.outcomes.Strict.Violation o => ok (eval.outcome.Stepped.Done reads1 o, heap2)
          | eval.reads.Gathered.Need p => ok (eval.outcome.Stepped.Need p 0#usize, heap1)
        | eval.reads.Gathered.Need p => ok (eval.outcome.Stepped.Need p 0#usize, heap)) := by
  unfold eval.steps.step eval.steps.step_with_reads
  rw [s1_node_index ctx place _ hn]
  simp only [bind_ok]
  unfold eval.steps.step_unit eval.steps.unit_columns
  rw [hl0]
  simp only [bind_ok]
  show (do
      let reads ← eval.reads.places_of place.frame (alloc.vec.Vec.deref exprs)
      let g ← eval.reads.gather memo (alloc.vec.Vec.deref reads)
      _ : Result (eval.outcome.Stepped × eval.heap.Heap)) = _
  rw [hreads]
  simp only [bind_ok]
  rfl


/-- After the first gather and the places of the sizes. -/
theorem unit_exec2 (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (factors : alloc.vec.Vec ir.program.Factor)
    (exps : alloc.vec.Vec I64) (mexps : alloc.vec.Vec (Usize × I64))
    (reads : alloc.vec.Vec eval.outcome.Place) (names : alloc.vec.Vec (Usize × Usize))
    (os : alloc.vec.Vec eval.outcome.Outcome)
    (sizes : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap)
    (hsz : eval.units.size_places ctx heap (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os) =
      ok (sizes, heap1))
    (R : Result (eval.outcome.Stepped × eval.heap.Heap))
    (hR : R = (do
        let (sizes, heap1) ←
          eval.units.size_places ctx heap (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os)
        let g1 ← eval.reads.gather memo (alloc.vec.Vec.deref sizes)
        match g1 with
        | eval.reads.Gathered.Got x =>
          let reads1 ← eval.steps.step_unit_loop0 reads sizes 0#usize
          let all ← eval.steps.step_unit_loop1 x os 0#usize
          let (s6, heap2) ← eval.outcomes.strict heap1 (alloc.vec.Vec.deref all)
          match s6 with
          | eval.outcomes.Strict.Values vs =>
            let dimension ← eval.context.Ctx.factors_dimension_narrow ctx
              (alloc.vec.Vec.deref mexps)
            let sizes_only ← eval.copies.copy_tail (alloc.vec.Vec.deref vs)
              (Slice.len (alloc.vec.Vec.deref factors))
            let (out, heap3) ← eval.units.unit_out ctx heap2 place.frame
              (alloc.vec.Vec.deref exps) (alloc.vec.Vec.deref dimension)
              (alloc.vec.Vec.deref sizes_only)
            match out with
            | none => fail Error.panic
            | some o => ok (eval.outcome.Stepped.Done reads1 o, heap3)
          | eval.outcomes.Strict.Violation o => ok (eval.outcome.Stepped.Done reads1 o, heap2)
        | eval.reads.Gathered.Need p => ok (eval.outcome.Stepped.Need p 0#usize, heap1))) :
    R = (do
        let g1 ← eval.reads.gather memo (alloc.vec.Vec.deref sizes)
        match g1 with
        | eval.reads.Gathered.Got x =>
          let reads1 ← eval.steps.step_unit_loop0 reads sizes 0#usize
          let all ← eval.steps.step_unit_loop1 x os 0#usize
          let (s6, heap2) ← eval.outcomes.strict heap1 (alloc.vec.Vec.deref all)
          match s6 with
          | eval.outcomes.Strict.Values vs =>
            let dimension ← eval.context.Ctx.factors_dimension_narrow ctx
              (alloc.vec.Vec.deref mexps)
            let sizes_only ← eval.copies.copy_tail (alloc.vec.Vec.deref vs)
              (Slice.len (alloc.vec.Vec.deref factors))
            let (out, heap3) ← eval.units.unit_out ctx heap2 place.frame
              (alloc.vec.Vec.deref exps) (alloc.vec.Vec.deref dimension)
              (alloc.vec.Vec.deref sizes_only)
            match out with
            | none => fail Error.panic
            | some o => ok (eval.outcome.Stepped.Done reads1 o, heap3)
          | eval.outcomes.Strict.Violation o => ok (eval.outcome.Stepped.Done reads1 o, heap2)
        | eval.reads.Gathered.Need p => ok (eval.outcome.Stepped.Need p 0#usize, heap1)) := by
  rw [hR, hsz]
  simp only [bind_ok]
  rfl

end Lemma.Link.Apply
