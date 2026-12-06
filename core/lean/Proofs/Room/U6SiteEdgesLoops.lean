module
public import Proofs.Room.U5SiteEdges

/-! The loops of `graph::site_edges` and `site_edges_spec`: the edges are `EdgesRep`, and their
number is at most the entries of the table of applications and the members of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- The number of edges. -/
def edgeCount (out : List (alloc.vec.Vec (eval.heap.Seg × Usize))) : Nat :=
  (out.map fun v => v.val.length).sum

/-- The first loop: an empty list of edges for each definition. -/
theorem site_edges_loop0_spec (n : Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Usize)
    (hd : d.val ≤ n.val) (hout : out.val.length = d.val) (he : ∀ v ∈ out.val, v.val = []) :
    eval.query.graph.site_edges_loop0 n out d ⦃ out' =>
      out'.val.length = n.val ∧ ∀ v ∈ out'.val, v.val = [] ⦄ := by
  unfold eval.query.graph.site_edges_loop0 eval.query.graph.site_edges_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧ ∀ v ∈ q.1.val, v.val = [])
  · rintro ⟨o, k⟩ ⟨hk, hol, hoe⟩
    dsimp only at hk hol hoe ⊢
    by_cases hkn : k.val < n.val
    · have hkn' : k < n := by scalar_tac
      simp only [hkn', ↓reduceIte]
      step with alloc.vec.Vec.push_spec o _ (by scalar_tac) as ⟨o1, ho1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by rw [ho1, hk1]; simp [hol], ?_, by omega⟩
      intro v hv
      rw [ho1] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hoe v hv
      · simp only [List.mem_singleton] at hv
        rw [hv]; rfl
    · have hkn' : ¬ k < n := by scalar_tac
      simp only [hkn', ↓reduceIte, spec_ok]
      exact ⟨by omega, hoe⟩
  · exact ⟨hd, hout, he⟩

theorem edgeCount_empty (out : List (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (he : ∀ v ∈ out, v.val = []) : edgeCount out = 0 := by
  unfold edgeCount
  induction out with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun v hv => he v (List.mem_cons_of_mem _ hv)), he a (List.mem_cons_self)]
    rfl

/-- The second loop: the edges of the applications. -/
theorem site_edges_loop1_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hA : AppAgree ctx P A) (n : Usize) (hn : n.val = P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (i1 : Usize)
    (hi : i1.val ≤ ctx.tables.application_of.entries.val.length)
    (hinv : EInv P A ctx.tables.application_of.entries.val out.val i1.val (fun _ => 0))
    (hcount : edgeCount out.val ≤ i1.val) :
    eval.query.graph.site_edges_loop1 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request n out i1 ⦃ out' =>
      EInv P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (fun _ => 0) ∧
      edgeCount out'.val ≤ ctx.tables.application_of.entries.val.length ⦄ := by
  unfold eval.query.graph.site_edges_loop1 eval.query.graph.site_edges_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      ctx.tables.application_of.entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ctx.tables.application_of.entries.val.length ∧
      EInv P A ctx.tables.application_of.entries.val q.1.val q.2.val (fun _ => 0) ∧
      edgeCount q.1.val ≤ q.2.val)
  · rintro ⟨o, k⟩ ⟨hk, hI, hc⟩
    dsimp only at hk hI hc ⊢
    by_cases hkl : k.val < ctx.tables.application_of.entries.val.length
    · have hkl' : k < alloc.vec.Vec.len ctx.tables.application_of.entries :=
        (vec_len_lt _ k).mpr hkl
      simp only [hkl', ↓reduceIte]
      obtain ⟨ke, hke⟩ : ∃ ke, ctx.tables.application_of.entries.val[k.val]? = some ke :=
        ⟨_, List.getElem?_eq_getElem hkl⟩
      rw [vec_index_ok hke, bind_ok]
      rcases hkey : ke.key with ⟨kd, kn, kc⟩
      set_option pp.notation false in
      set_option pp.match false in
      set_option pp.letVarTypes true in
      trace_state
      by_cases hdn : kd.val < n.val
      · have hdn' : kd < n := by scalar_tac
        simp only [hdn', ↓reduceIte]
        refine spec_bind (hA.agree kd kn) ?_
        rintro o2 ⟨hnone, hsome⟩
        cases o2 with
        | none =>
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, by omega, by omega⟩
          rw [hk1]
          refine einv_apps_succ hI fun e he v hv l f args ha => ?_
          rw [hke] at he
          obtain rfl := Option.some.inj he
          rw [hkey] at ha
          exact absurd ha (hnone rfl l _)
        | some f =>
          obtain ⟨l0, args0, ha0⟩ := hsome f rfl
          obtain ⟨v, hv⟩ : ∃ v, o.val[kd.val]? = some v :=
            ⟨_, List.getElem?_eq_getElem (by rw [hI.1]; omega)⟩
          simp only [bind_ok]
          rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut kd hv]
          simp only [bind_ok]
          have hvl : v.val.length < Usize.max := by
            have := le_sum_of_getElem? (fun v : alloc.vec.Vec (eval.heap.Seg × Usize) =>
              v.val.length) o.val kd.val v hv
            unfold edgeCount at hc
            omega
          step with alloc.vec.Vec.push_spec v _ hvl as ⟨v5, hv5⟩
          step as ⟨k1, hk1⟩
          have hx : EdgeOk P A kd.val (eval.heap.Seg.Application kn, f) :=
            Or.inl ⟨kn, rfl, l0, args0, ha0⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hk1, alloc.vec.Vec.set_val_eq]
            refine einv_apps_succ (einv_push hI hv hv5 hx) fun e he w hw l f' args ha => ?_
            rw [hke] at he
            obtain rfl := Option.some.inj he
            rw [hkey] at ha hw
            dsimp only at ha hw
            rw [ha0] at ha
            simp only [Option.some.injEq, Prod.mk.injEq, Expr.apply.injEq] at ha
            have hkdl : kd.val < o.val.length := (List.getElem?_eq_some_iff.mp hv).1
            rw [List.getElem?_set_self hkdl] at hw
            obtain rfl := Option.some.inj hw
            exact ⟨(eval.heap.Seg.Application kn, f), by rw [hv5]; simp, ha.2.1⟩
          · rw [hk1, alloc.vec.Vec.set_val_eq]
            unfold edgeCount at hc ⊢
            rw [sum_set_succ (fun v : alloc.vec.Vec (eval.heap.Seg × Usize) => v.val.length)
              o.val kd.val v v5 hv (by rw [hv5]; simp)]
            omega
      · have hdn' : ¬ kd < n := by scalar_tac
        simp only [hdn', ↓reduceIte, bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega, by omega⟩
        rw [hk1]
        refine einv_apps_succ hI fun e he v hv l f args ha => ?_
        rw [hke] at he
        obtain rfl := Option.some.inj he
        rw [hkey] at hv
        have := (List.getElem?_eq_some_iff.mp hv).1
        rw [hI.1] at this
        exact absurd this (by dsimp only; omega)
    · have hkl' : ¬ k < alloc.vec.Vec.len ctx.tables.application_of.entries := by
        rw [vec_len_lt]; exact hkl
      simp only [hkl', ↓reduceIte, spec_ok]
      have : k.val = ctx.tables.application_of.entries.val.length := by omega
      rw [← this]
      exact ⟨hI, hc⟩
  · exact ⟨hi, hinv, hcount⟩

end Lemma.Link.RoomUnit
