module
public import Proofs.ListBindings
public import Proofs.Paths.Facts
public import Proofs.ListSites
public import Proofs.InputLists
public import Proofs.Query.SiteWalk

/-! Each edge checks its own argument bindings, even when two edges have the same target. The
edges are checked in their order: the pair that is found is of the first edge with a missing list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

structure ListCheck (ctx : eval.context.Ctx) (P : Program) (A : Annotations) : Prop where
  prog : ProgramRep ctx.program P
  wf : WfExprs ctx.program.exprs.nodes.val
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  shaped : Shaped P A
  scopeOk : Scoped P A
  typed : WellTyped P A

theorem check_edges_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (env : ListCheck ctx P A) (parent : Usize) (outgoing : Slice (eval.heap.Seg × Usize))
    (valid : ∀ x ∈ outgoing.val, EdgeOk P A parent.val x) :
    plan.input_lists.check_edges ctx parent outgoing ⦃ r => match r with
      | none => ∀ d l, ¬MissingOn P A parent.val outgoing.val d l
      | some (d,l) => MissingOn P A parent.val outgoing.val d.val l.val ∧
          FirstOn P A parent.val outgoing.val d.val l.val ⦄ := by
  unfold plan.input_lists.check_edges plan.input_lists.check_edges_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => outgoing.val.length - i.val)
    (inv := fun i => i.val ≤ outgoing.val.length ∧
      ∀ d l, ¬MissingOn P A parent.val (outgoing.val.take i.val) d l)
  · rintro i ⟨le,prior⟩
    unfold plan.input_lists.check_edges_loop.body
    by_cases hi : i.val < outgoing.val.length
    · have lt : i < Slice.len outgoing := by simpa [Slice.len,UScalar.lt_equiv] using hi
      have atIndex := List.getElem?_eq_getElem hi
      generalize outgoing.val[i.val] = pair at atIndex
      obtain ⟨seg,target⟩ := pair
      have mem := List.mem_of_getElem? atIndex
      have okEdge := valid _ mem
      have targetOk := QueryGraph.siteEdge_lt env.shaped env.scopeOk env.typed (edgeOk_siteEdge okEdge)
      let free := fun l => UnboundEdge P A parent.val l seg
      have binding : ChecksBinding ctx (some (parent,seg)) free := by
        rcases okEdge with ⟨n,hs,o,args,h⟩ | ⟨l,D,m,hs,_⟩
        · change seg = _ at hs
          subst seg
          exact fun label => unbound_application env.tables env.prog env.wf parent n label h
        · change seg = _ at hs
          subst seg
          intro label
          have agree : Encode.CtxAgree ctx P A := ⟨env.prog, env.tables, env.shaped,
            env.scopeOk.1, Encode.partsBelow_of_wf env.wf⟩
          obtain ⟨b,run,hb⟩ := spec_imp_exists (PathsSpec.row_binds_agree ctx parent l label agree)
          refine ⟨b,run,?_⟩
          change b = false ↔ UnboundEdge P A parent.val label.val (.Label l)
          simpa [UnboundEdge] using (not_congr hb)
      simp only [lt,↓reduceIte,slice_at i atIndex,bind_ok]
      refine spec_bind (unbound_list_spec ctx env.prog target targetOk _ free binding) ?_
      intro result post
      cases result with
      | some label =>
        simp only [spec_ok]
        exact ⟨⟨_,mem,rfl,FirstAt.missing post⟩,i.val,_,atIndex,rfl,post,prior⟩
      | none =>
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj,List.take_add_one,atIndex]
        rintro d l ⟨x,hx,rfl,miss⟩
        rcases List.mem_append.mp hx with prev | last
        · exact prior _ _ ⟨x,prev,rfl,miss⟩
        · simp only [Option.toList_some,List.mem_singleton] at last
          subst x
          exact post l miss
    · have stop : ¬ i < Slice.len outgoing := by simpa [Slice.len,UScalar.lt_equiv] using hi
      rw [List.take_of_length_le (by omega : outgoing.val.length ≤ i.val)] at prior
      simpa only [stop,↓reduceIte,spec_ok] using prior
  · simp [MissingOn]

end Lemma.Link.RoomUnit
