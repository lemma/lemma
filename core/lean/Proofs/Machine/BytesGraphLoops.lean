module
public import Proofs.Machine.BytesGraphGrowth

/-! The generated loops preserve the per-buffer growth relation, independently
of the semantic invariant. This includes the builder passed through site walks. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.QueryGraphKnown
open Lemma.Link.HeapSpec
open Lemma.eval.query.graph Lemma.eval.table

namespace Lemma.Machine.Growth

variable {b c : GraphBuilder}

theorem contextsGrowth {heap cl av} (h : contexts heap b cl = ok (av,c)) : Growth b c := by
  unfold contexts at h
  obtain ⟨⟨d,v,ids⟩,nodes,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨u,edges,h⟩ := (bind_eq_ok ..).mp h
  cases Result.ok_injective h
  have start : Growth b d := by
    unfold contexts_loop0 at nodes
    refine QueryCanon.loop_ok_inv (fun z => Growth b z.1) (fun z => Growth b z.1) ?_ .refl nodes
    rintro ⟨x,vec,k⟩ prev r eq
    simp only [contexts_loop0.body] at eq
    split at eq
    · obtain ⟨⟨d',v'⟩,call,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      apply prev.trans
      split at call
      · obtain ⟨⟨i,x'⟩,key,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨v,-,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact bindKey key
      · obtain ⟨⟨i,x'⟩,key,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨v,-,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact node key
    · cases Result.ok_injective eq
      exact prev
  unfold contexts_loop1 at edges
  refine QueryCanon.loop_ok_inv (fun z => Growth b z.1) (Growth b) ?_ start edges
  rintro ⟨x,i⟩ prev r eq
  simp only [contexts_loop1.body] at eq
  split at eq
  · obtain ⟨e,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨s,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨u,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨v,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨x',call,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact prev.trans (chain call)
  · cases Result.ok_injective eq
    exact prev

theorem needed {heap gs av i} (h : needed_graph_loop heap gs b av i = ok c) : Growth b c := by
  unfold needed_graph_loop at h
  refine QueryCanon.loop_ok_inv (fun z => Growth b z.1) (Growth b) ?_ .refl h
  rintro ⟨x,j⟩ prev r eq
  simp only [needed_graph_loop.body] at eq
  split at eq
  · obtain ⟨g,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨x',call,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨k,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    split at call
    · cases Result.ok_injective call
      exact prev
    split at call
    · obtain ⟨⟨n,d⟩,en,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨k,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨s,-,call⟩ := (bind_eq_ok ..).mp call
      exact prev.trans ((endNode en).trans (chain call))
    · cases Result.ok_injective call
      exact prev
  · cases Result.ok_injective eq
    exact prev

theorem supplied {heap g p a t v entries first i}
    (h : known_graph_loop1 heap g p a t v entries first b i = ok c) : Growth b c := by
  unfold known_graph_loop1 at h
  refine QueryCanon.loop_ok_inv (fun z => Growth b z.1) (Growth b) ?_ .refl h
  rintro ⟨x,j⟩ prev r eq
  simp only [known_graph_loop1.body] at eq
  split at eq
  · obtain ⟨⟨k,v⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨flag,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨x',call,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j',-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    split at call
    · obtain ⟨s,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨hit,-,call⟩ := (bind_eq_ok ..).mp call
      split at call
      · obtain ⟨⟨n,d⟩,en,call⟩ := (bind_eq_ok ..).mp call
        exact prev.trans ((endNode en).trans (chain call))
      · cases Result.ok_injective call
        exact prev
    · cases Result.ok_injective call
      exact prev
  · cases Result.ok_injective eq
    exact prev

theorem rows {p a t r heap ends limit keys j last}
    (h : consults_rows_loop p a t r heap b ends limit keys j = ok (last,c)) : Growth b c := by
  unfold consults_rows_loop at h
  refine QueryCanon.loop_ok_inv (fun z => Growth b z.2.1) (fun z => Growth b z.2) ?_ .refl h
  rintro ⟨hp,x,i⟩ prev out eq
  simp only [consults_rows_loop.body] at eq
  split at eq
  · obtain ⟨id,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨n,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨hp',x'⟩,call,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    split at call
    · obtain ⟨flag,-,call⟩ := (bind_eq_ok ..).mp call
      split at call
      · obtain ⟨s,-,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨⟨e,d⟩,en,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨u,ch,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact prev.trans ((endNode en).trans (chain ch))
      · obtain ⟨⟨fb,hp2⟩,-,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨u,ch,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        split at ch
        · obtain ⟨s,-,ch⟩ := (bind_eq_ok ..).mp ch
          obtain ⟨⟨e,d⟩,en,ch⟩ := (bind_eq_ok ..).mp ch
          exact prev.trans ((endNode en).trans (chain ch))
        · cases Result.ok_injective ch
          exact prev
    · cases Result.ok_injective call
      exact prev
  · cases Result.ok_injective eq
    exact prev

theorem walkEdges {e v v1 root a t r limit ends edges leads ta tf st d n x j ta' tf' st'}
    (h : site_walk_loop0_loop0 e v v1 root a t r b limit ends edges leads ta tf st d n x j =
      ok (c,ta',tf',st')) : Growth b c := by
  unfold site_walk_loop0_loop0 at h
  refine QueryCanon.loop_ok_inv (fun z => Growth b z.1) (fun z => Growth b z.1) ?_ .refl h
  rintro ⟨u,atIds,after,stack,i⟩ prev out eq
  simp only [site_walk_loop0_loop0.body] at eq
  obtain ⟨list,-,eq⟩ := (bind_eq_ok ..).mp eq
  split at eq
  · obtain ⟨⟨seg,f⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨flag,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨z,at2,after2,stack2⟩,call,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨k,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    apply prev.trans
    split at call
    case isFalse =>
      cases Result.ok_injective call
      exact .refl
    cases seg with
    | Position => simp at call
    | Application appName =>
      obtain ⟨o,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨u1,a1,s1,y⟩,step,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨ad,u2⟩,ed,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      refine trans ?_ (edge ed)
      split at step
      · obtain ⟨⟨y,u3⟩,fr,step⟩ := (bind_eq_ok ..).mp step
        obtain ⟨⟨ad,t'⟩,-,step⟩ := (bind_eq_ok ..).mp step
        obtain ⟨s',-,step⟩ := (bind_eq_ok ..).mp step
        cases Result.ok_injective step
        exact fresh fr
      · cases Result.ok_injective step
        exact .refl
    | Label l =>
      obtain ⟨all,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨u1,en,call⟩ := (bind_eq_ok ..).mp call
      have start : Growth u u1 := by
        split at en
        · obtain ⟨⟨k,u2⟩,nodeEq,en⟩ := (bind_eq_ok ..).mp en
          obtain ⟨⟨ad,u3⟩,ed,en⟩ := (bind_eq_ok ..).mp en
          cases Result.ok_injective en
          exact (endNode nodeEq).trans (edge ed)
        · obtain ⟨fb,-,en⟩ := (bind_eq_ok ..).mp en
          split at en
          · obtain ⟨⟨k,u2⟩,nodeEq,en⟩ := (bind_eq_ok ..).mp en
            obtain ⟨⟨ad,u3⟩,ed,en⟩ := (bind_eq_ok ..).mp en
            cases Result.ok_injective en
            exact (endNode nodeEq).trans (edge ed)
          · cases Result.ok_injective en
            exact .refl
      split at call
      · obtain ⟨o,-,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨⟨u2,af,nodeId⟩,step,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨⟨ad,u3⟩,ed,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨n',-,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨o',-,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨⟨u4,a1,s1,y⟩,step',call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨⟨ad',u5⟩,ed',call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        refine start.trans (trans ?_ ((edge ed).trans (trans ?_ (edge ed'))))
        · split at step
          · obtain ⟨⟨y,u'⟩,fr,step⟩ := (bind_eq_ok ..).mp step
            obtain ⟨t',-,step⟩ := (bind_eq_ok ..).mp step
            cases Result.ok_injective step
            exact fresh fr
          · cases Result.ok_injective step
            exact .refl
        · split at step'
          · obtain ⟨⟨y,u'⟩,fr,step'⟩ := (bind_eq_ok ..).mp step'
            obtain ⟨t',-,step'⟩ := (bind_eq_ok ..).mp step'
            obtain ⟨s',-,step'⟩ := (bind_eq_ok ..).mp step'
            cases Result.ok_injective step'
            exact fresh fr
          · cases Result.ok_injective step'
            exact .refl
      · cases Result.ok_injective call
        exact start
  · cases Result.ok_injective eq
    exact prev

theorem walk {ctx x units limit ends}
    (h : site_walk ctx b x units limit ends = ok c) : Growth b c := by
  unfold site_walk at h
  obtain ⟨empty,-,h⟩ := (bind_eq_ok ..).mp h
  split at h
  · cases Result.ok_injective h
    exact .refl
  obtain ⟨edges,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨leads,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨active,-,h⟩ := (bind_eq_ok ..).mp h
  split at h
  · obtain ⟨t,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨⟨ad,ta⟩,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨st,-,h⟩ := (bind_eq_ok ..).mp h
    unfold site_walk_loop0 at h
    refine QueryCanon.loop_ok_inv (fun z => Growth b z.1) (Growth b) ?_ .refl h
    rintro ⟨u,ids,after,stack⟩ prev out eq
    simp only [site_walk_loop0.body] at eq
    obtain ⟨stop,-,eq⟩ := (bind_eq_ok ..).mp eq
    split at eq
    · cases Result.ok_injective eq
      exact prev
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨d,n,y⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨s,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨u',ta',tf',st'⟩,call,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact prev.trans (walkEdges call)
  · cases Result.ok_injective h
    exact .refl

theorem consult {W hp g wk ends W' hp' wk'}
    (h : consults_rows W hp b g wk ends = ok (W',hp',c,wk')) :
    Growth b c ∧ Inserts wk wk' ∧ wk'.entries.val.length ≤ wk.entries.val.length + 1 := by
  unfold consults_rows at h
  obtain ⟨flag,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨u,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨o,-,h⟩ := (bind_eq_ok ..).mp h
  split at h
  · cases Result.ok_injective h
    exact ⟨.refl,.refl,Nat.le_succ _⟩
  have start : Growth b b := .refl
  split at h
  case' h_2 =>
    obtain ⟨pl,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨shape,-,h⟩ := (bind_eq_ok ..).mp h
    split at h
    case' isTrue =>
      obtain ⟨⟨ks,hp1⟩,-,h⟩ := (bind_eq_ok ..).mp h
      obtain ⟨⟨hp2,d⟩,call,h⟩ := (bind_eq_ok ..).mp h
      have start := rows call
  all_goals
    split at h
    · obtain ⟨⟨ad,t⟩,ins,h⟩ := (bind_eq_ok ..).mp h
      simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨units,-,h⟩ := (bind_eq_ok ..).mp h
        obtain ⟨z,site,h⟩ := (bind_eq_ok ..).mp h
        cases Result.ok_injective h
        exact ⟨start.trans (walk site),.step .refl ins,(insertLength ins).2⟩
      · cases Result.ok_injective h
        exact ⟨start,.step .refl ins,(insertLength ins).2⟩
    · cases Result.ok_injective h
      exact ⟨start,.refl,Nat.le_succ _⟩

/-- The loop drops walked at exit. Keep the actual insertion path and
the number of processed givens in the loop invariant. -/
def WalkGrowth (b c : GraphBuilder) (kt : KeyTable) (n : Nat) : Prop :=
  Growth b c ∧ ∃ walked, Inserts kt walked ∧ walked.entries.val.length ≤ n

theorem walkCount {i j : Usize} {n} (lt : i.val < n) (size : n ≤ Usize.max)
    (add : i + 1#usize = ok j) : j.val = i.val + 1 := by
  simpa using QueryCanon.usize_add_eq_ok add (by simp; omega)

theorem reach {W : eval.query.world.World} {hp last gs av kt}
    (new : KeyTable.new = ok kt)
    (h : reach_graph_loop W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
      W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting W.asked
      W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals W.global_sets
      hp gs b av kt 0#usize = ok (RD W last c)) :
    WalkGrowth b c kt gs.val.length := by
  obtain ⟨t,eq,empty,-⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  rw [new,Result.ok.injEq] at eq
  subst t
  unfold reach_graph_loop at h
  refine QueryCanon.loop_ok_inv
    (fun z => ∃ world heap u wk i, z = RS world heap u wk i ∧ Growth b u ∧
      Inserts kt wk ∧ wk.entries.val.length ≤ i.val ∧ i.val ≤ gs.val.length)
    (fun z => WalkGrowth b z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 kt gs.val.length) ?_
    ⟨W,hp,b,kt,0#usize,rfl,.refl,.refl,by simp [empty],by simp⟩ h
  rintro z ⟨world,heap,u,wk,i,rfl,prev,path,len,bound⟩ r call
  simp only [RS,reach_graph_loop.body] at call
  by_cases lt : i < gs.len <;> simp only [lt, ↓reduceIte] at call
  · have small : i.val < gs.val.length := by simpa [alloc.vec.Vec.len] using lt
    obtain ⟨g,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨n,d⟩,en,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨id,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨own,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d',ch,call⟩ := (bind_eq_ok ..).mp call
    have mid := (endNode en).trans (chain ch)
    obtain ⟨⟨world',heap',u',wk'⟩,cs,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨j,add,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    obtain ⟨after,step,count⟩ := consult cs
    have next := walkCount small (by scalar_tac) add
    exact ⟨world',heap',u',wk',j,rfl,prev.trans (mid.trans after),path.trans step,by omega,by omega⟩
  · cases Result.ok_injective call
    exact ⟨prev,wk,path,len.trans bound⟩

theorem fallback {W : eval.query.world.World} {hp last cl av kt}
    (new : KeyTable.new = ok kt)
    (h : known_graph_loop0 W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
      W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting W.asked
      W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals W.global_sets
      hp cl W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request b av kt 0#usize = ok (RD W last c)) :
    WalkGrowth b c kt cl.givens.val.length := by
  obtain ⟨t,eq,empty,-⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  rw [new,Result.ok.injEq] at eq
  subst t
  unfold known_graph_loop0 at h
  refine QueryCanon.loop_ok_inv
    (fun z => ∃ world heap u wk i, z = RS world heap u wk i ∧ Growth b u ∧
      Inserts kt wk ∧ wk.entries.val.length ≤ i.val ∧ i.val ≤ cl.givens.val.length)
    (fun z => WalkGrowth b z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 kt cl.givens.val.length) ?_
    ⟨W,hp,b,kt,0#usize,rfl,.refl,.refl,by simp [empty],by simp⟩ h
  rintro z ⟨world,heap,u,wk,i,rfl,prev,path,len,bound⟩ r call
  simp only [RS,known_graph_loop0.body] at call
  by_cases lt : i < cl.givens.len <;> simp only [lt, ↓reduceIte] at call
  · have small : i.val < cl.givens.val.length := by simpa [alloc.vec.Vec.len] using lt
    obtain ⟨g,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨own,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨ct,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨base,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨whole,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨key,hp1⟩,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨fb,hp2⟩,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d',ch,call⟩ := (bind_eq_ok ..).mp call
    have mid : Growth u d' := by
      split at ch
      · obtain ⟨⟨n,d⟩,en,ch⟩ := (bind_eq_ok ..).mp ch
        obtain ⟨id,-,ch⟩ := (bind_eq_ok ..).mp ch
        exact (endNode en).trans (chain ch)
      · cases Result.ok_injective ch
        exact .refl
    obtain ⟨⟨world',heap',u',wk'⟩,cs,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨j,add,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    obtain ⟨after,step,count⟩ := consult cs
    have next := walkCount small (by scalar_tac) add
    exact ⟨world',heap',u',wk',j,rfl,prev.trans (mid.trans after),path.trans step,by omega,by omega⟩
  · cases Result.ok_injective call
    exact ⟨prev,wk,path,len.trans bound⟩

end Lemma.Machine.Growth
