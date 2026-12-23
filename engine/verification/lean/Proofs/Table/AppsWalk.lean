module
public import Proofs.Table.AppsTail

/-! A walk of the search for the applications (`ApplicationSearch::walk`) from a root of a
definition: its loop keeps `WInv` until the stack is empty (`walk_loop_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Encode

open PlanRoom eval.context

def walkCall (s : Slice ir.program.Node) (du : Usize) (owner : Option Usize)
    (stamp : Usize) (current : ApplicationSearch) : SearchCall :=
  fun host state => current.walk_loop (SearchBuffer.Blanket host) s du owner state stamp

theorem walk_loop_spec (rp : ir.program.Program) {d k : Nat} {R : List (Option Usize × Usize)}
    {owner : Option Usize} {ρ : Usize} (s : Slice ir.program.Node)
    (hs : s.val = rp.exprs.nodes.val) (du stamp : Usize) (hdu : du.val = d)
    (hst : stamp.val = d + 1) (hR : R[k]? = some (owner, ρ)) (base : Nat)
    (stackRoom : 1 + reachedParts rp.exprs.nodes.val R ≤ Usize.max)
    (tableRoom : base + reachedCount rp.exprs.nodes.val R + 2 ≤ Usize.max)
    (hnodes : ∀ (e : Nat) (n : ir.program.Node), Reached rp.exprs.nodes.val R e →
      rp.exprs.nodes.val[e]? = some n → ∀ j ∈ partsOutside n, j < rp.exprs.nodes.val.length)
    (kt : eval.table.KeyTable) (v : alloc.vec.Vec eval.context.Application)
    (seen : alloc.vec.Vec Usize) (st : eval.stacks.IdStack)
    (hI : WInv rp d R k ρ.val base kt v.val seen.val st) :
    eval.context.ApplicationSearch.walk_loop directSearch ⟨kt,v,seen,st⟩ s du owner () stamp ⦃ r =>
      r.1 = .Ok () ∧
        SearchReplay (WalkFits rp.exprs.nodes.val R base) r.2.1
          (walkCall s du owner stamp ⟨kt,v,seen,st⟩) ∧ WInv rp d R k ρ.val base r.2.1.table r.2.1.applications.val
        r.2.1.seen.val r.2.1.stack ∧ r.2.1.stack.top.val = 0 ⦄ := by
  unfold eval.context.ApplicationSearch.walk_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Lemma.plan.occurrences.Direct =>
      wMeasure rp d q.1.seen.val q.1.stack.top.val)
    (inv := fun q => WInv rp d R k ρ.val base q.1.table q.1.applications.val q.1.seen.val q.1.stack ∧
      ∀ out, SearchReplay (WalkFits rp.exprs.nodes.val R base) out (walkCall s du owner stamp q.1) →
        SearchReplay (WalkFits rp.exprs.nodes.val R base) out (walkCall s du owner stamp ⟨kt,v,seen,st⟩))
  · rintro ⟨⟨kt, v, seen, st⟩, ⟨⟩⟩ ⟨hI,pre⟩
    dsimp only at hI ⊢
    unfold eval.context.ApplicationSearch.walk_loop.body
    simp only [eval.stacks.IdStack.is_empty, bind_ok]
    by_cases h0 : st.top.val = 0
    · have : st.top = 0#usize := usize_ext (by simpa using h0)
      simp only [this, decide_true, ↓reduceIte, spec_ok]
      refine ⟨trivial,pre _ (SearchReplay.done ?_),hI,by simp⟩
      intro M host state
      unfold walkCall ApplicationSearch.walk_loop
      rw [loop.eq_def]
      simp [ApplicationSearch.walk_loop.body,eval.stacks.IdStack.is_empty,this]
    · have : (st.top = 0#usize) = False := by
        apply eq_false; intro h; apply h0; rw [h]; rfl
      simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨⟨id,st1⟩,pop,hok1,hitems,hit,htop⟩ := spec_imp_exists
        (stack_pop_spec st hI.2.2.2.1 (by omega))
      dsimp only at hok1 hitems hit htop
      rw [pop,bind_ok]
      simp only [uncurry]
      obtain ⟨hT, hcnt, hW, hok, htopW, hO⟩ := hI
      have hidN : id.val < rp.exprs.nodes.val.length :=
        (hW.2.2.2.2.2.2 id.val (by rw [hit]; simp)).1
      have hidl : id.val < seen.val.length := by rw [hW.1]; exact hidN
      obtain ⟨x, hx⟩ : ∃ x, seen.val[id.val]? = some x := ⟨_, List.getElem?_eq_getElem hidl⟩
      rw [vec_index_ok hx, bind_ok]
      by_cases hxs : x = stamp
      · subst hxs
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hsx : Stamped seen.val (d + 1) id.val := by simp [Stamped, hx, hst]
        rw [hit, List.map_append] at hW
        obtain ⟨V0, V, hVs, hV0, hrun⟩ := hO
        rw [hit, List.map_append, List.reverse_append] at hrun
        have hO' : WOrd rp.exprs.nodes.val d ρ.val seen.val ((stackItems st1).map (·.val)) :=
          ⟨V0, V, hVs, hV0, run_seen_inv (by simpa using hrun) ((hVs id.val).mp hsx)⟩
        refine ⟨⟨⟨hT, hcnt, wseen_skip hW hsx, hok1, by omega, hO'⟩,?_⟩, ?_⟩
        · intro out tail
          apply pre
          refine tail.same ?_
          intro M host state
          unfold walkCall ApplicationSearch.walk_loop
          rw [loop.eq_def]
          simp only [ApplicationSearch.walk_loop.body,eval.stacks.IdStack.is_empty,this,
            decide_false,Bool.false_eq_true,ite_false,pop,bind_ok,uncurry,vec_index_ok hx,
            bne_self_eq_false]
        unfold wMeasure
        omega
      · have hb : (x != stamp) = true := by simpa using hxs
        simp only [hb, ↓reduceIte]
        obtain ⟨node, hnode⟩ : ∃ nd, rp.exprs.nodes.val[id.val]? = some nd :=
          ⟨_, List.getElem?_eq_getElem hidN⟩
        rw [vec_index_mut_ok hx,bind_ok]
        simp only [uncurry]
        have hun : ¬ Stamped seen.val (d + 1) id.val := by
          simp only [Stamped, hx, Option.map_some, Option.some.injEq]
          intro h; apply hxs; exact usize_ext (by omega)
        obtain ⟨⟨_,S,⟨⟩⟩,visit,rfl,paid,inv,decr⟩ := spec_imp_exists
          (tail_spec rp du stamp hdu hst hR base stackRoom tableRoom hnodes kt v seen st st1 id
            node ⟨hT, hcnt, hW, hok, htopW, hO⟩ hok1 hit htop hnode hun s hs)
        simp only [visit,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
        refine ⟨⟨inv,?_⟩,decr⟩
        intro out tail
        apply pre
        refine paid.prepend tail ?_ ?_
        · intro M host state next call
          unfold walkCall ApplicationSearch.walk_loop
          rw [loop.eq_def]
          simp only [ApplicationSearch.walk_loop.body,eval.stacks.IdStack.is_empty,this,
            decide_false,Bool.false_eq_true,ite_false,pop,bind_ok,uncurry,vec_index_ok hx,
            hb,ite_true,vec_index_mut_ok hx,call,core.result.Result.Insts.CoreOpsTry.branch]
        · intro M host state next reason partialState call
          unfold walkCall ApplicationSearch.walk_loop
          rw [loop.eq_def]
          simp only [decide_false,Bool.false_eq_true,ite_false,ite_true,bind_ok,ApplicationSearch.walk_loop.body,eval.stacks.IdStack.is_empty,this,pop,uncurry,
            vec_index_ok hx,hb,vec_index_mut_ok hx,call,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp
  · exact ⟨hI,fun _ h => h⟩

/-- The search after the walks from the roots of `R` before the position `k`, of the definition
`d`: the marks of the definition are the nodes those roots reach, and the stack is empty. -/
def BInv (rp : ir.program.Program) (d : Nat) (R : List (Option Usize × Usize)) (k base : Nat)
    (S : eval.context.ApplicationSearch) : Prop :=
  TabInv rp d R k S.table S.applications.val S.seen.val ∧
  S.table.entries.val.length ≤ base + stampW S.seen.val (d + 1) (fun _ => 1) ∧
  S.seen.val.length = rp.exprs.nodes.val.length ∧
  (∀ (e : Nat) (x : Usize), S.seen.val[e]? = some x → x.val ≤ d + 1) ∧
  (∀ e, Stamped S.seen.val (d + 1) e ↔ Reached rp.exprs.nodes.val (R.take k) e) ∧
  S.stack.top.val = 0 ∧ StackOk S.stack

/-- `TabInv` holds after more walks when no mark changed. -/
theorem tabInv_succ {rp : ir.program.Program} {d : Nat} {R : List (Option Usize × Usize)}
    {k : Nat} {kt : eval.table.KeyTable} {apps : List eval.context.Application}
    {seen : List Usize} (h : TabInv rp d R k kt apps seen) : TabInv rp d R (k + 1) kt apps seen := by
  obtain ⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩ := h
  refine ⟨hw, hl, hsl, hfin, hgt, hc, fun n => ?_⟩
  have := hpart n
  unfold KeyPartial at this ⊢
  split
  · next k' hk =>
    rw [hk] at this
    obtain ⟨ap, i, r, ha, hi, hr, ho, hf, hne⟩ := this
    exact ⟨ap, i, r, ha, by omega, hr, ho, hf, hne⟩
  · next hk => rw [hk] at this; exact this

theorem stackItems_zero {st : eval.stacks.IdStack} (h : st.top.val = 0) : stackItems st = [] := by
  simp [stackItems, h]

def rootCall (current : ApplicationSearch) (s : Slice ir.program.Node) (du : Usize)
    (owner : Option Usize) (root : Usize) : SearchCall :=
  fun host state => current.walk (SearchBuffer.Blanket host) s du owner root state

/-- A walk from the root `k` of `R` marks the nodes it reaches and keeps the table of applications
as `TabInv` says. -/
theorem walk_spec (rp : ir.program.Program) {d k : Nat} {R : List (Option Usize × Usize)}
    {owner : Option Usize} {ρ : Usize} (S : eval.context.ApplicationSearch)
    (s : Slice ir.program.Node) (hs : s.val = rp.exprs.nodes.val) (du : Usize) (hdu : du.val = d)
    (hR : R[k]? = some (owner, ρ)) (hρ : ρ.val < rp.exprs.nodes.val.length)
    (hb : PartsBelow rp.exprs.nodes.val) (base : Nat)
    (hd : d < Usize.max)
    (stackRoom : 1 + reachedParts rp.exprs.nodes.val R ≤ Usize.max)
    (tableRoom : base + reachedCount rp.exprs.nodes.val R + 2 ≤ Usize.max)
    (hnodes : ∀ (e : Nat) (n : ir.program.Node), Reached rp.exprs.nodes.val R e →
      rp.exprs.nodes.val[e]? = some n → ∀ j ∈ partsOutside n, j < rp.exprs.nodes.val.length)
    (hB : BInv rp d R k base S) :
    eval.context.ApplicationSearch.walk directSearch S s du owner ρ () ⦃ r =>
      r.1 = .Ok () ∧ SearchReplay (WalkFits rp.exprs.nodes.val R base) r.2.1
        (rootCall S s du owner ρ) ∧ BInv rp d R (k + 1) base r.2.1 ⦄ := by
  obtain ⟨hT, hcnt, hl, hle, hiff, htop, hok⟩ := hB
  unfold eval.context.ApplicationSearch.walk
  obtain ⟨stamp, hst, hstv⟩ := usize_add_ok (x := du) (y := 1#usize) (by simp; omega)
  have hstv' : stamp.val = d + 1 := by simp at hstv; omega
  rw [hst, bind_ok]
  obtain ⟨st,push,hok1,hit1,htop1⟩ := spec_imp_exists (stack_push_spec S.stack ρ hok (by omega))
  simp only [directSearch,Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer,
    Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push,push,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  have hit : stackItems st = [ρ] := by rw [hit1, stackItems_zero htop]; rfl
  have hW : WSeen rp.exprs.nodes.val d R k ρ.val S.seen.val ((stackItems st).map (·.val)) := by
    rw [hit]
    refine ⟨hl, hle, fun e he => (hiff e).mpr he, fun e he => Or.inl ((hiff e).mp he),
      fun x nd hx hnd p hp => Or.inl ?_, Or.inr (by simp), fun s' hs' => ?_⟩
    · obtain ⟨r, hr, hre⟩ := (hiff x).mp hx
      exact (hiff p).mpr ⟨r, hr, ReachesOutside.tail hre hnd hp⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs'
      subst hs'
      exact ⟨hρ, .refl _⟩
  have hO : WOrd rp.exprs.nodes.val d ρ.val S.seen.val ((stackItems st).map (·.val)) := by
    classical
    refine ⟨(List.range S.seen.val.length).filter (fun e => decide (Stamped S.seen.val (d + 1) e)),
      (List.range S.seen.val.length).filter (fun e => decide (Stamped S.seen.val (d + 1) e)),
      fun e => ?_, List.prefix_refl _, ?_⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · intro he
        refine ⟨?_, he⟩
        unfold Stamped at he
        cases hx : S.seen.val[e]? with
        | none => rw [hx] at he; simp at he
        | some x => exact (List.getElem?_eq_some_iff.mp hx).1
      · exact fun h => h.2
    · rw [hit]
      refine run_root hb _ ρ.val fun y hy z hz => ?_
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hy ⊢
      obtain ⟨r, hr, hre⟩ := (hiff y).mp hy.2
      have hzs : Stamped S.seen.val (d + 1) z := (hiff z).mpr ⟨r, hr, reach_trans hre hz⟩
      refine ⟨?_, hzs⟩
      unfold Stamped at hzs
      cases hx : S.seen.val[z]? with
      | none => rw [hx] at hzs; simp at hzs
      | some x => exact (List.getElem?_eq_some_iff.mp hx).1
  have hI : WInv rp d R k ρ.val base S.table S.applications.val S.seen.val st :=
    ⟨tabInv_succ hT, hcnt, hW, hok1, by omega, hO⟩
  refine spec_mono (walk_loop_spec rp s hs du stamp hdu hstv' hR base stackRoom tableRoom hnodes
    S.table S.applications S.seen st hI) ?_
  rintro ⟨_,⟨kt,v,seen,st2⟩,⟨⟩⟩ ⟨rfl,paid,hI2,htop2⟩
  refine ⟨rfl,?_,?_⟩
  · intro g word entry app
    obtain ⟨trail,layout,rest⟩ := paid g word entry app
    refine ⟨.seq (.root S.stack) trail,
      fun fits w e a => (pushes_layout g w (by have := Lemma.Ir.nodeLimit_large; omega)).append (layout fits w e a),?_⟩
    intro M host m live state prior physical obs here passed
    rw [SearchTrail.events,← List.append_assoc]
    rw [SearchTrail.Observed,SearchTrail.Observed] at obs
    obtain ⟨next,h⟩ := search_push (g := g) (obs.1 here passed) here passed
      physical.width hok (by omega) push
    unfold rootCall ApplicationSearch.walk
    rcases h with ⟨call,alive,pass⟩ | ⟨reason,call,stop⟩
    · simp only [hst,bind_ok,SearchBuffer.Blanket,SearchBuffer.Blanket.push,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact rest physical obs.2 alive pass
    · exact ⟨next,.inr ⟨reason,S,by simp [hst,SearchBuffer.Blanket,SearchBuffer.Blanket.push,
        call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop.extend (trail.events g word entry app)⟩⟩
  dsimp only at hI2 htop2
  obtain ⟨hT2, hcnt2, hW2, hok2, -⟩ := hI2
  rw [stackItems_zero htop2] at hW2
  exact ⟨hT2, hcnt2, hW2.1, hW2.2.1, wseen_end (r := (owner, ρ)) hR hW2, htop2, hok2⟩

end Lemma.Link.TableSpec
