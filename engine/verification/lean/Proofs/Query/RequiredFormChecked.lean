module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredThunk
public import Proofs.Query.RequiredProjectChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {wanted : alloc.vec.Vec eval.outcome.Place}


open Classical
variable {z : Sizes}

set_option maxHeartbeats 4800000 in
theorem RequiredHost.form_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv (some z) nodes c dp)
    (T : St (some z) nodes c dp S ms W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length + 2 ≤ bound)
    (records : OperandCalls host m live bound nodes c dp z W heap ps)
    (parts : Lemma.Size.NodesWithin nodes c.prog Lemma.Size.needLen bound)
    (active : live state prior) (pass : Passed m prior) :
    ms.try_form_set (RequiredBuffer.Blanket host) W heap p wanted state ⦃ RuleEnded m live prior
      (ms.try_form_set Lemma_irEvalQueryMachineRequiredBuffer W heap p wanted ()) ⦄ := by
  have room := b.layout.room
  have hwe := T.world.exprs
  have hwfh := T.world.wf
  have hca := T.world.env.agree
  obtain ⟨Φ,x⟩ := π
  obtain ⟨hΦ,hx⟩ := hp
  dsimp only at hΦ hx hs
  obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance hΦ)
  obtain ⟨n,hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_,by assumption⟩
  have progEq : (base c dp).ctx.prog = c.prog := by cases dp <;> rfl
  have size := parts _ n _ hn hx
    (by rw [← progEq]; exact Works.good_hasExpr (w := base c dp) hg.1)
  have idx : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := by
    rw [T.world.nodesEq]; exact hn
  unfold Requireds.try_form_set
  simp only [read,vec_index_ok idx,bind_ok]
  have hNG : (∀ e l ds ty, x ≠ .project e l ds ty) → ∀ σ, Needs c (Rc c dp) ⟨Φ,x⟩ σ → NG c dp ⟨Φ,x⟩ σ :=
    fun h σ hn => ng_of T.world hg hs hn fun _ _ _ _ _ he => by cases he; exact absurd rfl (h _ _ _ _)
  cases hx with
  | boolean h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | number h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | text h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | self h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | apply h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | unit h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | prim h | isVeto h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | range h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | lower h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | upper h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | member h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | list h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | append h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | map h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | filter h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | sort h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | find h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | any h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | all h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | sum h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | product h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | top h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | first h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | last h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | unique h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | index h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | lookup h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | sizeOf h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.empty_rule active pass
  | @givenNone _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    obtain ⟨o,arg,ho⟩ := spec_imp_exists (gv_instance_argument hinst u)
    simp only [arg,bind_ok]
    cases o with
    | some t =>
      obtain ⟨τ,hτ,ht⟩ := ho
      rw [hl.1] at hτ
      refine b.pending_rule T ht ?_ places (by omega) active pass
      intro e' Φ' eq
      subst τ
      exact hw _ (hNG (by simp) _ (.bound hτ))
    | none =>
      obtain ⟨path,get,hpath⟩ := spec_imp_exists (gv_instance_path hinst)
      simp only [get,bind_ok]
      by_cases hc : ms.collect_keys = true
      case neg =>
        simp only [hc]
        exact b.empty_rule active pass
      simp only [hc,core.option.Option.is_none,Option.isNone_none,↓reduceIte]
      obtain ⟨xs,ax,paths,next,ans⟩ := b.path_facts runtime T.world hpath (by omega) active pass
      rcases ans with ⟨pf,run,call,here,paid⟩ | ⟨reason,run,stop⟩
      case inr =>
        simp only [run,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          from_halt,spec_ok]
        exact .stopped pass ax stop rfl
      simp only [run,call,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine WorldEnded.after_writes ax pass ?_
      cases zero : pf.zero
      case true =>
        simp only [↓reduceIte]
        exact b.empty_rule here paid
      simp only [Bool.false_eq_true,↓reduceIte]
      obtain ⟨ys,bill,s1,ans1⟩ := b.records.merge.start_run b.records.width (bound := bound) here paid
      have ay := bill.layout b.layout.cells b.layout.start
      rcases ans1 with ⟨ids,run1,here1,paid1,call1⟩ | ⟨reason,run1,stop⟩
      case inr =>
        simp only [run1,uncurry,bind_ok,from_halt,spec_ok]
        exact .stopped paid ay stop rfl
      have empty := (post_spec idSet_new_spec)
      rw [direct_new_ids] at call1
      obtain ⟨⟨ids',t⟩,new,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call1
      cases ok_injective eq
      simp only [run1,direct_new_ids,new,uncurry,bind_ok]
      refine WorldEnded.after_writes ay paid ?_
      obtain ⟨⟨i,heap1⟩,push,-⟩ := spec_imp_exists (Apply.path_push_grew (Machine.gvInternAt_of hwe)
        (s := .Label u) (g := .label l) hwfh (by omega) hpath hl)
      obtain ⟨zs,charged,s2,ans2⟩ := runtime.collect.single (length := 0)
        (d := .PathPush path (.Label u)) b.records.width here1 paid1 trivial (by omega)
        (bound := bound) (by omega) push
      have az := charged.layout b.layout.cells items
      simp only [Lemma_irEvalStepsApplicationBuffer.extend,steps.ApplicationBuffer.Blanket.extend,
        eval.heap.Heap.try_path_push,Std.bind_assoc,uncurry,bind_ok]
      rcases ans2 with ⟨run2,here2,paid2⟩ | ⟨reason,run2,stop⟩
      case inr =>
        simp only [run2,bind_ok,from_halt,spec_ok]
        exact .stopped paid1 az stop rfl
      simp only [run2,push,bind_ok]
      refine WorldEnded.after_writes az paid1 ?_
      obtain ⟨ws,charge,s3,ans3⟩ := b.records.merge.decision_insert b.records.width here2 paid2
        (empty.out new) (bound := bound) (by simp;omega) (by simp;omega) i
      have aw := charge.layout b.layout.cells b.layout.start
      rcases ans3 with ⟨added,dst,run3,here3,paid3,call3⟩ | ⟨reason,dst,run3,stop⟩
      · simp only [run3,direct_insert_id,call3,uncurry,bind_ok,spec_ok]
        exact .granted aw here3 paid3 rfl
      · simp only [run3,uncurry,bind_ok,from_halt,spec_ok]
        exact .stopped paid2 aw stop rfl
  | @givenSome _ u j l e h hl he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    obtain ⟨o,arg,ho⟩ := spec_imp_exists (gv_instance_argument hinst u)
    simp only [arg,bind_ok]
    cases o with
    | some t =>
      obtain ⟨τ,hτ,ht⟩ := ho
      rw [hl.1] at hτ
      refine b.pending_rule T ht ?_ places (by omega) active pass
      intro e' Φ' eq
      subst τ
      exact hw _ (hNG (by simp) _ (.bound hτ))
    | none =>
      obtain ⟨path,get,hpath⟩ := spec_imp_exists (gv_instance_path hinst)
      simp only [get,bind_ok]
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,ite_self]
      exact b.empty_rule active pass

  | @«name» _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    obtain ⟨d,get,hd⟩ := spec_imp_exists (gv_instance_definition hinst)
    obtain ⟨o,memberCall,ho⟩ := spec_imp_exists (Lemma.Link.given_member hca.prog hca.tables d u)
    simp only [get,memberCall,bind_ok]
    rw [hd.1,hl.1] at ho
    cases hD : c.prog.definitions[Φ.instance.definition]? with
    | none =>
      rw [show (requestContext c dp).prog.definitions[Φ.instance.definition]? = _ from hD] at ho
      dsimp only at ho
      subst o
      exact b.empty_rule active pass
    | some D =>
    rw [show (requestContext c dp).prog.definitions[Φ.instance.definition]? = _ from hD] at ho
    dsimp only at ho
    cases hm : D.member l with
    | none =>
      rw [hm] at ho
      dsimp only at ho
      subst o
      exact b.empty_rule active pass
    | some member =>
    rw [hm] at ho
    obtain ⟨mr,rfl,hmr⟩ := ho
    obtain ⟨f,heap1,frame,hext,hlen1,hwf1,hf,hsm1⟩ :=
      Machine.make_frame_small (Machine.gvInternAt_of hwe) hwfh (by omega)
        T.world.small hinst (o := some u) (ol := some l) hl
    have hq : PlaceRep nodes heap1 ⟨f,mr.expr⟩ ⟨Φ.instance.frame l,member.expr⟩ :=
      ⟨hf,by rw [← T.world.nodesEq]; exact hmr.2.2.2.1⟩
    obtain ⟨T1,hs1⟩ := T.grow hext hwf1 hsm1
    have hneed : Needs c (Rc c dp) ⟨Φ,.name l⟩ ⟨Φ.instance.frame l,member.expr⟩ := .name hD hm
    obtain ⟨xs,bill,next,ans⟩ := runtime.collect.single (length := 0)
      (d := .FrameRoot inst (some u)) b.records.width active pass trivial (by omega)
      (bound := bound) (by omega) frame
    have ax := bill.layout b.layout.cells items
    rcases ans with ⟨run,here,paid⟩ | ⟨reason,run,stop⟩
    · simp only [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,run,
        Lemma_irEvalCellsFrameBuffer.frame,frame,uncurry,bind_ok,query.astep.lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch]
      refine WorldEnded.after_writes ax pass ?_
      exact b.get_rule T1 hq (fun h => hw _ (hNG (by simp) _ hneed) ((hs1.wait T _).mp h))
        places (by omega) here paid
    · simp only [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,run,uncurry,bind_ok,
        query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
      exact .stopped pass ax stop rfl
  | @binder _ u k h hk =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hpl : Φ.positions.length = Φ.binders.length := by
      simp [Frame.positions, Frame.binders]
    obtain ⟨xs,ax,next,ans⟩ := b.positions hwfh hΦ (by omega) active pass
    rcases ans with ⟨positions,run,readPositions,here,paid,hpos⟩ | ⟨reason,run,stop⟩
    case inr =>
      simp only [run,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        from_halt,spec_ok]
      exact .stopped pass ax stop rfl
    simp only [run,readPositions,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes ax pass ?_
    have hpl' : positions.val.length = Φ.positions.length := hpos.length_eq
    by_cases hbk : k < Φ.binders.length
    · obtain ⟨t, ht, τ, hτ, htr⟩ := s1_frame_binder_some heap hwfh hΦ u (by rw [hk.1]; exact hbk)
      simp only [ht,bind_ok]
      rw [hk.1] at hτ
      have hlt : u < alloc.vec.Vec.len positions := by
        have : u.val < positions.val.length := by rw [hk.1]; omega
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨i2, pk, hi2, hpk, hi2r⟩ := Lemma.Link.ga_f2_get hpos (i := u.val) (by rw [hk.1]; omega)
      rw [hk.1] at hi2 hpk
      rw [show (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) positions u) =
        ok i2 from vec_index_ok (by rw [hk.1]; exact hi2),bind_ok,bind_ok]
      by_cases hz : pk = 0
      · have hi2z : (i2 != 0#usize) = false := by
          have : i2.val = 0 := by rw [hi2r.1, hz]
          simp
          scalar_tac
        rw [hi2z]
        simp only [Bool.false_eq_true, ↓reduceIte]

        exact b.empty_rule here paid
      · have hi2z : (i2 != 0#usize) = true := by
          have : i2.val ≠ 0 := by rw [hi2r.1]; exact hz
          simp [bne_iff_ne, ne_eq]
          intro h0
          apply this
          rw [h0]
        rw [hi2z]
        simp only [↓reduceIte]
        have hp0 : Φ.positions[k]? ≠ some 0 := by rw [hpk]; simpa using hz
        refine b.pending_rule T htr ?_ places (by omega) here paid
        intro e' Φ' eq
        subst τ
        exact hw _ (hNG (by simp) _ (.binder hτ hp0))
    · have hnone : Φ.binders[k]? = none := List.getElem?_eq_none (by omega)
      simp only [s1_frame_binder_none heap hwfh hΦ u (by rw [hk.1]; exact hnone),bind_ok]
      exact b.empty_rule here paid
  | project h he hl hds hty =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact b.project_run runtime items hrep hδ hZ T hΦ he hl hg hm hs hw places (by omega) records active pass
  | @and _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    simp only [Lemma.Size.needLen,Lemma.Size.formLen] at size
    dsimp only
    simp only [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl,bind_ok]
    cases decide (v.length = 0)
    case true =>
      simp only [↓reduceIte]
      exact b.empty_rule active pass
    obtain ⟨xs,ax,s,ans⟩ := b.fresh_places fresh (v := v) (es := es) hΦ he (by omega) active pass
    rcases ans with ⟨run,here,paid,qs,call,rep⟩ | ⟨reason,run,stop⟩
    case inr =>
      simp only [Bool.false_eq_true,↓reduceIte,run,uncurry,query.astep.lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
      exact .stopped pass ax stop rfl
    simp only [Bool.false_eq_true,↓reduceIte,run,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
      query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,call]
    refine WorldEnded.after_writes ax pass ?_
    refine WorldEnded.rule_read (b.inter_of T rep ?_ places (by omega) here paid)
    intro σ hs
    obtain ⟨q,hq,rfl⟩ := mem_parts.mp hs
    exact hw _ (hNG (by simp) _ (.and hq))
  | @or _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    simp only [Lemma.Size.needLen,Lemma.Size.formLen] at size
    dsimp only
    simp only [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl,bind_ok]
    cases decide (v.length = 0)
    case true =>
      simp only [↓reduceIte]
      exact b.empty_rule active pass
    obtain ⟨xs,ax,s,ans⟩ := b.fresh_places fresh (v := v) (es := es) hΦ he (by omega) active pass
    rcases ans with ⟨run,here,paid,qs,call,rep⟩ | ⟨reason,run,stop⟩
    case inr =>
      simp only [Bool.false_eq_true,↓reduceIte,run,uncurry,query.astep.lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
      exact .stopped pass ax stop rfl
    simp only [Bool.false_eq_true,↓reduceIte,run,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
      query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,call]
    refine WorldEnded.after_writes ax pass ?_
    refine WorldEnded.rule_read (b.inter_of T rep ?_ places (by omega) here paid)
    intro σ hs
    obtain ⟨q,hq,rfl⟩ := mem_parts.mp hs
    exact hw _ (hNG (by simp) _ (.or hq))
  | @choose _ d bs t x bl ty h hd hb ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hneed : ∀ σ, σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ → Needs c (Rc c dp) ⟨Φ, .choose x bl ty⟩ σ := fun σ h => by
      rcases h with rfl | ⟨b, hb, rfl | rfl⟩
      · exact .choose (Or.inl rfl)
      · exact .choose (Or.inr ⟨b, hb, Or.inl rfl⟩)
      · exact .choose (Or.inr ⟨b, hb, Or.inr rfl⟩)
    exact WorldEnded.rule_read (b.choose_set T (bs := alloc.vec.Vec.deref bs) hΦ hd
      (by simpa [alloc.vec.Vec.deref] using hb) (fun σ h => hw σ (hNG (by simp) σ (hneed σ h)))
      places (by omega) active pass)
  | violate h hg' he ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    simp only [RuleEnded,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl

end Lemma.Ir.Execution
