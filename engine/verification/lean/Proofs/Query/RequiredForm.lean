module
public import Proofs.Query.RequiredProject

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists
open Lemma.Ir.RequiredRule Lemma.Ir.Possible
open Lemma.Link.QueryRequired (KSet kSet_mono ks_copy_spec ks_union_spec ks_inter_spec ks_none_spec
  strict_parts_spec strictIds strictIds_rep)

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

open plan.occurrences.Direct.Insts

theorem read_path_direct {path : Usize} {pf : eval.paths.PathFacts} {W1 : eval.query.world.World}
    (call : W.facts heap path = ok (pf,W1)) :
    ∃ paths, W.paths.read_path Lemma_irEvalPathsPathBuffer W.ctx heap path () = ok (.Ok pf,paths,()) ∧
      W1 = {W with paths := paths} := by
  unfold eval.query.world.World.facts eval.paths.Paths.at at call
  simp only [Std.bind_assoc] at call
  obtain ⟨⟨res,paths,⟨⟩⟩,read,eq⟩ := (bind_eq_ok ..).mp call
  cases res <;> simp [uncurry] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨paths,read,rfl⟩

theorem direct_positions {p : Usize} {Φ : Frame}
    (valid : WfHeap nodes heap) (room : heap.cells.val.length < Usize.max)
    (rep : FrameRep nodes heap p.val Φ) :
    eval.cells.try_positions (Lemma_irPlanTypingSlot _) heap p () ⦃ r =>
      ∃ out, r.1 = .Ok out ∧ List.Forall₂ WordRep out.val Φ.positions ⦄ := by
  have bound := s1_frame_bound_le valid.2.1 p.val rep
  have small := FrameRep.lt rep
  obtain ⟨out,rows,run,eq,hold⟩ := Apply.positions_loop valid p.val rep p (alloc.vec.Vec.new _) rfl
    (by simp [alloc.vec.Vec.new]; omega)
  rw [eval.cells.try_positions,run,spec_ok]
  exact ⟨out,rfl,by simpa [eq,alloc.vec.Vec.new] using hold⟩

set_option maxHeartbeats 2600000 in
/-- **`Requireds::form_set`**: the rule of the form of a place. -/
theorem form_set_spec (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (T : St Z nodes c dp S ms W heap ps) (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : InG Z π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    ms.try_form_set Lemma_irEvalQueryMachineRequiredBuffer W heap p wanted () ⦃ r =>
      FPost Z nodes c dp S ms W heap ps π (ruleResult r) ⦄ := by
  have hbig := usize_big
  have hroom2 : 2 * heap.cells.val.length + 2 ≤ Usize.max := by omega
  have hwe := T.world.exprs
  have hwfh := T.world.wf
  have hca := T.world.env.agree
  obtain ⟨Φ, x⟩ := π
  obtain ⟨hΦ, hx⟩ := hp
  dsimp only at hΦ hx hs
  unfold eval.query.machine.Requireds.try_form_set
  refine spec_bind (gv_frame_instance hΦ) ?_
  intro inst hinst
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_, by assumption⟩
  rw [vec_index_ok (by rw [T.world.nodesEq]; exact hn), bind_ok]
  have hNG : (∀ e l ds ty, x ≠ .project e l ds ty) → ∀ σ, Needs c (Rc c dp) ⟨Φ, x⟩ σ → NG c dp ⟨Φ, x⟩ σ :=
    fun h σ hn => ng_of T.world hg hs hn fun _ _ _ _ _ he => by cases he; exact absurd rfl (h _ _ _ _)
  cases hx with
  | boolean h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | number h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | text h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | self h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | apply h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | unit h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | prim h | isVeto h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | range h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | lower h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | upper h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | member h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | list h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | append h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | map h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | filter h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | sort h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | find h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | any h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | all h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | sum h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | product h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | top h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | first h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | last h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | unique h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | index h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | lookup h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | sizeOf h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | @givenNone _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_argument hinst u) ?_
    intro o ho
    cases o with
    | some t =>
      obtain ⟨τ, hτ, ht⟩ := ho
      rw [hl.1] at hτ
      refine fpost_pending T hroom2 hwanted (by simp) hw (hNG (by simp)) ht (fun e' Φ' h => ?_) fun v h => ?_
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ => ⟨fun h => ?_, fun h => h ▸ .bound hτ⟩⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb; rfl
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ h => ?_⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    | none =>
      rw [hl.1] at ho
      have hno : ∀ σ, ¬ Needs c (Rc c dp) ⟨Φ, .given l none⟩ σ := fun σ h => by
        cases h with
        | bound hb => rw [ho] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      by_cases hc : ms.collect_keys = true
      case neg =>
        simp only [hc]
        refine spec_mono (empty_rule_spec ms W heap wanted) ?_
        rintro _ ⟨ks,rfl,hk⟩
        refine ⟨ps, T, T.refl, ?_, fun σ h => absurd h (hno σ), hroom2, hwanted⟩
        have hf : (formSet c (Rc c dp) S Φ (.given l none)).Finite := by
          by_cases hz : Segment.position 0 ∈ Φ.instance.path <;> simp [formSet, ho, hz]
        exact ⟨.inr hf, by simpa [storedKeys, hc, finite_ne hf, finite_ne (Set.finite_empty (α := Key))] using hk.keys⟩
      rw [ite_eq_left hc]
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      obtain ⟨⟨pf,W1⟩,read,hf,hW1,hst1⟩ := spec_imp_exists (facts_spec T.world path hpath)
      dsimp only at hf hW1 hst1
      obtain ⟨paths,call,rfl⟩ := read_path_direct read
      let W1 := {W with paths := paths}
      erw [call,bind_ok]
      simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      have T1 : St Z nodes c dp S ms W1 heap ps := ⟨hW1, T.requireds⟩
      have hs1 : Stp nodes ms W heap ps ms W1 heap ps := ⟨hst1, .refl _⟩
      by_cases hz : Segment.position 0 ∈ Φ.instance.path
      · rw [hf.zero.mpr hz]
        simp only [↓reduceIte]
        refine spec_bind (try_none_spec ms.collect_keys heap) ?_
        rintro ⟨r,⟨⟩⟩ ⟨ks,eq,hk⟩
        dsimp only at eq
        subst r
        simp only [uncurry,bind_ok,spec_ok]
        exact ⟨ps, T1, hs1, by simpa [formSet, ho, hz] using hk, fun σ h => absurd h (hno σ), hroom2, hwanted⟩
      · have hz' : pf.zero = false := by
          cases h : pf.zero with
          | false => rfl
          | true => exact absurd (hf.zero.mp h) hz
        rw [hz']
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨s,new,hsr⟩ := spec_imp_exists idSet_new_spec
        erw [direct_new_ids]
        simp only [new,uncurry,bind_ok,Lemma_irEvalStepsApplicationBuffer.extend,Std.bind_assoc]
        refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of hwe) (s := .Label u)
          (g := .label l) hwfh (by omega) hpath hl) ?_
        rintro ⟨i, heap1⟩ ⟨⟨hext, hwf1, hlen1, hsm1⟩, hi⟩
        dsimp only at hext hwf1 hlen1 hsm1 hi
        dsimp only
        erw [direct_insert_id]
        simp only [Std.bind_assoc]
        refine spec_bind (idSet_insert_spec hsr i (by simp; omega)) ?_
        rintro ⟨bb, s1⟩ ⟨-, hsr1⟩
        simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hsr1
        simp only [uncurry,bind_ok,spec_ok]
        obtain ⟨T2, hs2⟩ := T1.grow hext hwf1 (hsm1 T.world.small)
        refine ⟨ps, T2, hs1.trans hs2, ?_, fun σ h => absurd h (hno σ), by dsimp only; omega, hwanted⟩
        have hS : formSet c (Rc c dp) S Φ (.given l none) = {Φ.keyOf l} := by simp [formSet, ho, hz]
        show Tracks ms.collect_keys heap1 _ (formSet c (Rc c dp) S Φ (.given l none))
        rw [hS]
        refine ⟨.inr (Set.finite_singleton _), ?_⟩
        simp only [storedKeys, hc, ↓reduceIte]
        refine ⟨[i.val], hsr1, fun j hj => ⟨_, (List.mem_singleton.mp hj).symm ▸ hi⟩, fun k => ?_⟩
        simp only [Set.mem_singleton_iff, List.mem_singleton, exists_eq_left]
        exact ⟨fun h => h ▸ hi, fun h => given_pathRep_functional h hi⟩
  | @givenSome _ u j l e h hl he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_argument hinst u) ?_
    intro o ho
    cases o with
    | some t =>
      obtain ⟨τ, hτ, ht⟩ := ho
      rw [hl.1] at hτ
      refine fpost_pending T hroom2 hwanted (by simp) hw (hNG (by simp)) ht (fun e' Φ' h => ?_) fun v h => ?_
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ => ⟨fun h => ?_, fun h => h ▸ .bound hτ⟩⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb; rfl
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ h => ?_⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    | none =>
      rw [hl.1] at ho
      have hno : ∀ σ, ¬ Needs c (Rc c dp) ⟨Φ, .given l (some e)⟩ σ := fun σ h => by
        cases h with
        | bound hb => rw [ho] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact fpost_none T hroom2 hwanted (by simp [formSet, ho]) (hNG (by simp)) fun σ h => absurd h (hno σ)
  | @«name» _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_definition hinst) ?_
    intro d hd
    refine spec_bind (given_member hca.prog hca.tables d u) ?_
    intro o ho
    rw [hd.1, hl.1] at ho
    have hno : (∀ D m, c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m → False) →
        ∀ σ, ¬ Needs c (Rc c dp) ⟨Φ, .name l⟩ σ := fun hc σ h => by
      cases h with
      | «name» hD hm => exact hc _ _ hD hm
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    cases hD : c.prog.definitions[Φ.instance.definition]? with
    | none =>
      rw [show (requestContext c dp).prog.definitions[Φ.instance.definition]? = _ from hD] at ho
      dsimp only at ho
      subst ho
      exact fpost_none T hroom2 hwanted (by simp [formSet, hD]) (hNG (by simp)) fun σ h =>
        absurd h (hno (fun D m h _ => by rw [hD] at h; cases h) σ)
    | some D =>
    rw [show (requestContext c dp).prog.definitions[Φ.instance.definition]? = _ from hD] at ho
    dsimp only at ho
    cases hm : D.member l with
    | none =>
      rw [hm] at ho
      dsimp only at ho
      subst ho
      exact fpost_none T hroom2 hwanted (by simp [formSet, hD, hm]) (hNG (by simp)) fun σ h =>
        absurd h (hno (fun D' m h h' => by rw [hD] at h; cases h; rw [hm] at h'; cases h') σ)
    | some m =>
    rw [hm] at ho
    obtain ⟨mr, rfl, hmr⟩ := ho
    simp only []
    obtain ⟨f,heap1,frame,hext,hlen1,hwf1,hf,hsm1⟩ :=
      Machine.make_frame_small (Machine.gvInternAt_of hwe) hwfh (by omega)
        T.world.small hinst (o := some u) (ol := some l) hl
    have hq : PlaceRep nodes heap1 ⟨f,mr.expr⟩ ⟨Φ.instance.frame l,m.expr⟩ :=
      ⟨hf,by rw [← T.world.nodesEq]; exact hmr.2.2.2.1⟩
    simp only [Lemma_irEvalCellsFrameBuffer.frame,frame,uncurry,bind_ok,eval.query.astep.lists.allocated,
      core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨T1, hs1⟩ := T.grow hext hwf1 hsm1
    have hneed : Needs c (Rc c dp) ⟨Φ, .name l⟩ ⟨Φ.instance.frame l, m.expr⟩ := .name hD hm
    refine spec_bind (get_got T1 (by omega) hq fun h => hw _ (hNG (by simp) _ hneed)
      ((hs1.wait T _).mp h)) ?_
    rintro ⟨r, ms1, ⟨⟩⟩ hg1
    simp only [uncurry, spec_ok]
    refine fpost_got (by simp) (hg1.after T hs1) hwanted (by dsimp only; omega) (by simp [formSet, hD, hm]) (hNG (by simp))
      (fun σ h => h ▸ hneed) fun σ h => Or.inl ?_
    cases h with
    | «name» hD' hm' =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rfl
    | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | @binder _ u k h hk =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hpl : Φ.positions.length = Φ.binders.length := by
      simp [Frame.positions, Frame.binders]
    obtain ⟨⟨result,⟨⟩⟩,run,positions,eq,hpos⟩ := spec_imp_exists (direct_positions hwfh (by omega) hΦ)
    dsimp only at eq
    subst result
    simp only [run,uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    have hpl' : positions.val.length = Φ.positions.length := hpos.length_eq
    by_cases hbk : k < Φ.binders.length
    · obtain ⟨t, ht, τ, hτ, htr⟩ := s1_frame_binder_some heap hwfh hΦ u (by rw [hk.1]; exact hbk)
      rw [ht, bind_ok]
      rw [hk.1] at hτ
      have hlt : u < alloc.vec.Vec.len positions := by
        have : u.val < positions.val.length := by rw [hk.1]; omega
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨i2, pk, hi2, hpk, hi2r⟩ := Lemma.Link.ga_f2_get hpos (i := u.val) (by rw [hk.1]; omega)
      rw [hk.1] at hi2 hpk
      rw [show (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) positions u) =
        ok i2 from vec_index_ok (by rw [hk.1]; exact hi2), bind_ok]
      by_cases hz : pk = 0
      · have hi2z : (i2 != 0#usize) = false := by
          have : i2.val = 0 := by rw [hi2r.1, hz]
          simp
          scalar_tac
        rw [hi2z]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine fpost_none T hroom2 hwanted ?_ (hNG (by simp)) fun σ h => ?_
        · cases τ with
          | ready v' => simp [formSet, hτ]
          | pending y Φ' => simp [formSet, hτ, hpk, hz]
        · cases h with
          | binder _ hj => exact absurd (by rw [hpk, hz]) hj
          | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      · have hi2z : (i2 != 0#usize) = true := by
          have : i2.val ≠ 0 := by rw [hi2r.1]; exact hz
          simp [bne_iff_ne, ne_eq]
          intro h0
          apply this
          rw [h0]
        rw [hi2z]
        simp only [↓reduceIte]
        have hp0 : Φ.positions[k]? ≠ some 0 := by rw [hpk]; simpa using hz
        refine fpost_pending T hroom2 hwanted (by simp) hw (hNG (by simp)) htr (fun e' Φ' h => ?_) fun v h => ?_
        · subst h
          refine ⟨by simp [formSet, hτ, hp0], fun σ => ⟨fun h => ?_, fun h => h ▸ .binder hτ hp0⟩⟩
          cases h with
          | binder hb _ => rw [hτ] at hb; cases hb; rfl
          | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
        · subst h
          refine ⟨by simp [formSet, hτ], fun σ h => ?_⟩
          cases h with
          | binder hb _ => rw [hτ] at hb; cases hb
          | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    · have hnone : Φ.binders[k]? = none := List.getElem?_eq_none (by omega)
      rw [s1_frame_binder_none heap hwfh hΦ u (by rw [hk.1]; exact hnone), bind_ok]
      refine fpost_none T hroom2 hwanted (by simp [formSet, hnone]) (hNG (by simp)) fun σ h => ?_
      cases h with
      | binder hb _ => rw [hnone] at hb; cases hb
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | project h he hl hds hty =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact project_set_spec hrep hδ hZ T hroom2 hΦ he hl hg hm hs hw hwanted
  | @and _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hlen : v.val.length = es.length := by
      have := he.length_eq
      simpa [ids] using this
    dsimp only
    rw [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl, bind_ok]
    by_cases hv : v.val = []
    · have hes : es = [] := by
        rw [hv] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      have hb : decide (v.length = 0) = true := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [↓reduceIte]
      refine fpost_none T hroom2 hwanted (by simp [formSet, hes]) (hNG (by simp)) fun σ h => ?_
      cases h with
      | and hp => rw [hes] at hp; simp at hp
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
        eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (places_of_rep p.frame Φ (alloc.vec.Vec.deref v) es hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)) ?_
      intro qs hqs
      have hneed : ∀ σ ∈ Parts Φ es, Needs c (Rc c dp) ⟨Φ, .and es⟩ σ := fun σ h => by
        obtain ⟨q, hq, rfl⟩ := mem_parts.mp h
        exact .and hq
      refine spec_bind (inter_of_spec T hroom2 (qs := alloc.vec.Vec.deref qs) (σs := Parts Φ es)
        (by rw [show (alloc.vec.Vec.deref qs).val = qs.val by simp [alloc.vec.Vec.deref]]; exact hqs)
        fun σ h => hw σ (hNG (by simp) σ (hneed σ h))) ?_
      rintro ⟨r, ms1, W1, ⟨⟩⟩ hg1
      simp only [uncurry, spec_ok]
      refine fpost_got (by simp) hg1 hwanted hroom2 ?_ (hNG (by simp)) hneed fun σ h => Or.inl ?_
      · ext k
        simp only [formSet, hes, Meet, mem_parts, Set.mem_ofPred_eq]
        exact ⟨fun h σ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
      · cases h with
        | and hp => exact mem_parts.mpr ⟨_, hp, rfl⟩
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | @or _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hlen : v.val.length = es.length := by
      have := he.length_eq
      simpa [ids] using this
    dsimp only
    rw [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl, bind_ok]
    by_cases hv : v.val = []
    · have hes : es = [] := by
        rw [hv] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      have hb : decide (v.length = 0) = true := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [↓reduceIte]
      refine fpost_none T hroom2 hwanted (by simp [formSet, hes]) (hNG (by simp)) fun σ h => ?_
      cases h with
      | or hp => rw [hes] at hp; simp at hp
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
        eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (places_of_rep p.frame Φ (alloc.vec.Vec.deref v) es hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)) ?_
      intro qs hqs
      have hneed : ∀ σ ∈ Parts Φ es, Needs c (Rc c dp) ⟨Φ, .or es⟩ σ := fun σ h => by
        obtain ⟨q, hq, rfl⟩ := mem_parts.mp h
        exact .or hq
      refine spec_bind (inter_of_spec T hroom2 (qs := alloc.vec.Vec.deref qs) (σs := Parts Φ es)
        (by rw [show (alloc.vec.Vec.deref qs).val = qs.val by simp [alloc.vec.Vec.deref]]; exact hqs)
        fun σ h => hw σ (hNG (by simp) σ (hneed σ h))) ?_
      rintro ⟨r, ms1, W1, ⟨⟩⟩ hg1
      simp only [uncurry, spec_ok]
      refine fpost_got (by simp) hg1 hwanted hroom2 ?_ (hNG (by simp)) hneed fun σ h => Or.inl ?_
      · ext k
        simp only [formSet, hes, Meet, mem_parts, Set.mem_ofPred_eq]
        exact ⟨fun h σ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
      · cases h with
        | or hp => exact mem_parts.mpr ⟨_, hp, rfl⟩
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | @choose _ d bs t x bl ty h hd hb ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hneed : ∀ σ, σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ → Needs c (Rc c dp) ⟨Φ, .choose x bl ty⟩ σ := fun σ h => by
      rcases h with rfl | ⟨b, hb, rfl | rfl⟩
      · exact .choose (Or.inl rfl)
      · exact .choose (Or.inr ⟨b, hb, Or.inl rfl⟩)
      · exact .choose (Or.inr ⟨b, hb, Or.inr rfl⟩)
    refine spec_bind (choose_set_spec T hroom2 (bs := alloc.vec.Vec.deref bs) hΦ hd
      (by simpa [alloc.vec.Vec.deref] using hb) fun σ h => hw σ (hNG (by simp) σ (hneed σ h))) ?_
    rintro ⟨r, ms1, W1, ⟨⟩⟩ hg1
    simp only [uncurry, spec_ok]
    refine fpost_got (by simp) hg1 hwanted hroom2 rfl (hNG (by simp)) hneed fun σ h => Or.inl ?_
    cases h with
    | choose hp =>
      rcases hp with rfl | ⟨b, hb, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, Or.inl rfl⟩
      · exact Or.inr ⟨b, hb, Or.inr rfl⟩
    | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | violate h hg' he ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    simp only [spec_ok]
    refine ⟨ps, T, T.refl, Tracks.all, fun σ h => ?_, hroom2, hwanted⟩
    cases h with
    | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp

def CPost (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (π : Place)
    (r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt ×
      eval.query.machine.Requireds × eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  match r.1 with
  | .Ok ks => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Tracks ms.collect_keys r.2.2.2.1 ks (rule c (Rc c dp) S π) ∧
      ∀ σ, Needs c (Rc c dp) π σ → NG c dp π σ ∧ Avail r.2.1 ps' σ
  | .Err (.Need q) => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q ∧
      ∀ q' ∈ r.2.2.2.2.val, Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q'
  | .Err (.Stop s) => s = .Index

/-- **`Requireds::compute`**: the rule of a place. -/
theorem compute_spec (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (T : St Z nodes c dp S ms W heap ps) (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : InG Z π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    ms.try_compute Lemma_irEvalQueryMachineRequiredBuffer W heap p wanted () ⦃ r =>
      CPost Z nodes c dp S ms W heap ps π (ruleResult r) ⦄ := by
  unfold eval.query.machine.Requireds.try_compute
  refine spec_bind (form_set_spec hrep hδ hZ T hroom hp hg hm hs hw hwanted) ?_
  rintro ⟨r, ms1, W1, heap1, wanted1,⟨⟩⟩ hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    cases h <;> exact hr
  | Ok k1 =>
  obtain ⟨ps1, T1, hs1, hk1, hneed, hroom1, hwanted1⟩ := hr
  dsimp only at T1 hs1 hk1 hneed hroom1 hwanted1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hp1 := heapExtends_place hs1.world.heap hp
  obtain ⟨Φ, x⟩ := π
  obtain ⟨hΦ, hx⟩ := hp1
  dsimp only at hΦ hx
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_, by assumption⟩
  rw [vec_index_ok (by rw [T.world.nodesEq]; exact hn), bind_ok]
  refine spec_bind (QueryRequired.try_strict_parts_spec n (by
    rw [(strictIds_rep hx hn).length_eq]
    have h1 := QueryTop.strictParts_le_parts x
    have h2 : x.parts.length ≤ partRoom := QueryTop.goodParts (w := base c dp) (π := ⟨Φ, x⟩) (by cases dp <;> exact hrep.1) hg
    have := usize_big
    have := partRoom_eq
    omega)) ?_
  rintro ⟨status,⟨⟩⟩ ⟨parts,eq,hparts⟩
  dsimp only at eq
  subst status
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,Lemma_irPlanPremisesTableBuffer.fresh]
  refine spec_bind (places_of_rep p.frame Φ (alloc.vec.Vec.deref parts) x.strictParts hΦ
    (by rw [show (alloc.vec.Vec.deref parts).val = parts.val by simp [alloc.vec.Vec.deref], hparts]
        exact strictIds_rep hx hn)) ?_
  intro qs hqs
  have hst : ∀ σ ∈ Parts Φ x.strictParts, Needs c (Rc c dp) ⟨Φ, x⟩ σ := fun σ h => by
    obtain ⟨q, hq, rfl⟩ := mem_parts.mp h
    exact .strict hq
  refine spec_bind (union_of_spec T1 hroom1 (qs := alloc.vec.Vec.deref qs) (σs := Parts Φ x.strictParts)
    (by rw [show (alloc.vec.Vec.deref qs).val = qs.val by simp [alloc.vec.Vec.deref]]; exact hqs) fun σ h h' => hw σ (hneed σ (hst σ h)).1
      ((hs1.wait T σ).mp h')) ?_
  rintro ⟨r, ms2, W2, ⟨⟩⟩ hg2
  dsimp only at hg2
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    cases h with
    | Stop s => exact hg2
    | Need q =>
      obtain ⟨ps2, T2, hs2, σ, h1, h2, h3⟩ := hg2
      exact ⟨ps2, T2, hs1.trans hs2, ⟨σ, ⟨(hneed σ (hst σ h1)).1, by
        obtain ⟨q, hq, rfl⟩ := mem_parts.mp h1
        exact .strict hq⟩, h2, h3.back T hs1⟩, fun q' hq => by
        dsimp only at hq
        rw [hwanted1] at hq
        simp at hq⟩
  | Ok k2 =>
  obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg2
  simp only [bind_ok]
  rw [hs1.requireds.mode] at hk2
  refine spec_bind (try_union_spec hk1 hk2 hroom1) ?_
  rintro ⟨status,⟨⟩⟩ ⟨k3,eq,hk3⟩
  dsimp only at eq
  subst status
  simp only [uncurry,bind_ok,spec_ok]
  refine ⟨ps2, T2, hs1.trans hs2, ?_, fun σ hn => ?_⟩
  · have : rule c (Rc c dp) S ⟨Φ, x⟩ = formSet c (Rc c dp) S Φ x ∪ Join S (Parts Φ x.strictParts) := by
      unfold rule
      congr 1
      ext k
      simp [Join, mem_parts]
    show Tracks ms.collect_keys heap1 k3 (rule c (Rc c dp) S ⟨Φ, x⟩)
    rw [this]
    exact hk3
  · obtain ⟨h1, h2⟩ := hneed σ hn
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨q, hq, rfl⟩
    · exact h2.step T1 hs2
    · exact hav2 _ (mem_parts.mpr ⟨q, hq, rfl⟩)

end Lemma.Link.RequiredLoop
