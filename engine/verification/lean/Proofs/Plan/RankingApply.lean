module
public import Proofs.Plan.RankingPush
public import Proofs.CommonRust

/-! `apply_ranks_ok` of `engine/src/core/plan/ranking.rs`: the arguments of an application are below it
and have a rank below the member they bind, and are pushed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_zip_take_succ {α β : Type} (l1 : List α) (l2 : List β) (Q : α × β → Prop) (j : Nat)
    (h1 : j < l1.length) (h2 : j < l2.length) :
    (∀ p ∈ (l1.take (j + 1)).zip (l2.take (j + 1)), Q p) ↔
      (∀ p ∈ (l1.take j).zip (l2.take j), Q p) ∧ Q (l1[j], l2[j]) := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  have hl : (l1.take j).length = (l2.take j).length := by simp; omega
  simp only [Option.toList_some]
  rw [List.zip_append hl, List.forall_mem_append]
  simp

theorem rk_zip_take_mono {α β : Type} (Q : α × β → Prop) :
    ∀ (j : Nat) (l1 : List α) (l2 : List β), (∀ p ∈ l1.zip l2, Q p) →
      ∀ p ∈ (l1.take j).zip (l2.take j), Q p
  | 0, _, _, _ => by simp
  | _ + 1, [], _, _ => by simp
  | _ + 1, _ :: _, [], _ => by simp
  | j + 1, a :: u, b :: v, h => by
    intro p hp
    simp only [List.take_succ_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h _ (by simp)
    · exact rk_zip_take_mono Q j u v (fun q hq => h q (by simp [hq])) p hp

/-- The condition of an argument of an application of the definition `f`. -/
def rkApplyCond (A : Annotations) (f : Nat) (x : Ann) (p : (Nat × Expr) × Ann) : Prop :=
  Ann.Below p.2 x ∧ p.2.rank < (A.member f p.1.1).rank

open SC.DiscoveryWriter

theorem rk_apply_loop {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {A : Annotations} (hw : WfAnnotations ra)
    (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (item : plan.ranking.Item) (x : Ann) (hx : AnnRefRep ra item.ann x)
    (f : Usize) (args : Slice ir.program.Argument) (ars : List (Nat × Expr))
    (hargs : ArgsRep rp.exprs.nodes.val args.val ars) (hlen : x.parts.length = args.val.length)
    (stack0 : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack0.val.length + args.val.length ≤ nodeLimit) (copies : RankCopies item)
    (st : RankItems) (valid : Bool) (j : Usize)
    (hj : j.val ≤ args.val.length) (refs : List plan.AnnRef)
    (hrefs : List.Forall₂ (AnnRefRep ra) refs (x.parts.take j.val))
    (hst : st.val = stack0.val ++ (((args.val.map (·.expr)).take j.val).zip refs).map (rkMk item))
    (hok : valid = true ↔ ∀ p ∈ (ars.take j.val).zip (x.parts.take j.val), rkApplyCond A f.val x p) :
    ∃ r, Checks (fun inst state =>
      plan.ranking.apply_ranks_ok_loop inst state roots ra item.expr item.ann item.scope item.ops f args st
        item.ann valid j) r ∧
      (r.1 = true ↔ ∀ p ∈ ars.zip x.parts, rkApplyCond A f.val x p) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack0.val ++ ((args.val.map (·.expr)).zip refs).map (rkMk item)) := by
  have hal : args.val.length = ars.length := scopeA_args_length hargs
  cases valid with
  | false =>
    refine ⟨(false,st),Checks.constant _ ?_,⟨by simp,fun h => hok.mpr (rk_zip_take_mono _ j.val ars x.parts h)⟩,by simp⟩
    intro M inst state
    unfold plan.ranking.apply_ranks_ok_loop
    rw [loop.eq_def]
    simp [plan.ranking.apply_ranks_ok_loop.body]
  | true =>
    by_cases hlt : j.val < args.val.length
    · have active := (slice_len_lt args j).mpr hlt
      have hjx : j.val < x.parts.length := by omega
      obtain ⟨part,hpart,hprep⟩ := AnnRefRep.part hw hx j hjx
      obtain ⟨a2,ha2⟩ : ∃ a2, args.val[j.val]? = some a2 := ⟨_,List.getElem?_eq_getElem hlt⟩
      obtain ⟨q,hq,hql,_⟩ := scopeA_args_get hargs ha2
      have hjars : j.val < ars.length := by omega
      obtain ⟨ar,root,har⟩ := spec_imp_exists (rk_root_annotation hAll hRoots f a2.label)
      obtain ⟨mr,hmr,hmrv⟩ := har.rank
      obtain ⟨b,read,hbb⟩ := spec_imp_exists (rk_below hprep hx)
      obtain ⟨pr,hpr,hprv⟩ := hprep.rank
      have hrl : refs.length = j.val := by
        have := hrefs.length_eq
        simp at this
        omega
      have room : st.val.length < nodeLimit := by
        rw [hst]; simp [List.length_zip,hrl]; omega
      have hqj : ars[j.val] = q := by
        rw [List.getElem?_eq_getElem hjars] at hq; exact Option.some.inj hq
      have hlabel : A.member f.val a2.label.val = A.member f.val q.1 := by rw [hql.1]
      rw [hlabel] at hmrv
      let good := b && decide (pr < mr)
      have good_iff : good = true ↔ rkApplyCond A f.val x (q,x.parts[j.val]) := by
        simp only [good,Bool.and_eq_true,hbb,decide_eq_true_eq,UScalar.lt_equiv,hprv,hmrv,rkApplyCond]
      obtain ⟨st1,push,hst1⟩ := rk_push_part st item a2.expr part copies room
      obtain ⟨j1,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
        (by have := args.property; scalar_tac))
      have hj1 : j1.val = j.val + 1 := by rw [eq]; simp
      have htakeA : (args.val.map (·.expr)).take (j.val + 1) =
          (args.val.map (·.expr)).take j.val ++ [a2.expr] := by
        rw [List.take_add_one]
        have : (args.val.map (·.expr))[j.val]? = some a2.expr := by simp [ha2]
        rw [this]; rfl
      have htakeX : x.parts.take (j.val + 1) = x.parts.take j.val ++ [x.parts[j.val]] := by
        rw [List.take_add_one,List.getElem?_eq_getElem hjx]; rfl
      obtain ⟨r,tail,post⟩ := rk_apply_loop hw hAll hRoots item x hx f args ars hargs hlen stack0 hcap
        copies st1 good j1 (by omega) (refs ++ [part])
        (by rw [hj1,htakeX]; exact List.rel_append hrefs (.cons hprep .nil))
        (by rw [hj1,hst1,hst,htakeA,List.zip_append (by simp [hrl]; omega)]; simp)
        (by rw [hj1,rk_zip_take_succ ars x.parts _ j.val hjars hjx,hqj,← hok,eq_self,true_and]; exact good_iff)
      refine ⟨r,push.thenCall tail ?_ ?_,post⟩
      · intro M inst state mid h
        unfold plan.ranking.apply_ranks_ok_loop
        rw [loop.eq_def]
        simp only [plan.ranking.apply_ranks_ok_loop.body,ite_true,active,hpart,bind_ok,
          slice_at j ha2,root,hmr,read]
        cases b <;> simp [hpr,h,good,inc,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason mid h
        unfold plan.ranking.apply_ranks_ok_loop
        rw [loop.eq_def]
        simp only [plan.ranking.apply_ranks_ok_loop.body,ite_true,active,hpart,bind_ok,
          slice_at j ha2,root,hmr,read]
        cases b <;> simp [hpr,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · have stop := mt (slice_len_lt args j).mp hlt
      have hjl : j.val = args.val.length := by omega
      rw [hjl,List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at hok
      rw [hjl,List.take_of_length_le (by omega)] at hrefs
      rw [hjl,List.take_of_length_le (by simp)] at hst
      refine ⟨(true,st),Checks.constant _ ?_,hok,fun _ => ⟨refs,hrefs,hst⟩⟩
      intro M inst state
      unfold plan.ranking.apply_ranks_ok_loop
      rw [loop.eq_def]
      simp only [plan.ranking.apply_ranks_ok_loop.body,ite_true,stop,ite_false,bind_ok]
termination_by args.val.length - j.val

theorem rk_apply_ranks_ok {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {A : Annotations} (hw : WfAnnotations ra)
    (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (item : plan.ranking.Item) (x : Ann) (hx : AnnRefRep ra item.ann x)
    (f : Usize) (args : Slice ir.program.Argument) (ars : List (Nat × Expr))
    (hargs : ArgsRep rp.exprs.nodes.val args.val ars) (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + args.val.length ≤ nodeLimit) (copies : RankCopies item) :
    ∃ r, Checks (fun inst state => plan.ranking.apply_ranks_ok inst state roots ra item f args stack) r ∧
      (r.1 = true ↔ x.parts.length = ars.length ∧ ∀ p ∈ ars.zip x.parts, rkApplyCond A f.val x p) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack.val ++ ((args.val.map (·.expr)).zip refs).map (rkMk item)) := by
  unfold plan.ranking.apply_ranks_ok
  have hal : args.val.length = ars.length := scopeA_args_length hargs
  obtain ⟨n1, hn1, hn1v⟩ := hx.parts_len
  rw [hn1]
  simp only [bind_ok]
  by_cases hne : Slice.len args = n1
  · have hlen : x.parts.length = args.val.length := by
      have : (Slice.len args).val = args.val.length := rfl
      rw [← hn1v, ← hne, this]
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hloop := rk_apply_loop hw hAll hRoots item x hx f args ars hargs hlen stack hcap copies stack true
      0#usize (by simp) [] (by simp) (by simp) (by simp)
    obtain ⟨r,checks,hr⟩ := hloop
    exact ⟨r,checks,⟨fun h => ⟨by omega, hr.1.mp h⟩, fun h => hr.1.mpr h.2⟩, hr.2⟩
  · have hne' : (Slice.len args != n1) = true := by simpa using hne
    simp only [hne', ↓reduceIte]
    have hlen : ¬ x.parts.length = args.val.length := by
      intro h
      apply hne
      apply UScalar.eq_of_val_eq
      have : (Slice.len args).val = args.val.length := rfl
      rw [this, hn1v, h]
    exact ⟨(false,stack),Checks.pure _,by simp [← hal,hlen]⟩

end Lemma.Link
