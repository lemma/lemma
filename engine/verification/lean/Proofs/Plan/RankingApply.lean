module
public import Proofs.Plan.RankingPush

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

theorem rk_args_get {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) {j : Nat} {a : ir.program.Argument}
    (hj : args[j]? = some a) :
    ∃ q, ars[j]? = some q ∧ NatRep a.label q.1 ∧ ExprRep nodes a.expr.val q.2 := by
  induction args generalizing ars j with
  | nil => simp at hj
  | cons y ys ih =>
    cases h with
    | cons hl he hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, hl, he⟩
      | succ j => exact ih hr hj

theorem rk_args_length {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) : args.length = ars.length := by
  induction args generalizing ars with
  | nil => cases h; rfl
  | cons y ys ih => cases h with | cons hl he hr => simp [ih hr]

/-- The condition of an argument of an application of the definition `f`. -/
def rkApplyCond (A : Annotations) (f : Nat) (x : Ann) (p : (Nat × Expr) × Ann) : Prop :=
  Ann.Below p.2 x ∧ p.2.rank < (A.member f p.1.1).rank

/-- What one iteration of `apply_ranks_ok_loop` ends with. -/
def rkApplyPost (ra : ir.annotations.Annotations) (A : Annotations) (item : plan.ranking.Item)
    (x : Ann) (f : Usize) (args : Slice ir.program.Argument) (ars : List (Nat × Expr))
    (stack0 : alloc.vec.Vec plan.ranking.Item) (j : Usize) :
    ControlFlow (alloc.vec.Vec plan.ranking.Item × Bool × Usize)
      (Bool × alloc.vec.Vec plan.ranking.Item) → Prop
  | done y =>
    (y.1 = true ↔ ∀ p ∈ ars.zip x.parts, rkApplyCond A f.val x p) ∧
      (y.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        y.2.val = stack0.val ++ ((args.val.map (·.expr)).zip refs).map (rkMk item))
  | cont x' =>
    x'.2.2.val ≤ args.val.length ∧
      (∃ refs, List.Forall₂ (AnnRefRep ra) refs (x.parts.take x'.2.2.val) ∧
        x'.1.val = stack0.val ++
          (((args.val.map (·.expr)).take x'.2.2.val).zip refs).map (rkMk item) ∧
        (x'.2.1 = true ↔ ∀ p ∈ (ars.take x'.2.2.val).zip (x.parts.take x'.2.2.val),
          rkApplyCond A f.val x p)) ∧
      (args.val.length - x'.2.2.val + if x'.2.1 = true then 1 else 0) <
        args.val.length - j.val + 1

theorem rk_apply_loop (hCT : TypesCloneTy) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {A : Annotations} (hw : WfAnnotations ra)
    (hAll : AnnRepAll ra A) (item : plan.ranking.Item) (x : Ann) (hx : AnnRefRep ra item.ann x)
    (f : Usize) (args : Slice ir.program.Argument) (ars : List (Nat × Expr))
    (hargs : ArgsRep rp.exprs.nodes.val args.val ars) (hlen : x.parts.length = args.val.length)
    (stack0 : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack0.val.length + args.val.length ≤ Usize.max) :
    ∀ (stack1 : alloc.vec.Vec plan.ranking.Item) (ok1 : Bool) (i1 : Usize),
    i1.val ≤ args.val.length → ∀ (refs0 : List plan.AnnRef),
    List.Forall₂ (AnnRefRep ra) refs0 (x.parts.take i1.val) →
    stack1.val = stack0.val ++ (((args.val.map (·.expr)).take i1.val).zip refs0).map (rkMk item) →
    (ok1 = true ↔ ∀ p ∈ (ars.take i1.val).zip (x.parts.take i1.val), rkApplyCond A f.val x p) →
    plan.ranking.apply_ranks_ok_loop ra item.expr item.ann item.scope item.ops f args stack1
      item.ann ok1 i1 ⦃ r =>
      (r.1 = true ↔ ∀ p ∈ ars.zip x.parts, rkApplyCond A f.val x p) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack0.val ++ ((args.val.map (·.expr)).zip refs).map (rkMk item)) ⦄ := by
  intro stack1 ok1 i1 hi refs0 hrefs hstack hok
  have hal : args.val.length = ars.length := rk_args_length hargs
  unfold plan.ranking.apply_ranks_ok_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking.Item × Bool × Usize) =>
      args.val.length - q.2.2.val + (if q.2.1 = true then 1 else 0))
    (inv := fun q => q.2.2.val ≤ args.val.length ∧
      ∃ refs, List.Forall₂ (AnnRefRep ra) refs (x.parts.take q.2.2.val) ∧
        q.1.val = stack0.val ++ (((args.val.map (·.expr)).take q.2.2.val).zip refs).map (rkMk item) ∧
        (q.2.1 = true ↔ ∀ p ∈ (ars.take q.2.2.val).zip (x.parts.take q.2.2.val),
          rkApplyCond A f.val x p))
  · rintro ⟨st, ok2, j⟩ ⟨hj, refs, hrefs', hst, hok'⟩
    simp only at hj hrefs' hst hok' ⊢
    unfold plan.ranking.apply_ranks_ok_loop.body
    cases ok2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun h => absurd h (by simp)⟩
      have := hok'.mpr (rk_zip_take_mono _ j.val ars x.parts h)
      simp at this
    | true =>
      simp only [↓reduceIte]
      by_cases hlt : j.val < args.val.length
      · have hlt' : j < Slice.len args := (slice_len_lt args j).mpr hlt
        simp only [hlt', ↓reduceIte]
        have hjx : j.val < x.parts.length := by omega
        obtain ⟨part, hpart, hprep⟩ := AnnRefRep.part hw hx j hjx
        rw [hpart]
        simp only [bind_ok]
        obtain ⟨a2, ha2⟩ : ∃ a2, args.val[j.val]? = some a2 := ⟨_, List.getElem?_eq_getElem hlt⟩
        rw [slice_at j ha2]
        simp only [bind_ok]
        obtain ⟨q, hq, hql, hqe⟩ := rk_args_get hargs ha2
        have hjars : j.val < ars.length := by omega
        have hmem := rk_member_ann hAll f a2.label
        step with hmem as ⟨ar, har⟩
        obtain ⟨mr, hmr, hmrv⟩ := har.rank
        rw [hmr]
        simp only [bind_ok]
        have hb := rk_below hprep hx
        step with hb as ⟨b, hbb⟩
        obtain ⟨pr, hpr, hprv⟩ := hprep.rank
        have hcap' : st.val.length < Usize.max := by
          have hrl : refs.length = j.val := by
            have := hrefs'.length_eq
            simp at this; omega
          have : st.val.length = stack0.val.length + j.val := by
            rw [hst]; simp [List.length_zip, hrl]; omega
          omega
        have hrl : refs.length = j.val := by
          have := hrefs'.length_eq
          simp at this; omega
        have hqj : ars[j.val] = q := by
          have := hq; rw [List.getElem?_eq_getElem hjars] at this; exact Option.some.inj this
        have hlabel : A.member f.val a2.label.val = A.member f.val q.1 := by rw [hql.1]
        have hfin : ∀ ok2 : Bool,
            (ok2 = true ↔ rkApplyCond A f.val x (q, x.parts[j.val])) →
            (do
              let stack1 ← plan.ranking.push_part st
                { expr := item.expr, ann := item.ann, scope := item.scope, ops := item.ops } a2.expr part
              let i3 ← j + 1#usize
              ok (cont (stack1, ok2, i3))) ⦃ rkApplyPost ra A item x f args ars stack0 j ⦄ := by
          intro ok2 hok2
          step with rk_push_part hCT st item a2.expr part hcap' as ⟨st1, hst1⟩
          step as ⟨j1, hj1⟩
          have htakeA : (args.val.map (·.expr)).take (j.val + 1) =
              (args.val.map (·.expr)).take j.val ++ [a2.expr] := by
            rw [List.take_add_one]
            have : (args.val.map (·.expr))[j.val]? = some a2.expr := by simp [ha2]
            rw [this]; rfl
          have htakeX : x.parts.take (j.val + 1) = x.parts.take j.val ++ [x.parts[j.val]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hjx]; rfl
          unfold rkApplyPost
          dsimp only
          refine ⟨by omega, ⟨refs ++ [part], ?_, ?_, ?_⟩, ?_⟩
          · rw [hj1, htakeX]
            exact List.rel_append hrefs' (.cons hprep .nil)
          · rw [hj1, hst1, hst, htakeA, List.zip_append (by simp [hrl]; omega)]
            simp [rkMk]
          · rw [hj1, rk_zip_take_succ ars x.parts _ j.val hjars hjx]
            rw [hqj]
            constructor
            · intro h
              exact ⟨hok'.mp rfl, hok2.mp h⟩
            · rintro ⟨-, h⟩
              exact hok2.mpr h
          · rw [hj1]
            cases ok2 <;> simp <;> omega
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          refine spec_mono (hfin false ?_) (fun r hr => by cases r with | done y => exact hr | cont x' => exact hr)
          constructor
          · intro h; exact absurd h (by simp)
          · rintro ⟨h, -⟩; exact absurd (hbb.mpr h) (by simp)
        | true =>
          simp only [↓reduceIte]
          rw [hpr]
          simp only [bind_ok]
          refine spec_mono (hfin _ ?_) (fun r hr => by cases r with | done y => exact hr | cont x' => exact hr)
          rw [hlabel] at hmrv
          constructor
          · intro h
            have : pr.val < mr.val := by simpa [UScalar.lt_equiv] using h
            exact ⟨hbb.mp rfl, by rw [← hprv, ← hmrv]; exact this⟩
          · rintro ⟨-, h⟩
            simp only [decide_eq_true_eq, UScalar.lt_equiv]
            rw [hprv, hmrv]; exact h
      · have hlt' : ¬ j < Slice.len args := fun h => hlt ((slice_len_lt args j).mp h)
        simp only [hlt', ↓reduceIte, spec_ok]
        have hjl : j.val = args.val.length := by omega
        rw [hjl, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hok'
        rw [hjl, List.take_of_length_le (by omega)] at hrefs'
        rw [hjl, List.take_of_length_le (by simp)] at hst
        refine ⟨⟨fun _ => hok'.mp rfl, fun h => by simp⟩, fun _ => ⟨refs, hrefs', hst⟩⟩
  · exact ⟨hi, refs0, hrefs, hstack, hok⟩

theorem rk_apply_ranks_ok (hCT : TypesCloneTy) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {A : Annotations} (hw : WfAnnotations ra)
    (hAll : AnnRepAll ra A) (item : plan.ranking.Item) (x : Ann) (hx : AnnRefRep ra item.ann x)
    (f : Usize) (args : Slice ir.program.Argument) (ars : List (Nat × Expr))
    (hargs : ArgsRep rp.exprs.nodes.val args.val ars) (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + args.val.length ≤ Usize.max) :
    plan.ranking.apply_ranks_ok ra item f args stack ⦃ r =>
      (r.1 = true ↔ x.parts.length = ars.length ∧ ∀ p ∈ ars.zip x.parts, rkApplyCond A f.val x p) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack.val ++ ((args.val.map (·.expr)).zip refs).map (rkMk item)) ⦄ := by
  unfold plan.ranking.apply_ranks_ok
  have hal : args.val.length = ars.length := rk_args_length hargs
  obtain ⟨n1, hn1, hn1v⟩ := hx.parts_len
  rw [hn1]
  simp only [bind_ok]
  by_cases hne : Slice.len args = n1
  · have hlen : x.parts.length = args.val.length := by
      have : (Slice.len args).val = args.val.length := rfl
      rw [← hn1v, ← hne, this]
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hloop := rk_apply_loop hCT hw hAll item x hx f args ars hargs hlen stack hcap stack true
      0#usize (by simp) [] (by simp) (by simp) (by simp)
    refine spec_mono hloop ?_
    intro r hr
    exact ⟨⟨fun h => ⟨by omega, hr.1.mp h⟩, fun h => hr.1.mpr h.2⟩, hr.2⟩
  · have hne' : (Slice.len args != n1) = true := by simpa using hne
    simp only [hne', ↓reduceIte, spec_ok]
    have hlen : ¬ x.parts.length = args.val.length := by
      intro h
      apply hne
      apply UScalar.eq_of_val_eq
      have : (Slice.len args).val = args.val.length := rfl
      rw [this, hn1v, h]
    refine ⟨⟨fun h => absurd h (by simp), fun h => absurd (by omega) hlen⟩, fun h => absurd h (by simp)⟩

end Lemma.Link
