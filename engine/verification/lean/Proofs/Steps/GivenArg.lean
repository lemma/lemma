module
public import Proofs.Steps.GivenAt
public import Proofs.Steps.GivenRequest

/-! The argument of an instance, and the request in an extended heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gv_instArgs_forall₂ {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {a : List eval.heap.Arg} {b : List (Nat × Thunk)} (h : InstArgsRep nodes heap a b) :
    List.Forall₂ (fun (x : eval.heap.Arg) (y : Nat × Thunk) =>
      NatRep x.label y.1 ∧ ThunkRep nodes heap x.thunk.val y.2) a b := by
  induction a generalizing b with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | cons hl ht hr => exact .cons ⟨hl, ht⟩ (ih hr)

/-- `Instance::argument`: the thunk of the first argument that binds a member. -/
theorem gv_instance_argument {nodes : List ir.program.Node} {heap : eval.heap.Heap} {inst : Usize}
    {I : Instance} (h : InstanceRep nodes heap inst.val I) (label : Usize) :
    eval.cells.instance_argument heap inst label ⦃ r =>
      match r with
      | none => I.argument label.val = none
      | some t => ∃ T, I.argument label.val = some T ∧ ThunkRep nodes heap t.val T ⦄ := by
  cases h with
  | @mk i d p sp dl k al hc hd hp hs ha0 =>
    unfold eval.cells.instance_argument
    rw [Lemma.Link.HeapSpec.vec_index_ok hc]
    simp only [bind_ok]
    have hao : eval.heap.Heap.args_of heap sp ⦃ r => r.val = spanOf heap.args.val sp ⦄ := by
      unfold eval.heap.Heap.args_of
      exact range_of_deref_spec _ _ hs
    step with hao as ⟨args, hargs⟩
    have ha : InstArgsRep nodes heap args.val al := by rw [hargs]; exact ha0
    have hl := given_instance_argument_loop label args none 0#usize (by simp) (by simp)
    step with hl as ⟨r, hr⟩
    subst hr
    have hf := given_forall₂_find? (p := fun a : eval.heap.Arg => decide (a.label = label))
      (q := fun y : Nat × Thunk => decide (y.1 = label.val)) (gv_instArgs_forall₂ ha) (by
        intro x y hxy
        simp only [decide_eq_decide]
        constructor
        · intro h; rw [← hxy.1.1, h]
        · intro h; exact UScalar.eq_of_val_eq (by rw [hxy.1.1]; exact h))
    unfold Instance.argument Instance.arguments
    cases hx : args.val.find? (fun a => decide (a.label = label)) with
    | none =>
      rw [hx] at hf
      cases hy : al.find? (fun y => decide (y.1 = label.val)) with
      | none => simp
      | some y => rw [hy] at hf; simp at hf
    | some x =>
      rw [hx] at hf
      cases hy : al.find? (fun y => decide (y.1 = label.val)) with
      | none => rw [hy] at hf; simp at hf
      | some y =>
        rw [hy] at hf
        exact ⟨y.2, rfl, hf.2⟩

theorem gv_reqValRep_ext {vals : List eval.request.ReqVal} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') {i : Nat} {x : Ir.ReqVal} (h : ReqValRep vals heap i x) :
    ReqValRep vals heap' i x := by
  refine ReqValRep.rec (motive_1 := fun i x _ => ReqValRep vals heap' i x)
    (motive_2 := fun a b _ => List.Forall₂ (ReqValRep vals heap') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h; exact .bool h
  · intro i r q h hv hq; exact .num h hv hq
  · intro i v ps h hp; exact .text h hp
  · intro i r v n fs h hv hq hf
    exact .amount h hv hq (hf.imp fun f p hfp => ⟨gv_pathRep_ext hext hfp.1, hfp.2⟩)
  · intro i r u n h hv hq; exact .ratio h hv hq
  · intro i a b x y h hx hy ihx ihy; exact .range h ihx ihy
  · intro i v items h hi ih; exact .list h ih
  · intro i n nl h hn; exact .rows h hn
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2

theorem gv_reqValRep_fun {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    {i : Nat} {x : Ir.ReqVal} (h : ReqValRep vals heap i x) :
    ∀ y, ReqValRep vals heap i y → x = y := by
  refine ReqValRep.rec (motive_1 := fun i x _ => ∀ y, ReqValRep vals heap i y → x = y)
    (motive_2 := fun a b _ => ∀ b', List.Forall₂ (ReqValRep vals heap) a b' → b = b') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h y hy
    cases hy <;> simp_all
  · intro i r q h hv hq y hy
    cases hy <;> simp_all
  · intro i v ps h hp y hy
    cases hy <;> simp_all
  · intro i r v n fs h hv hq hf y hy
    cases hy with
    | amount h' hv' hq' hf' =>
      rw [h] at h'; simp at h'; obtain ⟨rfl, rfl⟩ := h'
      have : fs = _ := Lemma.Machine.forall₂_fun (R := ReqFactorRep heap) (fun a x y hx hy => by
        obtain ⟨hp1, hm1, hu1, he1⟩ := hx
        obtain ⟨hp2, hm2, hu2, he2⟩ := hy
        have e1 := Lists.pathFun hp1 _ hp2
        have e2 := Lemma.Link.TMFun.natRep_fun hm1 hm2
        have e3 := Lemma.Link.TMFun.natRep_fun hu1 hu2
        have e4 := Lemma.Link.TMFun.intRep_fun he1 he2
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))) hf hf'
      rw [← hq, ← hq', this]
    | _ => simp_all
  · intro i r u n h hv hq y hy
    cases hy <;> simp_all
  · intro i a b x y h hx hy ihx ihy z hz
    cases hz with
    | range h' hx' hy' =>
      rw [h] at h'; simp at h'; obtain ⟨rfl, rfl⟩ := h'
      rw [ihx _ hx', ihy _ hy']
    | _ => simp_all
  · intro i v items h hi ih y hy
    cases hy with
    | list h' hi' => rw [h] at h'; simp at h'; subst h'; rw [ih _ hi']
    | _ => simp_all
  · intro i n nl h hn y hy
    cases hy with
    | rows h' hn' => rw [h] at h'; simp at h'; subst h'; rw [← hn.1, ← hn'.1]
    | _ => simp_all
  · intro b' hb'; cases hb'; rfl
  · intro a b l1 l2 h1 h2 ih1 ih2 b' hb'
    cases hb' with
    | cons h1' h2' => rw [ih1 _ h1', ih2 _ h2']

theorem gv_requestRep_ext {heap heap' : eval.heap.Heap} (hext : HeapExtends heap heap')
    {rq : eval.request.Request} {f : Key → Option Ir.ReqVal} (h : RequestRep heap rq f) :
    RequestRep heap' rq f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e he => ?_, fun k x => ?_, h3⟩
  · obtain ⟨k, x, hk, hx⟩ := h1 e he
    exact ⟨k, x, gv_pathRep_ext hext hk, gv_reqValRep_ext hext hx⟩
  · constructor
    · intro hfk
      obtain ⟨i, e, hi, hpe, hbefore, hx⟩ := (h2 k x).mp hfk
      refine ⟨i, e, hi, gv_pathRep_ext hext hpe, ?_, gv_reqValRep_ext hext hx⟩
      intro j e' hj hje' hp'
      obtain ⟨k0, x0, hk0, -⟩ := h1 e' (List.mem_of_getElem? hje')
      have := Lists.pathFun (gv_pathRep_ext hext hk0) _ hp'
      subst this
      exact hbefore j e' hj hje' hk0
    · rintro ⟨i, e, hi, hpe, hbefore, hx⟩
      obtain ⟨k0, x0, hk0, hx0⟩ := h1 e (List.mem_of_getElem? hi)
      have hkk := Lists.pathFun (gv_pathRep_ext hext hk0) _ hpe
      subst hkk
      have hxx := gv_reqValRep_fun (gv_reqValRep_ext hext hx0) _ hx
      subst hxx
      refine (h2 k0 x0).mpr ⟨i, e, hi, hk0, ?_, hx0⟩
      intro j e' hj hje' hp'
      exact hbefore j e' hj hje' (gv_pathRep_ext hext hp')

end Lemma.Link
