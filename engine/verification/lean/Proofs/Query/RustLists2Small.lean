module
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.RustLists1Comp
public import Proofs.Query.RustSearchAdd
public import Proofs.QueryAbsStepKeys

/-! The small functions and loops of `instance_keys`, `top_reading` and `lookup` of
`astep/lists.rs`.

- `instance_flags_spec`: the flag loop of `instance_keys` gives whether every rep has an outcome and
  whether one is `Top`.
- `instance_push_spec`: the loop that appends the key places to the reads.
- `read_places_spec`: the reads of the places in order.
- `lookup_find_spec`, `lookup_keys_spec`: the distinct key places of `lookup` and the index of each
  key's place are `lookupKeys` (expression ids are one to one, `WfExprs`).
- `lookup_flags_spec`: whether some key rep is empty and whether one is `Top`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem isEmptyB_of {A : ARep} {b : Bool} (h : b = true ↔ ∃ P, A = .plain false P ∧ P.isEmpty) :
    b = A.isEmptyB := by
  cases A with
  | top p => cases b <;> simp_all [ARep.isEmptyB]
  | single r => cases b <;> simp_all [ARep.isEmptyB]
  | plain f p => cases b <;> cases f <;> simp_all [ARep.isEmptyB]

theorem isTop_of {A : ARep} {b : Bool} (h : b = true ↔ ∃ P, A = .top P) : b = A.isTop := by
  cases A <;> cases b <;> simp_all [ARep.isTop]

/-! ## The loops of `instance_keys` -/

/-- **The flag loop of `instance_keys`**: every rep has an outcome; one is `Top`. -/
theorem instance_flags_spec {reps : alloc.vec.Vec eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As) :
    eval.query.astep.lists.instance_keys_loop0 reps true false 0#usize ⦃ x =>
      x = (As.all (fun a => !a.isEmptyB), As.any ARep.isTop) ⦄ := by
  unfold eval.query.astep.lists.instance_keys_loop0
  have hlen := hr.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : Bool × Bool × Usize => As.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ As.length ∧
      (x.1, x.2.1) = ((As.take x.2.2.val).all (fun a => !a.isEmptyB),
        (As.take x.2.2.val).any ARep.isTop))
  · rintro ⟨al, at_, m⟩ ⟨hm, hfl⟩
    simp only at hm hfl ⊢
    unfold eval.query.astep.lists.instance_keys_loop0.body
    by_cases hlt : m < alloc.vec.Vec.len reps
    · have hlt' : m.val < As.length := by scalar_tac
      obtain ⟨a, ha⟩ : ∃ a, As[m.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨r, hrr, hra⟩ := Lemma.Link.forall₂_getElem?' hr ha
      have hidx := Lemma.Machine.scan_vec_index_ok reps m r hrr
      obtain ⟨be, hbe, hbev⟩ := spec_imp_exists (rep_is_empty_spec hra)
      obtain ⟨bt, hbt, hbtv⟩ := spec_imp_exists (rep_is_top_spec hra)
      have hite : ∀ (p : Prop) [Decidable p] (x y : Bool),
          (if p then (ok x : Result Bool) else ok y) = ok (if p then x else y) := by
        intro p _ x y
        split <;> rfl
      simp only [hlt, ↓reduceIte, hidx, hbe, hbt, bind_ok, hite]
      rw [isEmptyB_of hbev] at *
      rw [isTop_of hbtv] at *
      clear hbev hbtv hite
      step as ⟨m1, hm1⟩
      simp only [Prod.mk.injEq] at hfl
      obtain ⟨rfl, rfl⟩ := hfl
      have hif : ∀ b x : Bool, (if b = true then true else x) = (b || x) := by decide
      have hif' : ∀ b x : Bool, (if b = true then x else false) = (b && x) := by decide
      have hnot : ∀ b : Bool, decide (¬ b = true) = !b := by decide
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩ <;>
        rw [hm1, Lemma.Link.QueryGraph.take_succ_of ha] <;>
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hif, hif',
          List.all_append, List.all_cons, List.all_nil, Bool.and_true, hnot]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = As.length := by scalar_tac
      rw [hin, List.take_length] at hfl
      exact hfl
  · exact ⟨by simp, by simp⟩

/-- The extra slot is required only when a field is appended. -/
def KeyStore {M T : Type} (slots : plan.typing.Slot M T)
    (live : M → Prop) (denied : M → eval.storage.Stop → Prop) (count : Nat) : Prop :=
  ∀ s, live s → ∀ {keys : alloc.vec.Vec T} {p dst},
    keys.val.length < count → alloc.vec.Vec.push keys p = ok dst → ∃ t,
      (slots.store s keys p = ok (.Ok (),t,dst) ∧ live t) ∨
      ∃ reason rest, slots.store s keys p = ok (.Err reason,t,rest) ∧ denied t reason

theorem direct_store {T : Type} (count : Nat) :
    KeyStore (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot T)
      (fun _ => True) (fun _ _ => False) count := by
  intro s _ keys p dst _ push
  refine ⟨(),.inl ⟨?_,trivial⟩⟩
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push,bind_ok]

/-- Every key field of a successful instance is appended in declaration order. -/
theorem instance_push_spec {M : Type} {slots : plan.typing.Slot M eval.outcome.Place}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    (v keys : alloc.vec.Vec eval.outcome.Place)
    (hroom : v.val.length + keys.val.length ≤ Usize.max)
    (calls : KeyStore slots live denied (v.val.length + keys.val.length)) (start : live state) :
    eval.query.astep.lists.instance_keys_loop1 slots v state keys true 0#usize ⦃ r =>
      (r.1 = .Ok true ∧ r.2.1.val = v.val ++ keys.val ∧ live r.2.2) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2 reason ⦄ := by
  unfold eval.query.astep.lists.instance_keys_loop1
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.outcome.Place × M × Usize => keys.val.length - x.2.2.val)
    (inv := fun x => live x.2.1 ∧ x.2.2.val ≤ keys.val.length ∧
      x.1.val = v.val ++ keys.val.take x.2.2.val)
  · rintro ⟨u, t, m⟩ ⟨ready,hm,hu⟩
    simp only at hm hu ⊢
    unfold eval.query.astep.lists.instance_keys_loop1.body
    by_cases hlt : m < alloc.vec.Vec.len keys
    · have hlt' : m.val < keys.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [Lemma.Machine.scan_vec_index_ok keys m _ (List.getElem?_eq_getElem hlt'), bind_ok]
      have hul : u.val.length < v.val.length + keys.val.length := by
        rw [hu]; simp; omega
      obtain ⟨u1,push,hu1⟩ := Lemma.Link.gv_push_ok u keys.val[m.val] (by omega)
      obtain ⟨next,⟨store,active⟩ | ⟨reason,rest,no,stop⟩⟩ := calls t ready hul push
      case inr =>
        simp only [no,uncurry,bind_ok,eval.query.astep.lists.allocated,QueryWorld.branch_err',
          QueryWorld.from_residual_err',spec_ok]
        exact .inr ⟨reason,rfl,stop⟩
      simp only [store,uncurry,bind_ok,eval.query.astep.lists.allocated,QueryWorld.branch_ok']
      step as ⟨m1, hm1⟩
      refine ⟨active,by scalar_tac, ?_, by scalar_tac⟩
      rw [hu1, hu, hm1, List.take_add_one, List.getElem?_eq_getElem hlt']
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : keys.val.length ≤ m.val := by scalar_tac
      exact .inl ⟨trivial,by rw [hu,List.take_of_length_le hin],ready⟩
  · exact ⟨start,by simp,by simp⟩

/-- **`Gathered::read` over a slice of places** (`top_reading`): the places are
read in order, the rep stays. -/
theorem try_read_places_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {v : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) v.val πs)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) (hroom : rs.length + πs.length + 2 ≤ Usize.max) :
    eval.query.astep.lists.try_read_places Lemma.Link.QueryTable.directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g v () ⦃ r =>
      ∃ g', r = (.Ok (),g',()) ∧
      GatheredRep nodes heap g' A (readsAdd rs πs) any ∧ g'.rep = g.rep ⦄ := by
  exact try_read_places_exact hn hw hp hg (by have := length_readsAdd rs πs; omega)

theorem read_places_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {v : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) v.val πs)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) (hroom : rs.length + πs.length + 2 ≤ Usize.max) :
    Lemma.Link.QueryLists.directReadPlaces g v ⦃ g' =>
      GatheredRep nodes heap g' A (readsAdd rs πs) any ∧ g'.rep = g.rep ⦄ := by
  obtain ⟨_,call,g',rfl,rep,eq⟩ := spec_imp_exists (try_read_places_spec hn hw hp hg hroom)
  simp only [Lemma.Link.QueryLists.directReadPlaces,call,uncurry,bind_ok,plan.types.copied,spec_ok]
  exact ⟨rep,eq⟩

/-! ## The distinct key places of `lookup` -/

/-- **The search for a key among the distinct places** (lines 919 to 921): the index of the first
distinct place of the key's expression, or the number of distinct places. -/
theorem firstIdx_of_lt {e : Expr} : ∀ (ds : List Expr) (d : Nat) (hd : d < ds.length),
    ds[d] = e → (∀ j < d, ∀ (hj : j < ds.length), ds[j] ≠ e) → firstIdx e ds = some d
  | [], _, hd, _, _ => by simp at hd
  | z :: zs, 0, _, he, _ => by
    simp only [List.getElem_cons_zero] at he
    simp [firstIdx, he]
  | z :: zs, d + 1, hd, he, hne => by
    have hz : z ≠ e := hne 0 (by omega) (by simp)
    unfold firstIdx
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz), firstIdx_of_lt zs d (by simpa using hd) (by simpa using he)
      (fun j hj hjl => by
        have := hne (j + 1) (by omega) (by simpa using hjl)
        rwa [List.getElem_cons_succ] at this)]
    rfl

theorem firstIdx_of_none {e : Expr} : ∀ (ds : List Expr),
    (∀ j (hj : j < ds.length), ds[j] ≠ e) → firstIdx e ds = none
  | [], _ => rfl
  | z :: zs, hne => by
    have hz : z ≠ e := hne 0 (by simp)
    unfold firstIdx
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz), firstIdx_of_none zs (fun j hj => by
      have := hne (j + 1) (by simpa using hj)
      rwa [List.getElem_cons_succ] at this)]
    rfl

theorem lookup_find_spec (hn : WfExprs nodes) {ks : Slice Usize} {i : Usize} {e : Expr}
    (hki : ∃ x, ks.val[i.val]? = some x ∧
      ExprRep nodes x.val e)
    {distinct : alloc.vec.Vec eval.outcome.Place} {ds : List Expr}
    (hd : List.Forall₂ (fun (p : eval.outcome.Place) x => ExprRep nodes p.expr.val x) distinct.val ds) :
    eval.query.astep.lists.lookup_keys_loop0_loop0 ks distinct i 0#usize ⦃ d =>
      d.val = (firstIdx e ds).getD ds.length ⦄ := by
  obtain ⟨x, hx, hxe⟩ := hki
  have hlen := hd.length_eq
  unfold eval.query.astep.lists.lookup_keys_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun d : Usize => ds.length - d.val)
    (inv := fun d => d.val ≤ ds.length ∧ ∀ j < d.val, ∀ (hj : j < ds.length), ds[j] ≠ e)
  · intro d ⟨hdl, hne⟩
    unfold eval.query.astep.lists.lookup_keys_loop0_loop0.body
    by_cases hlt : d < alloc.vec.Vec.len distinct
    · have hlt' : d.val < ds.length := by scalar_tac
      obtain ⟨y, hy⟩ : ∃ y, ds[d.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpp, hpr⟩ := Lemma.Link.forall₂_getElem?' hd hy
      simp only [hlt, ↓reduceIte, Lemma.Machine.scan_vec_index_ok distinct d p hpp, bind_ok, show Slice.index_usize ks i = ok x by simp [Slice.index_usize,hx]]
      have hiff : p.expr = x ↔ y = e := by
        constructor
        · intro h
          rw [h] at hpr
          exact Lemma.Link.TMFun.exprFun hpr _ hxe
        · intro h
          subst h
          exact UScalar.eq_of_val_eq (hn.2.1 _ _ _ hpr hxe)
      by_cases heq : p.expr = x
      · have : (p.expr != x) = false := by simp [heq]
        simp only [this, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hye : y = e := hiff.mp heq
        have hdy : ds[d.val] = y := by simpa [hy] using (List.getElem?_eq_getElem hlt').symm
        rw [firstIdx_of_lt ds d.val hlt' (hdy.trans hye) (fun j hj hjl => hne j hj hjl)]
        rfl
      · have : (p.expr != x) = true := by simp [heq]
        simp only [this, ↓reduceIte]
        step as ⟨d1, hd1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj hjl
        by_cases hjd : j < d.val
        · exact hne j hjd hjl
        · have hjd' : j = d.val := by scalar_tac
          have : ds[j] = y := by
            have h2 : ds[j]? = some y := by rw [hjd']; exact hy
            simpa [List.getElem?_eq_getElem hjl] using h2
          rw [this]
          exact fun h => heq (hiff.mpr h)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : d.val = ds.length := by scalar_tac
      rw [firstIdx_of_none ds (fun j hj => hne j (by omega) hj), hin]
      rfl
  · exact ⟨by simp, fun j hj => by simp at hj⟩

theorem lookupStep_len (acc : List Expr × List Nat) (e : Expr) :
    (lookupStep acc e).2.length = acc.2.length + 1 ∧ (lookupStep acc e).1.length ≤ acc.1.length + 1 := by
  unfold lookupStep
  split <;> simp

theorem foldl_lookupStep_len : ∀ (l : List Expr) (acc : List Expr × List Nat),
    (l.foldl lookupStep acc).2.length = acc.2.length + l.length ∧
      (l.foldl lookupStep acc).1.length ≤ acc.1.length + l.length
  | [], acc => by simp
  | e :: l, acc => by
    have h1 := lookupStep_len acc e
    have h2 := foldl_lookupStep_len l (lookupStep acc e)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **The distinct key places of `lookup` and the index of each key's place** (lines 917 to 930):
`lookupKeys` of the key expressions, at the frame of the place. -/
theorem lookup_keys_spec (hn : WfExprs nodes) {frame : Usize} {Φ : Ir.Frame}
    (hΦ : FrameRep nodes heap frame.val Φ) {ks : Slice Usize} {es : List Expr}
    (hks : List.Forall₂ (fun (x : Usize) e => ExprRep nodes x.val e) ks.val es) :
    eval.query.astep.lists.lookup_keys
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot Usize) frame ks () ⦃ r =>
      ∃ dv kv, r = (.Ok (dv,kv),()) ∧
        List.Forall₂ (PlaceRep nodes heap) dv.val ((lookupKeys es).1.map fun e => (⟨Φ, e⟩ : Place)) ∧
        kv.val.map (·.val) = (lookupKeys es).2 ⦄ := by
  unfold eval.query.astep.lists.lookup_keys eval.query.astep.lists.lookup_keys_loop0
  have hlen := hks.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : Unit × alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec Usize × Usize =>
      es.length - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ es.length ∧
      List.Forall₂ (fun (p : eval.outcome.Place) e => p.frame = frame ∧ ExprRep nodes p.expr.val e)
        x.2.1.val ((es.take x.2.2.2.val).foldl lookupStep ([], [])).1 ∧
      x.2.2.1.val.map (·.val) = ((es.take x.2.2.2.val).foldl lookupStep ([], [])).2)
  · rintro ⟨⟨⟩, dv, kv, i⟩ ⟨hi, hd, hk⟩
    simp only at hi hd hk ⊢
    unfold eval.query.astep.lists.lookup_keys_loop0.body
    by_cases hlt : i < Slice.len ks
    · have hlt' : i.val < es.length := by scalar_tac
      obtain ⟨e, he⟩ : ∃ e, es[i.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x, hx, hxe⟩ := Lemma.Link.forall₂_getElem?' hks he
      have hla := foldl_lookupStep_len (es.take i.val) ([], [])
      simp only [List.length_take, List.length_nil, Nat.zero_add, Nat.min_eq_left hi] at hla
      set acc := (es.take i.val).foldl lookupStep ([], []) with hacc
      have hdl : dv.val.length ≤ i.val := by rw [hd.length_eq]; omega
      have hkl : kv.val.length = i.val := by
        have := congrArg List.length hk
        simp only [List.length_map] at this
        omega
      simp only [show ¬ i ≥ Slice.len ks from not_le.mpr hlt, ↓reduceIte]
      have hd' : List.Forall₂ (fun (p : eval.outcome.Place) x => ExprRep nodes p.expr.val x) dv.val
          acc.1 := hd.imp fun _ _ h => h.2
      step with lookup_find_spec hn ⟨x, hx, hxe⟩ hd' as ⟨d, hdv⟩
      have hstep : (es.take (i.val + 1)).foldl lookupStep ([], []) = lookupStep acc e := by
        rw [Lemma.Link.QueryGraph.take_succ_of he, List.foldl_append]
        rfl
      cases hf : firstIdx e acc.1 with
      | some d0 =>
        rw [hf] at hdv
        have hd0 : d0 < acc.1.length := (List.getElem?_eq_some_iff.mp (firstIdx_some hf)).1
        have hne : ¬ d = alloc.vec.Vec.len dv := by
          intro h
          have : d.val = dv.val.length := by rw [h]; simp
          rw [hd.length_eq] at this
          simp only [Option.getD_some] at hdv
          omega
        simp only [hne, ↓reduceIte,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨kv1, hkv1⟩
        step as ⟨i4, hi4⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hi4, hstep]
          unfold lookupStep
          rw [hf]
          exact hd
        · rw [hi4, hstep, hkv1]
          unfold lookupStep
          rw [hf]
          simp [hk, hdv]
      | none =>
        rw [hf] at hdv
        have heq : d = alloc.vec.Vec.len dv := by
          apply UScalar.eq_of_val_eq
          simp only [Option.getD_none] at hdv
          rw [hdv, ← hd.length_eq]
          simp
        simp only [heq, ↓reduceIte,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        rw [show Slice.index_usize ks i = ok x by simp [Slice.index_usize,hx],bind_ok]
        step as ⟨dv1, hdv1⟩
        step as ⟨kv1, hkv1⟩
        step as ⟨i4, hi4⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hi4, hstep, hdv1]
          unfold lookupStep
          rw [hf]
          exact List.rel_append hd (.cons ⟨rfl, hxe⟩ .nil)
        · rw [hi4, hstep, hkv1]
          unfold lookupStep
          rw [hf]
          simp [hk, ← hd.length_eq]
    · simp only [show i ≥ Slice.len ks from le_of_not_gt hlt, ↓reduceIte, spec_ok]
      have hin : es.length ≤ i.val := by scalar_tac
      rw [List.take_of_length_le hin] at hd hk
      refine ⟨dv,kv,rfl,?_,hk⟩
      rw [List.forall₂_map_right_iff]
      exact hd.imp fun p e h => by
        refine ⟨?_, h.2⟩
        rw [h.1]
        exact hΦ
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩

/-- **The flags of the key reps of `lookup`** (lines 935 to 939): whether the table or some key
rep is empty, and whether some key rep is `Top`. -/
theorem lookup_flags_spec {reps : Slice eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As) (e0 : Bool) :
    eval.query.astep.lists.lookup_flags_loop reps e0 false 0#usize ⦃ x =>
      x = (e0 || As.any ARep.isEmptyB, As.any ARep.isTop) ⦄ := by
  unfold eval.query.astep.lists.lookup_flags_loop
  have hlen := hr.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : Bool × Bool × Usize => As.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ As.length ∧
      (x.1, x.2.1) = (e0 || (As.take x.2.2.val).any ARep.isEmptyB,
        (As.take x.2.2.val).any ARep.isTop))
  · rintro ⟨ae, at_, m⟩ ⟨hm, hfl⟩
    simp only at hm hfl ⊢
    unfold eval.query.astep.lists.lookup_flags_loop.body
    by_cases hlt : m < Slice.len reps
    · have hlt' : m.val < As.length := by scalar_tac
      obtain ⟨a, ha⟩ : ∃ a, As[m.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨r, hrr, hra⟩ := Lemma.Link.forall₂_getElem?' hr ha
      have hidx : Slice.index_usize reps m = ok r := by simp [Slice.index_usize,hrr]
      obtain ⟨be, hbe, hbev⟩ := spec_imp_exists (rep_is_empty_spec hra)
      obtain ⟨bt, hbt, hbtv⟩ := spec_imp_exists (rep_is_top_spec hra)
      have hite : ∀ (p : Prop) [Decidable p] (x y : Bool),
          (if p then (ok x : Result Bool) else ok y) = ok (if p then x else y) := by
        intro p _ x y
        split <;> rfl
      simp only [hlt, ↓reduceIte, hidx, hbe, hbt, bind_ok, hite]
      rw [isEmptyB_of hbev] at *
      rw [isTop_of hbtv] at *
      clear hbev hbtv hite
      step as ⟨m1, hm1⟩
      simp only [Prod.mk.injEq] at hfl
      obtain ⟨rfl, rfl⟩ := hfl
      have hif : ∀ b x : Bool, (if b = true then true else x) = (b || x) := by decide
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩ <;>
        rw [hm1, Lemma.Link.QueryGraph.take_succ_of ha] <;>
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hif, Bool.or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = As.length := by scalar_tac
      rw [hin, List.take_length] at hfl
      exact hfl
  · exact ⟨by simp, by simp⟩

end Lemma.Link.QueryLists
