module

public import Proofs.Query.RustLists2Odo
public import Proofs.Plan.OccParts

/-! Part C8 of goal 5 (proof plan 2.5): the small functions and loops of `keyed`, `keys_of_list`,
`choice_of`, `keyed_values` and `lookup` of `astep/lists.rs`.

- `has_values` is `ARep.hasValues`; `values_of` gives the values of a rep that is not `Top`, in
  the order of the Rust (`ARep.valuesR`: instances, lists, other), the same members as
  `ARep.values`; `key_values_of` those of a given place.
- `choice_flags_spec`: the flag loop of `choice_of` gives whether every rep has an outcome,
  whether one is `Top`, whether one may be a violation and whether every one has values.
- `choice_push_spec`: the loop that appends the key places to the reads.
- `reads_loop_spec`: `Gathered::read` over a vector of places (`keys_of_list`, and the two copies
  in `lookup`) reads them in order (`readsAdd`).
- `lookup_find_spec`, `lookup_keys_spec`: the distinct key places of `lookup` and the index of each
  key's place are `lookupKeys` (expression ids are one to one, `WfExprs`).
- `lookup_flags_spec`: whether some key rep is empty and whether one is `Top`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Ir

/-- `values_of`: the values of a set that is not `Top`, in the order of the Rust. -/
def ARep.valuesR : ARep → List Value
  | .single r => [r]
  | .plain _ p => p.insts.map .inst ++ p.lists ++ p.other
  | .top _ => []

theorem ARep.mem_valuesR (A : ARep) (u : Value) : u ∈ A.valuesR ↔ u ∈ A.values := by
  cases A with
  | top => simp [ARep.valuesR, ARep.values]
  | single => simp [ARep.valuesR, ARep.values]
  | plain f p => simp only [ARep.valuesR, ARep.values, List.mem_append]; tauto

end Lemma.Ir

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

/-- **`has_values`** is `ARep.hasValues`. -/
theorem has_values_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.astep.lists.has_values r ⦃ b => b = A.hasValues ⦄ := by
  unfold eval.query.astep.lists.has_values
  cases r with
  | Top p =>
    obtain ⟨P, rfl, -⟩ := repRep_top h
    simp [ARep.hasValues]
  | Single v =>
    obtain ⟨R, rfl, -⟩ := repRep_single h
    simp [ARep.hasValues]
  | Plain f p =>
    obtain ⟨P, rfl, hP⟩ := repRep_plain h
    simp only
    obtain ⟨b, hb, hbv⟩ := spec_imp_exists (parts_is_empty_spec hP)
    rw [hb, bind_ok, spec_ok, hbv]
    simp [ARep.hasValues]

/-- **`values_of`**: the values of a rep that is not `Top`, in the order of the Rust. -/
theorem values_of_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A)
    (hnt : A.isTop = false) (hroom : A.size ≤ Usize.max) :
    eval.query.astep.lists.values_of r ⦃ v =>
      List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) v.val A.valuesR ⦄ := by
  unfold eval.query.astep.lists.values_of
  cases r with
  | Top p =>
    obtain ⟨P, rfl, -⟩ := repRep_top h
    simp [ARep.isTop] at hnt
  | Single v =>
    obtain ⟨R, rfl, hR⟩ := repRep_single h
    simp only [lift, Array.to_slice, bind_ok]
    refine spec_mono (extend_usize_spec _ _ (by simp [alloc.vec.Vec.new]; scalar_tac)) ?_
    intro out hout
    rw [hout]
    simp [alloc.vec.Vec.new, Array.make, ARep.valuesR, hR]
  | Plain f p =>
    obtain ⟨P, rfl, ⟨ls, ⟨hls, -⟩, hl⟩, ⟨is, ⟨his, -⟩, hi⟩, ⟨os, ⟨hos, -⟩, ho⟩⟩ := repRep_plain h
    have hsz : P.lists.length + P.insts.length + P.other.length ≤ Usize.max := hroom
    have hli : p.lists.items.val.length = P.lists.length := by
      rw [← hl.length_eq, ← hls]; simp
    have hii : p.insts.items.val.length = P.insts.length := by
      rw [← hi.length_eq, ← his]; simp
    have hoi : p.other.items.val.length = P.other.length := by
      rw [← ho.length_eq, ← hos]; simp
    simp only
    refine spec_bind (to_vec_usize_spec _) ?_
    intro out hout
    refine spec_bind (extend_usize_spec _ _ ?_) ?_
    · rw [hout]; simp [alloc.vec.Vec.deref]; omega
    intro out1 hout1
    refine spec_mono (extend_usize_spec _ _ ?_) ?_
    · rw [hout1, hout]; simp [alloc.vec.Vec.deref]; omega
    intro out2 hout2
    rw [hout2, hout1, hout]
    have hd : ∀ v : alloc.vec.Vec Usize, (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    rw [hd, hd, hd]
    simp only [ARep.valuesR]
    refine List.rel_append (List.rel_append ?_ ?_) ?_
    · subst his
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_map_left_iff.mp hi
    · subst hls
      exact List.forall₂_map_left_iff.mp hl
    · subst hos
      exact List.forall₂_map_left_iff.mp ho

/-- **`key_values_of`**: the values of a given place whose rep is not `Top`. -/
theorem key_values_of_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {at_ : eval.query.astep.lists.At} {ps : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap at_.look.reps ps R) {q : eval.outcome.Place} {π : Place}
    (hq : PlaceRep nodes heap q π) (hin : π ∈ ps) (hnt : (R π).rep.isTop = false)
    (hroom : (R π).rep.size ≤ Usize.max) :
    eval.query.astep.lists.key_values_of at_ q ⦃ v =>
      List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) v.val (R π).rep.valuesR ⦄ := by
  unfold eval.query.astep.lists.key_values_of
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hq)
  rw [ho, bind_ok]
  cases o with
  | none => exact absurd hin (hon.mp rfl)
  | some x =>
    simp only
    exact values_of_spec (hos x rfl).2 hnt hroom

/-! ## The flags of `choice_of` -/

/-- The flags of `choice_of` over the reps of the key places, `complete` starting at `c0`: `c0` and
every one has an outcome, one is `Top`, one may be a violation, every one has values. -/
def choiceFlags (c0 : Bool) (As : List ARep) : Bool × Bool × Bool × Bool :=
  (c0 && As.all (fun a => !a.isEmptyB), As.any ARep.isTop, As.any ARep.mayViolation,
    As.all ARep.hasValues)

theorem take_succ_of {α : Type} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    l.take (k + 1) = l.take k ++ [a] := by
  rw [List.take_add_one, h]
  rfl

/-- **The flag loop of `choice_of`** (lines 756 to 762), its flag `complete` starting at `c0`
(`reps.len() == keys.len()`). -/
theorem choice_flags_spec {reps : alloc.vec.Vec eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As) (c0 : Bool) :
    eval.query.astep.lists.choice_of_loop1 reps c0 false false true 0#usize ⦃ x =>
      x = choiceFlags c0 As ⦄ := by
  unfold eval.query.astep.lists.choice_of_loop1
  have hlen := hr.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : Bool × Bool × Bool × Bool × Usize => As.length - x.2.2.2.2.val)
    (inv := fun x => x.2.2.2.2.val ≤ As.length ∧
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1) = choiceFlags c0 (As.take x.2.2.2.2.val))
  · rintro ⟨c, t, f, v, m⟩ ⟨hm, hfl⟩
    simp only at hm hfl ⊢
    unfold eval.query.astep.lists.choice_of_loop1.body
    by_cases hlt : m < alloc.vec.Vec.len reps
    · have hlt' : m.val < As.length := by scalar_tac
      obtain ⟨a, ha⟩ : ∃ a, As[m.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨r, hrr, hra⟩ := Lists.forall₂_getElem?_right hr ha
      have hidx := vec_index_ok reps m r hrr
      simp only [hlt, ↓reduceIte]
      obtain ⟨be, hbe, hbev⟩ := spec_imp_exists (rep_is_empty_spec hra)
      obtain ⟨bt, hbt, hbtv⟩ := spec_imp_exists (rep_is_top_spec hra)
      obtain ⟨bm, hbm, hbmv⟩ := spec_imp_exists (may_violation_spec hra)
      obtain ⟨bh, hbh, hbhv⟩ := spec_imp_exists (has_values_spec hra)
      have hite : ∀ (p : Prop) [Decidable p] (x y : Bool),
          (if p then (ok x : Result Bool) else ok y) = ok (if p then x else y) := by
        intro p _ x y
        split <;> rfl
      simp only [hidx, hbe, hbt, hbm, hbh, bind_ok, hite]
      rw [isEmptyB_of hbev] at *
      rw [isTop_of hbtv] at *
      subst hbmv hbhv
      step as ⟨m1, hm1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hm1, take_succ_of ha]
      simp only [choiceFlags, Prod.mk.injEq] at hfl ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hfl
      simp only [List.all_append, List.any_append, List.all_cons, List.any_cons, List.all_nil,
        List.any_nil, Bool.and_true, Bool.or_false]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp_all
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = As.length := by scalar_tac
      rw [hin, List.take_length] at hfl
      exact hfl
  · exact ⟨by simp, by simp [choiceFlags]⟩

/-- **The loop that appends the key places to the reads** (lines 761 to 764). -/
theorem choice_push_spec (v keys : alloc.vec.Vec eval.outcome.Place)
    (hroom : v.val.length + keys.val.length ≤ Usize.max) :
    eval.query.astep.lists.choice_of_loop2 v keys 0#usize ⦃ x => x.val = v.val ++ keys.val ⦄ := by
  unfold eval.query.astep.lists.choice_of_loop2
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.outcome.Place × Usize => keys.val.length - x.2.val)
    (inv := fun x => x.2.val ≤ keys.val.length ∧ x.1.val = v.val ++ keys.val.take x.2.val)
  · rintro ⟨u, m⟩ ⟨hm, hu⟩
    simp only at hm hu ⊢
    unfold eval.query.astep.lists.choice_of_loop2.body
    by_cases hlt : m < alloc.vec.Vec.len keys
    · have hlt' : m.val < keys.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [vec_index_ok keys m _ (List.getElem?_eq_getElem hlt'), bind_ok]
      have hul : u.val.length < Usize.max := by
        rw [hu]; simp; omega
      step as ⟨u1, hu1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hu1, hu, hm1, List.take_add_one, List.getElem?_eq_getElem hlt']
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : keys.val.length ≤ m.val := by scalar_tac
      rw [hu, List.take_of_length_le hin]
  · exact ⟨by simp, by simp⟩

/-! ## Reading a vector of places -/

/-- **`Gathered::read` over a vector of places** (`keys_of_list`, lines 636 to 639): the places are
read in order, the rep stays. -/
theorem reads_loop_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {v : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) v.val πs)
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    (hg : GatheredRep nodes heap g A rs any) (hroom : rs.length + πs.length + 2 ≤ Usize.max) :
    eval.query.astep.lists.keys_of_list_loop1 g v 0#usize ⦃ g' =>
      GatheredRep nodes heap g' A (readsAdd rs πs) any ∧ g'.rep = g.rep ⦄ := by
  unfold eval.query.astep.lists.keys_of_list_loop1
  have hlen := hp.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.astep.Gathered × Usize => πs.length - x.2.val)
    (inv := fun x => x.2.val ≤ πs.length ∧
      GatheredRep nodes heap x.1 A (readsAdd rs (πs.take x.2.val)) any ∧ x.1.rep = g.rep)
  · rintro ⟨g1, i⟩ ⟨hi, hg1, hrep⟩
    simp only at hi hg1 hrep ⊢
    unfold eval.query.astep.lists.keys_of_list_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len v
    · have hlt' : i.val < πs.length := by scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[i.val]? = some π := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpp, hpr⟩ := Lists.forall₂_getElem?_right hp hπ
      simp only [hlt, ↓reduceIte, vec_index_ok v i p hpp, bind_ok]
      have hl1 := length_readsAdd rs (πs.take i.val)
      simp only [List.length_take] at hl1
      obtain ⟨g2, hg2, hg2r, hg2e⟩ := spec_imp_exists (gathered_read_spec hn hw hg1 hpr (by omega))
      rw [hg2, bind_ok]
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hi2, take_succ_of hπ, readsAdd_append]
        exact hg2r
      · rw [hg2e, hrep]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : πs.length ≤ i.val := by scalar_tac
      rw [List.take_of_length_le hin] at hg1
      exact ⟨hg1, hrep⟩
  · exact ⟨by simp, by simpa [readsAdd] using hg, rfl⟩

theorem lookup_loop2_eq : eval.query.astep.lists.lookup_loop2 =
    fun v g i => eval.query.astep.lists.keys_of_list_loop1 g v i := rfl

theorem lookup_loop4_eq : eval.query.astep.lists.lookup_loop4 =
    fun v g i => eval.query.astep.lists.keys_of_list_loop1 g v i := rfl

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

theorem lookup_find_spec (hn : WfExprs nodes) {ks : alloc.vec.Vec Usize} {i : Usize} {e : Expr}
    (hki : ∃ x, ks.val[i.val]? = some x ∧
      ExprRep nodes x.val e)
    {distinct : alloc.vec.Vec eval.outcome.Place} {ds : List Expr}
    (hd : List.Forall₂ (fun (p : eval.outcome.Place) x => ExprRep nodes p.expr.val x) distinct.val ds) :
    eval.query.astep.lists.lookup_loop0_loop0 ks distinct i 0#usize ⦃ d =>
      d.val = (firstIdx e ds).getD ds.length ⦄ := by
  obtain ⟨x, hx, hxe⟩ := hki
  have hlen := hd.length_eq
  unfold eval.query.astep.lists.lookup_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun d : Usize => ds.length - d.val)
    (inv := fun d => d.val ≤ ds.length ∧ ∀ j < d.val, ∀ (hj : j < ds.length), ds[j] ≠ e)
  · intro d ⟨hdl, hne⟩
    unfold eval.query.astep.lists.lookup_loop0_loop0.body
    by_cases hlt : d < alloc.vec.Vec.len distinct
    · have hlt' : d.val < ds.length := by scalar_tac
      obtain ⟨y, hy⟩ : ∃ y, ds[d.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpp, hpr⟩ := Lists.forall₂_getElem?_right hd hy
      simp only [hlt, ↓reduceIte, vec_index_ok distinct d p hpp, bind_ok, vec_index_ok ks i x hx]
      have hiff : p.expr = x ↔ y = e := by
        constructor
        · intro h
          rw [h] at hpr
          exact Lists.exprFun hpr _ hxe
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
theorem lookup_keys_spec (hn : WfExprs nodes) {frame : Usize} {Φ : Frame}
    (hΦ : FrameRep nodes heap frame.val Φ) {ks : alloc.vec.Vec Usize} {es : List Expr}
    (hks : List.Forall₂ (fun (x : Usize) e => ExprRep nodes x.val e) ks.val es) :
    eval.query.astep.lists.lookup_loop0 frame ks (alloc.vec.Vec.new eval.outcome.Place)
      (alloc.vec.Vec.new Usize) 0#usize ⦃ x =>
      List.Forall₂ (PlaceRep nodes heap) x.1.val ((lookupKeys es).1.map fun e => (⟨Φ, e⟩ : Place)) ∧
      x.2.val.map (·.val) = (lookupKeys es).2 ⦄ := by
  unfold eval.query.astep.lists.lookup_loop0
  have hlen := hks.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec Usize × Usize =>
      es.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ es.length ∧
      List.Forall₂ (fun (p : eval.outcome.Place) e => p.frame = frame ∧ ExprRep nodes p.expr.val e)
        x.1.val ((es.take x.2.2.val).foldl lookupStep ([], [])).1 ∧
      x.2.1.val.map (·.val) = ((es.take x.2.2.val).foldl lookupStep ([], [])).2)
  · rintro ⟨dv, kv, i⟩ ⟨hi, hd, hk⟩
    simp only at hi hd hk ⊢
    unfold eval.query.astep.lists.lookup_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len ks
    · have hlt' : i.val < es.length := by scalar_tac
      obtain ⟨e, he⟩ : ∃ e, es[i.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x, hx, hxe⟩ := Lists.forall₂_getElem?_right hks he
      have hla := foldl_lookupStep_len (es.take i.val) ([], [])
      simp only [List.length_take, List.length_nil, Nat.zero_add, Nat.min_eq_left hi] at hla
      set acc := (es.take i.val).foldl lookupStep ([], []) with hacc
      have hdl : dv.val.length ≤ i.val := by rw [hd.length_eq]; omega
      have hkl : kv.val.length = i.val := by
        have := congrArg List.length hk
        simp only [List.length_map] at this
        omega
      simp only [hlt, ↓reduceIte]
      have hd' : List.Forall₂ (fun (p : eval.outcome.Place) x => ExprRep nodes p.expr.val x) dv.val
          acc.1 := hd.imp fun _ _ h => h.2
      step with lookup_find_spec hn ⟨x, hx, hxe⟩ hd' as ⟨d, hdv⟩
      have hstep : (es.take (i.val + 1)).foldl lookupStep ([], []) = lookupStep acc e := by
        rw [take_succ_of he, List.foldl_append]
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
        simp only [hne, ↓reduceIte]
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
        simp only [heq, ↓reduceIte]
        step as ⟨xi, hxi⟩
        have hxix : xi = x := by
          rw [hxi]
          simpa [List.getElem?_eq_getElem (by omega : i.val < ks.val.length)] using hx
        subst hxix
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
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : es.length ≤ i.val := by scalar_tac
      rw [List.take_of_length_le hin] at hd hk
      refine ⟨?_, hk⟩
      rw [List.forall₂_map_right_iff]
      exact hd.imp fun p e h => by
        refine ⟨?_, h.2⟩
        rw [h.1]
        exact hΦ
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩

/-- **The flags of the key reps of `lookup`** (lines 935 to 939): whether the table or some key
rep is empty, and whether some key rep is `Top`. -/
theorem lookup_flags_spec {reps : alloc.vec.Vec eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As) (e0 : Bool) :
    eval.query.astep.lists.lookup_loop1 reps e0 false 0#usize ⦃ x =>
      x = (e0 || As.any ARep.isEmptyB, As.any ARep.isTop) ⦄ := by
  unfold eval.query.astep.lists.lookup_loop1
  have hlen := hr.length_eq
  apply loop.spec_decr_nat
    (measure := fun x : Bool × Bool × Usize => As.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ As.length ∧
      (x.1, x.2.1) = (e0 || (As.take x.2.2.val).any ARep.isEmptyB,
        (As.take x.2.2.val).any ARep.isTop))
  · rintro ⟨ae, at_, m⟩ ⟨hm, hfl⟩
    simp only at hm hfl ⊢
    unfold eval.query.astep.lists.lookup_loop1.body
    by_cases hlt : m < alloc.vec.Vec.len reps
    · have hlt' : m.val < As.length := by scalar_tac
      obtain ⟨a, ha⟩ : ∃ a, As[m.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨r, hrr, hra⟩ := Lists.forall₂_getElem?_right hr ha
      have hidx := vec_index_ok reps m r hrr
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
        rw [hm1, take_succ_of ha] <;>
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hif, Bool.or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = As.length := by scalar_tac
      rw [hin, List.take_length] at hfl
      exact hfl
  · exact ⟨by simp, by simp⟩

end Lemma.Link.QueryLists
