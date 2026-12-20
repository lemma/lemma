module
public import Proofs.Machine.TreeRoom
public import Proofs.Steps.GivenContext

/-! `Request::amounts`: the amounts of a supplied value that the rule of its `given` may read, in
the order in which it reads their paths (`ReqVal.pathsRead`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The value `a` of the table of a request is the amount `y`. -/
def AmRep (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (a : Usize) (y : ReqVal) :
    Prop :=
  ReqValRep vals heap a.val y ∧ ∃ n fs, y = .amount n fs

/-- The units that a value names when it is an amount, in order. -/
def amountFactors : ReqVal → List (Key × Nat × Nat × Int)
  | .amount _ fs => fs
  | _ => []

/-- The units that an item of a list names: those of an amount, or of the ends of a range. -/
def itemFactors : ReqVal → List (Key × Nat × Nat × Int)
  | .range a b => amountFactors a ++ amountFactors b
  | v => amountFactors v

/-- The units that reading a supplied value reads, in order (`ReqVal.pathsRead` gives their paths). -/
def _root_.Lemma.Ir.ReqVal.factorsRead : ReqVal → List (Key × Nat × Nat × Int)
  | .list items => items.flatMap itemFactors
  | v => itemFactors v

theorem amountFactors_paths (v : ReqVal) : (amountFactors v).map (·.1) = amountPaths v := by
  cases v <;> rfl

theorem itemFactors_paths (v : ReqVal) : (itemFactors v).map (·.1) = itemPaths v := by
  cases v <;> simp [itemFactors, itemPaths, amountFactors_paths]

theorem factorsRead_paths (v : ReqVal) : v.factorsRead.map (·.1) = v.pathsRead := by
  cases v <;> simp [ReqVal.factorsRead, ReqVal.pathsRead, itemFactors_paths, List.map_flatMap]

/-- Whether a value of the table of a request is an amount. -/
def isAmount : eval.request.ReqVal → Bool
  | .Amount _ _ => true
  | _ => false

theorem rep_isAmount {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {x : ReqVal} (h : ReqValRep vals heap i x) :
    ∃ r, vals[i]? = some r ∧
      ((isAmount r = true ∧ ∃ n fs, x = .amount n fs) ∨
        (isAmount r = false ∧ amountFactors x = [])) := by
  cases h with
  | amount h _ _ _ => exact ⟨_, h, .inl ⟨rfl, _, _, rfl⟩⟩
  | bool h => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | num h _ _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | text h _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | ratio h _ _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | range h _ _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | list h _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | rows h _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

/-- An end of a range is added when it is an amount, before what follows. -/
theorem amount_end {rq : eval.request.Request} {heap : eval.heap.Heap} {a : Usize} {x : ReqVal}
    (f : eval.request.ReqVal → Result Bool) (hf : ∀ r, f r = ok (isAmount r))
    (found : alloc.vec.Vec Usize) (rest : alloc.vec.Vec Usize → Result (alloc.vec.Vec Usize))
    (Q : alloc.vec.Vec Usize → Prop)
    (hx : ReqValRep rq.values.val heap a.val x) (hroom : found.val.length + 1 ≤ Usize.max)
    (hrest : ∀ (f' : alloc.vec.Vec Usize) (am : List Usize) (ys : List ReqVal),
      f'.val = found.val ++ am → List.Forall₂ (AmRep rq.values.val heap) am ys →
      ys.flatMap amountFactors = amountFactors x → am.length ≤ 1 → rest f' ⦃ Q ⦄) :
    (do
      let rv1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.request.ReqVal)
        rq.values a
      let b1 ← f rv1
      let found1 ← if b1 then alloc.vec.Vec.push found a else ok found
      rest found1) ⦃ Q ⦄ := by
  obtain ⟨r, hr, hc⟩ := rep_isAmount hx
  rw [scan_vec_index_ok _ _ _ hr]
  simp only [bind_ok, hf]
  rcases hc with ⟨hb, n, fs, rfl⟩ | ⟨hb, hp⟩
  · simp only [hb, ite_true]
    obtain ⟨f', he, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec found a (by scalar_tac))
    rw [he, bind_ok]
    exact hrest f' [a] [.amount n fs] (by simp [hv]) (.cons ⟨hx, n, fs, rfl⟩ .nil) (by simp)
      (by simp)
  · simp only [hb, Bool.false_eq_true, ite_false, bind_ok]
    exact hrest found [] [] (by simp) .nil (by simp [hp]) (by simp)

/-- The last end of a range is added when it is an amount. -/
theorem amount_end_last {rq : eval.request.Request} {heap : eval.heap.Heap} {a : Usize}
    {x : ReqVal} (f : eval.request.ReqVal → Result Bool) (hf : ∀ r, f r = ok (isAmount r))
    (found : alloc.vec.Vec Usize) (Q : alloc.vec.Vec Usize → Prop)
    (hx : ReqValRep rq.values.val heap a.val x) (hroom : found.val.length + 1 ≤ Usize.max)
    (hrest : ∀ (f' : alloc.vec.Vec Usize) (am : List Usize) (ys : List ReqVal),
      f'.val = found.val ++ am → List.Forall₂ (AmRep rq.values.val heap) am ys →
      ys.flatMap amountFactors = amountFactors x → am.length ≤ 1 → Q f') :
    (do
      let rv1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.request.ReqVal)
        rq.values a
      let b1 ← f rv1
      if b1 then alloc.vec.Vec.push found a else ok found) ⦃ Q ⦄ := by
  obtain ⟨r, hr, hc⟩ := rep_isAmount hx
  rw [scan_vec_index_ok _ _ _ hr]
  simp only [bind_ok, hf]
  rcases hc with ⟨hb, n, fs, rfl⟩ | ⟨hb, hp⟩
  · simp only [hb, ite_true]
    obtain ⟨f', he, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec found a (by scalar_tac))
    rw [he, spec_ok]
    exact hrest f' [a] [.amount n fs] (by simp [hv]) (.cons ⟨hx, n, fs, rfl⟩ .nil) (by simp)
      (by simp)
  · simp only [hb, Bool.false_eq_true, ite_false, spec_ok]
    exact hrest found [] [] (by simp) .nil (by simp [hp]) (by simp)

/-- The amounts of a value that is no list: itself, or the ends of a range. -/
theorem amounts_of_item_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {x : ReqVal} (found : alloc.vec.Vec Usize)
    (hrep : ReqValRep rq.values.val heap v.val x) (hroom : found.val.length + 2 ≤ Usize.max) :
    eval.request.Request.amounts_of_item rq v found ⦃ r => ∃ am ys,
      r.val = found.val ++ am ∧ List.Forall₂ (AmRep rq.values.val heap) am ys ∧
      ys.flatMap amountFactors = itemFactors x ∧ am.length ≤ 2 ⦄ := by
  have hrep0 := hrep
  unfold eval.request.Request.amounts_of_item
  cases hrep with
  | amount h hv0 hq hf =>
    rename_i r fv n fs
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok]
    obtain ⟨f', he, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec found v (by scalar_tac))
    rw [he]
    simp only [spec_ok]
    exact ⟨[v], [.amount n fs], by simp [hv], .cons ⟨hrep0, n, fs, rfl⟩ .nil,
      by simp [itemFactors], by simp⟩
  | range h hx hy =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok]
    refine amount_end _ ?hf found _ _ hx (by omega) ?k
    case hf => intro r; cases r <;> rfl
    case k =>
      intro f1 am1 ys1 hf1 hr1 hp1 hl1
      have hlen1 : f1.val.length ≤ found.val.length + 1 := by rw [hf1]; simp; omega
      refine amount_end_last _ ?hf2 f1 _ hy (by omega) ?k2
      case hf2 => intro r; cases r <;> rfl
      case k2 =>
        intro f2 am2 ys2 hf2 hr2 hp2 hl2
        refine ⟨am1 ++ am2, ys1 ++ ys2, by rw [hf2, hf1, List.append_assoc],
          List.rel_append hr1 hr2, ?_, by simp; omega⟩
        simp [itemFactors, hp1, hp2]
  | bool h =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok, spec_ok]
    exact ⟨[], [], by simp, .nil, by simp [itemFactors, amountFactors], by simp⟩
  | num h _ _ =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok, spec_ok]
    exact ⟨[], [], by simp, .nil, by simp [itemFactors, amountFactors], by simp⟩
  | text h _ =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok, spec_ok]
    exact ⟨[], [], by simp, .nil, by simp [itemFactors, amountFactors], by simp⟩
  | ratio h _ _ =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok, spec_ok]
    exact ⟨[], [], by simp, .nil, by simp [itemFactors, amountFactors], by simp⟩
  | list h _ =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok, spec_ok]
    exact ⟨[], [], by simp, .nil, by simp [itemFactors, amountFactors], by simp⟩
  | rows h _ =>
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok, spec_ok]
    exact ⟨[], [], by simp, .nil, by simp [itemFactors, amountFactors], by simp⟩

theorem flatMap_take_succ {α β : Type} (f : α → List β) (xs : List α) {i : Nat}
    (hi : i < xs.length) :
    (xs.take (i + 1)).flatMap f = (xs.take i).flatMap f ++ f xs[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append]
  simp

/-- `Request::amounts` gives the amounts of a value that one step can read, in the order of the
units that reading the value reads. -/
theorem amounts_factors_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) (hroom : ReqStepRoom rv) :
    eval.request.Request.amounts rq v ⦃ am => ∃ ys,
      List.Forall₂ (AmRep rq.values.val heap) am.val ys ∧
      ys.flatMap amountFactors = rv.factorsRead ⦄ := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hnew : (alloc.vec.Vec.new Usize).val = [] := rfl
  have item : ∀ x, ReqValRep rq.values.val heap v.val x → x.factorsRead = itemFactors x →
      eval.request.Request.amounts_of_item rq v (alloc.vec.Vec.new Usize) ⦃ am => ∃ ys,
        List.Forall₂ (AmRep rq.values.val heap) am.val ys ∧
        ys.flatMap amountFactors = x.factorsRead ⦄ := by
    intro x hx hp
    refine spec_mono (amounts_of_item_spec _ hx (by rw [hnew]; simp; omega)) ?_
    rintro r ⟨am, ys, hr, hf, hpaths, -⟩
    rw [hnew, List.nil_append] at hr
    exact ⟨ys, by rw [hr]; exact hf, by rw [hp]; exact hpaths⟩
  have hrep0 := hrep
  unfold eval.request.Request.amounts
  cases hrep with
  | list h hi =>
    rename_i items ys
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok]
    have hlen : items.val.length = ys.length := by
      have := List.Forall₂.length_eq hi
      simpa [ids] using this
    have hl64 : ys.length ≤ stepRoom := (hroom _ .refl).1
    have hrq : eval.request.Request.mk rq.values rq.entries rq.first = rq := rfl
    unfold eval.request.Request.amounts_loop
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Usize × Usize) => items.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ items.val.length ∧ q.1.val.length ≤ 2 * q.2.val ∧
        ∃ zs, List.Forall₂ (AmRep rq.values.val heap) q.1.val zs ∧
          zs.flatMap amountFactors = (ys.take q.2.val).flatMap itemFactors)
    · rintro ⟨found, i⟩ ⟨hi', hfl, zs, hzs, hzp⟩
      simp only at hi' hfl hzs hzp ⊢
      unfold eval.request.Request.amounts_loop.body
      by_cases hlt : i < alloc.vec.Vec.len items
      · have hil : i.val < items.val.length := by simpa using hlt
        simp only [hlt, ite_true, hrq]
        have hyi : i.val < ys.length := by omega
        have hidx : items.val[i.val]? = some items.val[i.val] := List.getElem?_eq_getElem hil
        rw [scan_vec_index_ok _ _ _ hidx]
        simp only [bind_ok]
        have hR : ReqValRep rq.values.val heap (items.val[i.val]).val ys[i.val] := by
          have := given_forall₂_getElem? hi i.val
          simp only [ids, List.getElem?_map, hidx, Option.map_some,
            List.getElem?_eq_getElem hyi] at this
          exact this
        refine spec_bind (amounts_of_item_spec found hR (by omega)) ?_
        rintro f1 ⟨am, ys1, hf1, hr1, hp1, hl1⟩
        step as ⟨i1, hi1⟩
        have hl2 : f1.val.length ≤ 2 * i1.val := by
          have : f1.val.length = found.val.length + am.length := by rw [hf1]; simp
          omega
        refine ⟨by omega, hl2, ⟨zs ++ ys1, ?_, ?_⟩, by omega⟩
        · rw [hf1]; exact List.rel_append hzs hr1
        · rw [hi1, flatMap_take_succ _ _ hyi, List.flatMap_append, hzp, hp1]
      · simp only [hlt, ite_false, spec_ok]
        have hil : items.val.length ≤ i.val := by simpa using hlt
        have hie : i.val = ys.length := by omega
        refine ⟨zs, hzs, ?_⟩
        rw [hzp, hie, List.take_length]
        rfl
    · exact ⟨by simp, by simp [hnew], [], by rw [hnew]; exact .nil, by simp⟩
  | bool h => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact item _ hrep0 rfl
  | num h _ _ => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact item _ hrep0 rfl
  | text h _ => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact item _ hrep0 rfl
  | amount h _ _ _ => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact item _ hrep0 rfl
  | ratio h _ _ => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact item _ hrep0 rfl
  | range h _ _ => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact item _ hrep0 rfl
  | rows h _ => rw [scan_vec_index_ok _ _ _ h]; simp only [bind_ok]; exact item _ hrep0 rfl

/-- `Request::amounts` gives the amounts of a value that one step can read, in the order of the
paths that reading the value reads. -/
theorem amounts_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) (hroom : ReqStepRoom rv) :
    eval.request.Request.amounts rq v ⦃ am => ∃ ys,
      List.Forall₂ (AmRep rq.values.val heap) am.val ys ∧
      ys.flatMap amountPaths = rv.pathsRead ⦄ := by
  refine spec_mono (amounts_factors_spec hrep hroom) ?_
  rintro am ⟨ys, h1, h2⟩
  refine ⟨ys, h1, ?_⟩
  rw [← factorsRead_paths, ← h2, List.map_flatMap]
  simp only [amountFactors_paths]

end Lemma.Machine
