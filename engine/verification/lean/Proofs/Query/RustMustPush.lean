module
public import Proofs.Query.RustMustCompute
public import Proofs.Query.PrivateEnsure

/-! Part C10b of goal 5, run 2: **`Musts::wait`** and **`push_needs`** (`machine.rs`).

`wait` marks an id as under way (`wait_spec`). `push_needs` puts the ids of the places that a place
under way needs on the stack, the first place `q` on top (`push_needs_spec`); the places are in the
table already, so `World::id` keeps the world. Its panic (an id under way) is excluded by the
premise `hW`, which the loop of `must` proves from the order `μ`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-! ## `Musts::wait` -/

open Lemma.Machine

def WaitTrace (ms : eval.query.machine.Musts) (id : Usize) (live : alloc.vec.Vec Bool) : Prop :=
  ∃ flags : alloc.vec.Vec Bool, flags.val.length = live.val.length ∧
    max ms.waiting.val.length (id.val + 1) ≤ live.val.length ∧
    History (eval.query.machine.Musts.wait_loop.body id)
      (fun state _ => state.waiting.val.length ≤ max ms.waiting.val.length (id.val + 1))
      ms (ms.index,ms.sets,flags)

theorem wait_loop_spec (ms : eval.query.machine.Musts) (id : Usize) (hid : id.val < Usize.max) :
    eval.query.machine.Musts.wait_loop ms id ⦃ r =>
      History (eval.query.machine.Musts.wait_loop.body id)
        (fun state _ => state.waiting.val.length ≤ max ms.waiting.val.length (id.val + 1)) ms r ∧
      r.1 = ms.index ∧ r.2.1 = ms.sets ∧
      ∃ k, r.2.2.val = ms.waiting.val ++ List.replicate k false ∧ id.val < r.2.2.val.length ∧
        r.2.2.val.length ≤ max ms.waiting.val.length (id.val + 1) ⦄ := by
  unfold eval.query.machine.Musts.wait_loop
  apply history
    (measure := fun (m : eval.query.machine.Musts) => id.val + 1 - m.waiting.val.length)
    (inv := fun m => m.index = ms.index ∧ m.sets = ms.sets ∧
      ∃ k, m.waiting.val = ms.waiting.val ++ List.replicate k false ∧
        m.waiting.val.length ≤ max ms.waiting.val.length (id.val + 1))
  · rintro m ⟨hi, hs, k, hk, hl⟩
    unfold eval.query.machine.Musts.wait_loop.body
    by_cases hle : alloc.vec.Vec.len m.waiting ≤ id
    · simp only [hle, ↓reduceIte]
      have hlen : m.waiting.val.length ≤ id.val := by scalar_tac
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec m.waiting false (by omega))
      rw [hv, bind_ok, spec_ok]
      refine ⟨hl, ⟨hi, hs, k + 1, ?_, ?_⟩, ?_⟩
      · show v.val = _
        rw [hvv, hk, List.replicate_succ', List.append_assoc]
      · show v.val.length ≤ _
        rw [hvv, List.length_append]
        simp only [List.length_singleton]
        omega
      · show id.val + 1 - v.val.length < id.val + 1 - m.waiting.val.length
        rw [hvv, List.length_append]
        simp only [List.length_singleton]
        omega
    · simp only [hle, ↓reduceIte, spec_ok]
      have hlt : id.val < m.waiting.val.length := by scalar_tac
      exact ⟨hl, hi, hs, k, hk, hlt, hl⟩
  · exact ⟨rfl, rfl, 0, by simp, by omega⟩

/-- **`Musts::wait`**: the id is under way; the index and the sets are kept. -/
theorem wait_spec (ms : eval.query.machine.Musts) (id : Usize) (hid : id.val < Usize.max) :
    eval.query.machine.Musts.wait ms id ⦃ r => WaitTrace ms id r.waiting ∧ r.index = ms.index ∧ r.sets = ms.sets ∧
      ∃ k, id.val < (ms.waiting.val ++ List.replicate k false).length ∧
        (ms.waiting.val ++ List.replicate k false).length ≤ max ms.waiting.val.length (id.val + 1) ∧
        r.waiting.val = (ms.waiting.val ++ List.replicate k false).set id.val true ⦄ := by
  unfold eval.query.machine.Musts.wait
  refine spec_bind (wait_loop_spec ms id hid) ?_
  rintro ⟨kt, v, v1⟩ ⟨trace,hkt, hv, k, hk, hl, hlm⟩
  dsimp only at hkt hv hk hl hlm
  obtain ⟨b, hb⟩ : ∃ b, v1.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hl⟩
  show (do
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1 id
    ok ({ index := kt, sets := v, waiting := index_mut_back true } :
      eval.query.machine.Musts)) ⦃ _ ⦄
  rw [vec_index_mut_ok hb, bind_ok]
  show (ok ({ index := kt, sets := v, waiting := v1.set id true } : eval.query.machine.Musts) :
    Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨?_,hkt, hv, k, by rw [← hk]; exact hl, by rw [← hk]; exact hlm, ?_⟩
  · have size : v1.val.length = (v1.set id true).val.length := by
      rw [alloc.vec.Vec.set_val_eq,List.length_set]
    refine ⟨v1,size,?_,?_⟩
    · change max ms.waiting.val.length (id.val + 1) ≤ (v1.set id true).val.length
      rw [← size]
      have := congrArg List.length hk
      rw [List.length_append] at this
      omega
    · rw [← hkt,← hv]
      exact trace
  show (v1.set id true).val = _
  rw [alloc.vec.Vec.set_val_eq, hk]

/-- What is under way after `wait`: the id, and what was. -/
theorem wait_true {ws ws' : List Bool} {k id : Nat}
    (h : ws' = (ws ++ List.replicate k false).set id true) (hl : id < (ws ++ List.replicate k false).length)
    (i : Nat) : ws'[i]? = some true ↔ i = id ∨ ws[i]? = some true := by
  subst h
  by_cases hi : i = id
  · subst hi
    simp [List.getElem?_set_self hl]
  · rw [List.getElem?_set_ne (Ne.symm hi)]
    simp only [hi, false_or]
    by_cases hlt : i < ws.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
        List.getElem?_eq_none (by omega)]
      split_ifs <;> simp

/-! ## `push_needs` -/

/-- The invariant of the loop of `push_needs`: `k` places left, the ids of the others pushed. -/
def PInv (W : eval.query.world.World) (ps : List Place) (Q : Place → Prop) (πq : Place)
    (stack : alloc.vec.Vec Usize) (n : Nat) (x : WTup (alloc.vec.Vec Usize × Usize)) (d : Nat) :
    Prop :=
  ∃ (s : alloc.vec.Vec Usize) (k : Usize) (ids : List Usize), x = tup W (s, k) ∧ k.val = d ∧
    s.val = stack.val ++ ids ∧ ids.length + k.val = n + 1 ∧
    (∀ c ∈ ids, ∃ π, ps[c.val]? = some π ∧ Q π) ∧
    (k.val = 0 → ∃ ids0 cq, ids = ids0 ++ [cq] ∧ ps[cq.val]? = some πq)

/-- What `push_needs` gives: the ids of `more` (last first), then that of `q`, on top. -/
def PPost (ps : List Place) (Q : Place → Prop) (πq : Place) (stack : alloc.vec.Vec Usize)
    (n : Nat) (s : alloc.vec.Vec Usize) : Prop :=
  ∃ (ids0 : List Usize) (cq : Usize), s.val = stack.val ++ ids0 ++ [cq] ∧ ids0.length = n ∧
    ps[cq.val]? = some πq ∧ ∀ c ∈ ids0 ++ [cq], ∃ π, ps[c.val]? = some π ∧ Q π

def needsBody (waiting : Slice Bool) (q : eval.outcome.Place) (more : Slice eval.outcome.Place) :=
  (fun (p1, a1, t1, r2, k2, i4, i5, pt1, v7, v8, v9, v10, v11, v12, i6, i7,
      kt3, kt4, r3, dt1, kt5, v13, stack1, k3) =>
      eval.query.machine.push_needs_loop.body waiting q more p1 a1 t1 r2 k2 i4
      i5 pt1 v7 v8 v9 v10 v11 v12 i6 i7 kt3 kt4 r3 dt1 kt5 v13 stack1 k3)

/-- The world is unchanged at each id lookup. Each successful body pushes
one more id before the loop tests the remaining count again. -/
def NeedsTurn (W : eval.query.world.World) (limit : Nat)
    (x : WTup (alloc.vec.Vec Usize × Usize))
    (r : ControlFlow (WTup (alloc.vec.Vec Usize × Usize)) (WTup (alloc.vec.Vec Usize))) : Prop :=
  ∃ s : alloc.vec.Vec Usize, ∃ k : Usize, x = tup W (s,k) ∧ s.val.length + k.val = limit ∧
    match r with
    | .done z => k.val = 0 ∧ z = tup W s
    | .cont y => ∃ p id v j, W.id p = ok (id,W) ∧ s.push id = ok v ∧
        j.val + 1 = k.val ∧ y = tup W (v,j)

def NeedsTrace (waiting : Slice Bool) (W : eval.query.world.World) (q : eval.outcome.Place)
    (more : Slice eval.outcome.Place) (st final : alloc.vec.Vec Usize) : Prop :=
  ∃ k : Usize, k.val = more.val.length + 1 ∧ History (needsBody waiting q more)
    (NeedsTurn W (st.val.length + more.val.length + 1)) (tup W (st,k)) (tup W final)

/-- **The loop of `push_needs`.** -/
theorem push_needs_loop_spec {heap : eval.heap.Heap} {W : eval.query.world.World} {wid : Bool}
    {ps : List Place} {T : List Key} (hwe : WfExprs nodes) (hwf : WfHeap nodes heap)
    (hrep : WorldRep nodes heap W w wid ps T) {Q : Place → Prop}
    {waiting : Slice Bool} {q : eval.outcome.Place} {πq : Place} {more : Slice eval.outcome.Place}
    {stack : alloc.vec.Vec Usize}
    (hq : PlaceRep nodes heap q πq ∧ πq ∈ ps ∧ Q πq)
    (hm : ∀ z ∈ more.val, ∃ π, PlaceRep nodes heap z π ∧ π ∈ ps ∧ Q π)
    (hW : ∀ (c : Nat) π, ps[c]? = some π → Q π → waiting.val[c]? ≠ some true)
    (hroom : ps.length + 2 ≤ Usize.max)
    (hs : stack.val.length + more.val.length + 1 ≤ Usize.max)
    (x : WTup (alloc.vec.Vec Usize × Usize)) (d : Nat)
    (hx : PInv W ps Q πq stack more.val.length x d) :
    loop (needsBody waiting q more) x
      ⦃ r => History (needsBody waiting q more) (NeedsTurn W (stack.val.length + more.val.length + 1)) x r ∧
        ∃ s, r = tup W s ∧ PPost ps Q πq stack more.val.length s ⦄ := by
  refine historyGhost wellFounded_lt (PInv W ps Q πq stack more.val.length) _ _ _ x
    (fun x d hx => ?_) d hx
  obtain ⟨s, k, ids, rfl, rfl, hsv, hlen, hids, hlast⟩ := hx
  have total : s.val.length + k.val = stack.val.length + more.val.length + 1 := by
    rw [hsv,List.length_append]
    omega
  dsimp only [needsBody,tup]
  unfold eval.query.machine.push_needs_loop.body
  by_cases hk : k > 0#usize
  · simp only [hk, ↓reduceIte]
    have hk0 : 0 < k.val := by scalar_tac
    obtain ⟨k2, hk2, hk2v⟩ := usize_sub_ok (x := k) (y := 1#usize) (by simp; omega)
    have hk2' : k2.val = k.val - 1 := by simpa using hk2v
    rw [hk2, bind_ok]
    obtain ⟨z, π, hz, hπ, hzr, hπps, hQ⟩ : ∃ z π, (if k2 = 0#usize then ok q else do
        let i4 ← k2 - 1#usize
        Slice.index_usize more i4) = ok z ∧ (k2.val = 0 → π = πq) ∧
        PlaceRep nodes heap z π ∧ π ∈ ps ∧ Q π := by
      by_cases h0 : k2 = 0#usize
      · simp only [h0, ↓reduceIte]
        exact ⟨q, πq, rfl, fun _ => rfl, hq⟩
      · simp only [h0, ↓reduceIte]
        have h0' : k2.val ≠ 0 := fun h => h0 (usize_ext (by simpa using h))
        obtain ⟨i4, hi4, hi4v⟩ := usize_sub_ok (x := k2) (y := 1#usize) (by simp; omega)
        have hi4' : i4.val = k2.val - 1 := by simpa using hi4v
        have hlt : i4.val < more.val.length := by omega
        obtain ⟨z, hzv⟩ : ∃ z, more.val[i4.val]? = some z := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨π, h1, h2, h3⟩ := hm z (List.mem_of_getElem? hzv)
        refine ⟨z, π, ?_, fun h => absurd h h0', h1, h2, h3⟩
        rw [hi4, bind_ok, slice_index_ok hzv]
    rw [hz, bind_ok]
    refine spec_bind (with_call (world_id_spec hwe hwf hrep hzr hroom)) ?_
    rintro ⟨id2, W2⟩ ⟨lookup,ps2, hps2, hid2, -, hpad, -⟩
    have hps2e : ps2 = ps := by
      rcases hps2 with e | ⟨hn, -⟩
      · exact e
      · exact absurd hπps hn
    subst hps2e
    have hW2 := padded_zero (by simpa using hpad)
    subst hW2
    have hwt : waiting.val[id2.val]? ≠ some true := hW id2.val π hid2 hQ
    show (do
      let world1 ← (if id2 < Slice.len waiting then _ else ok _)
      let stack1 ← alloc.vec.Vec.push s id2
      ok (cont _)) ⦃ _ ⦄
    have hlen2 : (stack.val ++ ids).length < Usize.max := by
      rw [List.length_append]
      omega
    obtain ⟨s1, hs1, hs1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec s id2 (by rw [hsv]; exact hlen2))
    by_cases hlt : id2 < Slice.len waiting
    · simp only [hlt, ↓reduceIte]
      have hlt' : id2.val < waiting.val.length := by scalar_tac
      obtain ⟨b, hb⟩ : ∃ b, waiting.val[id2.val]? = some b := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hbf : b = false := by
        cases b
        · rfl
        · exact absurd hb hwt
      subst hbf
      rw [slice_index_ok hb, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [hs1, bind_ok, spec_ok]
      refine ⟨⟨s,k,rfl,total,z,id2,s1,k2,lookup,hs1,by omega,rfl⟩,k2.val, ⟨s1, k2, ids ++ [id2], rfl, rfl, by rw [hs1v, hsv, List.append_assoc],
        by rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩, by omega⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hids c hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact ⟨π, hid2, hQ⟩
      · intro h0
        exact ⟨ids, id2, rfl, by rw [← hπ h0]; exact hid2⟩
    · simp only [hlt, ↓reduceIte, bind_ok]
      rw [hs1, bind_ok, spec_ok]
      refine ⟨⟨s,k,rfl,total,z,id2,s1,k2,lookup,hs1,by omega,rfl⟩,k2.val, ⟨s1, k2, ids ++ [id2], rfl, rfl, by rw [hs1v, hsv, List.append_assoc],
        by rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩, by omega⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hids c hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact ⟨π, hid2, hQ⟩
      · intro h0
        exact ⟨ids, id2, rfl, by rw [← hπ h0]; exact hid2⟩
  · simp only [hk, ↓reduceIte, spec_ok]
    have hk0 : k.val = 0 := by scalar_tac
    obtain ⟨ids0, cq, rfl, hcq⟩ := hlast hk0
    refine ⟨⟨s,k,rfl,total,hk0,rfl⟩,s, rfl, ids0, cq, by rw [hsv, List.append_assoc], ?_, hcq, hids⟩
    rw [List.length_append, List.length_singleton] at hlen
    omega

/-- **`push_needs`** of places in the table none of which is under way: the world is kept. -/
theorem push_needs_spec {heap : eval.heap.Heap} {W : eval.query.world.World} {wid : Bool}
    {ps : List Place} {T : List Key} (hwe : WfExprs nodes) (hwf : WfHeap nodes heap)
    (hrep : WorldRep nodes heap W w wid ps T) {Q : Place → Prop}
    {waiting : Slice Bool} {q : eval.outcome.Place} {πq : Place} {more : Slice eval.outcome.Place}
    {stack : alloc.vec.Vec Usize}
    (hq : PlaceRep nodes heap q πq ∧ πq ∈ ps ∧ Q πq)
    (hm : ∀ z ∈ more.val, ∃ π, PlaceRep nodes heap z π ∧ π ∈ ps ∧ Q π)
    (hW : ∀ (c : Nat) π, ps[c]? = some π → Q π → waiting.val[c]? ≠ some true)
    (hroom : ps.length + 2 ≤ Usize.max)
    (hs : stack.val.length + more.val.length + 1 ≤ Usize.max) :
    eval.query.machine.push_needs waiting W q more stack ⦃ r =>
      NeedsTrace waiting W q more stack r.2 ∧ r.1 = W ∧ PPost ps Q πq stack more.val.length r.2 ⦄ := by
  unfold eval.query.machine.push_needs
  obtain ⟨k, hk, hkv⟩ := usize_add_ok (x := Slice.len more) (y := 1#usize) (by simp; scalar_tac)
  have hk' : k.val = more.val.length + 1 := by simpa using hkv
  dsimp only
  rw [hk, bind_ok]
  unfold eval.query.machine.push_needs_loop
  refine spec_bind (push_needs_loop_spec hwe hwf hrep hq hm hW hroom hs (tup W (stack, k)) k.val
    ⟨stack, k, [], rfl, rfl, by simp, by simp [hk'], by simp, fun h => by omega⟩) ?_
  rintro _ ⟨trace,s, rfl, hp⟩
  show (ok (W, s) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  exact ⟨⟨k,hk',trace⟩,rfl, hp⟩

end Lemma.Link.QueryMust
