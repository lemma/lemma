module

public import Proofs.Query.RustLists2Small

/-! Part C8 of goal 5 (proof plan 2.5): the loops of `keyed_values` of `astep/lists.rs` that build,
for one choice of an instance per element, the key values (`loop1_loop0`), and for one choice of a
value per key place, the flat row (`loop1_loop1_loop0`).

The model is over ids (`Nat`), as the Rust has them: `pool` gives per choice its instance id
(`poolInst`) and its key places (`poolKeys`); `spans` per element the indices of its choices; an
instance pick `ip` chooses per element one entry of its span (`chosenOf`); `KV` is the vector of
values of each key place (`key_values_of`); a key pick `kp` chooses per key place one value
(`pickIds`), and `asm` lays out the row: per element its instance, then the chosen values of its
key places in order (`FKeyed.flat`). Picks are within their lengths (the odometer, `RustLists2Odo`),
so no index the model reads is out of range. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

/-! ## The model -/

/-- The entry `i` of each list, in order (the picks are within the lengths). -/
def pickIds (KL : List (List Nat)) (kp : List Nat) : List Nat :=
  List.zipWith (fun l i => l.getD i 0) KL kp

/-- The flat row of one choice: per element its instance and the values chosen for its key places,
each element taking the next `n` key places. -/
def asm : List Nat → List Nat → List (List Nat) → List Nat → List Nat
  | x :: xs, n :: ns, KL, kp => x :: pickIds (KL.take n) (kp.take n) ++ asm xs ns (KL.drop n) (kp.drop n)
  | _, _, _, _ => []

theorem asm_snoc : ∀ (xs ns : List Nat) (x n : Nat) (KL : List (List Nat)) (kp : List Nat),
    xs.length = ns.length →
    asm (xs ++ [x]) (ns ++ [n]) KL kp = asm xs ns KL kp ++
      (x :: pickIds ((KL.drop ns.sum).take n) ((kp.drop ns.sum).take n))
  | [], [], x, n, KL, kp, _ => by simp [asm]
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | x0 :: xs, n0 :: ns, x, n, KL, kp, h => by
    simp only [List.cons_append, asm, List.sum_cons, List.append_assoc]
    rw [asm_snoc xs ns x n (KL.drop n0) (kp.drop n0) (by simpa using h), List.drop_drop,
      List.drop_drop]

theorem pickIds_take_succ {KL : List (List Nat)} {kp : List Nat} {m : Nat} (hm : m < KL.length)
    (hm' : m < kp.length) :
    pickIds (KL.take (m + 1)) (kp.take (m + 1)) =
      pickIds (KL.take m) (kp.take m) ++ [KL[m].getD kp[m] 0] := by
  unfold pickIds
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hm,
    List.getElem?_eq_getElem hm']
  rw [List.zipWith_append (by simp; omega)]
  rfl

/-- The instance id of a choice. -/
def poolInst (pool : List eval.query.astep.lists.Choice) (c : Nat) : Nat :=
  ((pool.map (·.inst.val)).getD c 0)

/-- The number of key places of a choice. -/
def poolCount (pool : List eval.query.astep.lists.Choice) (c : Nat) : Nat :=
  ((pool.map (·.keys.val.length)).getD c 0)

/-- The key places of a choice. -/
def poolKeys (pool : List eval.query.astep.lists.Choice) (c : Nat) : List eval.outcome.Place :=
  ((pool.map (·.keys.val)).getD c [])

theorem poolInst_eq {pool : List eval.query.astep.lists.Choice} {c : Nat} (h : c < pool.length) :
    poolInst pool c = pool[c].inst.val := by
  simp [poolInst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem poolCount_eq {pool : List eval.query.astep.lists.Choice} {c : Nat} (h : c < pool.length) :
    poolCount pool c = pool[c].keys.val.length := by
  simp [poolCount, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem poolKeys_eq {pool : List eval.query.astep.lists.Choice} {c : Nat} (h : c < pool.length) :
    poolKeys pool c = pool[c].keys.val := by
  simp [poolKeys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem poolCount_keys (pool : List eval.query.astep.lists.Choice) (c : Nat) :
    poolCount pool c = (poolKeys pool c).length := by
  by_cases h : c < pool.length
  · rw [poolCount_eq h, poolKeys_eq h]
  · simp [poolCount, poolKeys, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]

/-! ## The flat row of one choice (`loop1_loop1_loop0`) -/

/-- The values of a vector of vectors of ids. -/
def idsOf (v : List (alloc.vec.Vec Usize)) : List (List Nat) := v.map fun x => x.val.map (·.val)

theorem idsOf_length (v : List (alloc.vec.Vec Usize)) : (idsOf v).length = v.length := by
  simp [idsOf]

/-- **The key values of one element** (lines 849 to 853). -/
theorem row_keys_loop_spec (pool : Slice eval.query.astep.lists.Choice)
    (chosen : alloc.vec.Vec Usize) (key_values : alloc.vec.Vec (alloc.vec.Vec Usize))
    (key_pick : alloc.vec.Vec Usize) (k : Usize) (hk : k.val < chosen.val.length)
    (hc : chosen.val[k.val].val < pool.val.length)
    (hlen : key_values.val.length = key_pick.val.length)
    (hval : ∀ a (h1 : a < key_values.val.length) (h2 : a < key_pick.val.length),
      key_pick.val[a].val < key_values.val[a].val.length)
    (vs : alloc.vec.Vec Usize) (at_key : Usize)
    (hroom : at_key.val + poolCount pool.val chosen.val[k.val].val ≤ key_values.val.length)
    (hvroom : vs.val.length + poolCount pool.val chosen.val[k.val].val < Usize.max) :
    eval.query.astep.lists.keyed_values_loop1_loop1_loop0_loop0 pool chosen key_values key_pick vs
      at_key k 0#usize ⦃ x =>
      x.1.val.map (·.val) = vs.val.map (·.val) ++
        pickIds (((idsOf key_values.val).drop at_key.val).take (poolCount pool.val chosen.val[k.val].val))
          (((key_pick.val.map (·.val)).drop at_key.val).take
            (poolCount pool.val chosen.val[k.val].val)) ∧
      x.2.val = at_key.val + poolCount pool.val chosen.val[k.val].val ⦄ := by
  unfold eval.query.astep.lists.keyed_values_loop1_loop1_loop0_loop0
  set c := chosen.val[k.val] with hcdef
  set N := poolCount pool.val c.val with hN
  have hNk : N = pool.val[c.val].keys.val.length := poolCount_eq hc
  set KL := idsOf key_values.val with hKL
  set KP := key_pick.val.map (·.val) with hKP
  have hKLl : KL.length = key_values.val.length := idsOf_length _
  have hKPl : KP.length = key_pick.val.length := by simp [hKP]
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec Usize × Usize × Usize => N - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ N ∧ x.2.1.val = at_key.val + x.2.2.val ∧
      x.1.val.map (·.val) = vs.val.map (·.val) ++
        pickIds ((KL.drop at_key.val).take x.2.2.val) ((KP.drop at_key.val).take x.2.2.val))
  · rintro ⟨u, a, m⟩ ⟨hm, ha, hu⟩
    simp only at hm ha hu ⊢
    unfold eval.query.astep.lists.keyed_values_loop1_loop1_loop0_loop0.body
    have hci := vec_index_ok chosen k c (List.getElem?_eq_getElem hk)
    have hpi := slice_index_ok pool c pool.val[c.val] (List.getElem?_eq_getElem hc)
    simp only [hci, hpi, bind_ok]
    by_cases hlt : m < alloc.vec.Vec.len pool.val[c.val].keys
    · have hlt' : m.val < N := by rw [hNk]; scalar_tac
      have hal : a.val < key_values.val.length := by omega
      have hap : a.val < key_pick.val.length := by omega
      simp only [hlt, ↓reduceIte]
      have hv := vec_index_ok key_values a _ (List.getElem?_eq_getElem hal)
      have hp := vec_index_ok key_pick a _ (List.getElem?_eq_getElem hap)
      have hvp := hval a.val hal hap
      have hx := vec_index_ok key_values.val[a.val] key_pick.val[a.val] _
        (List.getElem?_eq_getElem hvp)
      simp only [hv, hp, hx, bind_ok]
      have hul : u.val.length < Usize.max := by
        have := congrArg List.length hu
        simp only [List.length_map, List.length_append, pickIds, List.length_zipWith,
          List.length_take, List.length_drop] at this
        omega
      step as ⟨u1, hu1⟩
      step as ⟨a1, ha1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hu1, List.map_append, hu, hm1, List.append_assoc]
      congr 1
      have hmK : m.val < (KL.drop at_key.val).length := by simp; omega
      have hmP : m.val < (KP.drop at_key.val).length := by simp; omega
      rw [pickIds_take_succ hmK hmP]
      congr 2
      simp only [List.getElem_drop, hKL, hKP, idsOf, List.getElem_map, ← ha]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hvp]
      rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = N := by rw [hNk]; scalar_tac
      rw [hin] at hu ha
      exact ⟨hu, ha⟩
  · exact ⟨by simp, by simp, by simp [pickIds]⟩

/-- **The flat row of one choice** (lines 846 to 855): per element its instance and the values its
key places take in the key pick. -/
theorem row_loop_spec (pool : Slice eval.query.astep.lists.Choice) (n : Usize)
    (chosen : alloc.vec.Vec Usize) (key_values : alloc.vec.Vec (alloc.vec.Vec Usize))
    (key_pick : alloc.vec.Vec Usize) (hn : n.val = chosen.val.length)
    (hc : ∀ c ∈ chosen.val, c.val < pool.val.length)
    (hlen : key_values.val.length = key_pick.val.length)
    (htot : ((chosen.val.map (·.val)).map (poolCount pool.val)).sum = key_values.val.length)
    (hval : ∀ a (h1 : a < key_values.val.length) (h2 : a < key_pick.val.length),
      key_pick.val[a].val < key_values.val[a].val.length)
    (hroom : chosen.val.length + key_values.val.length < Usize.max) :
    eval.query.astep.lists.keyed_values_loop1_loop1_loop0 pool n chosen key_values key_pick
      (alloc.vec.Vec.new Usize) 0#usize 0#usize ⦃ vs =>
      vs.val.map (·.val) = asm ((chosen.val.map (·.val)).map (poolInst pool.val))
        ((chosen.val.map (·.val)).map (poolCount pool.val)) (idsOf key_values.val)
        (key_pick.val.map (·.val)) ⦄ := by
  unfold eval.query.astep.lists.keyed_values_loop1_loop1_loop0
  set cs := chosen.val.map (·.val) with hcs
  set KL := idsOf key_values.val with hKL
  set KP := key_pick.val.map (·.val) with hKP
  have hcsl : cs.length = chosen.val.length := by simp [hcs]
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec Usize × Usize × Usize => n.val - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ n.val ∧ x.2.1.val = ((cs.take x.2.2.val).map (poolCount pool.val)).sum ∧
      x.1.val.length = x.2.2.val + x.2.1.val ∧
      x.1.val.map (·.val) = asm ((cs.take x.2.2.val).map (poolInst pool.val))
        ((cs.take x.2.2.val).map (poolCount pool.val)) KL KP)
  · rintro ⟨u, a, k⟩ ⟨hk, ha, hul, hu⟩
    simp only at hk ha hul hu ⊢
    unfold eval.query.astep.lists.keyed_values_loop1_loop1_loop0.body
    by_cases hlt : k < n
    · have hlt' : k.val < chosen.val.length := by scalar_tac
      have hck := hc _ (List.getElem_mem hlt')
      have hci := vec_index_ok chosen k _ (List.getElem?_eq_getElem hlt')
      have hpi := slice_index_ok pool chosen.val[k.val] _ (List.getElem?_eq_getElem hck)
      have hcsk : cs[k.val]'(by omega) = chosen.val[k.val].val := by simp [hcs]
      have hsum : ((cs.take (k.val + 1)).map (poolCount pool.val)).sum =
          a.val + poolCount pool.val chosen.val[k.val].val := by
        rw [take_succ_of (List.getElem?_eq_getElem (by omega : k.val < cs.length)), List.map_append,
          List.sum_append, ha, hcsk]
        simp
      have htk : ((cs.take (k.val + 1)).map (poolCount pool.val)).sum ≤ key_values.val.length := by
        rw [← htot]
        have := List.sum_take_add_sum_drop ((cs.map (poolCount pool.val))) (k.val + 1)
        rw [List.map_take]
        omega
      have hKLl : KL.length = key_values.val.length := idsOf_length _
      have hKPl : KP.length = key_pick.val.length := by simp [hKP]
      set cnt := poolCount pool.val chosen.val[k.val].val with hcnt
      simp only [hlt, ↓reduceIte, hci, hpi, bind_ok]
      have hul' : u.val.length < Usize.max := by omega
      step as ⟨u1, hu1⟩
      step with row_keys_loop_spec pool chosen key_values key_pick k hlt' hck hlen hval u1 a
        (by omega) (by rw [hu1]; simp; omega) as ⟨x2, a2, hu2, ha2⟩
      step as ⟨k1, hk1⟩
      have hpl : (pickIds ((KL.drop a.val).take cnt) ((KP.drop a.val).take cnt)).length = cnt := by
        simp only [pickIds, List.length_zipWith, List.length_take, List.length_drop]
        omega
      have hinst : (pool.val[chosen.val[k.val].val]'hck).inst.val = poolInst pool.val cs[k.val] := by
        rw [hcsk, poolInst_eq hck]
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [hk1, hsum, ha2]
      · have := congrArg List.length hu2
        rw [List.length_map, List.length_append, List.length_map, hpl, hu1] at this
        rw [this, hk1, ha2]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [hu2, hu1, hk1, take_succ_of (List.getElem?_eq_getElem (by omega : k.val < cs.length))]
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [asm_snoc _ _ _ _ _ _ (by simp), ← hu, ← ha, hinst]
        simp only [List.append_assoc, List.cons_append, List.nil_append, hKL, hKP, hcsk]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : cs.length ≤ k.val := by scalar_tac
      rw [List.take_of_length_le hin] at hu
      exact hu
  · exact ⟨by simp, by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new, asm]⟩

/-! ## The key values of one instance pick (`loop1_loop0`) -/

/-- The `At` that the loops of `keyed_values` rebuild from its fields. -/
def mkAt (p : ir.program.Program) (a : ir.annotations.Annotations) (t : eval.context.Tables)
    (r : eval.request.Request) (p1 : ir.program.Program) (a1 : ir.annotations.Annotations)
    (t1 : eval.context.Tables) (r1 : eval.request.Request) (rr : eval.query.astep.ReadReps)
    (i : Usize) (p2 p3 : eval.outcome.Place) : eval.query.astep.lists.At :=
  { ctx := { program := p, annotations := a, tables := t, request := r }
    look := { ctx := { program := p1, annotations := a1, tables := t1, request := r1 }
              reps := rr
              limit := i }
    place := p2
    rho := p3 }

/-- The choice of each element in an instance pick: the entry of its span. -/
def chosenOf (S : List (List Nat)) (ip : List Nat) : List Nat :=
  List.zipWith (fun s i => s.getD i 0) S ip

/-- **The key values of one choice** (lines 832 to 837): the vector of values of each of its key
places, and their lengths. -/
theorem choice_keys_loop_spec (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (p1 : ir.program.Program)
    (a1 : ir.annotations.Annotations) (t1 : eval.context.Tables) (r1 : eval.request.Request)
    (rr : eval.query.astep.ReadReps) (i : Usize) (p2 p3 : eval.outcome.Place)
    (pool : Slice eval.query.astep.lists.Choice) (c : Usize) (hc : c.val < pool.val.length)
    (KVv : eval.outcome.Place → alloc.vec.Vec Usize)
    (hKV : ∀ q ∈ pool.val[c.val].keys.val, eval.query.astep.lists.key_values_of (mkAt p a t r p1 a1 t1 r1 rr i p2 p3) q = ok (KVv q))
    (kv : alloc.vec.Vec (alloc.vec.Vec Usize)) (kl : alloc.vec.Vec Usize)
    (hkl : kl.val.length = kv.val.length)
    (hroom : kv.val.length + pool.val[c.val].keys.val.length < Usize.max) :
    eval.query.astep.lists.keyed_values_loop1_loop0_loop0 p a t r p1 a1 t1 r1 rr i p2 p3 pool kv kl
      c 0#usize ⦃ x =>
      x.1.val = kv.val ++ pool.val[c.val].keys.val.map KVv ∧
      x.2.val.map (·.val) = kl.val.map (·.val) ++
        (pool.val[c.val].keys.val.map KVv).map (fun v => v.val.length) ⦄ := by
  unfold eval.query.astep.lists.keyed_values_loop1_loop0_loop0
  set ks := pool.val[c.val].keys.val with hks
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Usize × Usize =>
      ks.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ ks.length ∧
      x.1.val = kv.val ++ (ks.take x.2.2.val).map KVv ∧
      x.2.1.val.map (·.val) = kl.val.map (·.val) ++
        ((ks.take x.2.2.val).map KVv).map (fun v => v.val.length))
  · rintro ⟨u, l, m⟩ ⟨hm, hu, hl⟩
    simp only at hm hu hl ⊢
    unfold eval.query.astep.lists.keyed_values_loop1_loop0_loop0.body
    have hpi := slice_index_ok pool c pool.val[c.val] (List.getElem?_eq_getElem hc)
    simp only [hpi, bind_ok]
    by_cases hlt : m < alloc.vec.Vec.len pool.val[c.val].keys
    · have hlt' : m.val < ks.length := by scalar_tac
      have hk := hKV _ (List.getElem_mem hlt')
      simp only [mkAt] at hk
      simp only [hlt, ↓reduceIte, vec_index_ok _ m _ (List.getElem?_eq_getElem hlt'), bind_ok, hk]
      have hul : u.val.length = kv.val.length + m.val := by rw [hu]; simp; omega
      have hll : l.val.length = kv.val.length + m.val := by
        have := congrArg List.length hl
        simp only [List.length_map, List.length_append, List.length_take] at this
        omega
      step as ⟨l1, hl1⟩
      step as ⟨u1, hu1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hu1, hu, hm1, take_succ_of (List.getElem?_eq_getElem hlt')]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      · rw [hl1, List.map_append, hl, hm1, take_succ_of (List.getElem?_eq_getElem hlt')]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : ks.length ≤ m.val := by scalar_tac
      rw [List.take_of_length_le hin] at hu hl
      exact ⟨hu, hl⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- **The choices and key values of one instance pick** (lines 828 to 839). -/
theorem chosen_loop_spec (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (p1 : ir.program.Program)
    (a1 : ir.annotations.Annotations) (t1 : eval.context.Tables) (r1 : eval.request.Request)
    (rr : eval.query.astep.ReadReps) (i : Usize) (p2 p3 : eval.outcome.Place)
    (pool : Slice eval.query.astep.lists.Choice) (spans : Slice (alloc.vec.Vec Usize)) (n : Usize)
    (hn : n.val = spans.val.length) (inst_pick : alloc.vec.Vec Usize)
    (hip : List.Forall₂ (fun (x : Usize) (s : alloc.vec.Vec Usize) => x.val < s.val.length)
      inst_pick.val spans.val)
    (hsp : ∀ s ∈ spans.val, ∀ c ∈ s.val, c.val < pool.val.length)
    (KVv : eval.outcome.Place → alloc.vec.Vec Usize)
    (hKV : ∀ s ∈ spans.val, ∀ c ∈ s.val, ∀ (hc : c.val < pool.val.length),
      ∀ q ∈ pool.val[c.val].keys.val, eval.query.astep.lists.key_values_of (mkAt p a t r p1 a1 t1 r1 rr i p2 p3) q = ok (KVv q))
    (hroom : ((chosenOf (idsOf spans.val) (inst_pick.val.map (·.val))).map
      (poolCount pool.val)).sum < Usize.max) :
    eval.query.astep.lists.keyed_values_loop1_loop0 p a t r p1 a1 t1 r1 rr i p2 p3 pool spans n
      inst_pick (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new (alloc.vec.Vec Usize))
      (alloc.vec.Vec.new Usize) 0#usize ⦃ x =>
      x.1.val.map (·.val) = chosenOf (idsOf spans.val) (inst_pick.val.map (·.val)) ∧
      x.2.1.val = (chosenOf (idsOf spans.val) (inst_pick.val.map (·.val))).flatMap
        (fun c => (poolKeys pool.val c).map KVv) ∧
      x.2.2.val.map (·.val) = ((chosenOf (idsOf spans.val) (inst_pick.val.map (·.val))).flatMap
        (fun c => (poolKeys pool.val c).map KVv)).map (fun v => v.val.length) ⦄ := by
  unfold eval.query.astep.lists.keyed_values_loop1_loop0
  set S := idsOf spans.val with hS
  set ip := inst_pick.val.map (·.val) with hip'
  set cs := chosenOf S ip with hcs
  set F : Nat → List (alloc.vec.Vec Usize) := fun c => (poolKeys pool.val c).map KVv with hF
  have hlen := hip.length_eq
  have hcsl : cs.length = spans.val.length := by
    simp [hcs, chosenOf, hS, idsOf, hip', hlen]
  have hcsk : ∀ k (hk : k < spans.val.length), ∃ (h1 : k < inst_pick.val.length)
      (h2 : inst_pick.val[k].val < spans.val[k].val.length),
      cs[k]'(by omega) = (spans.val[k].val[inst_pick.val[k].val]'h2).val := by
    intro k hk
    have h1 : k < inst_pick.val.length := by omega
    have h2 : inst_pick.val[k].val < spans.val[k].val.length := List.Forall₂.get hip h1 hk
    refine ⟨h1, h2, ?_⟩
    simp only [hcs, chosenOf, hS, idsOf, hip', List.getElem_zipWith, List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem h2]
    rfl
  have hFl : ∀ c, (F c).length = poolCount pool.val c := by
    intro c; simp [hF, poolCount_keys]
  have hsumF : ∀ l : List Nat, (l.flatMap F).length = (l.map (poolCount pool.val)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp [List.flatMap_cons, hFl, ih]
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      alloc.vec.Vec Usize × Usize => n.val - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ n.val ∧ x.1.val.map (·.val) = cs.take x.2.2.2.val ∧
      x.2.1.val = (cs.take x.2.2.2.val).flatMap F ∧
      x.2.2.1.val.map (·.val) = ((cs.take x.2.2.2.val).flatMap F).map (fun v => v.val.length))
  · rintro ⟨ch, kv, kl, k⟩ ⟨hk, hch, hkv, hkl⟩
    simp only at hk hch hkv hkl ⊢
    unfold eval.query.astep.lists.keyed_values_loop1_loop0.body
    by_cases hlt : k < n
    · have hlt' : k.val < spans.val.length := by scalar_tac
      obtain ⟨h1, h2, hck⟩ := hcsk k.val hlt'
      have hcmem : spans.val[k.val].val[inst_pick.val[k.val].val] ∈ spans.val[k.val].val :=
        List.getElem_mem h2
      have hcp := hsp _ (List.getElem_mem hlt') _ hcmem
      simp only [hlt, ↓reduceIte, slice_index_ok spans k _ (List.getElem?_eq_getElem hlt'), bind_ok,
        vec_index_ok inst_pick k _ (List.getElem?_eq_getElem h1),
        vec_index_ok spans.val[k.val] inst_pick.val[k.val] _ (List.getElem?_eq_getElem h2)]
      have hchl : ch.val.length = k.val := by
        have := congrArg List.length hch
        simp only [List.length_map, List.length_take] at this
        omega
      have hkvl : kv.val.length = ((cs.take k.val).map (poolCount pool.val)).sum := by
        rw [hkv, hsumF]
      have hkll : kl.val.length = kv.val.length := by
        have := congrArg List.length hkl
        simp only [List.length_map] at this
        rw [this, hkv]
      have hsum1 : ((cs.take (k.val + 1)).map (poolCount pool.val)).sum =
          ((cs.take k.val).map (poolCount pool.val)).sum +
            poolCount pool.val (spans.val[k.val].val[inst_pick.val[k.val].val]).val := by
        rw [take_succ_of (List.getElem?_eq_getElem (by omega : k.val < cs.length)), List.map_append,
          List.sum_append, hck]
        simp
      have hle : ((cs.take (k.val + 1)).map (poolCount pool.val)).sum ≤
          (cs.map (poolCount pool.val)).sum := by
        have := List.sum_take_add_sum_drop ((cs.map (poolCount pool.val))) (k.val + 1)
        rw [List.map_take]
        omega
      step as ⟨ch1, hch1⟩
      step with choice_keys_loop_spec p a t r p1 a1 t1 r1 rr i p2 p3 pool _ hcp KVv
        (fun q hq => hKV _ (List.getElem_mem hlt') _ hcmem hcp q hq) kv kl hkll
        (by rw [poolCount_eq hcp] at hsum1; omega) as ⟨kv1, kl1, hkv1, hkl1⟩
      step as ⟨k1, hk1⟩
      have hFc : F (spans.val[k.val].val[inst_pick.val[k.val].val]).val =
          (pool.val[(spans.val[k.val].val[inst_pick.val[k.val].val]).val].keys.val).map KVv := by
        simp [hF, poolKeys_eq hcp]
      have htake : cs.take (k.val + 1) = cs.take k.val ++
          [(spans.val[k.val].val[inst_pick.val[k.val].val]).val] := by
        rw [take_succ_of (List.getElem?_eq_getElem (by omega : k.val < cs.length)), hck]
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [hch1, hk1, htake, List.map_append, hch]
        simp
      · rw [hkv1, hk1, htake, List.flatMap_append, hkv]
        simp [hFc]
      · rw [hkl1, hk1, htake, List.flatMap_append, hkl]
        simp [hFc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hkn : n.val ≤ k.val := by scalar_tac
      have hin : cs.length ≤ k.val := by omega
      rw [List.take_of_length_le hin] at hch hkv hkl
      exact ⟨hch, hkv, hkl⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new]⟩

end Lemma.Link.QueryLists
