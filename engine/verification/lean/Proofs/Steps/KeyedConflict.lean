module
public import Proofs.Steps.KeyedGroups
public import Proofs.CommonRust
public import Proofs.Steps.GroupStorage

/-! The first two loops of `conflict_rows` of `engine/src/core/eval/keyed.rs`: the rows whose parts all
match some scalar are kept, and the places that are a range in some kept key of a length are marked
(`kd_keep_spec`); the kept rows are grouped by their values at the places that are no range places
(`kd_groups_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec

namespace Lemma.Proofs

open Lemma.Ir

/-! ## The kept rows and the marked places -/

/-- The row `m` is kept: each part of its key matches some scalar. -/
def KdKept (rl : List (Instance × List Value)) (m : Nat) : Prop :=
  m < rl.length ∧ ∀ v ∈ kdKeyOf rl m, kdShapeOf v ≠ .never

open Classical in
/-- The test of `KdKept`. -/
noncomputable def kdKeptB (rl : List (Instance × List Value)) (m : Nat) : Bool :=
  decide (KdKept rl m)

/-- A shape is that of a range. -/
def kdIsSpan : KdShape → Bool
  | .span _ _ => true
  | _ => false

/-- The marks of the kept rows below `i`: a marked place is within the key, and every
place where a kept row below `i` has a range is marked. -/
def KdMarksOk (rl : List (Instance × List Value)) (marks : eval.table.KeyTable) (i : Nat) :
    Prop :=
  (∀ a b c, keyGet marks a b c ≠ none → b < a ∧ c = 0) ∧
  ∀ m < i, KdKept rl m → ∀ (k : Nat) (hk : k < (kdKeyOf rl m).length),
    kdIsSpan (kdShapeOf (kdKeyOf rl m)[k]) = true → kdMarked marks (kdKeyOf rl m).length k = true

open Merge Lemma.Ir.Execution

variable {M : Type} {host : KeyHost M} {prior : List Event} {state : M} {limit : Nat}

theorem kd_matches_some_spec (heap : eval.heap.Heap) (part : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap part.val v) (here : Active host.sort limit prior state) :
    eval.keyed.matches_some host.sort.limbs heap part state ⦃ r =>
      host.Post limit prior (fun b => b = true ↔ kdShapeOf v ≠ .never) r ⦄ := by
  obtain ⟨s,_,call,hs⟩ := kd_shape_of_checked heap part v nodes hv
  obtain ⟨⟨r,t⟩,get,post⟩ := spec_imp_exists (KeyHost.comparison (c := host) here call)
  change eval.keyed.try_shape_of host.sort.limbs heap part state = _ at get
  simp only [eval.keyed.matches_some,get,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KeyHost.Post] using post
  | Ok shape =>
  obtain ⟨ready,rfl⟩ := post
  cases shape with
  | Point a k =>
    obtain ⟨-, t, ht, -⟩ := hs
    simp [KeyHost.Post,ready,ht]
  | Span lo hi k =>
    obtain ⟨-, -, l, h, -, -, -, ht, -⟩ := hs
    simp [KeyHost.Post,ready,ht]
  | Never => simp only [KdShapeRep] at hs; simp [KeyHost.Post,ready,hs]

theorem kd_all_match_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv) (here : Active host.sort limit prior state) :
    eval.keyed.all_match host.sort.limbs heap key state ⦃ r =>
      host.Post limit prior (fun b => b = true ↔ ∀ v ∈ kv, kdShapeOf v ≠ .never) r ⦄ := by
  have hlen : kv.length = key.val.length := by simpa using hk.length_eq.symm
  unfold eval.keyed.all_match eval.keyed.all_match_loop
  apply loop.spec_decr_nat (measure := fun (s : M × Usize) => key.val.length - s.2.val)
    (inv := fun s => Active host.sort limit prior s.1 ∧ s.2.val ≤ key.val.length ∧
      ∀ (j : Nat) (hj : j < kv.length), j < s.2.val → kdShapeOf kv[j] ≠ .never)
  · rintro ⟨current,k⟩ ⟨active,hk1,hall⟩
    simp only at active hk1 hall ⊢
    unfold eval.keyed.all_match_loop.body
    by_cases done : k ≥ Slice.len key
    · have hge : key.val.length ≤ k.val := by scalar_tac
      simp only [done,↓reduceIte,spec_ok]
      refine ⟨active,?_⟩
      refine iff_of_true rfl ?_
      intro v hv
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
      exact hall j hj (by omega)
    simp only [done,↓reduceIte]
    have hlt' : k.val < key.val.length := by scalar_tac
    step as ⟨x, hx⟩
    have hxr : ValueRep nodes heap x.val kv[k.val] := by
      obtain ⟨_, h⟩ := kd_forall₂_getElem hk (j := k.val) (by simpa using hlt')
      simpa [hx] using h
    obtain ⟨⟨res,t⟩,test,post⟩ := spec_imp_exists
      (kd_matches_some_spec (host := host) heap x kv[k.val] nodes hxr active)
    rw [test]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases res with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,KeyHost.Post] using post
    | Ok b =>
    obtain ⟨ready,hb⟩ := post
    simp only [bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      refine ⟨ready,?_⟩
      exact ⟨fun h => False.elim (Bool.false_ne_true h),fun h => hb.mpr (h _ (List.getElem_mem _))⟩
    | true =>
      simp only [↓reduceIte]
      step as ⟨k1,hk1'⟩
      refine ⟨ready,by omega,?_,by omega⟩
      intro j hj hjk
      by_cases hjk' : j < k.val
      · exact hall j hj hjk'
      · have : j = k.val := by omega
        subst this
        exact hb.mp rfl
  · exact ⟨here,by simp⟩

/-- After `KeyTable::insert`, a key has a value when it had one or is the inserted key, and the
table has at most one more entry. -/
theorem kd_inserted_props {t : eval.table.KeyTable} {key : Usize × Usize × Usize} {value : Usize}
    {p : Bool × eval.table.KeyTable} (h : Inserted t key value p) :
    p.2.entries.val.length ≤ t.entries.val.length + 1 ∧
    ∀ a b c, (keyGet p.2 a b c ≠ none ↔
      (keyGet t a b c ≠ none ∨ (key.1.val = a ∧ key.2.1.val = b ∧ key.2.2.val = c))) := by
  refine ⟨?_, fun a b c => ?_⟩
  · obtain ⟨added, t'⟩ := p
    rcases h with ⟨-, -, he⟩ | ⟨-, -, ht⟩
    · simp [he]
    · simp [ht]
  · rw [keyGet_inserted h]
    by_cases hk : key.1.val = a ∧ key.2.1.val = b ∧ key.2.2.val = c
    · simp only [hk, and_self, ↓reduceIte, ne_eq, or_true, iff_true]
      cases keyGet t a b c <;> simp
    · simp only [hk, ↓reduceIte, Option.or_none, or_false]

/-- The marks of one kept key: its places that are a range, including every dimension. -/
theorem kd_mark_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (marks : eval.table.KeyTable) (hw : WfKeyTable marks)
    (hroom : marks.entries.val.length + kv.length + 1 ≤ Usize.max)
    (hsl : marks.slots.val.length ≤ max 16 (4 * marks.entries.val.length))
    (kept : ∀ v ∈ kv, kdShapeOf v ≠ .never)
    (few : marks.entries.val.length + kv.length ≤ limit) (here : Active host.sort limit prior state) :
    eval.keyed.mark_ranges host.buffer heap key marks state ⦃ r =>
      host.Post limit prior (fun m =>
      WfKeyTable m ∧ m.entries.val.length ≤ marks.entries.val.length + kv.length ∧
      m.slots.val.length ≤ max 16 (4 * m.entries.val.length) ∧
      (∀ a b c, keyGet m a b c ≠ none ↔
        (keyGet marks a b c ≠ none ∨ (a = kv.length ∧ b < kv.length ∧ c = 0 ∧
          ∃ (hb : b < kv.length), kdIsSpan (kdShapeOf kv[b]) = true)))) r ⦄ := by
  have hlen : kv.length = key.val.length := by simpa using hk.length_eq.symm
  unfold eval.keyed.mark_ranges eval.keyed.mark_ranges_loop
  apply loop.spec_decr_nat
    (measure := fun (s : eval.table.KeyTable × M × Usize) => key.val.length - s.2.2.val)
    (inv := fun s => Active host.sort limit prior s.2.1 ∧ s.2.2.val ≤ key.val.length ∧ WfKeyTable s.1 ∧
      s.1.entries.val.length ≤ marks.entries.val.length + s.2.2.val ∧
      s.1.slots.val.length ≤ max 16 (4 * s.1.entries.val.length) ∧
      (∀ a b c, keyGet s.1 a b c ≠ none ↔
        (keyGet marks a b c ≠ none ∨ (a = kv.length ∧ b < kv.length ∧ c = 0 ∧ b < s.2.2.val ∧
          ∃ (hb : b < kv.length), kdIsSpan (kdShapeOf kv[b]) = true))))
  · rintro ⟨m1,current,k⟩ ⟨active,hk1, hw1, hn1, hs1, hg1⟩
    simp only at active hk1 hw1 hn1 hs1 hg1 ⊢
    unfold eval.keyed.mark_ranges_loop.body
    by_cases hlt : ¬ k ≥ Slice.len key
    · have hlt' : k.val < key.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hxr : ValueRep nodes heap x.val kv[k.val] := by
        obtain ⟨_, h⟩ := kd_forall₂_getElem hk (j := k.val) (by simpa using hlt')
        simpa [hx] using h
      step with kd_kept_spec heap x kv[k.val] nodes hxr (kept _ (List.getElem_mem _)) as ⟨sh, hsh⟩
      -- the keys marked so far, up to the place after `k`, when `k` is no range
      have hkeep : kdIsSpan (kdShapeOf kv[k.val]) = false → ∀ a b c, (keyGet m1 a b c ≠ none ↔
          (keyGet marks a b c ≠ none ∨ (a = kv.length ∧ b < kv.length ∧ c = 0 ∧
            b < k.val + 1 ∧ ∃ (hb : b < kv.length), kdIsSpan (kdShapeOf kv[b]) = true))) := by
        intro hns a b c
        rw [hg1 a b c]
        constructor
        · rintro (h | ⟨h1, h2, h3, h4, h5⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, h3, by omega, h5⟩
        · rintro (h | ⟨h1, h2, h3, h4, hb, h5⟩)
          · exact Or.inl h
          · refine Or.inr ⟨h1, h2, h3, ?_, hb, h5⟩
            by_contra hbk
            have : b = k.val := by omega
            subst this
            rw [hns] at h5; cases h5
      cases sh with
      | Point a t =>
        obtain ⟨-, s0, hs0, -⟩ := hsh
        step as ⟨k1, hk1'⟩
        have hns : kdIsSpan (kdShapeOf kv[k.val]) = false := by rw [hs0]; rfl
        refine ⟨active,by omega, hw1, by omega, hs1, ?_, by omega⟩
        intro a b c; rw [hk1']; exact hkeep hns a b c
      | Never =>
        simp only [KdShapeRep] at hsh
        step as ⟨k1, hk1'⟩
        have hns : kdIsSpan (kdShapeOf kv[k.val]) = false := by rw [hsh]; rfl
        refine ⟨active,by omega, hw1, by omega, hs1, ?_, by omega⟩
        intro a b c; rw [hk1']; exact hkeep hns a b c
      | Span lo hi t =>
        obtain ⟨x0, y0, l, h, hv, -, -, hs0, -⟩ := hsh
        have hsp : kdIsSpan (kdShapeOf kv[k.val]) = true := by rw [hs0]; rfl
        obtain ⟨q,ins,hins,hw2,hsa⟩ := spec_imp_exists (Lemma.Bytes.insert_slots_spec m1 (Slice.len key, k, 0#usize) 0#usize hw1
          (fun _ => by omega))
        have hs2 := Lemma.Bytes.Inserted.slots_le hins hsa hs1
        obtain ⟨hn2, hg2⟩ := kd_inserted_props hins
        obtain ⟨added, m2⟩ := q
        simp only at hn2 hg2 hw2 hs2 ⊢
        obtain ⟨next,⟨call,ready⟩ | ⟨reason,call,stop⟩⟩ :=
          host.mark active (by omega) ins
        case inr =>
          simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,KeyHost.Post]
          exact stop
        simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨k1, hk1'⟩
        refine ⟨ready,by omega, hw2, by omega, hs2, ?_, by omega⟩
        intro a b c
        rw [hg2 a b c, hg1 a b c, hk1']
        simp only [Slice.len_val]
        constructor
        · rintro ((h | ⟨h1, h2, h3, h4, h5⟩) | ⟨h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, h3, by omega, h5⟩
          · have ha : a = kv.length := by rw [← h1, hlen]
            have hc : c = 0 := by rw [← h3]; rfl
            subst h2
            exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega, hsp⟩
        · rintro (h | ⟨h1, h2, h3, h4, hb, h5⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hbk : b < k.val
            · exact Or.inl (Or.inr ⟨h1, h2, h3, hbk, hb, h5⟩)
            · refine Or.inr ⟨?_, ?_, ?_⟩
              · rw [h1, hlen]
              · omega
              · rw [h3]; rfl
    · have hge : ¬ k.val < key.val.length := by scalar_tac
      simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have hke : k.val = key.val.length := by omega
      refine ⟨active, hw1, by omega, hs1, fun a b c => ?_⟩
      rw [hg1 a b c]
      constructor
      · rintro (h | ⟨h1, h2, h3, -, h5⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, h5⟩
      · rintro (h | ⟨h1, h2, h3, h5⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, by omega, h5⟩
  · refine ⟨here,by simp, hw, ?_, hsl, fun a b c => ?_⟩
    · simp
    · simp

/-- All range marks contributed before row `i` are bounded by the
number of components of the preceding rows. The instance id of the
current row leaves room for the checked table insertion. -/
theorem kd_mark_budget (rl : List (Instance × List Value)) (i : Nat) (hi : i < rl.length) :
    ((rl.take i).flatMap (·.2)).length + (kdKeyOf rl i).length + 1 ≤
      (rl.map fun r => r.2.length + 1).sum ∧
    ((rl.take (i + 1)).flatMap (·.2)).length =
      ((rl.take i).flatMap (·.2)).length + (kdKeyOf rl i).length := by
  induction rl generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => simp [kdKeyOf]
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [kdKeyOf, List.getElem?_cons_succ, List.take_succ_cons, List.flatMap_cons,
        List.length_append, List.map_cons, List.sum_cons] at h ⊢
      omega

/-- The first loop of `conflict_rows`: the kept rows, in order, and their marks. -/
theorem kd_keep_loop (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length)
    (hroom : rows.val.length + 1 ≤ Usize.max) (marks : eval.table.KeyTable)
    (hm0 : marks.entries.val = []) (hw0 : WfKeyTable marks) (hs0 : marks.slots.val.length = 16)
    (here : Active host.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.kept_rows_loop host.buffer host.sort.limbs heap rows vs state
      (alloc.vec.Vec.new Usize) marks 0#usize ⦃ result =>
      host.Post (max rows.val.length vs.val.length) prior (fun r =>
      r.1.val.map (·.val) = (List.range rows.val.length).filter (kdKeptB rl) ∧
      WfKeyTable r.2 ∧ KdMarksOk rl r.2 rows.val.length ∧
      r.2.slots.val.length ≤ max 16 (4 * r.2.entries.val.length)) result ⦄ := by
  have hn := kd_rowsRep_length hrows
  unfold eval.keyed.kept_rows_loop
  apply loop.spec_decr_nat
    (measure := fun (s : M × alloc.vec.Vec Usize × eval.table.KeyTable × Usize) =>
      rows.val.length - s.2.2.2.val)
    (inv := fun s => Active host.sort (max rows.val.length vs.val.length) prior s.1 ∧ s.2.2.2.val ≤ rows.val.length ∧
      s.2.1.val.map (·.val) = (List.range s.2.2.2.val).filter (kdKeptB rl) ∧
      WfKeyTable s.2.2.1 ∧ s.2.2.1.entries.val.length ≤ ((rl.take s.2.2.2.val).flatMap (·.2)).length ∧ KdMarksOk rl s.2.2.1 s.2.2.2.val ∧
      s.2.2.1.slots.val.length ≤ max 16 (4 * s.2.2.1.entries.val.length))
  · rintro ⟨current,kept, mk, i⟩ ⟨active,hi, hkept, hw, hne, hok, hsl⟩
    simp only at active hi hkept hw hne hok hsl ⊢
    unfold eval.keyed.kept_rows_loop.body
    by_cases hlt : ¬ i ≥ Slice.len rows
    · have hlt' : i.val < rows.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨r, hr⟩
      rw [hr]
      step with kd_key_of_rep rows vs rl hrows i.val hlt' as ⟨key, hkey⟩
      have ⟨budget,total⟩ := kd_mark_budget rl i.val (by omega)
      have width := Slice.length_ineq vs
      obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
        (kd_all_match_spec (host := host) heap key (kdKeyOf rl i.val) hkey active)
      rw [call]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,KeyHost.Post] using post
      | Ok ok1 =>
      obtain ⟨there,hok1⟩ := post
      simp only [bind_ok]
      have hkb : kdKeptB rl i.val = ok1 := by
        unfold kdKeptB KdKept
        cases ok1 <;> simp_all
      have hrange : List.range (i.val + 1) = List.range i.val ++ [i.val] := List.range_succ
      have hkl : kept.val.length ≤ i.val := by
        have := congrArg List.length hkept
        simp only [List.length_map] at this
        rw [this]
        exact (List.length_filter_le _ _).trans (by simp)
      by_cases hb : ok1 = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨kept1,push,hkept1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec kept i (by omega))
        obtain ⟨u,⟨write,stored⟩ | ⟨reason,write,stop⟩⟩ :=
          host.store there (by omega) (by omega) push
        case inr =>
          simp [write,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,KeyHost.Post]
          exact stop
        simp only [write,uncurry,bind_ok]
        obtain ⟨⟨res,w⟩,mark,post⟩ := spec_imp_exists (kd_mark_spec (host := host)
          heap key (kdKeyOf rl i.val) hkey mk hw (by omega) hsl (hok1.mp hb)
          (by omega) stored)
        rw [mark]
        simp only [uncurry,bind_ok]
        cases res with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,KeyHost.Post] using post
        | Ok mk1 =>
        obtain ⟨ready,hw1,hn1,hsl1,hg1⟩ := post
        simp only [bind_ok]
        step as ⟨i2, hi2⟩
        refine ⟨ready,by omega, ?_, hw1, by rw [hi2, total]; omega, ?_, hsl1, by omega⟩
        · rw [hi2, hrange, List.filter_append, hkept1, List.map_append, hkept]
          simp [hkb, hb]
        · rw [hi2]
          refine ⟨fun a b c h => ?_, fun m hm hkm k hk hsp => ?_⟩
          · rcases (hg1 a b c).mp h with h | ⟨h1, h2, h3, -⟩
            · exact hok.1 a b c h
            · exact ⟨by omega, h3⟩
          · unfold kdMarked
            rw [Option.isSome_iff_ne_none, hg1]
            by_cases hmi : m < i.val
            · left
              have := hok.2 m hmi hkm k hk hsp
              unfold kdMarked at this
              rwa [Option.isSome_iff_ne_none] at this
            · have hmi' : m = i.val := by omega
              subst hmi'
              right
              exact ⟨rfl, hk, rfl, hk, hsp⟩
      · have hb' : ok1 = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        step as ⟨i2, hi2⟩
        refine ⟨there,by omega, ?_, hw, by rw [hi2, total]; omega, ?_, hsl, by omega⟩
        · rw [hi2, hrange, List.filter_append, hkept]
          simp [hkb, hb']
        · rw [hi2]
          refine ⟨hok.1, fun m hm hkm k hk hsp => ?_⟩
          by_cases hmi : m < i.val
          · exact hok.2 m hmi hkm k hk hsp
          · have hmi' : m = i.val := by omega
            subst hmi'
            have : kdKeptB rl i.val = true := by simp [kdKeptB, hkm]
            rw [hkb, hb'] at this
            cases this
    · have hge : ¬ i.val < rows.val.length := by scalar_tac
      simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have hie : i.val = rows.val.length := by omega
      refine ⟨active,?_⟩
      rw [← hie]
      exact ⟨hkept, hw, hok, hsl⟩
  · refine ⟨here,by simp, by simp [alloc.vec.Vec.new], hw0, by simp [hm0], ?_, by rw [hs0, hm0]; simp⟩
    refine ⟨fun a b c h => ?_, fun m hm => absurd hm (by simp)⟩
    exfalso; apply h
    simp [keyGet, hm0]

theorem kd_keep_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length)
    (hroom : rows.val.length + 1 ≤ Usize.max) (here : Active host.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.kept_rows host.buffer host.sort.limbs heap rows vs state ⦃ result =>
      host.Post (max rows.val.length vs.val.length) prior (fun r =>
      r.1.val.map (·.val) = (List.range rows.val.length).filter (kdKeptB rl) ∧
      WfKeyTable r.2 ∧ KdMarksOk rl r.2 rows.val.length ∧
      r.2.slots.val.length ≤ max 16 (4 * r.2.entries.val.length)) result ⦄ := by
  obtain ⟨marks,get,hm0,hw0,hs0⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  unfold eval.keyed.kept_rows
  obtain ⟨next,⟨call,ready⟩ | ⟨reason,call,stop⟩⟩ := host.start here get
  case inr =>
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KeyHost.Post]
    exact stop
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact kd_keep_loop heap rows vs rl hrows fit hroom marks hm0 hw0 hs0 ready

/-! ## Rows with the same values at the places that are no range places -/

/-- The keys of the rows `a` and `b` have one length and the same values at the places that are
not marked for that length. -/
def kdSame (rl : List (Instance × List Value)) (marks : eval.table.KeyTable) (a b : Nat) : Prop :=
  KdSamePts (kdMarked marks (kdKeyOf rl b).length) (kdKeyOf rl a) (kdKeyOf rl b)

theorem kd_same_symm {rl : List (Instance × List Value)} {marks : eval.table.KeyTable} {a b : Nat}
    (h : kdSame rl marks a b) : kdSame rl marks b a := by
  obtain ⟨hl, hs⟩ := h
  refine ⟨hl.symm, fun k ha hb hP => ?_⟩
  rw [hl] at hP
  obtain ⟨s, h1, h2⟩ := hs k hb ha hP
  exact ⟨s, h2, h1⟩

theorem kd_same_trans {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {a b c : Nat} (h1 : kdSame rl marks a b) (h2 : kdSame rl marks b c) : kdSame rl marks a c := by
  obtain ⟨hl1, hs1⟩ := h1
  obtain ⟨hl2, hs2⟩ := h2
  refine ⟨hl1.trans hl2, fun k ha hc hP => ?_⟩
  have hb : k < (kdKeyOf rl b).length := by omega
  obtain ⟨s, hs, hs'⟩ := hs1 k ha hb (by rw [hl2]; exact hP)
  obtain ⟨t, ht, ht'⟩ := hs2 k hb hc hP
  rw [hs'] at ht
  cases ht
  exact ⟨s, hs, ht'⟩

/-- A value with a scalar matches it. -/
theorem kd_matches_of_scOf {v : Value} {s : Sc} (h : scOf v = some s) : Ir.partMatches v s := by
  cases v with
  | range a b => rw [kd_scOf_range] at h; cases h
  | _ => exact h

/-- At a place that is not marked, a part of a kept key has a scalar. -/
theorem kd_point_unmarked {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    (hok : KdMarksOk rl marks rl.length) {m : Nat} (hm : KdKept rl m) {k : Nat}
    (hk : k < (kdKeyOf rl m).length) (hP : kdMarked marks (kdKeyOf rl m).length k = false) :
    ∃ s, kdShapeOf (kdKeyOf rl m)[k] = .point s := by
  cases hsh : kdShapeOf (kdKeyOf rl m)[k] with
  | point s => exact ⟨s, rfl⟩
  | span l h =>
    have := hok.2 m hm.1 hm k hk (by rw [hsh]; rfl)
    rw [hP] at this; cases this
  | never => exact absurd hsh (hm.2 _ (List.getElem_mem hk))

/-- Kept rows whose keys conflict have the same values at the places that are not marked. -/
theorem kd_same_of_conflict {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    (hok : KdMarksOk rl marks rl.length) {a b : Nat} (ha : KdKept rl a) (hb : KdKept rl b)
    (hc : Conflict (kdKeyOf rl a) (kdKeyOf rl b)) : kdSame rl marks a b := by
  have hf := kd_conflict_iff.mp hc
  have hl := hf.length_eq
  refine ⟨hl, fun k hka hkb hP => ?_⟩
  obtain ⟨s, hs⟩ := kd_point_unmarked hok ha hka (by rw [hl]; exact hP)
  obtain ⟨t, ht⟩ := kd_point_unmarked hok hb hkb hP
  obtain ⟨hk2, hpc⟩ := kd_forall₂_getElem hf hka
  obtain ⟨x, hx1, hx2⟩ := hpc
  rw [kd_partMatches_shape, hs] at hx1
  rw [kd_partMatches_shape, ht] at hx2
  simp only at hx1 hx2
  subst hx1
  subst hx2
  exact ⟨x, kd_shape_point hs, kd_shape_point ht⟩

/-- Rows with the same values at the places that are not marked conflict when they conflict at
each marked place. -/
theorem kd_conflict_of_same {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {a b : Nat} (hs : kdSame rl marks a b)
    (hm : ∀ (k : Nat) (hka : k < (kdKeyOf rl a).length) (hkb : k < (kdKeyOf rl b).length),
      kdMarked marks (kdKeyOf rl b).length k = true →
        PartsConflict (kdKeyOf rl a)[k] (kdKeyOf rl b)[k]) :
    Conflict (kdKeyOf rl a) (kdKeyOf rl b) := by
  rw [kd_conflict_iff, List.forall₂_iff_get]
  refine ⟨hs.1, fun k hka hkb => ?_⟩
  simp only [List.get_eq_getElem]
  cases hP : kdMarked marks (kdKeyOf rl b).length k with
  | true => exact hm k hka hkb hP
  | false =>
    obtain ⟨s, h1, h2⟩ := hs.2 k hka hkb hP
    exact ⟨s, kd_matches_of_scOf h1, kd_matches_of_scOf h2⟩

/-- Rows with the same values at the places that are not marked conflict exactly when they
conflict at each marked place. -/
theorem kd_conflict_iff_same {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {a b : Nat} (hs : kdSame rl marks a b) :
    Conflict (kdKeyOf rl a) (kdKeyOf rl b) ↔
      ∀ (k : Nat) (hka : k < (kdKeyOf rl a).length) (hkb : k < (kdKeyOf rl b).length),
        kdMarked marks (kdKeyOf rl b).length k = true →
          PartsConflict (kdKeyOf rl a)[k] (kdKeyOf rl b)[k] := by
  refine ⟨fun hc k hka hkb _ => ?_, kd_conflict_of_same hs⟩
  obtain ⟨hk2, h⟩ := kd_forall₂_getElem (kd_conflict_iff.mp hc) hka
  exact h

/-! ## The chains of groups -/

/-- The members of the groups. -/
def kdGs (groups : List (alloc.vec.Vec Usize)) : List (List Nat) :=
  groups.map fun v => v.val.map (·.val)

/-- The first member of the group `g`. -/
def kdFirst (gs : List (List Nat)) (g : Nat) : Nat := (gs.getD g []).headD 0

open Classical in
/-- The groups of the key `κ` (a hash and a length), in the order they were made. -/
noncomputable def kdGk {α : Type} (ks : List α) (κ : α) : List Nat :=
  (List.range ks.length).filter fun g => decide (ks[g]? = some κ)

/-- The chain of a key: its first group, then the others from the last made. -/
noncomputable def kdChain {α : Type} (ks : List α) (κ : α) : List Nat :=
  match kdGk ks κ with
  | [] => []
  | h :: rest => h :: rest.reverse

/-- The group after `g` in a chain. -/
def kdSucc (L : List Nat) (g : Nat) : Option Nat := L[L.idxOf g + 1]?

/-- Search compares the first row of each group at every exact key position.
An absent result rules out all representatives on this chain. -/
def KdFound (rl : List (Instance × List Value)) (groups : List (List Nat))
    (P : Nat → Bool) (kv : List Value) (chain : List Nat) (found : Option Usize) : Prop :=
  (∀ g, found = some g → g.val ∈ chain ∧
    KdSamePts P (kdKeyOf rl (kdFirst groups g.val)) kv ∧
    ∀ x ∈ chain, KdSamePts P (kdKeyOf rl (kdFirst groups x)) kv →
      chain.idxOf g.val ≤ chain.idxOf x) ∧
  (found = none → ∀ x ∈ chain, ¬ KdSamePts P (kdKeyOf rl (kdFirst groups x)) kv)

/-- A collision chain is searched from its head, so the first match
is independent of the host that granted the comparisons. -/
theorem KdFound.unique {rl groups P kv chain a b}
    (left : KdFound rl groups P kv chain a) (right : KdFound rl groups P kv chain b) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y =>
      obtain ⟨mem,hit,-⟩ := right.1 y rfl
      exact False.elim (left.2 rfl _ mem hit)
  | some x =>
    obtain ⟨mx,hx,first⟩ := left.1 x rfl
    cases b with
    | none => exact False.elim (right.2 rfl _ mx hx)
    | some y =>
      obtain ⟨my,hy,second⟩ := right.1 y rfl
      have eq := Nat.le_antisymm (first _ my hy) (second _ mx hx)
      have same := congrArg (fun i => chain[i]?) eq
      simp only [List.getElem?_idxOf mx,List.getElem?_idxOf my,Option.some.injEq] at same
      exact congrArg some (UScalar.eq_of_val_eq same)

/-- The walk along a chain: the group of the chain whose first member has the same values as the
key at the places that are no range places, when there is one. -/
theorem kd_walk_checked (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (P : Nat → Bool)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize)) (next : alloc.vec.Vec (Option Usize))
    (key : Slice Usize) (kv : List Value)
    (hkey : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (ranges : Slice Usize)
    (hr : ranges.val.map (·.val) = (List.range key.val.length).filter P)
    (L : List Nat) (hLnd : L.Nodup)
    (hL : ∀ x ∈ L, x < groups.val.length ∧
      (kdGs groups.val).getD x [] ≠ [] ∧ kdFirst (kdGs groups.val) x < rows.val.length)
    (hnext : ∀ (j : Nat) (hj : j < L.length), next.val[L[j]]?.map (·.map (·.val)) = some L[j + 1]?)
    (head : Option Usize) (hhead : head.map (·.val) = L.head?) (here : Active host.sort limit prior state) :
    eval.keyed.try_find_group host.sort.limbs heap rows vs
      ⟨groups.deref,next.deref,head⟩ key ranges state ⦃ r =>
      host.Post limit prior (KdFound rl (kdGs groups.val) P kv L) r ⦄ := by
  unfold eval.keyed.try_find_group eval.keyed.try_find_group_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Option Usize × M) =>
      match s.1 with | none => 0 | some g => L.length - L.idxOf g.val + 1)
    (inv := fun s => Active host.sort limit prior s.2 ∧
      ∃ j ≤ L.length, s.1.map (·.val) = L[j]? ∧
        ∀ (j' : Nat) (hj' : j' < j) (hjl : j' < L.length), ¬ KdSamePts P
          (kdKeyOf rl (kdFirst (kdGs groups.val) L[j'])) kv)
  · rintro ⟨at0,current⟩ ⟨active,j,hjl,hat,hprev⟩
    simp only at active hat ⊢
    unfold eval.keyed.try_find_group_loop.body
    cases at0 with
    | none =>
      have hj : L.length ≤ j := by
        by_contra hc
        rw [Option.map_none, List.getElem?_eq_getElem (by omega)] at hat
        cases hat
      simp only [spec_ok]
      refine ⟨active,fun g hg => (by cases hg), fun _ x hx => ?_⟩
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hx
      exact hprev j' (by omega) hj'
    | some g =>
      have hjL : j < L.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hat
        cases hat
      have hgj : g.val = L[j] := by
        rw [List.getElem?_eq_getElem hjL] at hat
        simpa using hat
      have hidx : L.idxOf g.val = j := by rw [hgj]; exact hLnd.idxOf_getElem j hjL
      obtain ⟨hgl, hne, hfl⟩ := hL g.val (by rw [hgj]; exact List.getElem_mem hjL)
      have hgd : (alloc.vec.Vec.deref groups).val = groups.val := by simp
      step as ⟨v, hv⟩
      simp only [hgd] at hv
      have hv0 : 0 < v.val.length := by
        have : (kdGs groups.val).getD g.val [] = v.val.map (·.val) := by
          simp [kdGs, hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
        rw [this] at hne
        cases hvv : v.val with
        | nil => rw [hvv] at hne; simp at hne
        | cons _ _ => simp
      step as ⟨f, hf⟩
      have hff : f.val = kdFirst (kdGs groups.val) g.val := by
        rw [hf]
        have e : (kdGs groups.val).getD g.val [] = v.val.map (·.val) := by
          simp [kdGs, hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
        unfold kdFirst
        rw [e]
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_length_pos hv0
        simp only [hal, List.getElem_cons_zero, List.map_cons, List.headD_cons]
      have hfl' : f.val < rows.val.length := by rw [hff]; exact hfl
      step as ⟨r, hr'⟩
      rw [hr']
      step with kd_key_of_rep rows vs rl hrows f.val hfl' as ⟨sk, hsk⟩
      obtain ⟨b,events,compare,hb⟩ := kd_same_points_checked heap sk key ranges
        P nodes (kdKeyOf rl f.val) kv hsk hkey hr
      obtain ⟨⟨r,t⟩,get,post⟩ := spec_imp_exists (KeyHost.comparison (c := host) active compare)
      change eval.keyed.try_same_points host.sort.limbs heap sk key ranges current = _ at get
      rw [get]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases r with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,KeyHost.Post] using post
      | Ok hit =>
      obtain ⟨ready,rfl⟩ := post
      simp only [bind_ok]
      rw [hff] at hb
      cases hit with
      | true =>
        simp only [↓reduceIte,spec_ok]
        refine ⟨ready,fun g' hg' => ?_, fun h => (by cases h)⟩
        cases hg'
        refine ⟨by rw [hgj]; exact List.getElem_mem hjL, hb.mp rfl, ?_⟩
        intro x mem matched
        obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mem
        rw [hidx,hLnd.idxOf_getElem k hk]
        exact Nat.le_of_not_gt (fun before => hprev k before hk matched)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hns : ¬ KdSamePts P
            (kdKeyOf rl (kdFirst (kdGs groups.val) g.val)) kv := fun h => by simpa using hb.mpr h
        have hgn : g.val < next.val.length := by
          have := hnext j hjL
          rw [← hgj] at this
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at this
          cases this
        have nextRoom : g.val < next.deref.val.length := by simpa using hgn
        step as ⟨a1, ha1⟩
        simp only [deref_val] at ha1
        have hnx := hnext j hjL
        rw [← hgj, List.getElem?_eq_getElem hgn, ← ha1] at hnx
        simp only [Option.map_some, Option.some.injEq] at hnx
        refine ⟨ready,⟨j + 1, by omega, hnx, fun j' hj' hjl' => ?_⟩, ?_⟩
        · by_cases hjj : j' < j
          · exact hprev j' hjj hjl'
          · have : j' = j := by omega
            subst this
            rw [← hgj]; exact hns
        · rw [hidx]
          cases a1 with
          | none => simp only; omega
          | some g' =>
            simp only
            simp only [Option.map_some] at hnx
            have hj1 : j + 1 < L.length := by
              by_contra hc
              rw [List.getElem?_eq_none (by omega)] at hnx
              cases hnx
            rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hnx
            rw [hnx, hLnd.idxOf_getElem (j + 1) hj1]
            omega
  · refine ⟨here,0,by omega,?_,fun j' hj' => absurd hj' (by omega)⟩
    simp only [hhead]
    cases L <;> rfl


/-! ## Chains after a new group -/

theorem kd_gk_append {α : Type} [DecidableEq α] (ks : List α) (κ' κ : α) :
    kdGk (ks ++ [κ']) κ = kdGk ks κ ++ (if κ' = κ then [ks.length] else []) := by
  classical
  unfold kdGk
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro g hg
    rw [List.mem_range] at hg
    simp [List.getElem?_append_left hg]
  · by_cases h : κ' = κ <;> simp [h]

theorem kd_gk_mem {α : Type} {ks : List α} {κ : α} {g : Nat} :
    g ∈ kdGk ks κ ↔ ∃ (hg : g < ks.length), ks[g] = κ := by
  classical
  unfold kdGk
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hg, he⟩
    rw [List.getElem?_eq_getElem hg, Option.some.injEq] at he
    exact ⟨hg, he⟩
  · rintro ⟨hg, he⟩
    exact ⟨hg, by rw [List.getElem?_eq_getElem hg, he]⟩

theorem kd_gk_nodup {α : Type} (ks : List α) (κ : α) : (kdGk ks κ).Nodup :=
  (List.nodup_range).filter _

theorem kd_chain_mem {α : Type} {ks : List α} {κ : α} {g : Nat} :
    g ∈ kdChain ks κ ↔ g ∈ kdGk ks κ := by
  unfold kdChain
  split <;> simp_all

theorem kd_chain_nodup {α : Type} (ks : List α) (κ : α) : (kdChain ks κ).Nodup := by
  have h := kd_gk_nodup ks κ
  unfold kdChain
  split
  · exact List.nodup_nil
  · rename_i hh rest he
    rw [he, List.nodup_cons] at h
    rw [List.nodup_cons, List.mem_reverse, List.nodup_reverse]
    exact h

theorem kd_chain_head {α : Type} (ks : List α) (κ : α) :
    (kdChain ks κ).head? = (kdGk ks κ).head? := by
  unfold kdChain
  split <;> simp_all

/-- A key with no group before gets the chain of the new group alone. -/
theorem kd_chain_new {α : Type} [DecidableEq α] {ks : List α} {κ : α} (h : kdGk ks κ = []) :
    kdChain (ks ++ [κ]) κ = [ks.length] := by
  unfold kdChain
  rw [kd_gk_append, h]
  simp

/-- A key with groups before gets the new group after its first. -/
theorem kd_chain_add {α : Type} [DecidableEq α] {ks : List α} {κ : α} {h : Nat} {rest : List Nat}
    (he : kdGk ks κ = h :: rest) :
    kdChain (ks ++ [κ]) κ = h :: ks.length :: rest.reverse := by
  have e : kdGk (ks ++ [κ]) κ = h :: (rest ++ [ks.length]) := by
    rw [kd_gk_append, he]; simp
  unfold kdChain
  rw [e]
  simp

theorem kd_chain_old {α : Type} [DecidableEq α] (ks : List α) {κ' κ : α} (hne : κ' ≠ κ) :
    kdChain (ks ++ [κ']) κ = kdChain ks κ := by
  unfold kdChain
  rw [kd_gk_append]
  simp [hne]

theorem kd_chain_of {α : Type} (ks : List α) (κ : α) :
    kdChain ks κ = match kdGk ks κ with
      | [] => []
      | h :: rest => h :: rest.reverse := rfl

/-- The successor in a chain of a group after the new one: as before. -/
theorem kd_succ_shift {h n g : Nat} {R : List Nat} (hgh : g ≠ h) (hgn : g ≠ n) :
    kdSucc (h :: n :: R) g = kdSucc (h :: R) g := by
  unfold kdSucc
  have hh : (h == g) = false := by simp [Ne.symm hgh]
  have hn : (n == g) = false := by simp [Ne.symm hgn]
  rw [List.idxOf_cons, List.idxOf_cons, List.idxOf_cons, hh, hn]
  simp

/-! ## The groups -/

theorem kd_first_append_lt {gs : List (List Nat)} {l : List Nat} {g : Nat} (hg : g < gs.length) :
    kdFirst (gs ++ [l]) g = kdFirst gs g := by
  simp [kdFirst, List.getD_eq_getElem?_getD, List.getElem?_append_left hg]

theorem kd_first_append_new (gs : List (List Nat)) (l : List Nat) :
    kdFirst (gs ++ [l]) gs.length = l.headD 0 := by
  simp [kdFirst, List.getD_eq_getElem?_getD]

theorem kd_getD_append_lt {gs : List (List Nat)} {l : List Nat} {g : Nat} (hg : g < gs.length) :
    (gs ++ [l]).getD g [] = gs.getD g [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hg]

theorem kd_flatten_set_append (gs : List (List Nat)) (g : Nat) (hg : g < gs.length) (x : Nat) :
    (gs.set g (gs[g] ++ [x])).flatten.Perm (gs.flatten ++ [x]) := by
  induction gs generalizing g with
  | nil => simp at hg
  | cons l gs ih =>
    cases g with
    | zero =>
      simp only [List.set_cons_zero, List.flatten_cons, List.getElem_cons_zero, List.append_assoc]
      exact List.Perm.append_left l (List.perm_append_comm)
    | succ g =>
      simp only [List.set_cons_succ, List.flatten_cons, List.getElem_cons_succ, List.append_assoc]
      exact List.Perm.append_left l (ih g (by simpa using hg))

theorem kd_first_set {gs : List (List Nat)} {g : Nat} (hg : g < gs.length) (hne : gs[g] ≠ [])
    (x : Nat) (g' : Nat) : kdFirst (gs.set g (gs[g] ++ [x])) g' = kdFirst gs g' := by
  unfold kdFirst
  by_cases he : g = g'
  · subst he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hg, Option.getD_some,
      List.getElem?_eq_getElem hg]
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
    rw [hal]; rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne he]

/-- The hash of the first member of a group: every key with the same values at its places that
are not marked has it. -/
def KdHashOf (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (marks : eval.table.KeyTable) (f h : Nat) : Prop :=
  ∀ (s : Slice Usize) (xs : List Value), List.Forall₂ (ValueRep nodes heap) (s.val.map (·.val)) xs →
    KdSamePts (kdMarked marks xs.length) (kdKeyOf rl f) xs →
      ∃ hv : Usize, kdHash heap (kdMarked marks xs.length) s = ok hv ∧ hv.val = h

/-- The groups of the first `i` kept rows `K`, the chains of their keys (`nx` the next group of
each), and the first group of each key (`firsts`). -/
structure KdGroupsInv (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (marks : eval.table.KeyTable) (K : List Nat) (i : Nat)
    (gs : List (List Nat)) (nx : List (Option Nat)) (firsts : eval.table.KeyTable) : Prop where
  len_next : nx.length = gs.length
  le : gs.length ≤ i
  ne : ∀ l ∈ gs, l ≠ []
  perm : gs.flatten.Perm (K.take i)
  same : ∀ g < gs.length, ∀ m ∈ gs.getD g [], kdSame rl marks (kdFirst gs g) m
  apart : ∀ g g', g < gs.length → g' < gs.length → g ≠ g' →
    ¬ kdSame rl marks (kdFirst gs g) (kdFirst gs g')
  wf : WfKeyTable firsts
  room : firsts.entries.val.length ≤ gs.length
  slots : firsts.slots.val.length ≤ max 16 (4 * firsts.entries.val.length)
  chain : ∃ ks : List (Nat × Nat), ks.length = gs.length ∧
    (∀ (g : Nat) (hg : g < ks.length), KdHashOf nodes heap rl marks (kdFirst gs g) ks[g].1 ∧
      ks[g].2 = (kdKeyOf rl (kdFirst gs g)).length) ∧
    (∀ a b c, keyGet firsts a b c = if c = 0 then (kdGk ks (a, b)).head? else none) ∧
    (∀ (g : Nat) (hg : g < ks.length), nx[g]? = some (kdSucc (kdChain ks ks[g]) g))

theorem kd_groupsInv_init (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (marks : eval.table.KeyTable) (K : List Nat)
    (firsts : eval.table.KeyTable) (h0 : firsts.entries.val = []) (hw : WfKeyTable firsts)
    (hs : firsts.slots.val.length = 16) :
    KdGroupsInv nodes heap rl marks K 0 [] [] firsts := by
  refine ⟨rfl, le_rfl, by simp, by simp, by simp, by simp, hw, by simp [h0],
    by rw [hs, h0]; simp, [], rfl,
    by simp, fun a b c => ?_, by simp⟩
  simp [keyGet, h0, kdGk]

/-- A key of a kept row with the same values as another at the places that are not marked has
the same length and so the same marked places. -/
theorem kd_same_refl {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    (hok : KdMarksOk rl marks rl.length) {m : Nat} (hm : KdKept rl m) : kdSame rl marks m m := by
  refine ⟨rfl, fun k hk _ hP => ?_⟩
  obtain ⟨s, hs⟩ := kd_point_unmarked hok hm hk hP
  exact ⟨s, kd_shape_point hs, kd_shape_point hs⟩

theorem kd_take_succ_get {K : List Nat} {i : Nat} (hi : i < K.length) :
    K.take (i + 1) = K.take i ++ [K[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

/-- A kept row joins the group `g` whose first member has the same values. -/
theorem kd_groupsInv_join {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {marks : eval.table.KeyTable} {K : List Nat} {i : Nat}
    {gs : List (List Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdGroupsInv nodes heap rl marks K i gs nx firsts) (hi : i < K.length) {g : Nat}
    (hg : g < gs.length) (hs : kdSame rl marks (kdFirst gs g) K[i]) :
    KdGroupsInv nodes heap rl marks K (i + 1) (gs.set g (gs[g] ++ [K[i]])) nx firsts := by
  have hne : gs[g] ≠ [] := H.ne _ (List.getElem_mem hg)
  have hf := kd_first_set hg hne K[i]
  obtain ⟨ks, hkl, hks, hkg, hkn⟩ := H.chain
  refine ⟨by simp [H.len_next], by simp; have := H.le; omega, fun l hl => ?_, ?_,
    fun g' hg' m hm => ?_, fun a b ha hb hab => ?_, H.wf, by simp; exact H.room, H.slots,
    ks, by simp [hkl], fun g' hg' => ?_, hkg, hkn⟩
  · rcases List.mem_or_eq_of_mem_set hl with hl | hl
    · exact H.ne l hl
    · rw [hl]; simp
  · rw [kd_take_succ_get hi]
    exact (kd_flatten_set_append gs g hg K[i]).trans (H.perm.append_right [K[i]])
  · rw [hf]
    rw [List.length_set] at hg'
    by_cases he : g = g'
    · subst he
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hg, Option.getD_some,
        List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact H.same g hg m (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg] using hm)
      · exact hs
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne he] at hm
      exact H.same g' hg' m (by simpa [List.getD_eq_getElem?_getD] using hm)
  · rw [hf, hf]
    rw [List.length_set] at ha hb
    exact H.apart a b ha hb hab
  · rw [hf]; exact hks g' hg'

/-- The groups with a new group of the kept row `x` alone. -/
theorem kd_groups_push_fields {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {K : List Nat} {i : Nat} {gs : List (List Nat)} (hi : i < K.length)
    (hle : gs.length ≤ i) (hne : ∀ l ∈ gs, l ≠ []) (hperm : gs.flatten.Perm (K.take i))
    (hsame : ∀ g < gs.length, ∀ m ∈ gs.getD g [], kdSame rl marks (kdFirst gs g) m)
    (hapart : ∀ g g', g < gs.length → g' < gs.length → g ≠ g' →
      ¬ kdSame rl marks (kdFirst gs g) (kdFirst gs g'))
    (hrefl : kdSame rl marks K[i] K[i])
    (hnone : ∀ g < gs.length, ¬ kdSame rl marks (kdFirst gs g) K[i]) :
    (gs ++ [[K[i]]]).length ≤ i + 1 ∧ (∀ l ∈ gs ++ [[K[i]]], l ≠ []) ∧
    (gs ++ [[K[i]]]).flatten.Perm (K.take (i + 1)) ∧
    (∀ g < (gs ++ [[K[i]]]).length, ∀ m ∈ (gs ++ [[K[i]]]).getD g [],
      kdSame rl marks (kdFirst (gs ++ [[K[i]]]) g) m) ∧
    (∀ g g', g < (gs ++ [[K[i]]]).length → g' < (gs ++ [[K[i]]]).length → g ≠ g' →
      ¬ kdSame rl marks (kdFirst (gs ++ [[K[i]]]) g) (kdFirst (gs ++ [[K[i]]]) g')) := by
  have hfn : kdFirst (gs ++ [[K[i]]]) gs.length = K[i] := by
    rw [kd_first_append_new]; rfl
  refine ⟨by simp; omega, fun l hl => ?_, ?_, fun g hg m hm => ?_, fun a b ha hb hab => ?_⟩
  · rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hne l hl
    · simp
  · have e : (gs ++ [[K[i]]]).flatten = gs.flatten ++ [K[i]] := by simp
    rw [kd_take_succ_get hi, e]
    exact hperm.append_right [K[i]]
  · rw [List.length_append, List.length_singleton] at hg
    by_cases hgl : g < gs.length
    · rw [kd_first_append_lt hgl]
      rw [kd_getD_append_lt hgl] at hm
      exact hsame g hgl m hm
    · have : g = gs.length := by omega
      subst this
      simp [List.getD_eq_getElem?_getD] at hm
      subst hm
      rw [hfn]; exact hrefl
  · simp only [List.length_append, List.length_singleton] at ha hb
    by_cases hal : a < gs.length
    · by_cases hbl : b < gs.length
      · rw [kd_first_append_lt hal, kd_first_append_lt hbl]
        exact hapart a b hal hbl hab
      · have : b = gs.length := by omega
        subst this
        rw [kd_first_append_lt hal, hfn]
        exact hnone a hal
    · have : a = gs.length := by omega
      subst this
      have hbl : b < gs.length := by omega
      rw [kd_first_append_lt hbl, hfn]
      exact fun h => hnone b hbl (kd_same_symm h)

/-- A kept row whose key has no group yet makes the first group of its key. -/
theorem kd_groupsInv_alone {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {marks : eval.table.KeyTable} {K : List Nat} {i : Nat}
    {gs : List (List Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdGroupsInv nodes heap rl marks K i gs nx firsts) (hi : i < K.length)
    (hrefl : kdSame rl marks K[i] K[i])
    (hnone : ∀ g < gs.length, ¬ kdSame rl marks (kdFirst gs g) K[i])
    {hv : Nat} (hhash : KdHashOf nodes heap rl marks K[i] hv)
    (hhead : keyGet firsts hv (kdKeyOf rl K[i]).length 0 = none)
    {firsts' : eval.table.KeyTable} (hw' : WfKeyTable firsts')
    (hn' : firsts'.entries.val.length ≤ firsts.entries.val.length + 1)
    (hs' : firsts'.slots.val.length ≤ max 16 (4 * firsts'.entries.val.length))
    (hg' : ∀ a b c, keyGet firsts' a b c = (keyGet firsts a b c).or
      (if hv = a ∧ (kdKeyOf rl K[i]).length = b ∧ 0 = c then some gs.length else none)) :
    KdGroupsInv nodes heap rl marks K (i + 1) (gs ++ [[K[i]]]) (nx ++ [none]) firsts' := by
  obtain ⟨hl, hne, hperm, hsame, hapart⟩ :=
    kd_groups_push_fields hi H.le H.ne H.perm H.same H.apart hrefl hnone
  obtain ⟨ks, hkl, hks, hkg, hkn⟩ := H.chain
  have hgk : kdGk ks (hv, (kdKeyOf rl K[i]).length) = [] := by
    have := hkg hv (kdKeyOf rl K[i]).length 0
    rw [hhead] at this
    simp only [↓reduceIte] at this
    exact List.head?_eq_none_iff.mp this.symm
  have hroom := H.room
  have hnl := H.len_next
  refine ⟨by simp [hnl], hl, hne, hperm, hsame, hapart, hw', by simp; omega, hs',
    ks ++ [(hv, (kdKeyOf rl K[i]).length)], by simp [hkl], fun g hg => ?_, fun a b c => ?_,
    fun g hg => ?_⟩
  · rw [List.length_append, List.length_singleton] at hg
    by_cases hgl : g < ks.length
    · rw [List.getElem_append_left hgl, kd_first_append_lt (by omega)]
      exact hks g hgl
    · have : g = ks.length := by omega
      subst this
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hkl, kd_first_append_new]
      exact ⟨hhash, rfl⟩
  · rw [hg' a b c, hkg a b c, kd_gk_append]
    by_cases hc : c = 0
    · subst hc
      by_cases hab : hv = a ∧ (kdKeyOf rl K[i]).length = b
      · obtain ⟨rfl, rfl⟩ := hab
        simp [hgk, hkl]
      · have hne' : (hv, (kdKeyOf rl K[i]).length) ≠ (a, b) := by
          intro he; simp only [Prod.mk.injEq] at he; exact hab he
        simp only [↓reduceIte, hne', List.append_nil]
        simp [hab]
    · simp [hc]
  · rw [List.length_append, List.length_singleton] at hg
    by_cases hgl : g < ks.length
    · rw [List.getElem_append_left hgl, List.getElem?_append_left (by omega), hkn g hgl]
      have hne' : (hv, (kdKeyOf rl K[i]).length) ≠ ks[g] := by
        intro he
        have : g ∈ kdGk ks (hv, (kdKeyOf rl K[i]).length) := kd_gk_mem.mpr ⟨hgl, he.symm⟩
        rw [hgk] at this; cases this
      rw [kd_chain_old ks hne']
    · have : g = ks.length := by omega
      subst this
      rw [List.getElem_append_right (le_refl _), List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero, hnl, ← hkl, List.getElem?_cons_zero]
      rw [kd_chain_new hgk]
      simp [kdSucc]

/-- A kept row whose key has groups, none with its values, makes a group after the first of its
key. -/
theorem kd_groupsInv_after {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {marks : eval.table.KeyTable} {K : List Nat} {i : Nat}
    {gs : List (List Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdGroupsInv nodes heap rl marks K i gs nx firsts) (hi : i < K.length)
    (hrefl : kdSame rl marks K[i] K[i])
    (hnone : ∀ g < gs.length, ¬ kdSame rl marks (kdFirst gs g) K[i])
    {hv : Nat} (hhash : KdHashOf nodes heap rl marks K[i] hv) {hd : Nat}
    (hhead : keyGet firsts hv (kdKeyOf rl K[i]).length 0 = some hd) {o : Option Nat}
    (ho : nx[hd]? = some o) :
    KdGroupsInv nodes heap rl marks K (i + 1) (gs ++ [[K[i]]])
      ((nx ++ [o]).set hd (some gs.length)) firsts := by
  obtain ⟨hl, hne, hperm, hsame, hapart⟩ :=
    kd_groups_push_fields hi H.le H.ne H.perm H.same H.apart hrefl hnone
  obtain ⟨ks, hkl, hks, hkg, hkn⟩ := H.chain
  set κ := (hv, (kdKeyOf rl K[i]).length) with hκ
  obtain ⟨rest, hgk⟩ : ∃ rest, kdGk ks κ = hd :: rest := by
    have := hkg hv (kdKeyOf rl K[i]).length 0
    rw [hhead] at this
    simp only [↓reduceIte] at this
    cases he : kdGk ks κ with
    | nil => rw [he] at this; cases this
    | cons a rest =>
      rw [he] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨rest, by rw [this]⟩
  obtain ⟨hdl, hdk⟩ := kd_gk_mem.mp (show hd ∈ kdGk ks κ by rw [hgk]; simp)
  have hnd := kd_gk_nodup ks κ
  rw [hgk, List.nodup_cons] at hnd
  have hroom := H.room
  have hnl := H.len_next
  have hold : kdChain ks κ = hd :: rest.reverse := by rw [kd_chain_of, hgk]
  have hnew : kdChain (ks ++ [κ]) κ = hd :: ks.length :: rest.reverse := kd_chain_add hgk
  have ho' : o = rest.reverse[0]? := by
    have := hkn hd hdl
    rw [ho, hdk, hold] at this
    simp only [Option.some.injEq] at this
    rw [this]
    simp [kdSucc]
  refine ⟨by simp [hnl], hl, hne, hperm, hsame, hapart, H.wf, by simp; omega, H.slots,
    ks ++ [κ], by simp [hkl], fun g hg => ?_, fun a b c => ?_, fun g hg => ?_⟩
  · rw [List.length_append, List.length_singleton] at hg
    by_cases hgl : g < ks.length
    · rw [List.getElem_append_left hgl, kd_first_append_lt (by omega)]
      exact hks g hgl
    · have : g = ks.length := by omega
      subst this
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hkl, kd_first_append_new]
      exact ⟨hhash, rfl⟩
  · rw [hkg a b c, kd_gk_append]
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
      by_cases hab : κ = (a, b)
      · rw [← hab, hgk]; simp
      · simp [hab]
    · simp [hc]
  · rw [List.length_append, List.length_singleton] at hg
    have hdn : hd ≠ ks.length := by omega
    by_cases hgd : g = hd
    · subst hgd
      rw [List.getElem?_set_self (by simp; omega), List.getElem_append_left hdl, hdk, hnew]
      simp [kdSucc, hkl]
    · rw [List.getElem?_set_ne (Ne.symm hgd)]
      by_cases hgl : g < ks.length
      · rw [List.getElem?_append_left (by omega), hkn g hgl, List.getElem_append_left hgl]
        by_cases hk : ks[g] = κ
        · rw [hk, hold, hnew]
          have hgr : g ∈ rest := by
            have : g ∈ kdGk ks κ := kd_gk_mem.mpr ⟨hgl, hk⟩
            rw [hgk, List.mem_cons] at this
            rcases this with h | h
            · exact absurd h hgd
            · exact h
          rw [kd_succ_shift hgd (by omega)]
        · rw [kd_chain_old ks (Ne.symm hk)]
      · have : g = ks.length := by omega
        subst this
        rw [List.getElem?_append_right (by omega), List.getElem_append_right (le_refl _)]
        simp only [hnl, ← hkl, Nat.sub_self, List.getElem?_cons_zero, List.getElem_cons_zero,
          hnew, ho']
        have hne1 : (hd == ks.length) = false := by simp [hdn]
        simp [kdSucc, List.idxOf_cons, hne1]


/-- The range vector is bounded by the stored key length, even when
there are more intervals per row than there are rows. -/
theorem kd_key_width {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rows : List eval.heap.Row} {vs : List Nat} {rl : List (Instance × List Value)}
    (hrows : RowsRep nodes heap vs rows rl) (m : Nat) (hm : m < rows.length) :
    (kdKeyOf rl m).length ≤ vs.length := by
  obtain ⟨I, ks, elem, -, bound, parts⟩ := kd_rowsRep_get hrows m hm
  have n := parts.length_eq
  simp only [List.length_take, List.length_drop] at n
  simp only [kdKeyOf, elem, Option.map_some, Option.getD_some]
  omega

theorem kd_mark_limit {marks : eval.table.KeyTable} {n len : Nat} (width : len ≤ n) :
    ∀ k < len, kdMarked marks len k = true →
      ((List.range k).filter (kdMarked marks len)).length < n := by
  intro k hk
  exact fun _ => (List.length_filter_le _ _).trans_lt (by simp; omega)

variable {c : GroupHost M}

/-- The second loop of `conflict_rows`: the kept rows in groups, each of the rows with the same
values as its first member at the places that are not marked, the first members of two groups
never so. -/
theorem kd_groups_loop (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (hroom : rows.val.length + 1 ≤ Usize.max)
    (kept : alloc.vec.Vec Usize) (marks : eval.table.KeyTable)
    (hK : kept.val.map (·.val) = (List.range rows.val.length).filter (kdKeptB rl))
    (hwm : WfKeyTable marks) (hok : KdMarksOk rl marks rows.val.length)
    (firsts : eval.table.KeyTable) (hf0 : firsts.entries.val = []) (hwf : WfKeyTable firsts)
    (hsf : firsts.slots.val.length = 16)
    (here : Active c.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.conflict_groups_loop c.buffer c.sort.limbs c.groups c.links heap rows vs
      kept marks state (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) firsts 0#usize ⦃ result =>
      c.Post (max rows.val.length vs.val.length) prior (fun groups =>
        (∀ l ∈ kdGs groups.val, l ≠ []) ∧
        (kdGs groups.val).flatten.Perm (kept.val.map (·.val)) ∧
        (∀ g < (kdGs groups.val).length, ∀ m ∈ (kdGs groups.val).getD g [],
          kdSame rl marks (kdFirst (kdGs groups.val) g) m) ∧
        (∀ g g', g < (kdGs groups.val).length → g' < (kdGs groups.val).length → g ≠ g' →
          ¬ kdSame rl marks (kdFirst (kdGs groups.val) g) (kdFirst (kdGs groups.val) g'))) result ⦄ := by
  have hn := kd_rowsRep_length hrows
  have hok' : KdMarksOk rl marks rl.length := by rw [← hn]; exact hok
  set K := kept.val.map (·.val) with hKdef
  have hKl : kept.val.length = K.length := by simp [K]
  have hKk : ∀ m ∈ K, KdKept rl m := by
    intro m hm
    rw [hK, List.mem_filter] at hm
    simpa [kdKeptB] using hm.2
  have hKn : K.length ≤ rows.val.length := by
    rw [hK]; exact (List.length_filter_le _ _).trans (by simp)
  unfold eval.keyed.conflict_groups_loop
  have width := Slice.length_ineq vs
  apply loop.spec_decr_nat
    (measure := fun (s : M × alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec (Option Usize) ×
      eval.table.KeyTable × Usize) => kept.val.length - s.2.2.2.2.val)
    (inv := fun s => Active c.sort (max rows.val.length vs.val.length) prior s.1 ∧ s.2.2.2.2.val ≤ kept.val.length ∧
      KdGroupsInv nodes heap rl marks K s.2.2.2.2.val (kdGs s.2.1.val)
        (s.2.2.1.val.map (·.map (·.val))) s.2.2.2.1)
  · rintro ⟨current, groups, next, fs, i⟩ ⟨active, hi, H⟩
    simp only at active hi H ⊢
    unfold eval.keyed.conflict_groups_loop.body
    by_cases hlt : ¬ i ≥ alloc.vec.Vec.len kept
    · have hlt' : i.val < K.length := by
        rw [← hKl]; scalar_tac
      simp only [hlt, ↓reduceIte]
      have hiK : i.val < kept.val.length := by omega
      rw [Lemma.Link.Meas.vindex_eq kept i hiK, bind_ok]
      have hxK : kept.val[i.val].val = K[i.val] := by simp [K]
      have hxk : KdKept rl kept.val[i.val].val := hKk _ (by rw [hxK]; exact List.getElem_mem _)
      have hxn : kept.val[i.val].val < rows.val.length := by rw [hn]; exact hxk.1
      step as ⟨r, hr⟩
      rw [hr]
      step with kd_key_of_rep rows vs rl hrows kept.val[i.val].val hxn as ⟨key, hkey⟩
      have hlk : (kdKeyOf rl kept.val[i.val].val).length = key.val.length := by
        simpa using hkey.length_eq.symm
      have bound := kd_key_width hrows _ hxn
      rw [List.length_map] at bound
      obtain ⟨⟨res,s⟩,call,post⟩ := spec_imp_exists
        (kd_range_places_checked (host := c.toKeyHost) marks hwm (Slice.len key) (by omega)
        (kd_mark_limit (by change key.val.length ≤ _; omega)) active)
      rw [call]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,KeyHost.Post] using post
      | Ok ranges =>
      obtain ⟨there,hranges⟩ := post
      simp only [bind_ok]
      have hr2 : ranges.val.map (·.val) = (List.range key.val.length).filter
          (kdMarked marks (kdKeyOf rl kept.val[i.val].val).length) := by
        simpa [Slice.len_val, hlk] using hranges
      step with kd_hash_points_spec heap key (alloc.vec.Vec.deref ranges)
        (kdMarked marks (kdKeyOf rl kept.val[i.val].val).length) nodes _ hkey (by simpa using hr2)
        as ⟨h, hh⟩
      obtain ⟨ks, hkl, hks, hkg, hkn⟩ := H.chain
      step with get_spec fs (h, Slice.len key, 0#usize) H.wf as ⟨head, hhead⟩
      have hGl : (kdGs groups.val).length = groups.val.length := by simp [kdGs]
      have hnl : next.val.length = groups.val.length := by
        have := H.len_next; simp only [List.length_map] at this; rw [this, hGl]
      set kv := kdKeyOf rl kept.val[i.val].val with hkv
      set L := kdChain ks (h.val, kv.length) with hL
      have hmemL : ∀ y ∈ L, y < ks.length ∧ ks[y]? = some (h.val, kv.length) := by
        intro y hy
        rw [hL, kd_chain_mem, kd_gk_mem] at hy
        obtain ⟨hy1, hy2⟩ := hy
        exact ⟨hy1, by rw [List.getElem?_eq_getElem hy1, hy2]⟩
      have hfirst : ∀ g < (kdGs groups.val).length,
          kdFirst (kdGs groups.val) g ∈ K ∧ (kdGs groups.val).getD g [] ≠ [] := by
        intro g hg
        have hne := H.ne _ (List.getElem_mem hg)
        have hgd : (kdGs groups.val).getD g [] = (kdGs groups.val)[g] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
        refine ⟨?_, by rw [hgd]; exact hne⟩
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
        have ha : kdFirst (kdGs groups.val) g = a := by
          unfold kdFirst; rw [hgd, hal]; rfl
        have : a ∈ (kdGs groups.val).flatten :=
          List.mem_flatten.mpr ⟨_, List.getElem_mem hg, by rw [hal]; exact List.mem_cons_self⟩
        rw [ha]
        exact List.mem_of_mem_take (H.perm.subset this)
      have hwL : ∀ y ∈ L, y < groups.val.length ∧ (kdGs groups.val).getD y [] ≠ [] ∧
          kdFirst (kdGs groups.val) y < rows.val.length := by
        intro y hy
        have hy1 := (hmemL y hy).1
        rw [hkl] at hy1
        obtain ⟨hk1, hk2⟩ := hfirst y hy1
        exact ⟨by omega, hk2, by rw [hn]; exact (hKk _ hk1).1⟩
      have hnextL : ∀ (j : Nat) (hj : j < L.length),
          next.val[L[j]]?.map (·.map (·.val)) = some L[j + 1]? := by
        intro j hj
        obtain ⟨hy1, hy2⟩ := hmemL L[j] (List.getElem_mem hj)
        have := hkn L[j] hy1
        rw [List.getElem?_map] at this
        rw [this, List.getElem?_eq_getElem hy1, Option.some.injEq] at *
        rw [hy2]
        unfold kdSucc
        rw [← hL, (kd_chain_nodup ks _).idxOf_getElem j hj]
      have hheadL : head.map (·.val) = L.head? := by
        rw [hhead, hL, kd_chain_head, hkg]
        simp [hlk]
      obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
        (kd_walk_checked (host := c.toKeyHost) heap rows vs rl hrows (kdMarked marks kv.length)
        groups next key kv hkey ranges.deref (by simpa using hr2) L
        (kd_chain_nodup ks _) hwL hnextL head hheadL there)
      rw [call]
      simp only [uncurry,bind_ok]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,KeyHost.Post] using post
      | Ok found =>
      obtain ⟨searched,hf1,hf2⟩ := post
      simp only [bind_ok]
      have hGk : (kdGs groups.val).length = ks.length := hkl.symm
      have hsk : ∀ g < (kdGs groups.val).length,
          kdSame rl marks (kdFirst (kdGs groups.val) g) kept.val[i.val].val →
            g ∈ L := by
        intro g hg hs
        have hgk : g < ks.length := by omega
        obtain ⟨hh1, hh2⟩ := hks g hgk
        obtain ⟨hv, hv1, hv2⟩ := hh1 key kv hkey hs
        rw [hh] at hv1
        obtain rfl : h = hv := by simpa using hv1
        rw [hL, kd_chain_mem, kd_gk_mem]
        exact ⟨hgk, Prod.ext hv2.symm (hh2.trans hs.1)⟩
      have hxi : K[i.val] = kept.val[i.val].val := hxK.symm
      cases found with
      | some g =>
        obtain ⟨hgL, hgs,-⟩ := hf1 g rfl
        have hg : g.val < groups.val.length := (hwL g.val hgL).1
        simp only
        step with alloc.vec.Vec.index_mut_usize_spec groups g hg as ⟨v, back, hv, hback⟩
        have hvl : v.val.length < rows.val.length := by
          have hgs' : g.val < (kdGs groups.val).length := by rw [hGl]; exact hg
          have h1 := (List.sublist_flatten_of_mem (List.getElem_mem hgs')).length_le
          have h2 := H.perm.length_eq
          have h3 : (kdGs groups.val)[g.val].length = v.val.length := by simp [kdGs, hv]
          rw [List.length_take] at h2
          omega
        obtain ⟨v1,push,hv1⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec v kept.val[i.val] (by omega))
        obtain ⟨u,⟨write,paid⟩ | ⟨reason,write,stop⟩⟩ := c.store searched (by omega) (by omega) push
        case inr =>
          simp [write,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,KeyHost.Post]
          exact stop
        simp only [write,uncurry,bind_ok]
        step as ⟨i5, hi5⟩
        refine ⟨paid,by omega, ?_, by omega⟩
        rw [hi5, hback]
        have hgs' : g.val < (kdGs groups.val).length := by omega
        have e : kdGs (groups.set g v1).val = (kdGs groups.val).set g.val
            ((kdGs groups.val)[g.val] ++ [K[i.val]]) := by
          simp [kdGs, hv1, hv, hxi]
        rw [e]
        exact kd_groupsInv_join H hlt' hgs' (by rw [hxi]; exact hgs)
      | none =>
        have hnone : ∀ g < (kdGs groups.val).length,
            ¬ kdSame rl marks (kdFirst (kdGs groups.val) g) K[i.val] := by
          intro g hg hs
          rw [hxi] at hs
          exact hf2 rfl g (hsk g hg hs) hs
        have hrefl : kdSame rl marks K[i.val] K[i.val] := kd_same_refl hok' (by rw [hxi]; exact hxk)
        have hhash : KdHashOf nodes heap rl marks K[i.val] h.val := by
          intro s' xs hs' hsame
          rw [hxi] at hsame
          have hlen : xs.length = kv.length := hsame.1.symm
          rw [hlen] at hsame ⊢
          refine ⟨h, ?_, rfl⟩
          rw [← kd_hash_congr heap _ key s' nodes kv xs hkey hs' hsame]
          exact hh
        simp only
        obtain ⟨v,push,hv⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) kept.val[i.val] (by change 0 < _; omega))
        obtain ⟨u,⟨write,stored⟩ | ⟨reason,write,stop⟩⟩ := c.store searched (by change 0 < _; omega) (by omega) push
        case inr =>
          simp [write,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,KeyHost.Post]
          exact stop
        simp only [write,uncurry,bind_ok]
        have hGm : groups.val.length < rows.val.length := by
          have := H.le; omega
        obtain ⟨groups2,push,hgroups2⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec groups v (by omega))
        obtain ⟨w,⟨write,grouped⟩ | ⟨reason,write,stop⟩⟩ := c.group stored (by omega) (by omega) push
        case inr =>
          simp [write,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,KeyHost.Post]
          exact stop
        simp only [write,uncurry,bind_ok]
        have hg2 : kdGs groups2.val = kdGs groups.val ++ [[K[i.val]]] := by
          simp [kdGs, hgroups2, hv, hxi]
        cases head with
        | none =>
          have hhd : keyGet fs h.val kv.length 0 = none := by
            have := hhead
            simp only [Option.map_none, Slice.len_val] at this
            rw [hlk]; exact this.symm
          simp only
          obtain ⟨next2,push,hnext2⟩ := spec_imp_exists
            (alloc.vec.Vec.push_spec next none (by omega))
          obtain ⟨z,⟨write,linked⟩ | ⟨reason,write,stop⟩⟩ := c.link grouped (by omega) (by omega) push
          case inr =>
            simp [write,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,KeyHost.Post]
            exact stop
          simp only [write,uncurry,bind_ok]
          have hroomf : fs.entries.val.length + 2 ≤ Usize.max := by
            have := H.room; have := H.le; omega
          obtain ⟨q,ins,hins,hwq,hsa⟩ := spec_imp_exists (Lemma.Bytes.insert_slots_spec fs (h, Slice.len key, 0#usize)
            (alloc.vec.Vec.len groups) H.wf (fun _ => by have := hroomf; omega))
          obtain ⟨t2,⟨write,paid⟩ | ⟨reason,write,stop⟩⟩ := c.mark linked (by have := H.room; omega) ins
          case inr =>
            simp [write,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,KeyHost.Post]
            exact stop
          simp only [write,uncurry,bind_ok]
          have hsq := Lemma.Bytes.Inserted.slots_le hins hsa H.slots
          obtain ⟨hnq, -⟩ := kd_inserted_props hins
          have hgq := keyGet_inserted hins
          obtain ⟨added, fs2⟩ := q
          simp only at hnq hgq hwq hsq ⊢
          step as ⟨i5, hi5⟩
          refine ⟨paid,by omega, ?_, by omega⟩
          rw [hi5, hg2]
          have hnx : (next2.val.map (·.map (·.val))) =
              next.val.map (·.map (·.val)) ++ [none] := by simp [hnext2]
          rw [hnx]
          refine kd_groupsInv_alone H hlt' hrefl hnone hhash (by rw [hxi]; exact hhd) hwq hnq hsq
            (fun a b c => ?_)
          rw [hgq a b c]
          simp [hxi, hGl]
          rw [← hlk]
        | some hd =>
          have hhd : keyGet fs h.val kv.length 0 = some hd.val := by
            have := hhead
            simp only [Option.map_some, Slice.len_val] at this
            rw [hlk]; exact this.symm
          have hdl : hd.val < next.val.length := by
            have : hd.val ∈ L := by
              rw [hL, kd_chain_mem]
              have h2 := hkg h.val kv.length 0
              rw [hhd] at h2
              simp only [↓reduceIte] at h2
              cases he : kdGk ks (h.val, kv.length) with
              | nil => rw [he] at h2; cases h2
              | cons a l => rw [he] at h2; simp at h2; subst h2; simp
            have := (hwL _ this).1
            omega
          simp only
          step as ⟨o, ho⟩
          obtain ⟨next2,push,hnext2⟩ := spec_imp_exists
            (alloc.vec.Vec.push_spec next o (by omega))
          obtain ⟨z,⟨write,linked⟩ | ⟨reason,write,stop⟩⟩ := c.link grouped (by omega) (by omega) push
          case inr =>
            simp [write,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,KeyHost.Post]
            exact stop
          simp only [write,uncurry,bind_ok]
          step with alloc.vec.Vec.index_mut_usize_spec next2 hd (by simp [hnext2]; omega)
            as ⟨old, back, hw, hback⟩
          step as ⟨i5, hi5⟩
          refine ⟨linked,by omega, ?_, by omega⟩
          rw [hi5, hg2, hback]
          have hnx : ((next2.set hd (some (alloc.vec.Vec.len groups))).val.map (·.map (·.val))) =
              ((next.val.map (·.map (·.val))) ++ [o.map (·.val)]).set hd.val
                (some (kdGs groups.val).length) := by
            simp [hnext2, List.map_set, hGl]
          rw [hnx]
          refine kd_groupsInv_after H hlt' hrefl hnone hhash (by rw [hxi]; exact hhd) ?_
          rw [List.getElem?_map, List.getElem?_eq_getElem hdl, ho]
          rfl
    · have hge : ¬ i.val < kept.val.length := by scalar_tac
      simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have hie : i.val = K.length := by omega
      rw [hie] at H
      have hp := H.perm
      rw [List.take_length] at hp
      exact ⟨active,H.ne, hp, H.same, H.apart⟩
  · exact ⟨here,by simp, kd_groupsInv_init nodes heap rl marks K firsts hf0 hwf hsf⟩

theorem kd_groups_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (hroom : rows.val.length + 1 ≤ Usize.max)
    (kept : alloc.vec.Vec Usize) (marks : eval.table.KeyTable)
    (hK : kept.val.map (·.val) = (List.range rows.val.length).filter (kdKeptB rl))
    (hwm : WfKeyTable marks) (hok : KdMarksOk rl marks rows.val.length)
    (here : Active c.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.conflict_groups c.buffer c.sort.limbs c.groups c.links heap rows vs
      kept marks state ⦃ result =>
      c.Post (max rows.val.length vs.val.length) prior (fun groups =>
        (∀ l ∈ kdGs groups.val, l ≠ []) ∧
        (kdGs groups.val).flatten.Perm (kept.val.map (·.val)) ∧
        (∀ g < (kdGs groups.val).length, ∀ m ∈ (kdGs groups.val).getD g [],
          kdSame rl marks (kdFirst (kdGs groups.val) g) m) ∧
        (∀ g g', g < (kdGs groups.val).length → g' < (kdGs groups.val).length → g ≠ g' →
          ¬ kdSame rl marks (kdFirst (kdGs groups.val) g) (kdFirst (kdGs groups.val) g'))) result ⦄ := by
  obtain ⟨firsts,get,hf0,hwf,hsf⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  unfold eval.keyed.conflict_groups
  obtain ⟨next,⟨write,ready⟩ | ⟨reason,write,stop⟩⟩ := c.start here get
  case inr =>
    simp [write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KeyHost.Post]
    exact stop
  simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact kd_groups_loop (c := c) heap rows vs rl hrows hroom kept marks hK hwm hok firsts
    hf0 hwf hsf ready

end Lemma.Proofs
