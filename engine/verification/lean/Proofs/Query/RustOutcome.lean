module
public import Proofs.Query.RustRecord
public import Proofs.Steps.PureOutcomes
import all Aeneas.Data.List.List

/-! The closed set of one outcome in `engine/src/core/eval/query/table.rs`: `is_rigid`
decides `Value.Rigid` of the value of a cell (`is_rigid_spec`), `has_present` decides
`Outcome.HasPresent` of a violation (`has_present_spec`), `Rep::of_outcome` is `ARep.ofOutcome`
(`rep_of_outcome_spec`) and `Rep::add` the join with it (`rep_add_spec`). All return `ok` on a
heap that is well formed (`WfHeap`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Ir

open Classical in
/-- The closed set of one outcome: a rigid value is `single`; a list or a table, an instance value
and any other value are themselves; a violation with a `present` source is `top`, any other
violation `plain true`. `Rep::of_outcome`. -/
noncomputable def ARep.ofOutcome : Outcome → ARep
  | .violation ss hne =>
    if (Outcome.violation ss hne).HasPresent then .top AParts.empty else .plain true AParts.empty
  | .val v =>
    if v.Rigid then .single v else
      match v with
      | .list _ => .plain false ⟨[v], [], []⟩
      | .keyed _ => .plain false ⟨[v], [], []⟩
      | .inst j => .plain false ⟨[], [j], []⟩
      | _ => .plain false ⟨[], [], [v]⟩

theorem rigid_range {a b : Value} : (Value.range a b).Rigid ↔ a.Rigid ∧ b.Rigid := by
  constructor
  · intro h
    cases h with
    | scalar h => simp [view] at h
    | range ha hb => exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact .range ha hb

theorem not_rigid {v : Value} (hv : view v = none) (hr : ∀ a b, v ≠ .range a b) : ¬ v.Rigid := by
  intro h
  cases h with
  | scalar h => exact h hv
  | range => exact hr _ _ rfl

end Lemma.Ir

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Ir

/-! ## `is_rigid` -/

/-- The state of the loop of `is_rigid` for the value `x` of the cell `root`: the ids of the stack
are values, and the id at a position is at most `root` less the position (so the stack has at most
`root + 1` ids); while `rigid`, `x` is rigid exactly when the values of the stack are, and once not
`rigid`, `x` is not. -/
def RigidInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (root : Nat) (x : Value)
    (st : List Usize) (rigid : Bool) : Prop :=
  (∀ (k : Nat) (j : Usize), st[k]? = some j → j.val + k ≤ root ∧
    ∃ y, ValueRep nodes heap j.val y) ∧
  (rigid = true → (x.Rigid ↔ ∀ j ∈ st, ∀ y, ValueRep nodes heap j.val y → y.Rigid)) ∧
  (rigid = false → ¬ x.Rigid)

/-- The measure of the loop: while `rigid`, one more than the sum of `3 ^ id` over the stack. -/
def rigidMeasure (q : alloc.vec.Vec Usize × Bool) : Nat :=
  if q.2 then (q.1.val.map fun j => 3 ^ j.val).sum + 1 else 0

theorem resize_take {α : Type} (l : List α) (n : Nat) (a : α) (h : n ≤ l.length) :
    l.resize n a = l.take n := by
  simp [List.resize, Nat.sub_eq_zero_of_le h]

theorem cell_lt {heap : eval.heap.Heap} {i : Nat} {c : eval.heap.Cell}
    (h : heap.cells.val[i]? = some c) : i < heap.cells.val.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem value_cell_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {y : Value} (h : ValueRep nodes heap i y) : i < heap.cells.val.length := by
  cases h with
  | bool h => exact cell_lt h
  | num h | radical h | pair h => exact cell_lt h
  | amt h => exact cell_lt h
  | text h => exact cell_lt h
  | range h => exact cell_lt h
  | list h => exact cell_lt h
  | inst h => exact cell_lt h
  | keyed h => exact cell_lt h

theorem sum_pow_append {l : List Usize} {a b : Usize} :
    ((l ++ [a, b]).map fun j => 3 ^ j.val).sum =
      (l.map fun j => 3 ^ j.val).sum + 3 ^ a.val + 3 ^ b.val := by
  simp [List.sum_append]; omega

theorem sum_pow_one {l : List Usize} {a : Usize} :
    ((l ++ [a]).map fun j => 3 ^ j.val).sum = (l.map fun j => 3 ^ j.val).sum + 3 ^ a.val := by
  simp [List.sum_append]

theorem pow3_two {a b j : Nat} (ha : a < j) (hb : b < j) : 3 ^ a + 3 ^ b < 3 ^ j := by
  have h1 : 3 ^ a ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 ^ b ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ^ j = 3 * 3 ^ (j - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h4 : 0 < 3 ^ (j - 1) := Nat.pow_pos (by omega)
  omega

/-- `is_rigid` on a well formed heap: whether the value of the cell is rigid. -/
theorem is_rigid_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {v : Usize} {x : Value} (hx : ValueRep nodes heap v.val x) :
    eval.query.table.is_rigid heap v ⦃ b => b = true ↔ x.Rigid ⦄ := by
  have hcl : heap.cells.val.length ≤ Usize.max := heap.cells.property
  have hvl := value_cell_lt hx
  unfold eval.query.table.is_rigid
  obtain ⟨s0, hs0, hs0v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) v
    (by simp; scalar_tac))
  rw [hs0, bind_ok]
  have hs0' : s0.val = [v] := by rw [hs0v]; rfl
  unfold eval.query.table.is_rigid_loop
  apply loop.spec_decr_nat (measure := rigidMeasure)
    (inv := fun q => RigidInv nodes heap v.val x q.1.val q.2)
  · rintro ⟨st, rg⟩ ⟨hpos, htrue, hfalse⟩
    dsimp only at hpos htrue hfalse ⊢
    unfold eval.query.table.is_rigid_loop.body
    cases rg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
      exact hfalse rfl
    | true =>
      have hiff := htrue rfl
      simp only [↓reduceIte]
      unfold alloc.vec.Vec.is_empty
      rw [bind_ok]
      by_cases hemp : st.length = 0
      · simp only [hemp, decide_true, ↓reduceIte, spec_ok, true_iff]
        have : st.val = [] := List.eq_nil_of_length_eq_zero hemp
        rw [hiff, this]
        simp
      · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hn : 0 < st.val.length := by
          have : st.length = st.val.length := rfl
          omega
        obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
          (by simp; omega)
        rw [hi, bind_ok]
        have hiv' : i.val = st.val.length - 1 := by simpa using hiv
        have hil : i.val < st.val.length := by omega
        obtain ⟨j, hj⟩ : ∃ j, st.val[i.val]? = some j := ⟨_, List.getElem?_eq_getElem hil⟩
        rw [vec_index_ok hj, bind_ok]
        obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
          (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i j (by rfl))
        rw [hst1, bind_ok]
        rw [resize_take _ _ _ (by omega)] at hst1v
        have hsplit : st.val = st.val.take i.val ++ [j] := by
          have := List.take_append_drop i.val st.val
          rw [List.drop_eq_getElem_cons hil, List.drop_eq_nil_of_le (by omega)] at this
          have hjj : st.val[i.val] = j := by
            rw [List.getElem?_eq_getElem hil] at hj; exact Option.some.inj hj
          rw [hjj] at this
          exact this.symm
        obtain ⟨hjpos, y, hy⟩ := hpos i.val j hj
        have hpos1 : ∀ (k : Nat) (u : Usize), st1.val[k]? = some u → u.val + k ≤ v.val ∧
            ∃ y, ValueRep nodes heap u.val y := by
          intro k u hu
          rw [hst1v] at hu
          rw [List.getElem?_take] at hu
          split at hu
          · exact hpos k u hu
          · exact absurd hu (by simp)
        have hiff1 : x.Rigid ↔ (∀ u ∈ st1.val, ∀ z, ValueRep nodes heap u.val z → z.Rigid) ∧
            y.Rigid := by
          rw [hiff, hsplit, hst1v]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · intro h
            exact ⟨fun u hu z hz => h u (Or.inl hu) z hz, h j (Or.inr rfl) y hy⟩
          · rintro ⟨h1, h2⟩ u (hu | rfl) z hz
            · exact h1 u hu z hz
            · exact Lists.valueFun hy z hz ▸ h2
        have hsum : (st.val.map fun j => 3 ^ j.val).sum =
            (st1.val.map fun j => 3 ^ j.val).sum + 3 ^ j.val := by
          rw [hst1v, ← sum_pow_one, ← hsplit]
        generalize hjn : j.val = jn at hy
        cases hy with
        | bool hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar (by simp [view])⟩⟩,
            by simp⟩, ?_⟩
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | num hc | radical hc | pair hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar (by simp [view])⟩⟩,
            by simp⟩, ?_⟩
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | @amt _ _ _ _ _ n hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar ?_⟩⟩,
            by simp⟩, ?_⟩
          · cases n <;> simp [view]
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | text hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨hpos1, fun _ => hiff1.trans ⟨fun h => h.1, fun h => ⟨h, .scalar (by simp [view])⟩⟩,
            by simp⟩, ?_⟩
          simp only [rigidMeasure, ↓reduceIte, hsum]
          have : 0 < 3 ^ j.val := Nat.pow_pos (by omega)
          omega
        | @range _ a b xa xb hc ha hb =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok]
          simp only
          have hparts := hw.2.1 j.val _ hc
          have hab : a.val < j.val ∧ b.val < j.val :=
            ⟨hparts a.val (by simp [cellParts]), hparts b.val (by simp [cellParts])⟩
          have hst1l : st1.val.length = i.val := by rw [hst1v]; simp; omega
          obtain ⟨st2, hst2, hst2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st1 a
            (by rw [hst1l]; omega))
          rw [hst2, bind_ok]
          obtain ⟨st3, hst3, hst3v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st2 b
            (by rw [hst2v]; simp; omega))
          rw [hst3, bind_ok, spec_ok]
          have hst3' : st3.val = st1.val ++ [a, b] := by rw [hst3v, hst2v]; simp
          refine ⟨⟨?_, ?_, by simp⟩, ?_⟩
          · intro k u hu
            rw [hst3'] at hu
            by_cases hk : k < i.val
            · rw [List.getElem?_append_left (by omega)] at hu
              exact hpos1 k u hu
            · rw [List.getElem?_append_right (by omega), hst1l] at hu
              have : k - i.val = 0 ∨ k - i.val = 1 := by
                rcases Nat.lt_or_ge (k - i.val) 2 with h | h
                · omega
                · rw [List.getElem?_eq_none (by simp; omega)] at hu
                  exact absurd hu (by simp)
              rcases this with h0 | h1
              · rw [h0] at hu; simp at hu; subst hu
                exact ⟨by omega, xa, ha⟩
              · rw [h1] at hu; simp at hu; subst hu
                exact ⟨by omega, xb, hb⟩
          · intro _
            rw [hiff1, rigid_range, hst3']
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨h1, h2a, h2b⟩ u (hu | rfl | rfl) z hz
              · exact h1 u hu z hz
              · exact Lists.valueFun ha z hz ▸ h2a
              · exact Lists.valueFun hb z hz ▸ h2b
            · intro h
              exact ⟨fun u hu z hz => h u (Or.inl hu) z hz, h a (Or.inr (Or.inl rfl)) xa ha,
                h b (Or.inr (Or.inr rfl)) xb hb⟩
          · simp only [rigidMeasure, ↓reduceIte, hsum, hst3', sum_pow_append]
            have := pow3_two hab.1 hab.2
            omega
        | list hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨hpos1, by simp, fun _ h => ?_⟩, by simp [rigidMeasure]⟩
          exact not_rigid (by simp [view]) (by simp) (hiff1.mp h).2
        | inst hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨hpos1, by simp, fun _ h => ?_⟩, by simp [rigidMeasure]⟩
          exact not_rigid (by simp [view]) (by simp) (hiff1.mp h).2
        | keyed hc =>
          rw [← hjn] at hc
          rw [given_index_cell heap j _ hc, bind_ok, spec_ok]
          refine ⟨⟨hpos1, by simp, fun _ h => ?_⟩, by simp [rigidMeasure]⟩
          exact not_rigid (by simp [view]) (by simp) (hiff1.mp h).2
  · refine ⟨?_, fun _ => ?_, by simp⟩
    · intro k u hu
      rw [hs0'] at hu
      cases k with
      | zero => simp at hu; subst hu; exact ⟨by simp, x, hx⟩
      | succ k => simp at hu
    · rw [hs0']
      simp only [List.mem_singleton]
      constructor
      · rintro h u rfl z hz
        exact Lists.valueFun hx z hz ▸ h
      · intro h
        exact h v rfl x hx

/-! ## `has_present` -/

/-- A requirement of the Rust is `Present` exactly when the requirement it stands for is
`present`. -/
theorem reqRep_present {nodes : List ir.program.Node} {heap : eval.heap.Heap} {r : eval.heap.Req}
    {q : Requirement} (h : ReqRep nodes heap r q) : r = .Present ↔ q = .present := by
  constructor
  · rintro rfl
    cases q <;> simp [ReqRep] at h ⊢
  · rintro rfl
    cases r <;> simp [ReqRep] at h ⊢

/-- `has_present`: whether a violation has a `present` source (`Outcome.HasPresent`). -/
theorem has_present_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {ss : List Source} (h : SourcesRep nodes heap v.val ss) :
    eval.query.table.has_present heap v ⦃ b => b = true ↔ ∃ s ∈ ss, s.requirement = .present ⦄ := by
  obtain ⟨sp, hc, hin, hf⟩ := h
  unfold eval.query.table.has_present
  have hso : eval.heap.Heap.sources_of heap v ⦃ r => r.val = S1OutSrcs heap (.Violation v) ⦄ :=
    s1_sources_of heap (.Violation v) ⟨sp, hc, hin⟩
  obtain ⟨L, hL, hLv⟩ := spec_imp_exists hso
  simp only [S1OutSrcs, hc] at hLv
  rw [hL, bind_ok]
  have hf' : List.Forall₂ (SourceRep nodes heap) (L.val.map (·.val)) ss := by
    rw [hLv]; exact hf
  have hlen : L.val.length = ss.length := by
    have := hf'.length_eq; simpa using this
  unfold eval.query.table.has_present_loop
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => (if q.1 then 0 else 1) + (L.val.length - q.2.val))
    (inv := fun q => q.2.val ≤ L.val.length ∧
      (q.1 = true ↔ ∃ s ∈ ss.take q.2.val, s.requirement = .present))
  · rintro ⟨fd, k⟩ ⟨hk, hfd⟩
    dsimp only at hk hfd ⊢
    unfold eval.query.table.has_present_loop.body
    cases fd with
    | true =>
      simp only [↓reduceIte, spec_ok, true_iff]
      obtain ⟨s, hs, hsp⟩ := hfd.mp rfl
      exact ⟨s, List.mem_of_mem_take hs, hsp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnone : ¬ ∃ s ∈ ss.take k.val, s.requirement = .present := fun h => by
        simpa using hfd.mpr h
      by_cases hlt : k < Slice.len L
      · simp only [hlt, ↓reduceIte]
        have hlt' : k.val < L.val.length := by
          have e := Slice.len_val L
          have : k.val < (Slice.len L).val := hlt
          rw [e] at this; exact this
        obtain ⟨u, hu⟩ : ∃ u, L.val[k.val]? = some u := ⟨_, List.getElem?_eq_getElem hlt'⟩
        rw [slice_index_ok hu, bind_ok]
        have hkss : k.val < ss.length := by omega
        obtain ⟨src, hsrc⟩ : ∃ src, ss[k.val]? = some src := ⟨_, List.getElem?_eq_getElem hkss⟩
        obtain ⟨uu, huu, hrep⟩ := Lists.forall₂_getElem?_right hf' hsrc
        have huu' : uu = u.val := by
          rw [List.getElem?_map, hu] at huu; simp at huu; exact huu.symm
        subst huu'
        obtain ⟨j, r, subj, q, hcell, hsq, hr⟩ : ∃ j r subj q,
            heap.cells.val[u.val]? = some (.Source j r) ∧ src = ⟨subj, q⟩ ∧
              ReqRep nodes heap r q := by
          cases hrep with
          | mk h hs hr => exact ⟨_, _, _, _, h, rfl, hr⟩
        rw [given_index_cell heap u _ hcell, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by
          have : L.val.length ≤ Usize.max := L.property
          simp; omega)
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        have htake : ss.take k1.val = ss.take k.val ++ [src] := by
          rw [hk1', List.take_succ_eq_append_getElem hkss]
          rw [List.getElem?_eq_getElem hkss] at hsrc
          rw [Option.some.inj hsrc]
        have hpre := reqRep_present hr
        have hq : src.requirement = q := by rw [hsq]
        simp only
        have hk1l : k1.val ≤ L.val.length := by omega
        split <;> (rw [bind_ok, hk1, bind_ok, spec_ok]; refine ⟨⟨hk1l, ?_⟩, ?_⟩) <;>
          first
          | (show (if _ then 0 else 1) + (L.val.length - k1.val) < 1 + (L.val.length - k.val)
             simp only [↓reduceIte, Bool.false_eq_true]; omega)
          | (simp only [htake, List.mem_append, List.mem_singleton, true_iff]
             exact ⟨src, Or.inr rfl, by rw [hq]; exact hpre.mp rfl⟩)
          | (simp only [htake, List.mem_append, List.mem_singleton, Bool.false_eq_true, false_iff]
             rintro ⟨s, hs | rfl, hsp⟩
             · exact hnone ⟨s, hs, hsp⟩
             · rw [hq] at hsp; exact absurd (hpre.mpr hsp) (by simp))
      · simp only [hlt, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        have hk' : k.val = ss.length := by
          have e := Slice.len_val L
          have : ¬ k.val < (Slice.len L).val := hlt
          rw [e] at this
          have : ¬ k.val < L.val.length := this
          omega
        rw [hk', List.take_length] at hnone
        exact hnone
  · exact ⟨by simp, by simp⟩

/-! ## `Rep::of_outcome` and `Rep::add` -/

theorem ofOutcome_size (O : Outcome) : (ARep.ofOutcome O).size ≤ 1 := by
  cases O with
  | violation ss hne =>
    simp only [ARep.ofOutcome]
    split <;> simp [ARep.size, ARep.parts, AParts.size, AParts.empty]
  | val v =>
    simp only [ARep.ofOutcome]
    split
    · simp [ARep.size, ARep.parts, AParts.size, AParts.empty]
    · cases v <;> simp [ARep.size, ARep.parts, AParts.size]

/-- The parts with one value in the set `p.other`, `p.lists` or `p.insts` of empty parts. -/
theorem idSet_insert_one {s : eval.query.table.IdSet} (h : IdSetRep s []) (v : Usize) :
    eval.query.table.IdSet.insert s v ⦃ r => IdSetRep r.2 [v.val] ⦄ := by
  refine spec_mono (idSet_insert_spec h v (by simp; scalar_tac)) ?_
  rintro r ⟨-, hr⟩
  simpa using hr

/-- `Rep::of_outcome` on a well formed heap: `ARep.ofOutcome`. -/
theorem rep_of_outcome_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {o : eval.outcome.Outcome} {O : Outcome}
    (h : OutcomeRep nodes heap o O) :
    eval.query.table.Rep.of_outcome heap o ⦃ r => RepRep nodes heap r (ARep.ofOutcome O) ⦄ := by
  unfold eval.query.table.Rep.of_outcome
  cases h with
  | @violation v ss hne hs =>
    obtain ⟨b, hb, hbv⟩ := spec_imp_exists (has_present_spec hs)
    simp only
    rw [hb, bind_ok]
    obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
    have hhp : (Outcome.violation ss hne).HasPresent ↔ ∃ s ∈ ss, s.requirement = .present := by
      simp [Outcome.HasPresent, Outcome.sources]
    cases b with
    | true =>
      simp only [↓reduceIte]
      rw [hp, bind_ok, spec_ok]
      have : (Outcome.violation ss hne).HasPresent := hhp.mpr (hbv.mp rfl)
      simp only [ARep.ofOutcome, this, ↓reduceIte]
      exact hpr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hp, bind_ok, spec_ok]
      have : ¬ (Outcome.violation ss hne).HasPresent := fun h => by
        simpa using hbv.mpr (hhp.mp h)
      simp only [ARep.ofOutcome, this, ↓reduceIte]
      exact ⟨rfl, hpr⟩
  | @val v x hx =>
    obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_rigid_spec hw hx)
    simp only
    rw [hb, bind_ok]
    cases b with
    | true =>
      simp only [↓reduceIte, spec_ok]
      have : x.Rigid := hbv.mp rfl
      simp only [ARep.ofOutcome, this, ↓reduceIte]
      exact hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnr : ¬ x.Rigid := fun h => by simpa using hbv.mpr h
      obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
      rw [hp, bind_ok]
      obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := hpr
      cases hlf; cases hif; cases hof
      have hx' := hx
      generalize hvn : v.val = vn at hx'
      cases hx' with
      | bool hc => exact absurd (.scalar (by simp [view])) hnr
      | num hc | radical hc | pair hc => exact absurd (.scalar (by simp [view])) hnr
      | @amt _ _ _ _ _ n hc => exact absurd (.scalar (by cases n <;> simp [view])) hnr
      | text hc => exact absurd (.scalar (by simp [view])) hnr
      | range hc ha hb =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one ho v)
        rw [hs1, bind_ok]
        show (ok (eval.query.table.Rep.Plain false
          ({ lists := p.lists, insts := p.insts, other := s1 } : eval.query.table.Parts)) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[], hl, .nil⟩, ⟨[], hi, .nil⟩, ⟨[v.val], hs1r, .cons hx .nil⟩⟩
      | list hc =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one hl v)
        rw [hs1, bind_ok]
        show (ok (eval.query.table.Rep.Plain false
          ({ lists := s1, insts := p.insts, other := p.other } : eval.query.table.Parts)) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[v.val], hs1r, .cons hx .nil⟩, ⟨[], hi, .nil⟩, ⟨[], ho, .nil⟩⟩
      | inst hc =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one hi v)
        rw [hs1, bind_ok]
        show (ok (eval.query.table.Rep.Plain false
          ({ lists := p.lists, insts := s1, other := p.other } : eval.query.table.Parts)) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[], hl, .nil⟩, ⟨[v.val], hs1r, .cons hx .nil⟩, ⟨[], ho, .nil⟩⟩
      | keyed hc =>
        rw [← hvn] at hc
        rw [given_index_cell heap v _ hc, bind_ok]
        simp only
        obtain ⟨⟨_, s1⟩, hs1, hs1r⟩ := spec_imp_exists (idSet_insert_one hl v)
        rw [hs1, bind_ok]
        show (ok (eval.query.table.Rep.Plain false
          ({ lists := s1, insts := p.insts, other := p.other } : eval.query.table.Parts)) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        simp only [ARep.ofOutcome, hnr, ↓reduceIte]
        exact ⟨rfl, ⟨[v.val], hs1r, .cons hx .nil⟩, ⟨[], hi, .nil⟩, ⟨[], ho, .nil⟩⟩

/-- `Rep::add`: the join with the closed set of one more outcome. -/
theorem rep_add_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (eqv : Value → Value → Bool)
    (heqv : ∀ (i j : Usize) (x y : Value), ValueRep nodes heap i.val x → ValueRep nodes heap j.val y →
      (eqv x y = true ↔ i = j))
    {rep : eval.query.table.Rep} {A : ARep} (ha : RepRep nodes heap rep A)
    {o : eval.outcome.Outcome} {O : Outcome} (ho : OutcomeRep nodes heap o O)
    (hroom : A.size + 3 ≤ Usize.max) :
    eval.query.table.Rep.add heap rep o ⦃ r => ∃ C, RepRep nodes heap r C ∧
      ARep.Same C (ARep.join eqv A (ARep.ofOutcome O)) ⦄ := by
  unfold eval.query.table.Rep.add
  obtain ⟨one, h1, h1r⟩ := spec_imp_exists (rep_of_outcome_spec hw ho)
  rw [h1, bind_ok]
  have := ofOutcome_size O
  exact rep_join_spec eqv heqv ha h1r (by omega)

end Lemma.Link.QueryTable
