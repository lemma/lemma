module
public import Proofs.Steps.KeyedBasics

/-! `graph::mark_units` and `graph::leads_to`: the targets with the definitions of the units, and
the definitions from whose sites a target is reached along the site edges, as the least fixed point
of the edges (`LeadsE`). `mark_units` marks the definitions of the units; `leads_to` repeats a pass
over the definitions not marked, marking one with an edge to a marked one, until a pass marks none. Then the
marks are closed under the edges back (`Closed`), and every mark has a way to a unit (`Sound`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

/-- The edges of `d` have one to `f` (`site_edges`). -/
def EdgeTo (edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (d f : Nat) : Prop :=
  ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f

/-- From `d` a definition of `U` is reached along the edges. -/
inductive LeadsE (edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (U : Nat → Prop) :
    Nat → Prop where
  | here {d : Nat} (h : U d) : LeadsE edges U d
  | edge {d f : Nat} (he : EdgeTo edges d f) (h : LeadsE edges U f) : LeadsE edges U d

/-- The definition of some unit of `units` is `d`. -/
def UnitDef (units : List (Usize × Usize × Usize)) (d : Nat) : Prop := ∃ x ∈ units, x.1.val = d

theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, v.set i) := by
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, h]

theorem vec_index_mut_usize_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) : alloc.vec.Vec.index_mut_usize v i = ok (x, v.set i) := by
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

theorem vec_index_usize_ok' {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) : alloc.vec.Vec.index_usize v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem slice_index_usize_ok {α : Type} (v : Slice α) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) : Slice.index_usize v i = ok x := by
  simp [Slice.index_usize, h]

theorem slice_len_lt' {T : Type} (v : Slice T) (j : Usize) :
    (j < Slice.len v) ↔ j.val < v.val.length := by
  have : (Slice.len v).val = v.val.length := rfl
  constructor <;> intro h <;> scalar_tac

theorem count_set_true : ∀ (L : List Bool) (d : Nat), L[d]? = some false →
    (L.set d true).count false + 1 = L.count false
  | [], d, h => by simp at h
  | b :: L, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | b :: L, d + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have := count_set_true L d h
    simp only [List.set_cons_succ, List.count_cons]
    omega

theorem count_set_true_le (L : List Bool) (d : Nat) :
    (L.set d true).count false ≤ L.count false := by
  rcases h : L[d]? with _ | b
  · have hd : L.length ≤ d := by simpa using h
    rw [List.set_eq_of_length_le hd]
  · cases b
    · have := count_set_true L d h
      omega
    · have hd : d < L.length := (List.getElem?_eq_some_iff.mp h).1
      have e : L.set d true = L := by
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_set]
        split
        · subst_vars; rw [h]
        · rfl
      rw [e]

theorem getElem?_set_true {L : List Bool} {d j : Nat} {b : Bool}
    (h : (L.set d true)[j]? = some b) : (j = d ∧ b = true) ∨ (j ≠ d ∧ L[j]? = some b) := by
  rw [List.getElem?_set] at h
  split at h
  · subst_vars
    split at h
    · left; simp at h; exact ⟨rfl, h⟩
    · simp at h
  · right; exact ⟨fun e => by subst e; simp at *, h⟩

/-! ## `mark_units`: the definitions of the units join the targets -/

theorem mark_units_loop_spec (units : Slice (Usize × Usize × Usize)) (T : Nat → Prop)
    (targets : Slice Bool) (i : Usize)
    (hU : ∀ x ∈ units.val, x.1.val < targets.val.length) (hi : i.val ≤ units.val.length)
    (hinv : ∀ d b, targets.val[d]? = some b → (b = true ↔ T d ∨ UnitDef (units.val.take i.val) d)) :
    eval.query.graph.mark_units_loop targets units i ⦃ r =>
      r.val.length = targets.val.length ∧
        ∀ d b, r.val[d]? = some b → (b = true ↔ T d ∨ UnitDef units.val d) ⦄ := by
  unfold eval.query.graph.mark_units_loop eval.query.graph.mark_units_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Slice Bool × Usize) => units.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ units.val.length ∧ q.1.val.length = targets.val.length ∧
      ∀ d b, q.1.val[d]? = some b → (b = true ↔ T d ∨ UnitDef (units.val.take q.2.val) d))
  · rintro ⟨L, k⟩ ⟨hk, hL, hI⟩
    dsimp only at hk hL hI ⊢
    by_cases hkn : k.val < units.val.length
    · have hkn' : k < Slice.len units := (slice_len_lt' units k).mpr hkn
      simp only [hkn', ↓reduceIte]
      step with Slice.index_usize_spec units k (by scalar_tac) as ⟨a, b0, c0, hxe⟩
      have hx : units.val[k.val]? = some (a, b0, c0) := by rw [List.getElem?_eq_getElem hkn, hxe]
      have ha : a.val < L.val.length := by rw [hL]; exact hU _ (List.mem_of_getElem? hx)
      have hna : ¬ (a ≥ Slice.len L) := by simp; scalar_tac
      simp only [hna, not_false_eq_true, massert, ↓reduceIte, bind_ok]
      have hLa : L.val[a.val]? = some L.val[a.val] := List.getElem?_eq_getElem ha
      step with Slice.update_spec L a true (by simpa using ha) as ⟨L', hL'⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by simp [hL', hL], fun d b hd => ?_, by omega⟩
      rw [hk1, List.take_add_one, hx]
      simp only [hL', Slice.set_val_eq] at hd
      have hmem : ∀ y, y ∈ units.val.take k.val ++ [(a, b0, c0)] ↔ y ∈ units.val.take k.val ∨
          y = (a, b0, c0) := by simp
      unfold UnitDef
      rcases getElem?_set_true hd with ⟨rfl, rfl⟩ | ⟨hne, hd'⟩
      · simp only [Option.toList_some, true_iff]
        exact Or.inr ⟨(a, b0, c0), by simp, rfl⟩
      · rw [hI d b hd']
        simp only [Option.toList_some, UnitDef]
        apply or_congr_right
        constructor
        · rintro ⟨y, hy, hyd⟩
          exact ⟨y, List.mem_append_left _ hy, hyd⟩
        · rintro ⟨y, hy, hyd⟩
          rcases (hmem y).mp hy with hy | rfl
          · exact ⟨y, hy, hyd⟩
          · exact (hne hyd.symm).elim
    · have hkn' : ¬ k < Slice.len units := fun h => hkn ((slice_len_lt' units k).mp h)
      simp only [hkn', ↓reduceIte, spec_ok]
      have hke : k.val = units.val.length := by omega
      refine ⟨hL, fun d b hd => ?_⟩
      rw [hI d b hd, hke, List.take_length]
  · exact ⟨hi, rfl, hinv⟩

/-- **`mark_units`**: the targets and the definitions of the units. -/
theorem mark_units_spec (targets : Slice Bool) (units : Slice (Usize × Usize × Usize))
    (T : Nat → Prop) (hU : ∀ x ∈ units.val, x.1.val < targets.val.length)
    (hT : ∀ d b, targets.val[d]? = some b → (b = true ↔ T d)) :
    eval.query.graph.mark_units targets units ⦃ r =>
      r.val.length = targets.val.length ∧
        ∀ d b, r.val[d]? = some b → (b = true ↔ T d ∨ UnitDef units.val d) ⦄ :=
  mark_units_loop_spec units T targets 0#usize hU (by simp) (fun d b hd => by
    rw [hT d b hd]
    simp [UnitDef])

/-! ## The pass over the edges of one definition -/

/-- The state of the pass over the edges `es` of `d` (not marked in `L0`) after `k` of them: no
target marked so far, or `d` marked from a marked target. -/
def KState (L0 : List Bool) (d : Nat) (c0 : Bool) (es : List (eval.heap.Seg × Usize)) (k : Nat)
    (q : List Bool × Bool) : Prop :=
  (q.1 = L0 ∧ q.2 = c0 ∧ ∀ x ∈ es.take k, L0[x.2.val]? = some false) ∨
    (q.1 = L0.set d true ∧ q.2 = true ∧ ∃ x ∈ es, L0[x.2.val]? = some true)

theorem leads_k_spec (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Usize)
    (v : alloc.vec.Vec (eval.heap.Seg × Usize)) (hv : edges.val[d.val]? = some v)
    (L0 : List Bool) (hE : ∀ x ∈ v.val, x.2.val < L0.length) (hd : d.val < L0.length)
    (c0 : Bool) (leads : alloc.vec.Vec Bool) (c : Bool) (k : Usize) (hk : k.val ≤ v.val.length)
    (hs : KState L0 d.val c0 v.val k.val (leads.val, c)) :
    eval.query.graph.leads_to_loop0_loop0_loop0 edges leads c d k ⦃ r =>
      KState L0 d.val c0 v.val v.val.length (r.1.val, r.2) ⦄ := by
  unfold eval.query.graph.leads_to_loop0_loop0_loop0
    eval.query.graph.leads_to_loop0_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Bool × Usize) => v.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ v.val.length ∧ KState L0 d.val c0 v.val q.2.2.val (q.1.val, q.2.1))
  · rintro ⟨L, ch, j⟩ ⟨hj, hK⟩
    simp only [KState] at hj hK ⊢
    rw [slice_index_usize_ok edges d hv, bind_ok]
    have hLl : L.val.length = L0.length := by
      rcases hK with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
      simp
    by_cases hjn : j.val < v.val.length
    · have hjn' : j < alloc.vec.Vec.len v := by
        have := alloc.vec.Vec.len_val v; scalar_tac
      simp only [hjn', ↓reduceIte]
      step with alloc.vec.Vec.index_usize_spec v j hjn as ⟨sg, t, hxe⟩
      have hxv : v.val[j.val]? = some (sg, t) := by rw [List.getElem?_eq_getElem hjn, hxe]
      have hmx := List.mem_of_getElem? hxv
      have ht : t.val < L.val.length := by rw [hLl]; exact hE _ hmx
      rw [vec_index_usize_ok' L t (List.getElem?_eq_getElem ht), bind_ok]
      have hd' : d.val < L.val.length := by omega
      have hdL : L.val[d.val]? = some L.val[d.val] := List.getElem?_eq_getElem hd'
      by_cases hb : L.val[t.val] = true
      · simp only [hb, ↓reduceIte]
        rw [vec_index_mut_usize_ok L d hdL, bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [alloc.vec.Vec.set_val_eq]
        right
        rcases hK with ⟨h1, -, -⟩ | ⟨h1, -, hx⟩
        · refine ⟨by rw [h1], (sg, t), hmx, ?_⟩
          rw [← h1, List.getElem?_eq_getElem ht, hb]
        · exact ⟨by rw [h1, List.set_set], hx⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rcases hK with ⟨h1, h2, h3⟩ | h
        · left
          refine ⟨h1, h2, fun y hy => ?_⟩
          rw [hj1, List.take_add_one, hxv] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact h3 y hy
          · simp only [Option.toList_some, List.mem_singleton] at hy
            subst hy
            rw [← h1, List.getElem?_eq_getElem ht]
            simpa using hb
        · exact Or.inr h
    · have hjn' : ¬ j < alloc.vec.Vec.len v := by
        have := alloc.vec.Vec.len_val v; scalar_tac
      simp only [hjn', ↓reduceIte, spec_ok]
      have hje : j.val = v.val.length := by omega
      rw [hje] at hK
      exact hK
  · exact ⟨hk, hs⟩

/-! ## One pass over the definitions -/

/-- After the definitions below `d` of one pass from the marks `L0`: the marks grow, each has a way
to a unit, a change lowers the count of the definitions not marked, and with no change the marks
are `L0` and closed back at the definitions below `d`. -/
def DInv (edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (U : Nat → Prop) (L0 : List Bool)
    (d : Nat) (q : List Bool × Bool) : Prop :=
  q.1.length = L0.length ∧ (∀ j : Nat, L0[j]? = some true → q.1[j]? = some true) ∧
    (∀ j : Nat, q.1[j]? = some true → LeadsE edges U j) ∧ q.1.count false ≤ L0.count false ∧
    (q.2 = true → q.1.count false < L0.count false) ∧
    (q.2 = false → q.1 = L0 ∧
      ∀ d' < d, L0[d']? = some false → ∀ f, EdgeTo edges d' f → L0[f]? = some false)

theorem leads_d_spec (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize))) (n : Usize)
    (U : Nat → Prop) (hn : n.val = edges.val.length)
    (hE : ∀ (d : Nat) v, edges.val[d]? = some v → ∀ x ∈ v.val, x.2.val < edges.val.length)
    (L0 : List Bool) (hL0 : L0.length = n.val) (leads : alloc.vec.Vec Bool) (c : Bool) (d : Usize)
    (hd : d.val ≤ n.val) (hI : DInv edges.val U L0 d.val (leads.val, c)) :
    eval.query.graph.leads_to_loop0_loop0 edges n leads c d ⦃ r =>
      DInv edges.val U L0 n.val (r.1.val, r.2) ⦄ := by
  unfold eval.query.graph.leads_to_loop0_loop0
    eval.query.graph.leads_to_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Bool × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧ DInv edges.val U L0 q.2.2.val (q.1.val, q.2.1))
  · rintro ⟨L, ch, j⟩ ⟨hj, hlen, hmono, hsound, hcnt, hch, hcl⟩
    dsimp only at hj hlen hmono hsound hcnt hch hcl ⊢
    by_cases hjn : j.val < n.val
    · have hjn' : j < n := by scalar_tac
      simp only [hjn', ↓reduceIte]
      have hjL : j.val < L.val.length := by omega
      rw [kd_vec_index L j hjL, bind_ok]
      by_cases hb : L.val[j.val] = true
      · simp only [hb, ↓reduceIte]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ⟨hlen, hmono, hsound, hcnt, hch, fun h => ⟨(hcl h).1, ?_⟩⟩, by omega⟩
        intro d' hd' h0 f hf
        rw [hj1] at hd'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hd' | rfl
        · exact (hcl h).2 d' hd' h0 f hf
        · rw [← (hcl h).1, List.getElem?_eq_getElem hjL, hb] at h0
          cases h0
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hjE : j.val < edges.val.length := by omega
        have hv : edges.val[j.val]? = some edges.val[j.val] := List.getElem?_eq_getElem hjE
        have hLj : L.val[j.val]? = some false := by
          rw [List.getElem?_eq_getElem hjL]; simpa using hb
        refine spec_bind (leads_k_spec edges j _ hv L.val
          (fun x hx => by rw [hlen, hL0, hn]; exact hE _ _ hv x hx) hjL ch L ch 0#usize
          (by simp) (Or.inl ⟨rfl, rfl, by simp⟩)) ?_
        rintro ⟨L1, ch1⟩ hK
        simp only [KState] at hK
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rcases hK with ⟨h1, h2, h3⟩ | ⟨h1, h2, x, hx, hxt⟩
        · rw [h1, h2]
          refine ⟨hlen, hmono, hsound, hcnt, hch, fun h => ⟨(hcl h).1, ?_⟩⟩
          intro d' hd' h0 f hf
          rw [hj1] at hd'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hd' | rfl
          · exact (hcl h).2 d' hd' h0 f hf
          · obtain ⟨v', hv', y, hy, rfl⟩ := hf
            rw [hv] at hv'
            cases hv'
            rw [← (hcl h).1]
            exact h3 y (by simpa using hy)
        · rw [h1, h2]
          have hc1 := count_set_true L.val j.val hLj
          unfold DInv
          dsimp only
          refine ⟨by simp [hlen], fun i hi => ?_, fun i hi => ?_, by omega, fun _ => by omega,
            fun h => absurd h (by simp)⟩
          · rw [List.getElem?_set]
            split
            · subst_vars; simp
            · exact hmono i hi
          · rcases getElem?_set_true hi with ⟨rfl, -⟩ | ⟨-, hi'⟩
            · exact .edge ⟨_, hv, x, hx, rfl⟩ (hsound _ hxt)
            · exact hsound i hi'
    · have hjn' : ¬ j < n := by scalar_tac
      simp only [hjn', ↓reduceIte, spec_ok]
      have hje : j.val = n.val := by omega
      rw [hje] at hcl
      exact ⟨hlen, hmono, hsound, hcnt, hch, hcl⟩
  · exact ⟨hd, hI⟩

/-! ## `leads_to` -/

/-- The marks are closed back along the edges: a definition not marked has no edge to a marked
one. -/
def Closed (edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (L : List Bool) : Prop :=
  ∀ d f : Nat, L[d]? = some false → EdgeTo edges d f → L[f]? = some false

theorem leads_outer_spec (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize))) (n : Usize)
    (U : Nat → Prop) (hn : n.val = edges.val.length)
    (hE : ∀ (d : Nat) v, edges.val[d]? = some v → ∀ x ∈ v.val, x.2.val < edges.val.length)
    (leads : alloc.vec.Vec Bool) (c : Bool) (hl : leads.val.length = n.val)
    (hbase : ∀ j, j < n.val → U j → leads.val[j]? = some true)
    (hsound : ∀ j : Nat, leads.val[j]? = some true → LeadsE edges.val U j)
    (hcl : c = false → Closed edges.val leads.val) :
    eval.query.graph.leads_to_loop0 edges n leads c ⦃ r =>
      r.val.length = n.val ∧ ∀ d b, r.val[d]? = some b → (b = true ↔ LeadsE edges.val U d) ⦄ := by
  unfold eval.query.graph.leads_to_loop0 eval.query.graph.leads_to_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Bool) =>
      q.1.val.count false + (if q.2 then 1 else 0))
    (inv := fun q => q.1.val.length = n.val ∧ (∀ j, j < n.val → U j → q.1.val[j]? = some true) ∧
      (∀ j : Nat, q.1.val[j]? = some true → LeadsE edges.val U j) ∧
      (q.2 = false → Closed edges.val q.1.val))
  · rintro ⟨L, ch⟩ ⟨hlen, hb, hs, hc⟩
    dsimp only at hlen hb hs hc ⊢
    cases ch with
    | true =>
      simp only [↓reduceIte]
      step with leads_d_spec edges n U hn hE L.val hlen L false 0#usize (by simp)
        ⟨rfl, fun _ h => h, hs, le_rfl, fun h => absurd h (by simp),
          fun _ => ⟨rfl, fun _ h => absurd h (by simp)⟩⟩ as ⟨L1, ch1, hD⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
      dsimp only at h1 h2 h3 h4 h5 h6
      refine ⟨by omega, fun j hj hu => h2 j (hb j hj hu), h3, fun h => ?_, ?_⟩
      · obtain ⟨he, hcl'⟩ := h6 h
        rw [he]
        intro d f hd hf
        have hdn : d < n.val := by
          have := (List.getElem?_eq_some_iff.mp hd).1
          omega
        exact hcl' d hdn hd f hf
      · cases ch1 with
        | true => have := h5 rfl; simp; omega
        | false => rw [(h6 rfl).1]; simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨hlen, fun d b hd => ⟨fun hbt => hs d (hbt ▸ hd), fun hL => ?_⟩⟩
      have key : ∀ d', LeadsE edges.val U d' → d' < n.val → L.val[d']? = some true := by
        intro d' h
        induction h with
        | here hu => exact fun hd' => hb _ hd' hu
        | @edge d0 f he _ ih =>
          intro hd0
          obtain ⟨v, hv, x, hx, rfl⟩ := he
          have hf : x.2.val < n.val := by rw [hn]; exact hE _ _ hv x hx
          have hft := ih hf
          rcases hL0 : L.val[d0]? with _ | b0
          · exact absurd hL0 (by rw [List.getElem?_eq_getElem (by omega)]; simp)
          · cases b0
            · have := hc rfl d0 x.2.val hL0 ⟨v, hv, x, hx, rfl⟩
              rw [hft] at this
              cases this
            · rfl
      have hdn : d < n.val := by
        have := (List.getElem?_eq_some_iff.mp hd).1
        omega
      have := key d hL hdn
      rw [hd] at this
      exact Option.some.inj this
  · exact ⟨hl, hbase, hsound, hcl⟩

/-- **`leads_to`**: the marks of the definitions from which a marked target is reached along the
edges (`LeadsE`), one per definition. -/
theorem leads_to_spec (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (targets : alloc.vec.Vec Bool) (hl : targets.val.length = edges.val.length)
    (hE : ∀ (d : Nat) v, edges.val[d]? = some v → ∀ x ∈ v.val, x.2.val < edges.val.length) :
    eval.query.graph.leads_to edges targets ⦃ r =>
      r.val.length = edges.val.length ∧ ∀ d b, r.val[d]? = some b →
        (b = true ↔ LeadsE edges.val (fun j => targets.val[j]? = some true) d) ⦄ := by
  unfold eval.query.graph.leads_to
  have hn : (Slice.len edges).val = edges.val.length := rfl
  have hne : ¬ ((alloc.vec.Vec.len targets != Slice.len edges) = true) := by
    simp only [bne_iff_ne, ne_eq, not_not]
    apply UScalar.eq_of_val_eq
    simp [hl, hn]
  simp only [hne, massert]
  simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  refine spec_mono (leads_outer_spec edges (Slice.len edges) (fun j => targets.val[j]? = some true)
    hn hE targets true (by rw [hl, hn]) (fun j _ hu => hu) (fun j hj => .here hj)
    (fun h => absurd h (by simp))) ?_
  rintro r ⟨h1, h2⟩
  exact ⟨by rw [h1, hn], h2⟩

end Lemma.Link.QueryWorld
