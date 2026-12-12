module
public import Proofs.Query.RustGraphKnownRowRoom
public import Proofs.Query.RustGraphKnownRowKeys
public import Proofs.Query.RustWorldDemand
public import Proofs.Query.RustWorldGlobalDet

/-! Part C6b of goal 5: the loop of `consults_rows` over the row keys of a supplied value
(`rows_loop_spec`). Each key with at most `rows_limit` rows that the ends keep (every key for
`Ends::All`, a key of a member with a fallback for `Ends::Fallback`, `key_of_fallback`) is a direct
run from the start to the end node (`direct_step`); the direct runs added spell exactly these keys. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph

/-- The keys that the ends keep: every key (`Ends::All`), or the keys of a member whose `given` has
a fallback (`Ends::Fallback`). -/
def EndsF (P : Program) (A : Annotations) : eval.query.graph.Ends → Key → Prop
  | .All => fun _ => True
  | .Fallback => (Evidence.ofPlan P A).KeyOfFallback P

/-- The labels that the ends take: every label (`Ends::All`), or the members with a fallback
(`Ends::Fallback`). -/
def EndsSel (P : Program) : eval.query.graph.Ends → Nat → Nat → Prop
  | .All => fun _ _ => True
  | .Fallback => HasFallback P

/-- The keys of the path ids `ids` with at most `RL` rows that `F` keeps. -/
def RowsOf (heap : eval.heap.Heap) (ids : List Usize) (RL : Nat) (F : Key → Prop) (k : Key) :
    Prop :=
  ∃ id ∈ ids, ∃ κ, PathRep heap id.val κ ∧ k = κ ∧ Key.rows κ ≤ RL ∧ F κ

theorem rowsOf_snoc {heap : eval.heap.Heap} {ids : List Usize} {id : Usize} {RL : Nat}
    {F : Key → Prop} {κ : Key} (hκ : PathRep heap id.val κ) (k : Key) :
    RowsOf heap (ids ++ [id]) RL F k ↔ RowsOf heap ids RL F k ∨
      (k = κ ∧ Key.rows κ ≤ RL ∧ F κ) := by
  unfold RowsOf
  constructor
  · rintro ⟨i, hi, κ', h1, h2, h3, h4⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact Or.inl ⟨i, hi, κ', h1, h2, h3, h4⟩
    · rw [List.mem_singleton.mp hi] at h1
      obtain rfl := QueryWorld.pathRep_fun hκ h1
      exact Or.inr ⟨h2, h3, h4⟩
  · rintro (⟨i, hi, κ', h1, h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
    · exact ⟨i, List.mem_append_left _ hi, κ', h1, h2, h3, h4⟩
    · exact ⟨id, List.mem_append_right _ (List.mem_singleton_self _), κ, hκ, h2, h3, h4⟩

/-- The direct runs of keys spell those keys. -/
theorem direct_snoc {dnew : List BRun} {κ : Key} (hz : Segment.position 0 ∉ κ) {E : Nat}
    (k : Key) :
    (∃ q ∈ dnew ++ [(0, κ.map SegPat.ofSegment, E)], List.Forall₂ SegPat.Spells q.2.1 k) ↔
      (∃ q ∈ dnew, List.Forall₂ SegPat.Spells q.2.1 k) ∨ k = κ := by
  constructor
  · rintro ⟨q, hq, hs⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨q, hq, hs⟩
    · rw [List.mem_singleton.mp hq] at hs
      exact Or.inr ((spells_ofSegment hz).mp hs)
  · rintro (⟨q, hq, hs⟩ | rfl)
    · exact ⟨q, List.mem_append_left _ hq, hs⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (spells_ofSegment hz).mpr rfl⟩

section Loop

variable {a : AClosed} {gsel : List AGiven} {direct : List BRun} {walks : List WPart}
  {root Lr : Nat}

/-- What the loop over the row keys keeps after the keys before `j`. -/
def RowInv (nodes : List ir.program.Node) (heap1 : eval.heap.Heap) (keys : List Usize) (RL : Nat)
    (F : Key → Prop) (pool : Finset Key) (N : Nat) (a : AClosed) (gsel : List AGiven) (direct : List BRun)
    (walks : List WPart) (root Lr : Nat)
    (q : eval.heap.Heap × eval.query.graph.GraphBuilder × Usize) : Prop :=
  q.2.2.val ≤ keys.length ∧ HeapExtends heap1 q.1 ∧ WfHeap nodes q.1 ∧
    q.1.cells.val.length ≤ heap1.cells.val.length ∧
    ∃ dnew A E, PState a gsel (direct ++ dnew) walks root Lr q.2.1 A E ∧
      Sz q.2.1 (N + rowParts pool (direct ++ dnew)) ∧
      ∀ k, (∃ r ∈ dnew, List.Forall₂ SegPat.Spells r.2.1 k) ↔ RowsOf heap1 (keys.take q.2.2.val) RL F k

/-- **The loop of `consults_rows` over the row keys.** -/
theorem rows_loop_spec {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {P : Program} {An : Annotations} (hca : Encode.CtxAgree ctx P An)
    (ends : eval.query.graph.Ends) (RL : Usize) (keys : alloc.vec.Vec Usize) {heap1 : eval.heap.Heap}
    (hw1 : WfHeap nodes heap1) {pool : Finset Key} {N : Nat}
    (hk : ∀ id ∈ keys.val, ∃ κ, PathRep heap1 id.val κ ∧ κ ≠ [] ∧ Segment.position 0 ∉ κ ∧
      (Key.rows κ ≤ RL.val → κ ∈ pool))
    {b0 : eval.query.graph.GraphBuilder} {A0 : Built} {E0 : Nat}
    (I0 : PState a gsel direct walks root Lr b0 A0 E0) (hS0 : Sz b0 (N + rowParts pool direct))
    (hroom : N + (∑ k ∈ pool, k.length) + 3 ≤ Usize.max) :
    eval.query.graph.consults_rows_loop ctx.program ctx.annotations ctx.tables ctx.request heap1
      b0 ends RL keys 0#usize ⦃ r =>
      HeapExtends heap1 r.1 ∧ WfHeap nodes r.1 ∧
      r.1.cells.val.length ≤ heap1.cells.val.length ∧
      ∃ dnew A E, PState a gsel (direct ++ dnew) walks root Lr r.2 A E ∧ Sz r.2 (N + rowParts pool (direct ++ dnew)) ∧
        ∀ k, (∃ q ∈ dnew, List.Forall₂ SegPat.Spells q.2.1 k) ↔
          RowsOf heap1 keys.val RL.val (EndsF P An ends) k ⦄ := by
  unfold eval.query.graph.consults_rows_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × eval.query.graph.GraphBuilder × Usize =>
      keys.val.length - q.2.2.val)
    (inv := RowInv nodes heap1 keys.val RL.val (EndsF P An ends) pool N a gsel direct walks root Lr)
  · rintro ⟨heap, b, j⟩ ⟨hj, hx, hw, hc, dnew, A, E, I, hS, hsem⟩
    dsimp only at hj hx hw hc I hS hsem ⊢
    unfold eval.query.graph.consults_rows_loop.body
    by_cases hlt : j < alloc.vec.Vec.len keys
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < keys.val.length := by simpa [alloc.vec.Vec.len] using hlt
      obtain ⟨id, hid⟩ : ∃ id, keys.val[j.val]? = some id := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hid, bind_ok]
      obtain ⟨κ, hκ1, hne, hz, member⟩ := hk id (List.mem_of_getElem? hid)
      have hκ : PathRep heap id.val κ := pathRep_mono hx hκ1
      have htake : keys.val.take (j.val + 1) = keys.val.take j.val ++ [id] := by
        rw [List.take_add_one, hid]; rfl
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize)
        (by have := keys.property; simp; omega)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine spec_bind (QueryWorld.key_rows_spec heap hw id κ hκ) ?_
      intro i2 hi2
      refine spec_bind (Pₘ := fun p : eval.heap.Heap × eval.query.graph.GraphBuilder =>
        HeapExtends heap p.1 ∧ WfHeap nodes p.1 ∧
        p.1.cells.val.length ≤ heap.cells.val.length ∧
        ∃ dnew' A' E', PState a gsel (direct ++ dnew') walks root Lr p.2 A' E' ∧
          Sz p.2 (N + rowParts pool (direct ++ dnew')) ∧
          ∀ k, (∃ r ∈ dnew', List.Forall₂ SegPat.Spells r.2.1 k) ↔
            RowsOf heap1 (keys.val.take (j.val + 1)) RL.val (EndsF P An ends) k) ?_ ?_
      · -- the key: a direct run, or none
        have hsemK : ¬ (Key.rows κ ≤ RL.val ∧ EndsF P An ends κ) →
            ∀ k, (∃ r ∈ dnew, List.Forall₂ SegPat.Spells r.2.1 k) ↔
              RowsOf heap1 (keys.val.take (j.val + 1)) RL.val (EndsF P An ends) k := by
          intro hno k
          rw [htake, rowsOf_snoc hκ1, ← hsem k]
          constructor
          · exact Or.inl
          · rintro (h | ⟨-, h⟩)
            · exact h
            · exact absurd h hno
        have hsemA : Key.rows κ ≤ RL.val → EndsF P An ends κ → ∀ {E' : Nat}, ∀ k, (∃ r ∈ dnew ++ [(0, κ.map SegPat.ofSegment, E')], List.Forall₂ SegPat.Spells r.2.1 k) ↔
              RowsOf heap1 (keys.val.take (j.val + 1)) RL.val (EndsF P An ends) k := by
          intro h1 h2 E' k
          rw [direct_snoc hz, htake, rowsOf_snoc hκ1, hsem k]
          constructor
          · rintro (h | rfl)
            · exact Or.inl h
            · exact Or.inr ⟨rfl, h1, h2⟩
          · rintro (h | ⟨rfl, -⟩)
            · exact Or.inl h
            · exact Or.inr rfl
        by_cases hr : i2 ≤ RL
        · have hr' : Key.rows κ ≤ RL.val := by rw [← hi2]; exact hr
          simp only [hr, ↓reduceIte]
          rw [ends_eq_all, bind_ok]
          cases ends with
          | All =>
            simp only [isAll, ↓reduceIte]
            refine spec_bind (Encode.path_segments_spec heap hw id κ hκ) ?_
            rintro segs ⟨hsegs, -⟩
            refine row_step_k I hS (alloc.vec.Vec.deref segs)
              (by simpa [alloc.vec.Vec.deref] using hsegs) hne (member hr') hroom ?_
            rintro b' ⟨I', hS'⟩
            rw [spec_ok]
            exact ⟨heapExtends_refl _, hw, le_refl _,
              dnew ++ [(0, κ.map SegPat.ofSegment, E)], _, E, by rw [← List.append_assoc]; exact I',
              by simpa only [List.append_assoc] using hS', hsemA hr' trivial⟩
          | Fallback =>
            simp only [isAll, Bool.false_eq_true, ↓reduceIte]
            refine spec_bind (key_of_fallback_hit hca heap hw id hκ
              ⟨id.val, by rwa [QueryWorld.zeroToOne_of_no_zero hz]⟩) ?_
            rintro ⟨b3, heap2⟩ ⟨same, hb3⟩
            dsimp only at same
            subst heap2
            dsimp only at hb3 ⊢
            rw [QueryWorld.zeroToOne_of_no_zero hz] at hb3
            refine spec_bind (Pₘ := fun gb : eval.query.graph.GraphBuilder =>
              ∃ dnew' A' E', PState a gsel (direct ++ dnew') walks root Lr gb A' E' ∧
                Sz gb (N + rowParts pool (direct ++ dnew')) ∧
                ∀ k, (∃ r ∈ dnew', List.Forall₂ SegPat.Spells r.2.1 k) ↔
                  RowsOf heap1 (keys.val.take (j.val + 1)) RL.val
                    (EndsF P An .Fallback) k) ?_ ?_
            · by_cases hb : b3 = true
              · simp only [hb, ↓reduceIte]
                refine spec_bind (Encode.path_segments_spec heap hw id κ hκ) ?_
                rintro segs ⟨hsegs, -⟩
                refine spec_mono (row_step I hS (alloc.vec.Vec.deref segs)
                  (by simpa [alloc.vec.Vec.deref] using hsegs) hne (member hr') hroom) ?_
                rintro b' ⟨I', hS'⟩
                exact ⟨dnew ++ [(0, κ.map SegPat.ofSegment, E)], _, E,
                  by rw [← List.append_assoc]; exact I', by simpa only [List.append_assoc] using hS',
                  hsemA hr' (by simpa [EndsF] using hb3.mp hb)⟩
              · have hb' : b3 = false := by simpa using hb
                simp only [hb', Bool.false_eq_true, ↓reduceIte, spec_ok]
                exact ⟨dnew, A, E, I, hS, hsemK (fun h => hb (hb3.mpr (by simpa [EndsF] using h.2)))⟩
            · intro gb hgb
              rw [spec_ok]
              refine ⟨heapExtends_refl _, hw, ?_, hgb⟩
              show heap.cells.val.length ≤ heap.cells.val.length
              omega
        · have hr' : ¬ Key.rows κ ≤ RL.val := by rw [← hi2]; exact hr
          simp only [hr, ↓reduceIte, spec_ok]
          exact ⟨heapExtends_refl _, hw, le_refl _, dnew, A, E, I, hS,
            hsemK (fun h => hr' h.1)⟩
      · rintro ⟨heap', b'⟩ ⟨hx', hw', hc', dnew', A', E', I', hS', hsem'⟩
        dsimp only at hx' hw' hc' I' hS' hsem' ⊢
        rw [hj1]
        show (do let j2 ← ok j1; ok (cont (heap', b', j2))) ⦃ _ ⦄
        rw [bind_ok, spec_ok]
        simp only [RowInv]
        refine ⟨⟨by omega, heapExtends_trans hx hx', hw', ?_, dnew', A', E', I', ?_, ?_⟩, by omega⟩
        · omega
        · exact hS'
        · rw [hj1']; exact hsem'
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hje : j.val = keys.val.length := by
        have : ¬ j.val < keys.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      rw [hje, List.take_length] at hsem
      refine ⟨hx, hw, ?_, dnew, A, E, I, hS, hsem⟩
      · exact hc
  · refine ⟨by simp, heapExtends_refl _, hw1, by simp, [], A0, E0, by simpa using I0,
      by simpa using hS0, fun k => ?_⟩
    simp [RowsOf]

end Loop

end Lemma.Link.QueryGraphKnown
