module
public import Proofs.MultiRangeFollowing

/-! Mark all conflicting pairs from a stable sort of the first interval. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir Ir.Execution Lemma.Link.Merge

variable {M : Type} {c : SortHost M} {prior : List Event} {state : M} {limit : Nat}

theorem kd_sweep_composite (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members ranges : Slice Usize)
    (p : Usize) (ps : List Usize) (shape : ranges.val = p :: ps) (K : Nat)
    (hms : ∀ q ∈ ranges.val, ∀ m ∈ members.val, KdRowAt rows rl q.val m.val)
    (hkind : ∀ m ∈ members.val, scKind (kdSt rl p.val m.val) = K)
    (hnd : (members.val.map (·.val)).Nodup)
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length)
    (small : members.val.length ≤ limit) (live : c.Live limit prior state) :
    eval.keyed.sweep_composite c.limbs c.slots heap rows vs members ranges marked state ⦃ r =>
      c.Marked limit prior (fun dst => KdSet marked.val dst.val (fun i => i ∈ members.val.map (·.val) ∧
        ∃ j ∈ members.val.map (·.val), j ≠ i ∧ KdIntervals rl ranges.val i j)) r ⦄ := by
  have ne : 0 < ranges.val.length := by simp [shape]
  have first := hms p (by simp [shape])
  unfold eval.keyed.sweep_composite
  step as ⟨q,hq⟩
  have eq : q = p := by simp [hq,shape]
  rw [eq]
  obtain ⟨⟨r,t⟩,call,result⟩ := spec_imp_exists
    (kd_range_order_spec heap rows vs rl hrows members p K first hkind small live)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Marked,SortHost.Post] using result
  | Ok pair =>
  obtain ⟨starts,order⟩ := pair
  obtain ⟨ready,xs,hxs,hxl,hxv,hperm,hsorted⟩ := result
  have hol : order.val.length = members.val.length := by
    have := hperm.length_eq; simp at this; omega
  have H := kd_sorted_sweep rows rl members p K first hkind hnd order xs hol hxl hxv hperm hsorted
  let ms := members.val.map (·.val)
  let ord := order.val.map (·.val)
  let C := KdIntervals rl ranges.val
  have olen : ord.length = order.val.length := by simp [ord]
  simp only [bind_ok]
  unfold eval.keyed.sweep_composite_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Slice Bool × M × Usize) => order.val.length - s.2.2.val)
    (inv := fun s => c.Live limit prior s.2.1 ∧ s.2.2.val ≤ order.val.length ∧
      KdSet marked.val s.1.val (kdPairs ms ord C s.2.2.val))
  · rintro ⟨mk,host,i⟩ ⟨current,le,marks⟩
    simp only at current le marks ⊢
    unfold eval.keyed.sweep_composite_loop.body
    by_cases more : i < alloc.vec.Vec.len order
    · simp only [more,↓reduceIte]
      have hi : i.val < order.val.length := by scalar_tac
      obtain ⟨⟨res,dst,t⟩,run,post⟩ := spec_imp_exists
        (kd_sweep_following heap rows vs rl hrows members ranges p ps shape starts order xs K
          hms hxs hxl hxv H i hi mk (marks.1.trans hml) current)
      rw [Slice.ext starts.deref starts.slice (deref_val starts),
        Slice.ext order.deref order.slice (deref_val order), run]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Marked] using post
      | Ok accepted =>
      obtain ⟨there,following⟩ := post
      step as ⟨i1,hi1⟩
      refine ⟨there,by omega,?_,by omega⟩
      apply kd_set_congr (kd_set_trans marks following)
      intro x
      rw [hi1]
      change kdPairs ms ord C i.val x ∨ kdFollowing ms ord C i.val order.val.length x ↔ _
      rw [← olen]
      constructor
      · rintro (⟨k,lt,h⟩ | h)
        · exact ⟨k,by omega,h⟩
        · exact ⟨_,Nat.lt_succ_self _,h⟩
      · rintro ⟨k,lt,h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact .inl ⟨k,lt,h⟩
        · exact .inr h
    · simp only [more,↓reduceIte,spec_ok,SortHost.Marked]
      have eq : i.val = ord.length := by rw [olen]; scalar_tac
      rw [eq] at marks
      exact ⟨current,kd_set_congr marks (kd_pairs_done H (by simpa [ms,ord] using hol)
        (fun _ _ _ _ _ h q hq => kd_pc_symm (h q hq)))⟩
  · exact ⟨ready,by simp,kd_set_refl _ (by simp [kdPairs])⟩

end Lemma.Proofs
