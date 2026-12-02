module
public import Proofs.Steps.ListsIntern
public import Proofs.Math.LinkExact
public import Proofs.Encode.TyReps

/-! Package S3: `Heap::intern` for numbers, amounts and frames, and `frame_extend`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem measRep_inj {m m' : ir.syntax.Meas} {n : Meas} (h : MeasRep m n) (h' : MeasRep m' n) :
    m = m' := by
  cases m <;> cases m' <;> cases n <;> simp_all [MeasRep]
  rename_i v w d
  exact Encode.DimRep.inj h h'

theorem value_num_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (r : math.rationals.Rational) (q : ℚ) (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length < Usize.max) (hv : Rational.Valid r) (hq : Rational.toQ r = q) :
    eval.cells.value_num heap r ⦃ s => Grew nodes heap s.2 1 ∧
      ValueRep nodes s.2.cells.val s.1.val (.num q) ⦄ := by
  unfold eval.cells.value_num
  apply spec_mono (intern_grew heap (.Num r) hwf hlen
    (fun c hc => same_cell_num c r hv (hwf.2.2.2.2.2.2.2.2.2.1 _ _ (List.getElem?_of_mem hc).choose_spec)) ?_ (fun _ => by simp [CellSmallAt]))
  · intro s ⟨hg, hs⟩
    exact ⟨hg, .num hs hv hq⟩
  · intro hne
    refine wf_push_val hwf (by simp [ValKind]) (by simp [cellParts]) hv trivial ?_
    intro j v hj hn hj'
    cases hn
    case num hq' hv' h =>
      rw [getElem_new] at h
      cases h
      have hj'' := repDown hwf.2.1 hj' hj
      cases hj'' with
      | num h2 hv2 hq2 =>
        exact hne _ (List.mem_of_getElem? h2)
          (by rw [Rational.Valid.unique hv2 hv (hq2.trans hv'.symm)])
    all_goals simp_all

theorem amount_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (r : math.rationals.Rational) (m : ir.syntax.Meas) (q : ℚ) (n : Meas)
    (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q) (hm : MeasRep m n) :
    eval.heap.Heap.intern heap (.Amount r m) ⦃ s => Grew nodes heap s.2 1 ∧
      ValueRep nodes s.2.cells.val s.1.val (.amt q n) ⦄ := by
  apply spec_mono (intern_grew heap (.Amount r m) hwf hlen
    (fun c hc => same_cell_amount c r m hv (hwf.2.2.2.2.2.2.2.2.2.1 _ _ (List.getElem?_of_mem hc).choose_spec)) ?_ (fun _ => by simp [CellSmallAt]))
  · intro s ⟨hg, hs⟩
    exact ⟨hg, .amt hs hv hq hm⟩
  · intro hne
    refine wf_push_val hwf (by simp [ValKind]) (by simp [cellParts]) hv trivial ?_
    intro j v hj hn hj'
    cases hn
    case amt hv' hq' hm' h =>
      rw [getElem_new] at h
      cases h
      have hj'' := repDown hwf.2.1 hj' hj
      cases hj'' with
      | amt h2 hv2 hq2 hm2 =>
        have hmeq : _ = m := measRep_inj hm2 hm'
        have hr : _ = r := Rational.Valid.unique hv2 hv (hq2.trans hq'.symm)
        exact hne _ (List.mem_of_getElem? h2) (by rw [hmeq, hr])
    all_goals simp_all

theorem bindsRep_inj {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {n : Nat}
    (hprog : WfExprs nodes)
    (hT : ∀ a b t, a < n → b < n → ThunkRep nodes cs a t → ThunkRep nodes cs b t → a = b)
    (bs : List eval.heap.Bind) :
    ∀ (bs' : List eval.heap.Bind) (bl : List ((Ir.Thunk × Nat) × Expr)),
      BindsRep nodes cs bs bl → BindsRep nodes cs bs' bl →
      (∀ b ∈ bs, b.thunk.val < n) → (∀ b ∈ bs', b.thunk.val < n) → bs = bs' := by
  induction bs with
  | nil =>
    intro bs' bl h h' _ _
    cases h
    cases h'
    rfl
  | cons b xs ih =>
    intro bs' bl h h' hb hb'
    cases h with
    | cons ht hj he hr =>
      cases h' with
      | cons ht' hj' he' hr' =>
        rename_i b' xs'
        have e1 : b.thunk = b'.thunk := UScalar.eq_of_val_eq
          (hT _ _ _ (hb b (by simp)) (hb' b' (by simp)) ht ht')
        have e2 : b.position = b'.position := natRep_inj hj hj'
        have e3 : b.operator = b'.operator := UScalar.eq_of_val_eq (hprog.2.1 _ _ _ he he')
        have e4 : b = b' := by cases b; cases b'; simp_all
        rw [e4, ih xs' _ hr hr' (fun x hx => hb x (by simp [hx])) (fun x hx => hb' x (by simp [hx]))]

theorem frame_extend_loop_spec (old binds : alloc.vec.Vec eval.heap.Bind) (pre : List eval.heap.Bind)
    (k : Usize) (hk : k.val ≤ old.val.length)
    (hcap : pre.length + old.val.length ≤ Usize.max)
    (hb : binds.val = pre ++ old.val.take k.val) :
    eval.cells.frame_extend_loop old binds k ⦃ r => r.val = pre ++ old.val ⦄ := by
  unfold eval.cells.frame_extend_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Bind × Usize) => old.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ old.val.length ∧ q.1.val = pre ++ old.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    unfold eval.cells.frame_extend_loop.body
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hlt' : j.val < old.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have hl : c.val.length < Usize.max := by
        rw [hc]; simp only [List.length_append, List.length_take]; omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = old.val.length := by scalar_tac
      rw [hc, this]; simp
  · exact ⟨hk, hb⟩

theorem bindsRep_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    (bs : List eval.heap.Bind) :
    ∀ (bl : List ((Ir.Thunk × Nat) × Expr)), BindsRep nodes cs bs bl →
      ∀ b ∈ bs, b.thunk.val < cs.length := by
  induction bs with
  | nil => intro bl _ b hb; simp at hb
  | cons b xs ih =>
    intro bl h b' hb'
    cases h with
    | cons ht hj he hr =>
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact thunk_lt ht
      · exact ih _ hr b' hb'

theorem bindsMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') (bs : List eval.heap.Bind) :
    ∀ bl, BindsRep nodes cs bs bl → BindsRep nodes cs' bs bl := by
  induction bs with
  | nil => intro bl h; cases h; exact .nil
  | cons b xs ih =>
    intro bl h
    cases h with
    | cons ht hj he hr => exact .cons (thunkMono hp ht) hj he (ih _ hr)

theorem optNat_inj {a b : Option Usize} {l : Option Nat} (ha : OptNatRep a l) (hb : OptNatRep b l) :
    a = b := by
  cases a <;> cases b <;> cases l <;> simp_all [OptNatRep]
  exact natRep_inj ha hb

theorem frame_extend_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (frame operator thunk j : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (hwf : WfHeap nodes heap.cells.val) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length < Usize.max)
    (hΦ : FrameRep nodes heap.cells.val frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap.cells.val thunk.val t) (hj : NatRep j jl)
    (hcap : ∀ i bs o, heap.cells.val[frame.val]? = some (.Frame i bs o) →
      bs.val.length < Usize.max) :
    eval.cells.frame_extend heap frame operator thunk j ⦃ r => Grew nodes heap r.2 1 ∧
      FrameRep nodes r.2.cells.val r.1.val (Φ.extend op t jl) ⦄ := by
  cases hΦ with
  | mk h hi hb ho =>
    rename_i ij bs o I bl ol
    unfold eval.cells.frame_extend
    rw [given_index_cell heap frame _ h]
    simp only [Std.bind_ok]
    step as ⟨binds, hbinds⟩
    have hbl := hcap ij bs o h
    step with frame_extend_loop_spec bs binds [⟨thunk, j, operator⟩] 0#usize (by simp)
      (by simp; omega) (by simp [hbinds]) as ⟨binds1, hb1⟩
    have hb0 : ∀ b ∈ binds1.val, b.thunk.val < heap.cells.val.length := by
      intro b hb'
      rw [hb1] at hb'
      rcases List.mem_append.mp hb' with hb' | hb'
      · simp at hb'; subst hb'; exact thunk_lt ht
      · exact bindsRep_lt _ _ hb b hb'
    have hbinds1 : BindsRep nodes heap.cells.val binds1.val
        (((t, jl), op) :: bl) := by
      rw [hb1]
      exact .cons ht hj hop hb
    have hfs : CellsSmall heap → CellSmallAt (heap.cells.val.length + 1) (.Frame ij binds1 o) := by
      intro hs
      have := hs _ (List.mem_of_getElem? h)
      simp only [CellSmallAt, hb1]
      simp only at this
      simp only [List.length_append, List.length_singleton]
      omega
    apply spec_mono (intern_grew heap (.Frame ij binds1 o) hwf hlen
      (fun c _ => same_cell_frame c ij binds1 o) ?_ hfs)
    · intro r ⟨hg, hr⟩
      refine ⟨hg, ?_⟩
      exact .mk hr (instanceMono hg.1 hi) (bindsMono hg.1 _ _ hbinds1) ho
    · intro hne
      have hrange : ∀ b ∈ binds1.val, b.operator.val < nodes.length := by
        intro b hb'
        have hold := hwf.2.2.2.2.2.2.2.2.2.2 _ _ h
        rw [hb1] at hb'
        rcases List.mem_append.mp hb' with hb' | hb'
        · simp at hb'; subst hb'; exact expr_lt hop
        · exact hold b hb'
      refine wf_push_frame hwf (by simp [FrameKind]) ?_ trivial hrange ?_
      · intro x hx
        simp only [cellParts, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨b, hb', rfl⟩
        · exact instance_lt hi
        · exact hb0 b hb'
      · intro j' Ψ hj1 hn hj2
        cases hn
        case mk hinst hbind hopt h' =>
          rw [getElem_new] at h'
          cases h'
          have hj3 := frameDown hwf.2.1 hj2 hj1
          cases hj3 with
          | mk h3 hi3 hb3 ho3 =>
            rename_i j3 bs3 o3
            have hinst' := instanceDown hwf.2.1 hinst (instance_lt hi)
            have e1 : j3 = ij := UScalar.eq_of_val_eq (hwf.2.2.2.2.2.1 _ _ _ hi3 hinst')
            have hT : ∀ a b t, a < heap.cells.val.length → b < heap.cells.val.length →
                ThunkRep nodes (heap.cells.val ++ [.Frame ij binds1 o]) a t →
                ThunkRep nodes (heap.cells.val ++ [.Frame ij binds1 o]) b t → a = b := by
              intro a b t ha hb' h1 h2
              exact hwf.2.2.2.2.1 a b t (thunkDown hwf.2.1 h1 ha) (thunkDown hwf.2.1 h2 hb')
            have hb3' : ∀ b ∈ bs3.val, b.thunk.val < heap.cells.val.length := by
              intro b hb'
              have := hwf.2.1 j' _ h3 b.thunk.val (by simp [cellParts]; exact Or.inr ⟨b, hb', rfl⟩)
              omega
            have e2 : bs3.val = binds1.val := bindsRep_inj hprog hT bs3.val binds1.val _
              (bindsMono (cs' := heap.cells.val ++ [.Frame ij binds1 o]) ⟨[.Frame ij binds1 o], rfl⟩ _ _ hb3)
              hbind hb3' hb0
            have e2' : bs3 = binds1 := (alloc.vec.Vec.eq_iff _ _).mpr e2
            have e3 : o3 = o := optNat_inj ho3 hopt
            exact hne _ (List.mem_of_getElem? h3) (by rw [e1, e2', e3])


end Lemma.Link.Lists
