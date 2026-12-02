module
public import Proofs.Heap.Same
public import Proofs.Steps.ListsWf
public import Proofs.Heap.RepInj

/-! If a cell that is added to a heap stands for what an old cell stands for, it is equal to the old
cell (the Rust data of a representation are determined by what they stand for, on a heap that is
well formed). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link Lemma.Link.Lists

theorem usize_ext {a b : Usize} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem vec_ext {α : Type} {v w : alloc.vec.Vec α} (h : v.val = w.val) : v = w :=
  (alloc.vec.Vec.eq_iff v w).mpr h

theorem ids_inj {v w : alloc.vec.Vec Usize} (h : ids v = ids w) : v = w :=
  vec_ext ((List.map_injective_iff.mpr (fun (x y : Usize) (hxy : x.val = y.val) =>
    usize_ext hxy)) h)

theorem forall₂_ids_eq {α : Type} {R : Nat → α → Prop}
    (hu : ∀ i j x, R i x → R j x → i = j) {l l' : List Nat} {xs : List α}
    (h : List.Forall₂ R l xs) (h' : List.Forall₂ R l' xs) : l = l' := by
  induction h generalizing l' with
  | nil => cases h'; rfl
  | cons h1 _ ih =>
    cases h' with
    | cons h1' h2' => rw [hu _ _ _ h1 h1', ih h2']

theorem eq_getElem?_cell {cs : List eval.heap.Cell} {cell c : eval.heap.Cell} {j : Nat}
    (hj : j < cs.length) (h : (cs ++ [cell])[j]? = some c) : cs[j]? = some c :=
  getElem?_old hj h

theorem new_cell {cs : List eval.heap.Cell} {cell c : eval.heap.Cell}
    (h : (cs ++ [cell])[cs.length]? = some c) : cell = c := by
  simp at h
  exact h


/-! ## Paths and values -/

section Complete

variable {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}

theorem seg_ext {a b : eval.heap.Seg} {g : Segment} (ha : SegRep a g) (hb : SegRep b g) : a = b := by
  cases a <;> cases b <;> cases g <;> simp only [SegRep] at ha hb
  all_goals (congr 1; exact usize_ext (ha.1.trans hb.1.symm))

theorem path_inv {cells : List eval.heap.Cell} {i : Nat} {k : Key} (h : PathRep cells i k) :
    (cells[i]? = some .PathEnd ∧ k = []) ∨ ∃ (p : Usize) (s : eval.heap.Seg) (k0 : Key) (g : Segment),
      cells[i]? = some (.PathPush p s) ∧ PathRep cells p.val k0 ∧ SegRep s g ∧ k = k0 ++ [g] := by
  cases h with
  | nil h => exact Or.inl ⟨h, rfl⟩
  | push h hp hs => exact Or.inr ⟨_, _, _, _, h, hp, hs, rfl⟩

theorem path_complete (hwf : WfHeap nodes cs) (hp : ∀ j ∈ cellParts cell, j < cs.length)
    {k : Key} (h1 : PathRep (cs ++ [cell]) cs.length k) {j : Nat} (hj : j < cs.length)
    (h2 : PathRep (cs ++ [cell]) j k) : cs[j]? = some cell := by
  have hb : PartsBelow cs := hwf.2.1
  rcases path_inv h1 with ⟨h, rfl⟩ | ⟨p, s, k0, g, h, hp1, hs1, rfl⟩
  · have e1 := new_cell h
    rcases path_inv h2 with ⟨h', _⟩ | ⟨p', s', k0', g', h', _, _, hk⟩
    · rw [getElem?_old hj h', e1]
    · exact absurd hk.symm (by simp)
  · have e1 := new_cell h
    rcases path_inv h2 with ⟨h', hk⟩ | ⟨p', s', k0', g', h', hp2, hs2, hk⟩
    · exact absurd hk (by simp)
    · obtain ⟨hk0, hg⟩ := List.append_inj' hk (by simp)
      have hg' : g = g' := by simpa using hg
      subst hk0; subst hg'
      have h0 := getElem?_old hj h'
      have hlt1 : p.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have hlt2 : p'.val < j := hb _ _ h0 p'.val (by simp [cellParts])
      have hpp : p = p' := usize_ext (hwf.2.2.1 _ _ _ (pathDown hb hp1 hlt1)
        (pathDown hb hp2 (by omega)))
      subst hpp
      rw [h0, e1, seg_ext hs1 hs2]

theorem forall₂_down {α : Type} {R' R : Nat → α → Prop} {n : Nat}
    (hd : ∀ i x, R' i x → i < n → R i x) {l : List Nat} {xs : List α}
    (h : List.Forall₂ R' l xs) (hl : ∀ y ∈ l, y < n) : List.Forall₂ R l xs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (hd _ _ h1 (hl _ (by simp))) (ih fun y hy => hl y (by simp [hy]))

theorem ids_lt_of_cell {v : alloc.vec.Vec Usize} {n : Nat} (h : ∀ j ∈ ids v, j < n) :
    ∀ y ∈ ids v, y < n := h

theorem rows_down (hb : PartsBelow cs) :
    ∀ (rows : List eval.heap.Row) (rl : List (Instance × List Value)),
      (∀ r ∈ rows, r.instance.val < cs.length ∧ ∀ y ∈ ids r.key, y < cs.length) →
      RowsRep nodes (cs ++ [cell]) rows rl → RowsRep nodes cs rows rl := by
  intro rows
  induction rows with
  | nil => intro rl _ h; cases h; exact .nil
  | cons r rs ih =>
    intro rl hr h
    cases h with
    | cons hi hk hrest =>
      refine .cons (instanceDown hb hi (hr r (by simp)).1) ?_ (ih _ (fun r' hr' => hr r' (by simp [hr'])) hrest)
      exact forall₂_down (fun i x h hi => repDown hb h hi) hk (hr r (by simp)).2

theorem rows_eq (hv : ∀ i j v, ValueRep nodes cs i v → ValueRep nodes cs j v → i = j)
    (hi : ∀ i j v, InstanceRep nodes cs i v → InstanceRep nodes cs j v → i = j) :
    ∀ (rows rows' : List eval.heap.Row) (rl : List (Instance × List Value)),
      RowsRep nodes cs rows rl → RowsRep nodes cs rows' rl → rows = rows' := by
  intro rows
  induction rows with
  | nil => intro rows' rl h h'; cases h; cases h'; rfl
  | cons r rs ih =>
    intro rows' rl h h'
    cases h with
    | cons hi1 hk1 hr1 =>
      cases h' with
      | cons hi2 hk2 hr2 =>
        have e1 : r.instance = _ := usize_ext (hi _ _ _ hi1 hi2)
        have e2 : r.key = _ := ids_inj (forall₂_ids_eq hv hk1 hk2)
        rw [ih _ _ hr1 hr2]
        cases r; congr

theorem args_down (hb : PartsBelow cs) :
    ∀ (xs : List eval.heap.Arg) (al : List (Nat × Ir.Thunk)),
      (∀ a ∈ xs, a.thunk.val < cs.length) →
      InstArgsRep nodes (cs ++ [cell]) xs al → InstArgsRep nodes cs xs al := by
  intro xs
  induction xs with
  | nil => intro al _ h; cases h; exact .nil
  | cons a rs ih =>
    intro al hr h
    cases h with
    | cons hl ht hrest =>
      exact .cons hl (thunkDown hb ht (hr a (by simp)))
        (ih _ (fun r' hr' => hr r' (by simp [hr'])) hrest)

theorem args_eq (ht : ∀ i j v, ThunkRep nodes cs i v → ThunkRep nodes cs j v → i = j) :
    ∀ (xs xs' : List eval.heap.Arg) (al : List (Nat × Ir.Thunk)),
      InstArgsRep nodes cs xs al → InstArgsRep nodes cs xs' al → xs = xs' := by
  intro xs
  induction xs with
  | nil => intro xs' al h h'; cases h; cases h'; rfl
  | cons a rs ih =>
    intro xs' al h h'
    cases h with
    | cons hl1 ht1 hr1 =>
      cases h' with
      | cons hl2 ht2 hr2 =>
        have e1 : a.label = _ := usize_ext (hl1.1.trans hl2.1.symm)
        have e2 : a.thunk = _ := usize_ext (ht _ _ _ ht1 ht2)
        rw [ih _ _ hr1 hr2]
        cases a; congr

theorem binds_down (hb : PartsBelow cs) :
    ∀ (xs : List eval.heap.Bind) (bl : List ((Ir.Thunk × Nat) × Expr)),
      (∀ a ∈ xs, a.thunk.val < cs.length) →
      BindsRep nodes (cs ++ [cell]) xs bl → BindsRep nodes cs xs bl := by
  intro xs
  induction xs with
  | nil => intro al _ h; cases h; exact .nil
  | cons a rs ih =>
    intro al hr h
    cases h with
    | cons ht hj he hrest =>
      exact .cons (thunkDown hb ht (hr a (by simp))) hj he
        (ih _ (fun r' hr' => hr r' (by simp [hr'])) hrest)

theorem binds_eq (hwe : WfExprs nodes)
    (ht : ∀ i j v, ThunkRep nodes cs i v → ThunkRep nodes cs j v → i = j) :
    ∀ (xs xs' : List eval.heap.Bind) (bl : List ((Ir.Thunk × Nat) × Expr)),
      BindsRep nodes cs xs bl → BindsRep nodes cs xs' bl → xs = xs' := by
  intro xs
  induction xs with
  | nil => intro xs' al h h'; cases h; cases h'; rfl
  | cons a rs ih =>
    intro xs' al h h'
    cases h with
    | cons ht1 hj1 he1 hr1 =>
      cases h' with
      | cons ht2 hj2 he2 hr2 =>
        have e1 : a.thunk = _ := usize_ext (ht _ _ _ ht1 ht2)
        have e2 : a.position = _ := usize_ext (hj1.1.trans hj2.1.symm)
        have e3 : a.operator = _ := usize_ext (hwe.2.1 _ _ _ he1 he2)
        rw [ih _ _ hr1 hr2]
        cases a; congr

theorem enclosings_eq (hwe : WfExprs nodes) :
    ∀ (xs xs' : List eval.heap.Enclosing) (bl : List (Expr × Nat)),
      List.Forall₂ (EnclosingRep nodes) xs bl → List.Forall₂ (EnclosingRep nodes) xs' bl →
        xs = xs' := by
  intro xs
  induction xs with
  | nil => intro xs' al h h'; cases h; cases h'; rfl
  | cons a rs ih =>
    intro xs' al h h'
    cases h with
    | cons h1 hr1 =>
      cases h' with
      | cons h2 hr2 =>
        have e1 : a.operator = _ := usize_ext (hwe.2.1 _ _ _ h1.1 h2.1)
        have e2 : a.position = _ := usize_ext (h1.2.1.trans h2.2.1.symm)
        rw [ih _ _ hr1 hr2]
        cases a; congr

theorem text_ext {v w : alloc.vec.Vec U32} {ps : List Nat} (h1 : v.val.map (·.val) = ps)
    (h2 : w.val.map (·.val) = ps) : w = v :=
  vec_ext ((List.map_injective_iff.mpr (fun (x y : U32) (hxy : x.val = y.val) =>
    UScalar.eq_of_val_eq hxy)) (h2.trans h1.symm))

theorem value_complete (hwf : WfHeap nodes cs)
    (hp : ∀ j ∈ cellParts cell, j < cs.length)
    {x : Value} (h1 : ValueRep nodes (cs ++ [cell]) cs.length x) {j : Nat} (hj : j < cs.length)
    (h2 : ValueRep nodes (cs ++ [cell]) j x) : cs[j]? = some cell := by
  obtain ⟨h0, hb, hpa, hv, ht, hi, hf, hs, hr, hva, hra⟩ := hwf
  cases h1 with
  | bool h =>
    have e1 := new_cell h
    cases h2 with
    | bool h' => rw [getElem?_old hj h', e1]
  | num h hv1 hq =>
    have e1 := new_cell h
    cases h2 with
    | num h' hv' hq' =>
      rw [getElem?_old hj h', e1, hv1.unique hv' (hq.trans hq'.symm)]
  | amt h hv1 hq hm =>
    have e1 := new_cell h
    cases h2 with
    | amt h' hv' hq' hm' =>
      rw [getElem?_old hj h', e1, hv1.unique hv' (hq.trans hq'.symm),
        (meas_inj hm hm').mpr rfl]
  | text h hp1 =>
    have e1 := new_cell h
    cases h2 with
    | text h' hp2 => rw [getElem?_old hj h', e1, text_ext hp1 hp2]
  | @range i a b x y h hx hy =>
    have e1 := new_cell h
    cases h2 with
    | @range i' a' b' x' y' h' hx' hy' =>
      have h0' := getElem?_old hj h'
      have ha : a.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have hb' : b.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have ha' := hb _ _ h0' a'.val (by simp [cellParts])
      have hb2 := hb _ _ h0' b'.val (by simp [cellParts])
      rw [h0', e1, usize_ext (hv _ _ _ (repDown hb hx ha) (repDown hb hx' (by omega))),
        usize_ext (hv _ _ _ (repDown hb hy hb') (repDown hb hy' (by omega)))]
  | @list i v ts h htl =>
    have e1 := new_cell h
    cases h2 with
    | @list i' v' ts' h' htl' =>
      have h0' := getElem?_old hj h'
      have hl1 : ∀ y ∈ ids v, y < cs.length := fun y hy => hp y (by rw [e1]; simpa [cellParts] using hy)
      have hl2 : ∀ y ∈ ids v', y < j := fun y hy => hb _ _ h0' y (by simpa [cellParts] using hy)
      have := forall₂_ids_eq ht (forall₂_down (fun i x h hi => thunkDown hb h hi) htl hl1)
        (forall₂_down (fun i x h hi => thunkDown hb h hi) htl' (fun y hy => by have := hl2 y hy; omega))
      rw [h0', e1, ids_inj this]
  | @inst i jj I h hi1 =>
    have e1 := new_cell h
    cases h2 with
    | @inst i' jj' I' h' hi2 =>
      have h0' := getElem?_old hj h'
      have ha : jj.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have ha' := hb _ _ h0' jj'.val (by simp [cellParts])
      rw [h0', e1, usize_ext (hi _ _ _ (instanceDown hb hi1 ha) (instanceDown hb hi2 (by omega)))]
  | @keyed i rows rl h hr1 =>
    have e1 := new_cell h
    cases h2 with
    | @keyed i' rows' rl' h' hr2 =>
      have h0' := getElem?_old hj h'
      have hc1 : ∀ r ∈ rows.val, r.instance.val < cs.length ∧ ∀ y ∈ ids r.key, y < cs.length := by
        intro r hrm
        constructor
        · exact hp _ (by rw [e1]; simp only [cellParts, List.mem_flatMap]; exact ⟨r, hrm, by simp⟩)
        · intro y hy
          exact hp _ (by rw [e1]; simp only [cellParts, List.mem_flatMap]; exact ⟨r, hrm, by simp [hy]⟩)
      have hc2 : ∀ r ∈ rows'.val, r.instance.val < cs.length ∧ ∀ y ∈ ids r.key, y < cs.length := by
        intro r hrm
        have := hb _ _ h0'
        constructor
        · have := this r.instance.val (by simp only [cellParts, List.mem_flatMap]; exact ⟨r, hrm, by simp⟩); omega
        · intro y hy
          have := this y (by simp only [cellParts, List.mem_flatMap]; exact ⟨r, hrm, by simp [hy]⟩); omega
      rw [h0', e1, vec_ext (rows_eq hv hi _ _ _ (rows_down hb _ _ hc2 hr2) (rows_down hb _ _ hc1 hr1))]

theorem opt_ext {o o' : Option Usize} {ol : Option Nat} (h : OptNatRep o ol) (h' : OptNatRep o' ol) :
    o = o' := by
  cases o <;> cases o' <;> cases ol <;> simp only [OptNatRep] at h h'
  all_goals first | rfl | exact congrArg some (usize_ext (h.1.trans h'.1.symm))

theorem thunk_complete (hwf : WfHeap nodes cs) (hwe : WfExprs nodes)
    (hp : ∀ j ∈ cellParts cell, j < cs.length)
    {x : Ir.Thunk} (h1 : ThunkRep nodes (cs ++ [cell]) cs.length x) {j : Nat} (hj : j < cs.length)
    (h2 : ThunkRep nodes (cs ++ [cell]) j x) : cs[j]? = some cell := by
  obtain ⟨h0, hb, hpa, hv, ht, hi, hf, hs, hr, hva, hra⟩ := hwf
  cases h1 with
  | @ready i v y h hv1 =>
    have e1 := new_cell h
    cases h2 with
    | @ready i' v' y' h' hv2 =>
      have h0' := getElem?_old hj h'
      have ha : v.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have ha' := hb _ _ h0' v'.val (by simp [cellParts])
      rw [h0', e1, usize_ext (hv _ _ _ (repDown hb hv1 ha) (repDown hb hv2 (by omega)))]
  | @pending i e f y Φ h he hf1 =>
    have e1 := new_cell h
    cases h2 with
    | @pending i' e' f' y' Φ' h' he' hf2 =>
      have h0' := getElem?_old hj h'
      have ha : f.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have ha' := hb _ _ h0' f'.val (by simp [cellParts])
      rw [h0', e1, usize_ext (hwe.2.1 _ _ _ he he'),
        usize_ext (hf _ _ _ (frameDown hb hf1 ha) (frameDown hb hf2 (by omega)))]

theorem instance_complete (hwf : WfHeap nodes cs)
    (hp : ∀ j ∈ cellParts cell, j < cs.length)
    {x : Instance} (h1 : InstanceRep nodes (cs ++ [cell]) cs.length x) {j : Nat} (hj : j < cs.length)
    (h2 : InstanceRep nodes (cs ++ [cell]) j x) : cs[j]? = some cell := by
  obtain ⟨h0, hb, hpa, hv, ht, hi, hf, hs, hr, hva, hra⟩ := hwf
  cases h1 with
  | @mk i d p args dl k al h hd hp1 ha1 =>
    have e1 := new_cell h
    cases h2 with
    | @mk i' d' p' args' dl' k' al' h' hd' hp2 ha2 =>
      have h0' := getElem?_old hj h'
      have hl1 : p.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have hl2 : p'.val < j := hb _ _ h0' p'.val (by simp [cellParts])
      have hb1 : ∀ a ∈ args.val, a.thunk.val < cs.length := fun a ha =>
        hp _ (by rw [e1]; simp only [cellParts, List.mem_cons, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
      have hb2 : ∀ a ∈ args'.val, a.thunk.val < cs.length := fun a ha => by
        have := hb _ _ h0' a.thunk.val (by simp only [cellParts, List.mem_cons, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
        omega
      rw [h0', e1, usize_ext (hd'.1.trans hd.1.symm),
        usize_ext (hpa _ _ _ (pathDown hb hp1 hl1) (pathDown hb hp2 (by omega))),
        vec_ext (args_eq ht _ _ _ (args_down hb _ _ hb2 ha2) (args_down hb _ _ hb1 ha1))]

theorem frame_complete (hwf : WfHeap nodes cs) (hwe : WfExprs nodes)
    (hp : ∀ j ∈ cellParts cell, j < cs.length)
    {x : Frame} (h1 : FrameRep nodes (cs ++ [cell]) cs.length x) {j : Nat} (hj : j < cs.length)
    (h2 : FrameRep nodes (cs ++ [cell]) j x) : cs[j]? = some cell := by
  obtain ⟨h0, hb, hpa, hv, ht, hi, hf, hs, hr, hva, hra⟩ := hwf
  cases h1 with
  | @mk i jj bs o I bl ol h hj1 hb1 ho1 =>
    have e1 := new_cell h
    cases h2 with
    | @mk i' jj' bs' o' I' bl' ol' h' hj2 hb2 ho2 =>
      have h0' := getElem?_old hj h'
      have hl1 : jj.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have hl2 : jj'.val < j := hb _ _ h0' jj'.val (by simp [cellParts])
      have hc1 : ∀ a ∈ bs.val, a.thunk.val < cs.length := fun a ha =>
        hp _ (by rw [e1]; simp only [cellParts, List.mem_cons, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
      have hc2 : ∀ a ∈ bs'.val, a.thunk.val < cs.length := fun a ha => by
        have := hb _ _ h0' a.thunk.val (by simp only [cellParts, List.mem_cons, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
        omega
      rw [h0', e1, usize_ext (hi _ _ _ (instanceDown hb hj1 hl1) (instanceDown hb hj2 (by omega))),
        vec_ext (binds_eq hwe ht _ _ _ (binds_down hb _ _ hc2 hb2) (binds_down hb _ _ hc1 hb1)),
        opt_ext ho1 ho2]

theorem subject_complete (hwf : WfHeap nodes cs) (hwe : WfExprs nodes)
    (hp : ∀ j ∈ cellParts cell, j < cs.length)
    {x : Subject} (h1 : SubjectRep nodes (cs ++ [cell]) cs.length x) {j : Nat} (hj : j < cs.length)
    (h2 : SubjectRep nodes (cs ++ [cell]) j x) : cs[j]? = some cell := by
  obtain ⟨h0, hb, hpa, hv, ht, hi, hf, hs, hr, hva, hra⟩ := hwf
  cases h1 with
  | @mk p m en k ml bl h hp1 hm1 hb1 =>
    have e1 := new_cell h
    cases h2 with
    | @mk p' m' en' k' ml' bl' h' hp2 hm2 hb2 =>
      have h0' := getElem?_old hj h'
      have hl1 : p.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have hl2 : p'.val < j := hb _ _ h0' p'.val (by simp [cellParts])
      rw [h0', e1, usize_ext (hpa _ _ _ (pathDown hb hp1 hl1) (pathDown hb hp2 (by omega))),
        opt_ext hm1 hm2, vec_ext (enclosings_eq hwe _ _ _ hb2 hb1)]

theorem opIr_inj {o p : ir.syntax.Op} (h : opIr o = opIr p) : o = p := by
  cases o <;> cases p <;> simp [opIr] at h ⊢

theorem req_eq (hv : ∀ i j v, ValueRep nodes cs i v → ValueRep nodes cs j v → i = j)
    {r r' : eval.heap.Req} {q : Requirement} (h1 : ReqRep nodes cs r q) (h2 : ReqRep nodes cs r' q) :
    r = r' := by
  have hvs : ∀ {a b : alloc.vec.Vec Usize}  {ws : List Value}, List.Forall₂ (ValueRep nodes cs) (ids a) ws →
      List.Forall₂ (ValueRep nodes cs) (ids b) ws → a = b := fun h h' =>
    ids_inj (forall₂_ids_eq hv h h')
  cases q <;> cases r <;> cases r' <;> simp only [ReqRep] at h1 h2
  · rfl
  · rw [(ty_inj h1 h2).mpr rfl]
  · rfl
  · rw [usize_ext (hv _ _ _ h1 h2)]
  · rw [opIr_inj (h1.1.trans h2.1.symm), hvs h1.2 h2.2]
  · rw [opIr_inj (h1.trans h2.symm)]
  · rw [opIr_inj (h1.1.trans h2.1.symm), hvs h1.2 h2.2]
  · obtain ⟨a1, b1, c1, d1⟩ := h1
    obtain ⟨a2, b2, c2, d2⟩ := h2
    rw [usize_ext (a1.1.trans a2.1.symm), usize_ext (b1.1.trans b2.1.symm),
      c1.unique c2 (d1.trans d2.symm)]
  · rfl
  · rw [usize_ext (hv _ _ _ h1 h2)]
  · rw [hvs h1 h2]
  · rw [usize_ext (hv _ _ _ h1 h2)]
  · rw [hvs h1.1 h2.1, hvs h1.2 h2.2]
  · obtain ⟨a1, b1⟩ := h1
    obtain ⟨a2, b2⟩ := h2
    rw [usize_ext (a1.1.trans a2.1.symm), hvs b1 b2]

theorem source_complete (hwf : WfHeap nodes cs)
    (hp : ∀ j ∈ cellParts cell, j < cs.length)
    {x : Source} (h1 : SourceRep nodes (cs ++ [cell]) cs.length x) {j : Nat} (hj : j < cs.length)
    (h2 : SourceRep nodes (cs ++ [cell]) j x) : cs[j]? = some cell := by
  obtain ⟨h0, hb, hpa, hv, ht, hi, hf, hs, hr, hva, hra⟩ := hwf
  cases h1 with
  | @mk jj r s q h hs1 hr1 =>
    have e1 := new_cell h
    cases h2 with
    | @mk jj' r' s' q' h' hs2 hr2 =>
      have h0' := getElem?_old hj h'
      have hl1 : jj.val < cs.length := hp _ (by rw [e1]; simp [cellParts])
      have hl2 : jj'.val < j := hb _ _ h0' jj'.val (by simp [cellParts])
      have hq1 : ∀ y ∈ reqParts r, y < cs.length := fun y hy =>
        hp y (by rw [e1]; simp [cellParts, hy])
      have hq2 : ∀ y ∈ reqParts r', y < cs.length := fun y hy => by
        have := hb _ _ h0' y (by simp [cellParts, hy]); omega
      rw [h0', e1, usize_ext (hs _ _ _ (subjectDown hb hs1 hl1) (subjectDown hb hs2 (by omega))),
        req_eq hv (reqDown hb hr2 hq2) (reqDown hb hr1 hq1)]

end Complete

end Lemma.Link.HeapSpec
