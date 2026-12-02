module
public import Proofs.Steps.ListsWf
public import Proofs.Steps.ListsHeapFun
public import Proofs.Steps.ListsMono
public import Proofs.Steps.ListsDown
public import Proofs.Steps.GivenIntern
public import Proofs.Steps.GivenCells
public import Proofs.Steps.SimpleSameHeap

/-! Package S3: `Heap::intern` for the cells that the list rules make (a list, an instance, a
boolean, a ready or pending thunk): the cell found or added, the heap that is well formed and one cell
larger, and what the cell stands for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


theorem same_cell_bool (a : eval.heap.Cell) (b : Bool) :
    eval.heap.same_cell a (.Bool b) ⦃ r => r = true ↔ a = .Bool b ⦄ := by
  cases a <;> simp [eval.heap.same_cell, core.cmp.impls.PartialEqBool.eq]

theorem same_cell_inst (a : eval.heap.Cell) (j : Usize) :
    eval.heap.same_cell a (.Inst j) ⦃ r => r = true ↔ a = .Inst j ⦄ := by
  cases a <;> simp [eval.heap.same_cell, core.cmp.impls.PartialEqUsize.eq, lift]

theorem same_cell_ready (a : eval.heap.Cell) (j : Usize) :
    eval.heap.same_cell a (.Ready j) ⦃ r => r = true ↔ a = .Ready j ⦄ := by
  cases a <;> simp [eval.heap.same_cell, core.cmp.impls.PartialEqUsize.eq, lift]

theorem same_cell_pending (a : eval.heap.Cell) (e f : Usize) :
    eval.heap.same_cell a (.Pending e f) ⦃ r => r = true ↔ a = .Pending e f ⦄ := by
  cases a <;> simp [eval.heap.same_cell, core.cmp.impls.PartialEqUsize.eq, lift]
  rename_i x y
  by_cases h : x = e <;> simp [h]

theorem same_cell_list (a : eval.heap.Cell) (v : alloc.vec.Vec Usize) :
    eval.heap.same_cell a (.List v) ⦃ r => r = true ↔ a = .List v ⦄ := by
  cases a <;> simp [eval.heap.same_cell]
  apply spec_mono (s1_same_ids _ _)
  intro r hr
  rw [hr, s1_vec_eq]
theorem same_cell_frame (a : eval.heap.Cell) (i : Usize) (bs : alloc.vec.Vec eval.heap.Bind)
    (o : Option Usize) :
    eval.heap.same_cell a (.Frame i bs o) ⦃ r => r = true ↔ a = .Frame i bs o ⦄ := by
  cases a <;> simp [eval.heap.same_cell, core.cmp.impls.PartialEqUsize.eq, lift]
  rename_i j y p
  by_cases h : j = i
  · simp only [h, ↓reduceIte]
    apply spec_bind (s1_same_binds _ _)
    intro r hr
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
      rintro ⟨-, hy, -⟩
      subst hy
      exact absurd (hr.mpr rfl) (by simp)
    · simp only [↓reduceIte]
      have hy : y = bs := (s1_vec_eq y bs).mp (hr.mp rfl)
      apply spec_mono (s1_same_option _ _)
      intro r' hr'
      rw [hr']
      simp [hy]
  · simp [h]

theorem same_cell_num (a : eval.heap.Cell) (q : math.rationals.Rational) (hv : Rational.Valid q)
    (ha : CellValid a) :
    eval.heap.same_cell a (.Num q) ⦃ r => r = true ↔ a = .Num q ⦄ := by
  cases a <;> simp [eval.heap.same_cell]
  exact spec_mono (s1_same_number ha hv) (fun r hr => hr)

theorem same_cell_amount (a : eval.heap.Cell) (q : math.rationals.Rational) (m : ir.syntax.Meas)
    (hv : Rational.Valid q) (ha : CellValid a) :
    eval.heap.same_cell a (.Amount q m) ⦃ r => r = true ↔ a = .Amount q m ⦄ := by
  cases a <;> simp [eval.heap.same_cell]
  rename_i x n
  apply spec_bind (s1_same_number ha hv)
  intro r hr
  by_cases h : r = true
  · simp only [h, ↓reduceIte]
    apply spec_mono (s1_same_meas _ _)
    intro r' hr'
    rw [hr', and_comm]
    simp [h] at hr
    simp [hr]
  · simp only [h]
    have : ¬ x = q := fun hx => h (hr.mpr hx)
    simp [this]


theorem intern_cases (heap : eval.heap.Heap) (cell : eval.heap.Cell)
    (hlen : heap.cells.val.length < Usize.max)
    (hsame : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell ⦃ r => r = true ↔ c = cell ⦄) :
    eval.heap.Heap.intern heap cell ⦃ r =>
      (heap.cells.val[r.1.val]? = some cell ∧ r.2 = heap) ∨
        (r.1.val = heap.cells.val.length ∧ r.2.cells.val = heap.cells.val ++ [cell] ∧
          ∀ c ∈ heap.cells.val, c ≠ cell) ⦄ := by
  classical
  have hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell = ok (decide (c = cell)) := by
    intro c hc
    obtain ⟨r, hr, h⟩ := spec_imp_exists (hsame c hc)
    rw [hr]
    congr 1
    by_cases hb : r = true
    · simp [hb, h.mp hb]
    · have : ¬ c = cell := fun hc' => hb (h.mpr hc')
      simp [this, Bool.eq_false_iff.mpr hb]
  apply spec_mono (given_intern heap cell (fun c => decide (c = cell)) hP hlen)
  intro r hr
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨?_, h2⟩
    obtain ⟨hl, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h1
    rw [List.getElem?_eq_getElem hl]
    simpa using hp
  · right
    refine ⟨h2, h3, ?_⟩
    intro c hc hceq
    have := List.findIdx?_eq_none_iff.mp h1 c hc
    simp [hceq] at this


/-- A cell that stands for a value. -/
def ValKind : eval.heap.Cell → Prop
  | .Bool _ | .Num _ | .Amount _ _ | .Text _ | .Range _ _ | .List _ | .Inst _ | .Keyed _ => True
  | _ => False

/-- A cell that stands for a thunk. -/
def ThunkKind : eval.heap.Cell → Prop
  | .Ready _ | .Pending _ _ => True
  | _ => False

def FrameKind : eval.heap.Cell → Prop
  | .Frame _ _ _ => True
  | _ => False

theorem getElem_new (cs : List eval.heap.Cell) (c : eval.heap.Cell) :
    (cs ++ [c])[cs.length]? = some c := by simp

theorem path_new_false {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hk : ValKind cell ∨ ThunkKind cell ∨ FrameKind cell) {k : Key}
    (h : PathRep (cs ++ [cell]) cs.length k) : False := by
  cases h with
  | nil h => rw [getElem_new] at h; cases cell <;> simp_all [ValKind, ThunkKind, FrameKind]
  | push h _ _ => rw [getElem_new] at h; cases cell <;> simp_all [ValKind, ThunkKind, FrameKind]

theorem value_new_false {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hk : ThunkKind cell ∨ FrameKind cell) {v : Value}
    (h : ValueRep nodes (cs ++ [cell]) cs.length v) : False := by
  cases h <;> rename_i hh <;> rw [getElem_new] at hh <;>
    cases cell <;> simp_all [ThunkKind, FrameKind]

theorem thunk_new_false {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hk : ValKind cell ∨ FrameKind cell) {t : Ir.Thunk}
    (h : ThunkRep nodes (cs ++ [cell]) cs.length t) : False := by
  cases h <;> rename_i hh <;> rw [getElem_new] at hh <;>
    cases cell <;> simp_all [ValKind, FrameKind]

theorem instance_new_false {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hk : ValKind cell ∨ ThunkKind cell ∨ FrameKind cell) {I : Instance}
    (h : InstanceRep nodes (cs ++ [cell]) cs.length I) : False := by
  cases h
  rename_i hh
  rw [getElem_new] at hh
  cases cell <;> simp_all [ValKind, ThunkKind, FrameKind]

theorem frame_new_false {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hk : ValKind cell ∨ ThunkKind cell) {Φ : Frame}
    (h : FrameRep nodes (cs ++ [cell]) cs.length Φ) : False := by
  cases h
  rename_i hh
  rw [getElem_new] at hh
  cases cell <;> simp_all [ValKind, ThunkKind]

theorem subject_new_false {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hk : ValKind cell ∨ ThunkKind cell ∨ FrameKind cell) {s : Subject}
    (h : SubjectRep nodes (cs ++ [cell]) cs.length s) : False := by
  cases h with
  | mk h' _ _ _ =>
    rw [getElem_new] at h'
    cases cell <;> simp_all [ValKind, ThunkKind, FrameKind]

theorem source_new_false {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hk : ValKind cell ∨ ThunkKind cell ∨ FrameKind cell) {s : Source}
    (h : SourceRep nodes (cs ++ [cell]) cs.length s) : False := by
  cases h with
  | mk h' _ _ =>
    rw [getElem_new] at h'
    cases cell <;> simp_all [ValKind, ThunkKind, FrameKind]

theorem wf_push_val {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hwf : WfHeap nodes cs) (hk : ValKind cell)
    (hparts : ∀ j ∈ cellParts cell, j < cs.length)
    (hvalid : CellValid cell) (hrange : CellInRange nodes.length cell)
    (hval : ∀ j v, j < cs.length → ValueRep nodes (cs ++ [cell]) cs.length v →
      ValueRep nodes (cs ++ [cell]) j v → False) :
    WfHeap nodes (cs ++ [cell]) :=
  wf_push hwf hparts hvalid hrange
    (fun _ _ _ h _ => path_new_false (Or.inl hk) h) hval
    (fun _ _ _ h _ => thunk_new_false (Or.inl hk) h)
    (fun _ _ _ h _ => instance_new_false (Or.inl hk) h)
    (fun _ _ _ h _ => frame_new_false (Or.inl hk) h)
    (fun _ _ _ h _ => subject_new_false (Or.inl hk) h)
    (fun _ _ _ h _ => source_new_false (Or.inl hk) h)

theorem wf_push_thunk {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hwf : WfHeap nodes cs) (hk : ThunkKind cell)
    (hparts : ∀ j ∈ cellParts cell, j < cs.length)
    (hvalid : CellValid cell) (hrange : CellInRange nodes.length cell)
    (hthunk : ∀ j t, j < cs.length → ThunkRep nodes (cs ++ [cell]) cs.length t →
      ThunkRep nodes (cs ++ [cell]) j t → False) :
    WfHeap nodes (cs ++ [cell]) :=
  wf_push hwf hparts hvalid hrange
    (fun _ _ _ h _ => path_new_false (Or.inr (Or.inl hk)) h)
    (fun _ _ _ h _ => value_new_false (Or.inl hk) h) hthunk
    (fun _ _ _ h _ => instance_new_false (Or.inr (Or.inl hk)) h)
    (fun _ _ _ h _ => frame_new_false (Or.inr hk) h)
    (fun _ _ _ h _ => subject_new_false (Or.inr (Or.inl hk)) h)
    (fun _ _ _ h _ => source_new_false (Or.inr (Or.inl hk)) h)

theorem wf_push_frame {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hwf : WfHeap nodes cs) (hk : FrameKind cell)
    (hparts : ∀ j ∈ cellParts cell, j < cs.length)
    (hvalid : CellValid cell) (hrange : CellInRange nodes.length cell)
    (hframe : ∀ j Φ, j < cs.length → FrameRep nodes (cs ++ [cell]) cs.length Φ →
      FrameRep nodes (cs ++ [cell]) j Φ → False) :
    WfHeap nodes (cs ++ [cell]) :=
  wf_push hwf hparts hvalid hrange
    (fun _ _ _ h _ => path_new_false (Or.inr (Or.inr hk)) h)
    (fun _ _ _ h _ => value_new_false (Or.inr hk) h)
    (fun _ _ _ h _ => thunk_new_false (Or.inr hk) h)
    (fun _ _ _ h _ => instance_new_false (Or.inr (Or.inr hk)) h) hframe
    (fun _ _ _ h _ => subject_new_false (Or.inr (Or.inr hk)) h)
    (fun _ _ _ h _ => source_new_false (Or.inr (Or.inr hk)) h)



theorem forall₂_inj {α β : Type} {R : α → β → Prop} (hinj : ∀ a b x, R a x → R b x → a = b)
    {l l' : List α} {t : List β} (h : List.Forall₂ R l t) (h' : List.Forall₂ R l' t) : l = l' := by
  induction h generalizing l' with
  | nil => cases h'; rfl
  | cons hr _ ih =>
    cases h' with
    | cons hr' hrest' => rw [hinj _ _ _ hr hr', ih hrest']

theorem ids_inj {x v : alloc.vec.Vec Usize} (h : ids x = ids v) : x = v := by
  apply (alloc.vec.Vec.eq_iff x v).mpr
  unfold ids at h
  exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) h

theorem forall₂_lt {α : Type} {R : Nat → α → Prop} (hlt : ∀ i x, R i x → i < n)
    {l : List Nat} {t : List α} (h : List.Forall₂ R l t) : ∀ j ∈ l, j < n := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hlt _ _ hr
    · exact ih j hj


/-- What `CellsSmall` asks of a cell that is the last of `n` cells. -/
def CellSmallAt (n : Nat) : eval.heap.Cell → Prop
  | .List ts => ts.val.length ≤ 2 ^ 30
  | .Keyed rs => rs.val.length ≤ 2 ^ 30
  | .Frame _ bs _ => bs.val.length ≤ n
  | _ => True

theorem cellsSmall_push {heap heap' : eval.heap.Heap} {cell : eval.heap.Cell}
    (hs : CellsSmall heap) (h : heap'.cells.val = heap.cells.val ++ [cell])
    (hc : CellSmallAt (heap.cells.val.length + 1) cell) : CellsSmall heap' := by
  intro c hc'
  rw [h] at hc'
  have hl : heap'.cells.val.length = heap.cells.val.length + 1 := by rw [h]; simp
  rcases List.mem_append.mp hc' with hm | hm
  · have := hs c hm
    cases c <;> simp only [hl] at this ⊢ <;> first | exact this | omega
  · simp only [List.mem_singleton] at hm
    subst hm
    cases c <;> simp only [CellSmallAt, hl] at hc ⊢ <;> trivial

/-- The heap `h'` extends `h`, is well formed, has at most `k` more cells, and its lists and frames are
small when those of `h` are. -/
def Grew (nodes : List ir.program.Node) (h h' : eval.heap.Heap) (k : Nat) : Prop :=
  HeapExtends h h' ∧ WfHeap nodes h'.cells.val ∧ h'.cells.val.length ≤ h.cells.val.length + k ∧
    (CellsSmall h → CellsSmall h')

theorem Grew.refl {nodes : List ir.program.Node} {h : eval.heap.Heap} (hwf : WfHeap nodes h.cells.val) :
    Grew nodes h h 0 := ⟨List.prefix_refl _, hwf, by omega, id⟩

theorem Grew.trans {nodes : List ir.program.Node} {h h' h'' : eval.heap.Heap} {k l : Nat}
    (a : Grew nodes h h' k) (b : Grew nodes h' h'' l) : Grew nodes h h'' (k + l) :=
  ⟨a.1.trans b.1, b.2.1, by have := a.2.2.1; have := b.2.2.1; omega,
    fun h => b.2.2.2 (a.2.2.2 h)⟩

theorem Grew.mono {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {k l : Nat}
    (a : Grew nodes h h' k) (hkl : k ≤ l) : Grew nodes h h' l :=
  ⟨a.1, a.2.1, by have := a.2.2.1; omega, a.2.2.2⟩

theorem intern_grew {nodes : List ir.program.Node} (heap : eval.heap.Heap) (cell : eval.heap.Cell)
    (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max)
    (hsame : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell ⦃ r => r = true ↔ c = cell ⦄)
    (hnew : (∀ c ∈ heap.cells.val, c ≠ cell) → WfHeap nodes (heap.cells.val ++ [cell]))
    (hcell : CellsSmall heap → CellSmallAt (heap.cells.val.length + 1) cell) :
    eval.heap.Heap.intern heap cell ⦃ r =>
      Grew nodes heap r.2 1 ∧ r.2.cells.val[r.1.val]? = some cell ⦄ := by
  apply spec_mono (intern_cases heap cell hlen hsame)
  intro r hr
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h2
    exact ⟨(Grew.refl hwf).mono (by omega), h1⟩
  · refine ⟨⟨⟨[cell], h2.symm⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [h2]; exact hnew h3
    · rw [h2]; simp
    · intro hs; exact cellsSmall_push hs h2 (hcell hs)
    · rw [h2, h1]; simp

theorem value_list_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (thunks : alloc.vec.Vec Usize) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length < Usize.max) (hl30 : thunks.val.length ≤ 2 ^ 30)
    (hts : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids thunks) ts) :
    eval.cells.value_list heap thunks ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2.cells.val r.1.val (.list ts) ⦄ := by
  unfold eval.cells.value_list
  have hb := hwf.2.1
  have hlt : ∀ j ∈ cellParts (.List thunks), j < heap.cells.val.length := by
    intro j hj
    exact forall₂_lt (fun i x h => thunk_lt h) hts j (by simpa [cellParts] using hj)
  apply spec_mono (intern_grew heap (.List thunks) hwf hlen (fun c _ => same_cell_list c thunks) ?_ (fun _ => by simpa [CellSmallAt] using hl30))
  · intro r ⟨hg, hr⟩
    exact ⟨hg, .list hr (thunksMono hg.1 hts)⟩
  · intro hne
    refine wf_push_val hwf (by simp [ValKind]) hlt trivial trivial ?_
    intro j v hj hn hj'
    cases hn
    case list ht h =>
      rw [getElem_new] at h
      cases h
      have hts' := thunksMono (cs' := heap.cells.val ++ [.List thunks]) ⟨[.List thunks], rfl⟩ hts
      have e1 := thunksFun ht hts'
      subst e1
      have hj'' := repDown hwf.2.1 hj' hj
      cases hj'' with
      | list h2 ht2 =>
        have hts'' : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids thunks) _ := hts
        have := forall₂_inj (fun a b x ha hb' => hwf.2.2.2.2.1 a b x ha hb') ht2 hts''
        exact hne _ (List.mem_of_getElem? h2) (by rw [ids_inj this])
    all_goals simp_all

theorem value_bool_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (b : Bool)
    (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max) :
    eval.cells.value_bool heap b ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2.cells.val r.1.val (.bool b) ⦄ := by
  unfold eval.cells.value_bool
  apply spec_mono (intern_grew heap (.Bool b) hwf hlen (fun c _ => same_cell_bool c b) ?_ (fun _ => by simp [CellSmallAt]))
  · intro r ⟨hg, hr⟩
    exact ⟨hg, .bool hr⟩
  · intro hne
    refine wf_push_val hwf (by simp [ValKind]) (by simp [cellParts]) trivial trivial ?_
    intro j v hj hn hj'
    cases hn
    case bool h =>
      rw [getElem_new] at h
      cases h
      have hj'' := repDown hwf.2.1 hj' hj
      cases hj'' with
      | bool h2 => exact hne _ (List.mem_of_getElem? h2) rfl
    all_goals simp_all

theorem value_inst_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (i : Usize)
    (I : Instance) (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max)
    (hi : InstanceRep nodes heap.cells.val i.val I) :
    eval.cells.value_inst heap i ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2.cells.val r.1.val (.inst I) ⦄ := by
  unfold eval.cells.value_inst
  apply spec_mono (intern_grew heap (.Inst i) hwf hlen (fun c _ => same_cell_inst c i) ?_ (fun _ => by simp [CellSmallAt]))
  · intro r ⟨hg, hr⟩
    exact ⟨hg, .inst hr (instanceMono hg.1 hi)⟩
  · intro hne
    refine wf_push_val hwf (by simp [ValKind]) ?_ trivial trivial ?_
    · intro j hj
      simp only [cellParts, List.mem_singleton] at hj
      subst hj
      exact instance_lt hi
    intro j v hj hn hj'
    cases hn
    case inst hi' h =>
      rw [getElem_new] at h
      cases h
      have hi2 := instanceMono (cs' := heap.cells.val ++ [.Inst i]) ⟨[.Inst i], rfl⟩ hi
      have e1 := instanceFun hi' _ hi2
      subst e1
      have hj'' := repDown hwf.2.1 hj' hj
      cases hj'' with
      | inst h2 hi3 =>
        have := hwf.2.2.2.2.2.1 _ _ _ hi3 hi
        exact hne _ (List.mem_of_getElem? h2) (by rw [UScalar.eq_of_val_eq this])
    all_goals simp_all

theorem expr_lt {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x) :
    i < nodes.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1

theorem thunk_ready_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (v : Usize)
    (x : Value) (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max)
    (hv : ValueRep nodes heap.cells.val v.val x) :
    eval.cells.thunk_ready heap v ⦃ r => Grew nodes heap r.2 1 ∧
      ThunkRep nodes r.2.cells.val r.1.val (.ready x) ⦄ := by
  unfold eval.cells.thunk_ready
  apply spec_mono (intern_grew heap (.Ready v) hwf hlen (fun c _ => same_cell_ready c v) ?_ (fun _ => by simp [CellSmallAt]))
  · intro r ⟨hg, hr⟩
    exact ⟨hg, .ready hr (repMono hg.1 hv)⟩
  · intro hne
    refine wf_push_thunk hwf (by simp [ThunkKind]) ?_ trivial trivial ?_
    · intro j hj
      simp only [cellParts, List.mem_singleton] at hj
      subst hj
      exact value_lt hv
    intro j t hj hn hj'
    cases hn
    case ready hv' h =>
      rw [getElem_new] at h
      cases h
      have hv2 := repMono (cs' := heap.cells.val ++ [.Ready v]) ⟨[.Ready v], rfl⟩ hv
      have e1 := valueFun hv' _ hv2
      subst e1
      have hj'' := thunkDown hwf.2.1 hj' hj
      cases hj'' with
      | ready h2 hv3 =>
        have := hwf.2.2.2.1 _ _ _ hv3 hv
        exact hne _ (List.mem_of_getElem? h2) (by rw [UScalar.eq_of_val_eq this])
    next => simp_all

theorem thunk_pending_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (e f : Usize)
    (x : Expr) (Φ : Frame) (hwf : WfHeap nodes heap.cells.val) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length < Usize.max)
    (he : ExprRep nodes e.val x) (hf : FrameRep nodes heap.cells.val f.val Φ) :
    eval.cells.thunk_pending heap e f ⦃ r => Grew nodes heap r.2 1 ∧
      ThunkRep nodes r.2.cells.val r.1.val (.pending x Φ) ⦄ := by
  unfold eval.cells.thunk_pending
  apply spec_mono (intern_grew heap (.Pending e f) hwf hlen (fun c _ => same_cell_pending c e f) ?_ (fun _ => by simp [CellSmallAt]))
  · intro r ⟨hg, hr⟩
    exact ⟨hg, .pending hr he (frameMono hg.1 hf)⟩
  · intro hne
    refine wf_push_thunk hwf (by simp [ThunkKind]) ?_ trivial ?_ ?_
    · intro j hj
      simp only [cellParts, List.mem_singleton] at hj
      subst hj
      exact frame_lt hf
    · exact expr_lt he
    intro j t hj hn hj'
    cases hn
    case pending he' hf' h =>
      rw [getElem_new] at h
      cases h
      have e0 := exprFun he' _ he
      subst e0
      have hf2 := frameMono (cs' := heap.cells.val ++ [.Pending e f]) ⟨[.Pending e f], rfl⟩ hf
      have e1 := frameFun hf' _ hf2
      subst e1
      have hj'' := thunkDown hwf.2.1 hj' hj
      cases hj'' with
      | pending h2 he3 hf3 =>
        have h1 := hprog.2.1 _ _ _ he3 he
        have h2' := hwf.2.2.2.2.2.2.1 _ _ _ hf3 hf
        exact hne _ (List.mem_of_getElem? h2) (by
          rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2'])
    next => simp_all


end Lemma.Link.Lists
