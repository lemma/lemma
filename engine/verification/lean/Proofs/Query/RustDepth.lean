module
public import Proofs.Query.RustOutcome
public import Proofs.Steps.HeapReads
public import Proofs.Steps.ListsMemo
public import Proofs.Machine.History

/-! The table of depths of `engine/src/core/eval/query/table.rs` against `DepthRep`:
`DepthLE` is monotone (`thunk_depth_mono` and the others), so the least depth of a cell is
`Least (CellDepthLE i)`, and that of a cell that stands for a value, a thunk, an instance or a frame
is the greatest of those of the cells it is made from (`readParts`, which `part` reads), one more
for a pending thunk (`cellDepth_parts`); a frame nests at most as deep as its id
(`frame_depth_self`), which gives the room for that one more. `DepthTable::depth` makes the depth
of a cell that stands for something and of the cells it reaches, and only those, with a stack
(`depth_loop_spec`); `new`, `known`, `part`, `depth_of`, `grow`, `depth`, `outcome_depth` and
`within` refine `DepthRep` and `Outcome.DepthLE`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Ir

/-! ## `DepthLE` is monotone -/

theorem thunk_depth_mono {n : Nat} {t : Thunk} (h : Thunk.DepthLE n t) :
    ∀ m, n ≤ m → Thunk.DepthLE m t := by
  refine Thunk.DepthLE.rec
    (motive_1 := fun n t _ => ∀ m, n ≤ m → Thunk.DepthLE m t)
    (motive_2 := fun n v _ => ∀ m, n ≤ m → Value.DepthLE m v)
    (motive_3 := fun n i _ => ∀ m, n ≤ m → Instance.DepthLE m i)
    (motive_4 := fun n Φ _ => ∀ m, n ≤ m → Frame.DepthLE m Φ)
    ?k_ready ?k_pending ?k_bool ?k_num ?k_amt ?k_radical ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_imk
    ?k_fmk h
  case k_ready => intro n v _ ih m hm; exact .ready (ih m hm)
  case k_pending =>
    intro n e Φ _ ih m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .pending (ih k (by omega))
  case k_bool => intro n b m _; exact .bool
  case k_num => intro n q m _; exact .num
  case k_amt => intro n q u m _; exact .amt
  case k_radical => intros; exact .radical
  case k_text => intro n s m _; exact .text
  case k_range => intro n a b _ _ iha ihb m hm; exact .range (iha m hm) (ihb m hm)
  case k_list => intro n ts _ ih m hm; exact .list fun t ht => ih t ht m hm
  case k_inst => intro n i _ ih m hm; exact .inst (ih m hm)
  case k_keyed =>
    intro n rows _ _ ihi ihv m hm
    exact .keyed (fun r hr => ihi r hr m hm) (fun r hr x hx => ihv r hr x hx m hm)
  case k_imk => intro n d p args _ ih m hm; exact .mk fun a ha => ih a ha m hm
  case k_fmk =>
    intro n i bs ow _ _ ihi ihb m hm
    exact .mk (ihi m hm) (fun b hb hne => ihb b hb hne m hm)

theorem value_depth_mono {n : Nat} {v : Value} (h : Value.DepthLE n v) :
    ∀ m, n ≤ m → Value.DepthLE m v := by
  intro m hm
  have := thunk_depth_mono (Thunk.DepthLE.ready h) m hm
  cases this with
  | ready h' => exact h'

theorem instance_depth_mono {n : Nat} {i : Instance} (h : Instance.DepthLE n i) :
    ∀ m, n ≤ m → Instance.DepthLE m i := by
  intro m hm
  have := value_depth_mono (Value.DepthLE.inst h) m hm
  cases this with
  | inst h' => exact h'

theorem frame_depth_mono {n : Nat} {Φ : Frame} (h : Frame.DepthLE n Φ) :
    ∀ m, n ≤ m → Frame.DepthLE m Φ := by
  intro m hm
  cases h with
  | mk hi hb =>
    exact .mk (instance_depth_mono hi m hm) (fun b hb' hne => thunk_depth_mono (hb b hb' hne) m hm)

/-- `CellDepthLE` is monotone. -/
theorem cellDepth_mono {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i n : Nat}
    (h : CellDepthLE nodes heap i n) : ∀ m, n ≤ m → CellDepthLE nodes heap i m := by
  intro m hm
  rcases h with ⟨v, hv, hd⟩ | ⟨t, ht, hd⟩ | ⟨I, hI, hd⟩ | ⟨Φ, hΦ, hd⟩
  · exact Or.inl ⟨v, hv, value_depth_mono hd m hm⟩
  · exact Or.inr (Or.inl ⟨t, ht, thunk_depth_mono hd m hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨I, hI, instance_depth_mono hd m hm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Φ, hΦ, frame_depth_mono hd m hm⟩))

/-- The least depth of a cell: the cell nests at most `m` deep exactly when `n ≤ m`. -/
def DepthIs (nodes : List ir.program.Node) (heap : eval.heap.Heap) (i n : Nat) : Prop :=
  ∀ m, CellDepthLE nodes heap i m ↔ n ≤ m

theorem depthIs_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i n : Nat} :
    DepthIs nodes heap i n ↔
      CellDepthLE nodes heap i n ∧ ∀ m, CellDepthLE nodes heap i m → n ≤ m := by
  constructor
  · intro h
    exact ⟨(h n).mpr le_rfl, fun m hm => (h m).mp hm⟩
  · rintro ⟨h1, h2⟩ m
    exact ⟨h2 m, cellDepth_mono h1 m⟩

/-! ## A value cell nests as its value does -/

/-- A value cell stands for no thunk, instance or frame. -/
theorem value_not_other {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {v : Value} (hv : ValueRep nodes heap i v) :
    (∀ t, ¬ ThunkRep nodes heap i t) ∧ (∀ I, ¬ InstanceRep nodes heap i I) ∧
      (∀ Φ, ¬ FrameRep nodes heap i Φ) := by
  refine ⟨fun t ht => ?_, fun I hI => ?_, fun Φ hΦ => ?_⟩
  · cases hv <;> cases ht <;> simp_all
  · cases hv <;> cases hI <;> simp_all
  · cases hv <;> cases hΦ <;> simp_all

/-- A value cell nests at most `m` deep exactly when its value does. -/
theorem cellDepth_value {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {v : Value} (hv : ValueRep nodes heap i v) (m : Nat) :
    CellDepthLE nodes heap i m ↔ Value.DepthLE m v := by
  obtain ⟨ht, hI, hΦ⟩ := value_not_other hv
  constructor
  · rintro (⟨v', hv', hd⟩ | ⟨t, h, -⟩ | ⟨I, h, -⟩ | ⟨Φ, h, -⟩)
    · rw [Lists.valueFun hv v' hv']; exact hd
    · exact absurd h (ht t)
    · exact absurd h (hI I)
    · exact absurd h (hΦ Φ)
  · intro hd
    exact Or.inl ⟨v, hv, hd⟩

/-- A value cell is not a cell of a path, a subject, a source or a violation. -/
theorem value_not_noDepth {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {v : Value} (hv : ValueRep nodes heap i v) :
    ∃ c, heap.cells.val[i]? = some c ∧ ¬ NoDepthCell c := by
  cases hv <;> exact ⟨_, ‹_›, by simp [NoDepthCell]⟩


/-! ## Least depths -/

/-- `n` is the least number with `P`, and `P` holds from it on. -/
def Least (P : Nat → Prop) (n : Nat) : Prop := ∀ m, P m ↔ n ≤ m

theorem least_congr {P Q : Nat → Prop} {n : Nat} (h : Least P n) (hpq : ∀ m, P m ↔ Q m) :
    Least Q n := fun m => (hpq m).symm.trans (h m)

theorem least_and {P Q : Nat → Prop} {a b : Nat} (hp : Least P a) (hq : Least Q b) :
    Least (fun m => P m ∧ Q m) (max a b) := by
  intro m
  show P m ∧ Q m ↔ _
  rw [hp m, hq m, Nat.max_le]

theorem least_true : Least (fun _ => True) 0 := fun m => by simp

theorem least_succ {P : Nat → Prop} {a : Nat} (hp : Least P a) :
    Least (fun m => ∃ k, m = k + 1 ∧ P k) (a + 1) := by
  intro m
  constructor
  · rintro ⟨k, rfl, hk⟩
    have := (hp k).mp hk
    omega
  · intro hm
    exact ⟨m - 1, by omega, (hp (m - 1)).mpr (by omega)⟩

theorem least_imp {P : Nat → Prop} {a : Nat} (hp : Least P a) (c : Prop) [Decidable c] :
    Least (fun m => c → P m) (if c then a else 0) := by
  intro m
  by_cases hc : c
  · simp only [hc, true_implies, ↓reduceIte]
    exact hp m
  · simp [hc]

theorem least_forall_mem {α : Type} {P : α → Nat → Prop} {xs : List α} {a b : Nat}
    (ha : Least (fun m => ∀ y ∈ xs, P y m) a) (x : α) (hb : Least (P x) b) :
    Least (fun m => ∀ y ∈ xs ++ [x], P y m) (max a b) := by
  refine least_congr (least_and ha hb) fun m => ?_
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩ y (hy | rfl)
    · exact h1 y hy
    · exact h2
  · intro h
    exact ⟨fun y hy => h y (Or.inl hy), h x (Or.inr rfl)⟩

theorem depthIs_least {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i n : Nat} :
    DepthIs nodes heap i n ↔ Least (CellDepthLE nodes heap i) n := Iff.rfl

/-! ## Inversions of `DepthLE` -/

theorem range_depth_iff {m : Nat} {x y : Value} :
    Value.DepthLE m (.range x y) ↔ Value.DepthLE m x ∧ Value.DepthLE m y :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .range h.1 h.2⟩

theorem list_depth_iff {m : Nat} {ts : List Thunk} :
    Value.DepthLE m (.list ts) ↔ ∀ t ∈ ts, Thunk.DepthLE m t :=
  ⟨fun h => by cases h; assumption, fun h => .list h⟩

theorem inst_depth_iff {m : Nat} {I : Instance} :
    Value.DepthLE m (.inst I) ↔ Instance.DepthLE m I :=
  ⟨fun h => by cases h; assumption, fun h => .inst h⟩

theorem keyed_depth_iff {m : Nat} {rows : List (Instance × List Value)} :
    Value.DepthLE m (.keyed rows) ↔
      ∀ r ∈ rows, Instance.DepthLE m r.1 ∧ ∀ x ∈ r.2, Value.DepthLE m x :=
  ⟨fun h => by cases h with | keyed hi hv => exact fun r hr => ⟨hi r hr, hv r hr⟩,
   fun h => .keyed (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)⟩

theorem ready_depth_iff {m : Nat} {v : Value} :
    Thunk.DepthLE m (.ready v) ↔ Value.DepthLE m v :=
  ⟨fun h => by cases h; assumption, fun h => .ready h⟩

theorem pending_depth_iff {m : Nat} {e : Expr} {Φ : Frame} :
    Thunk.DepthLE m (.pending e Φ) ↔ ∃ k, m = k + 1 ∧ Frame.DepthLE k Φ :=
  ⟨fun h => by cases h with | pending h => exact ⟨_, rfl, h⟩,
   fun ⟨k, hk, h⟩ => hk ▸ .pending h⟩

theorem instance_depth_iff {m d : Nat} {p : Key} {args : List (Nat × Thunk)} :
    Instance.DepthLE m (.mk d p args) ↔ ∀ a ∈ args, Thunk.DepthLE m a.2 :=
  ⟨fun h => by cases h; assumption, fun h => .mk h⟩

theorem root_depth_iff {m : Nat} {I : Instance} {ow : Option Nat} :
    Frame.DepthLE m (.mk I [] ow) ↔ Instance.DepthLE m I :=
  ⟨fun h => by cases h; assumption, fun h => .mk h (by simp)⟩

theorem cons_depth_iff {m : Nat} {I : Instance} {t : Thunk} {n : Nat} {e : Expr}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} :
    Frame.DepthLE m (.mk I (((t, n), e) :: bs) ow) ↔
      (Instance.DepthLE m I ∧ Frame.DepthLE m (.mk I bs ow)) ∧ (n ≠ 0 → Thunk.DepthLE m t) := by
  constructor
  · intro h
    cases h with
    | mk hi hb =>
      exact ⟨⟨hi, .mk hi fun b hb' hne => hb b (List.mem_cons_of_mem _ hb') hne⟩,
        fun hne => hb _ List.mem_cons_self hne⟩
  · rintro ⟨⟨hi, hrest⟩, ht⟩
    cases hrest with
    | mk _ hb =>
      refine .mk hi fun b hb' hne => ?_
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact ht hne
      · exact hb b hb' hne

/-! ## Thunk, instance and frame cells -/

theorem thunk_not_other {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {t : Thunk} (ht : ThunkRep nodes heap i t) :
    (∀ v, ¬ ValueRep nodes heap i v) ∧ (∀ I, ¬ InstanceRep nodes heap i I) ∧
      (∀ Φ, ¬ FrameRep nodes heap i Φ) := by
  refine ⟨fun v hv => ?_, fun I hI => ?_, fun Φ hΦ => ?_⟩
  · cases hv <;> cases ht <;> simp_all
  · cases ht <;> cases hI <;> simp_all
  · cases hΦ <;> cases ht <;> simp_all

theorem instance_not_other {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {I : Instance} (hI : InstanceRep nodes heap i I) :
    (∀ v, ¬ ValueRep nodes heap i v) ∧ (∀ t, ¬ ThunkRep nodes heap i t) ∧
      (∀ Φ, ¬ FrameRep nodes heap i Φ) := by
  refine ⟨fun v hv => ?_, fun t ht => ?_, fun Φ hΦ => ?_⟩
  · cases hv <;> cases hI <;> simp_all
  · cases ht <;> cases hI <;> simp_all
  · cases hΦ <;> cases hI <;> simp_all

theorem frame_not_other {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {Φ : Frame} (hΦ : FrameRep nodes heap i Φ) :
    (∀ v, ¬ ValueRep nodes heap i v) ∧ (∀ t, ¬ ThunkRep nodes heap i t) ∧
      (∀ I, ¬ InstanceRep nodes heap i I) := by
  refine ⟨fun v hv => ?_, fun t ht => ?_, fun I hI => ?_⟩
  · cases hv <;> cases hΦ <;> simp_all
  · cases ht <;> cases hΦ <;> simp_all
  · cases hΦ <;> cases hI <;> simp_all

theorem cellDepth_thunk {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {t : Thunk} (ht : ThunkRep nodes heap i t) (m : Nat) :
    CellDepthLE nodes heap i m ↔ Thunk.DepthLE m t := by
  obtain ⟨hv, hI, hΦ⟩ := thunk_not_other ht
  constructor
  · rintro (⟨v, h, -⟩ | ⟨t', ht', hd⟩ | ⟨I, h, -⟩ | ⟨Φ, h, -⟩)
    · exact absurd h (hv v)
    · rw [Lists.thunkFun ht t' ht']; exact hd
    · exact absurd h (hI I)
    · exact absurd h (hΦ Φ)
  · intro hd
    exact Or.inr (Or.inl ⟨t, ht, hd⟩)

theorem cellDepth_instance {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {I : Instance} (hI : InstanceRep nodes heap i I) (m : Nat) :
    CellDepthLE nodes heap i m ↔ Instance.DepthLE m I := by
  obtain ⟨hv, ht, hΦ⟩ := instance_not_other hI
  constructor
  · rintro (⟨v, h, -⟩ | ⟨t, h, -⟩ | ⟨I', hI', hd⟩ | ⟨Φ, h, -⟩)
    · exact absurd h (hv v)
    · exact absurd h (ht t)
    · rw [Lists.instanceFun hI I' hI']; exact hd
    · exact absurd h (hΦ Φ)
  · intro hd
    exact Or.inr (Or.inr (Or.inl ⟨I, hI, hd⟩))

theorem cellDepth_frame {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {Φ : Frame} (hΦ : FrameRep nodes heap i Φ) (m : Nat) :
    CellDepthLE nodes heap i m ↔ Frame.DepthLE m Φ := by
  obtain ⟨hv, ht, hI⟩ := frame_not_other hΦ
  constructor
  · rintro (⟨v, h, -⟩ | ⟨t, h, -⟩ | ⟨I, h, -⟩ | ⟨Φ', hΦ', hd⟩)
    · exact absurd h (hv v)
    · exact absurd h (ht t)
    · exact absurd h (hI I)
    · rw [Lists.frameFun hΦ Φ' hΦ']; exact hd
  · intro hd
    exact Or.inr (Or.inr (Or.inr ⟨Φ, hΦ, hd⟩))

theorem thunk_not_noDepth {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {t : Thunk} (ht : ThunkRep nodes heap i t) :
    ∃ c, heap.cells.val[i]? = some c ∧ ¬ NoDepthCell c := by
  cases ht <;> exact ⟨_, ‹_›, by simp [NoDepthCell]⟩

theorem instance_not_noDepth {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {I : Instance} (hI : InstanceRep nodes heap i I) :
    ∃ c, heap.cells.val[i]? = some c ∧ ¬ NoDepthCell c := by
  cases hI; exact ⟨_, ‹_›, by simp [NoDepthCell]⟩

theorem frame_not_noDepth {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {Φ : Frame} (hΦ : FrameRep nodes heap i Φ) :
    ∃ c, heap.cells.val[i]? = some c ∧ ¬ NoDepthCell c := by
  cases hΦ <;> exact ⟨_, ‹_›, by simp [NoDepthCell]⟩



theorem max_ok (a b : Usize) : ∃ c, eval.query.table.max a b = ok c ∧ c.val = max a.val b.val := by
  unfold eval.query.table.max
  by_cases h : a < b
  · have : a.val < b.val := h
    exact ⟨b, by simp [h], by omega⟩
  · have : ¬ a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩

theorem least_and_mem {α : Type} {A : Nat → Prop} {P : α → Nat → Prop} {xs : List α} {a b : Nat}
    (ha : Least (fun m => A m ∧ ∀ y ∈ xs, P y m) a) (x : α) (hb : Least (P x) b) :
    Least (fun m => A m ∧ ∀ y ∈ xs ++ [x], P y m) (max a b) := by
  refine least_congr (least_and ha hb) fun m => ?_
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, fun y hy => ?_⟩
    rcases hy with hy | rfl
    · exact h1 y hy
    · exact h2
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, fun y hy => h y (Or.inl hy)⟩, h x (Or.inr rfl)⟩

theorem take_succ_some {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l.take (k + 1) = l.take k ++ [x] := by
  rw [List.take_add_one, h]
  rfl

/-! ## A frame cell nests at most as deep as its id -/

/-- A frame nests at most as deep as the id of its cell: a cell holds ids of earlier cells, and a
pending thunk is one deeper than its frame. -/
theorem frame_depth_self {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hparts : ∀ i c, heap.cells.val[i]? = some c → ∀ j ∈ cellParts heap c, j < i) {i : Nat}
    {Φ : Frame} (h : FrameRep nodes heap i Φ) : Frame.DepthLE i Φ := by
  refine FrameRep.rec
    (motive_1 := fun i x _ => Value.DepthLE i x)
    (motive_2 := fun i x _ => Thunk.DepthLE i x)
    (motive_3 := fun i x _ => Instance.DepthLE i x)
    (motive_4 := fun i x _ => Frame.DepthLE i x)
    (motive_5 := fun a b _ => ∀ m, (∀ y ∈ a, y.thunk.val ≤ m) → ∀ z ∈ b, Thunk.DepthLE m z.2)
    (motive_6 := fun vs a b _ => ∀ m, (∀ r ∈ a, r.instance.val ≤ m) → (∀ j ∈ vs, j ≤ m) →
      ∀ z ∈ b, Instance.DepthLE m z.1 ∧ ∀ x ∈ z.2, Value.DepthLE m x)
    (motive_7 := fun a b _ => ∀ m, (∀ j ∈ a, j ≤ m) → ∀ z ∈ b, Thunk.DepthLE m z)
    (motive_8 := fun a b _ => ∀ m, (∀ j ∈ a, j ≤ m) → ∀ z ∈ b, Value.DepthLE m z)
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  case k_bool => intros; exact .bool
  case k_num => intros; exact .num
  case k_amt => intros; exact .amt
  case k_radical | k_pair => intros; exact .radical
  case k_text => intros; exact .text
  case k_range =>
    intro i a b x y h hx hy ihx ihy
    have ha := hparts i _ h a.val (by simp [cellParts])
    have hb := hparts i _ h b.val (by simp [cellParts])
    exact .range (value_depth_mono ihx i (by omega)) (value_depth_mono ihy i (by omega))
  case k_list =>
    intro i s ts h hs ht ih
    exact .list (ih i fun j hj => Nat.le_of_lt (hparts i _ h j (by simpa [cellParts] using hj)))
  case k_inst =>
    intro i j I h hj ih
    have := hparts i _ h j.val (by simp [cellParts])
    exact .inst (instance_depth_mono ih i (by omega))
  case k_keyed =>
    intro i s v rl h hs hv hr ih
    have hall := ih i
      (fun r hr => Nat.le_of_lt (hparts i _ h r.instance.val
        (by simp only [cellParts, List.mem_append, List.mem_map]; exact Or.inl ⟨r, hr, rfl⟩)))
      (fun j hj => Nat.le_of_lt (hparts i _ h j
        (by simp only [cellParts, List.mem_append]; exact Or.inr hj)))
    exact keyed_depth_iff.mpr hall
  case k_ready =>
    intro i v x h hv ih
    have := hparts i _ h v.val (by simp [cellParts])
    exact .ready (value_depth_mono ih i (by omega))
  case k_pending =>
    intro i e f x Φ h he hf ih
    have := hparts i _ h f.val (by simp [cellParts])
    exact thunk_depth_mono (Thunk.DepthLE.pending (e := x) ih) i (by omega)
  case k_mk =>
    intro i d p s dl k al h hd hp hs ha ih
    exact .mk (ih i fun y hy => Nat.le_of_lt (hparts i _ h y.thunk.val
      (by simp only [cellParts, List.mem_cons, List.mem_map]; exact Or.inr ⟨y, hy, rfl⟩)))
  case k_root =>
    intro i j o I ol h hj ho ihj
    have := hparts i _ h j.val (by simp [cellParts])
    exact .mk (instance_depth_mono ihj i (by omega)) (by simp)
  case k_cons =>
    intro i j p o b I bl ol t n e h hj ho ht hn he hp ihj iht ihp
    have h1 := hparts i _ h j.val (by simp [cellParts])
    have h2 := hparts i _ h b.thunk.val (by simp [cellParts])
    have h3 := hparts i _ h p.val (by simp [cellParts])
    exact cons_depth_iff.mpr ⟨⟨instance_depth_mono ihj i (by omega),
      frame_depth_mono ihp i (by omega)⟩, fun _ => thunk_depth_mono iht i (by omega)⟩
  case k_argsNil => intro m _ z hz; simp at hz
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr m hm z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact thunk_depth_mono iht m (hm a List.mem_cons_self)
    · exact ihr m (fun y hy => hm y (List.mem_cons_of_mem _ hy)) z hz
  case k_rowsNil => intro vs m _ _ z hz; simp at hz
  case k_rowsCons =>
    intro vs r xs I ks rest hi hs hk hr ihi ihk ihr m hm hv z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨instance_depth_mono ihi m (hm r List.mem_cons_self),
        ihk m fun j hj => hv j (List.mem_of_mem_drop (List.mem_of_mem_take hj))⟩
    · exact ihr m (fun y hy => hm y (List.mem_cons_of_mem _ hy)) hv z hz
  case k_thNil => intro m _ z hz; simp at hz
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 m hm z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact thunk_depth_mono ih1 m (hm a List.mem_cons_self)
    · exact ih2 m (fun y hy => hm y (List.mem_cons_of_mem _ hy)) z hz
  case k_vNil => intro m _ z hz; simp at hz
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 m hm z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact value_depth_mono ih1 m (hm a List.mem_cons_self)
    · exact ih2 m (fun y hy => hm y (List.mem_cons_of_mem _ hy)) z hz

/-! ## The depth of a cell from those of its parts -/

theorem forall₂_all_iff {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2) (hpq : ∀ a b, R a b → (P a ↔ Q b)) :
    (∀ a ∈ l1, P a) ↔ ∀ b ∈ l2, Q b := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [hpq _ _ hab, ih]

theorem instArgs_mem {nodes : List ir.program.Node} {heap : eval.heap.Heap} {xs : List eval.heap.Arg}
    {al : List (Nat × Thunk)} (h : InstArgsRep nodes heap xs al) {x : eval.heap.Arg} (hx : x ∈ xs) :
    ∃ t, ThunkRep nodes heap x.thunk.val t := by
  induction xs generalizing al with
  | nil => cases hx
  | cons a xs ih =>
    cases h with
    | cons hl ht hr =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, ht⟩
      · exact ih hr hx

theorem instArgs_depth_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {xs : List eval.heap.Arg} {al : List (Nat × Thunk)} (h : InstArgsRep nodes heap xs al) (m : Nat) :
    (∀ a ∈ al, Thunk.DepthLE m a.2) ↔ ∀ x ∈ xs, CellDepthLE nodes heap x.thunk.val m := by
  induction xs generalizing al with
  | nil => cases h; simp
  | cons a xs ih =>
    cases h with
    | cons hl ht hr =>
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [ih hr, cellDepth_thunk ht]

/-! ## The parts of a cell -/

/-- The cell `i` stands for a value, a thunk, an instance or a frame. -/
def CellDecodes (nodes : List ir.program.Node) (heap : eval.heap.Heap) (i : Nat) : Prop :=
  (∃ v, ValueRep nodes heap i v) ∨ (∃ t, ThunkRep nodes heap i t) ∨
    (∃ I, InstanceRep nodes heap i I) ∨ (∃ Φ, FrameRep nodes heap i Φ)

/-- The cells whose depths make the depth of a cell, in the order `part` gives them: the ends of a
range, the elements of a list, the values of a table, the instance of an instance value, the value
of a ready thunk and the frame of a pending one, the thunks of the arguments of an instance, the
instance and the rest of a frame and the thunk of its binder at a known position. -/
def readParts (heap : eval.heap.Heap) : eval.heap.Cell → List Nat
  | .Range a b => [a.val, b.val]
  | .List s => spanIds heap s
  | .Keyed _ v => spanIds heap v
  | .Inst j => [j.val]
  | .Ready v => [v.val]
  | .Pending _ f => [f.val]
  | .Instance _ _ s => (spanOf heap.args.val s).map (·.thunk.val)
  | .FrameRoot j _ => [j.val]
  | .Frame j _ b p => if b.position.val ≠ 0 then [j.val, p.val, b.thunk.val] else [j.val, p.val]
  | _ => []

/-- The parts of the cell `i`, none past the cells. -/
def partsAt (heap : eval.heap.Heap) (i : Nat) : List Nat :=
  match heap.cells.val[i]? with
  | some c => readParts heap c
  | none => []

theorem partsAt_of {heap : eval.heap.Heap} {i : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) : partsAt heap i = readParts heap c := by
  simp [partsAt, hc]

/-- A pending thunk is one deeper than its parts. -/
def isPending : eval.heap.Cell → Bool
  | .Pending _ _ => true
  | _ => false

/-- The ranges that `part` reads are in the heap. -/
def SpansIn (heap : eval.heap.Heap) : eval.heap.Cell → Prop
  | .List s => SpanIn heap.ids.val s
  | .Keyed _ v => SpanIn heap.ids.val v
  | .Instance _ _ s => SpanIn heap.args.val s
  | _ => True

theorem readParts_sub (heap : eval.heap.Heap) (c : eval.heap.Cell) :
    ∀ j ∈ readParts heap c, j ∈ cellParts heap c := by
  intro j hj
  cases c with
  | Range a b => simpa [readParts, cellParts] using hj
  | List s => simpa [readParts, cellParts] using hj
  | Keyed s v => simp only [readParts] at hj; simp [cellParts, hj]
  | Inst i => simpa [readParts, cellParts] using hj
  | Ready v => simpa [readParts, cellParts] using hj
  | Pending e f => simpa [readParts, cellParts] using hj
  | Instance d p s =>
    simp only [readParts, List.mem_map] at hj
    simp only [cellParts, List.mem_cons, List.mem_map]
    exact Or.inr hj
  | FrameRoot i o => simpa [readParts, cellParts] using hj
  | Frame i o b p =>
    simp only [cellParts, List.mem_cons, List.not_mem_nil, or_false]
    simp only [readParts] at hj
    split at hj <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hj <;> omega
  | _ => simp [readParts] at hj

/-- A cell that stands for something is not of a path, a subject, a source or a violation, and the
ranges it holds are in the heap. -/
theorem decodes_cell {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    (h : CellDecodes nodes heap i) :
    ∃ c, heap.cells.val[i]? = some c ∧ ¬ NoDepthCell c ∧ SpansIn heap c := by
  rcases h with ⟨v, hv⟩ | ⟨t, ht⟩ | ⟨I, hI⟩ | ⟨Φ, hΦ⟩
  · cases hv <;> exact ⟨_, ‹_›, by simp [NoDepthCell],
      by first | (simp only [SpansIn]; assumption) | simp [SpansIn]⟩
  · cases ht <;> exact ⟨_, ‹_›, by simp [NoDepthCell], by simp [SpansIn]⟩
  · cases hI; exact ⟨_, ‹_›, by simp [NoDepthCell], by simp only [SpansIn]; assumption⟩
  · cases hΦ <;> exact ⟨_, ‹_›, by simp [NoDepthCell], by simp [SpansIn]⟩

theorem only_spec (x k : Usize) :
    eval.query.table.only x k ⦃ o => o.map (·.val) = [x.val][k.val]? ⦄ := by
  unfold eval.query.table.only
  by_cases hk : k = 0#usize
  · subst hk; simp
  · have : k.val ≠ 0 := by intro h; apply hk; scalar_tac
    simp only [hk, ↓reduceIte, spec_ok, Option.map_none]
    obtain ⟨n, hn⟩ : ∃ n, k.val = n + 1 := ⟨k.val - 1, by omega⟩
    simp [hn]

theorem nth_spec (ids : Slice Usize) (k : Usize) :
    eval.query.table.nth ids k ⦃ o => o.map (·.val) = (ids.val.map (·.val))[k.val]? ⦄ := by
  unfold eval.query.table.nth
  by_cases hk : k < Slice.len ids
  · have hk' : k.val < ids.val.length := by scalar_tac
    obtain ⟨x, hx⟩ : ∃ x, ids.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hk'⟩
    simp only [hk, ↓reduceIte]
    rw [Lists.slice_index_ok ids k x hx, bind_ok, spec_ok]
    simp [hx]
  · have hk' : ¬ k.val < ids.val.length := by scalar_tac
    simp only [hk, ↓reduceIte, spec_ok, Option.map_none]
    simp only [List.getElem?_map]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- `part`: the `k`th part of a cell that is not of a path, a subject, a source or a violation. -/
theorem part_spec {heap : eval.heap.Heap} {id : Usize} {c : eval.heap.Cell}
    (hc : heap.cells.val[id.val]? = some c) (hnd : ¬ NoDepthCell c) (hs : SpansIn heap c)
    (k : Usize) :
    eval.query.table.part heap id k ⦃ o => o.map (·.val) = (readParts heap c)[k.val]? ⦄ := by
  unfold eval.query.table.part
  rw [vec_index_ok hc, bind_ok]
  cases c with
  | Range a b =>
    simp only [readParts]
    by_cases h0 : k = 0#usize
    · subst h0; simp
    · have h0' : k.val ≠ 0 := by intro h; apply h0; scalar_tac
      by_cases h1 : k = 1#usize
      · subst h1; simp
      · have h1' : k.val ≠ 1 := by intro h; apply h1; scalar_tac
        simp only [h0, h1, ↓reduceIte, spec_ok, Option.map_none]
        rw [List.getElem?_eq_none (by simp; omega)]
  | List s =>
    simp only [readParts, SpansIn] at hs ⊢
    obtain ⟨r, hr, hrv⟩ := spec_imp_exists (ids_of_spec heap s hs)
    rw [hr, bind_ok]
    refine spec_mono (nth_spec r k) fun o ho => ?_
    rw [ho, hrv]
    rfl
  | Keyed s v =>
    simp only [readParts, SpansIn] at hs ⊢
    obtain ⟨r, hr, hrv⟩ := spec_imp_exists (ids_of_spec heap v hs)
    rw [hr, bind_ok]
    refine spec_mono (nth_spec r k) fun o ho => ?_
    rw [ho, hrv]
    rfl
  | Inst i => exact only_spec i k
  | Ready v => exact only_spec v k
  | Pending e f => exact only_spec f k
  | FrameRoot i o => exact only_spec i k
  | Instance d p s =>
    simp only [readParts, SpansIn] at hs ⊢
    obtain ⟨r, hr, hrv⟩ := spec_imp_exists (args_of_spec heap s hs)
    rw [hr, bind_ok]
    by_cases hk : k < Slice.len r
    · have hk' : k.val < r.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, r.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hk'⟩
      simp only [hk, ↓reduceIte]
      rw [Lists.slice_index_ok r k x hx, bind_ok, spec_ok]
      rw [← hrv]
      simp [hx]
    · have hk' : ¬ k.val < r.val.length := by scalar_tac
      simp only [hk, ↓reduceIte, spec_ok, Option.map_none]
      rw [← hrv, List.getElem?_map, List.getElem?_eq_none (by omega)]
      rfl
  | Frame i o b p =>
    simp only [readParts]
    by_cases h0 : k = 0#usize
    · subst h0; by_cases hp : b.position.val = 0 <;> simp [hp]
    · have h0' : k.val ≠ 0 := by intro h; apply h0; scalar_tac
      by_cases h1 : k = 1#usize
      · subst h1; by_cases hp : b.position.val = 0 <;> simp [hp]
      · have h1' : k.val ≠ 1 := by intro h; apply h1; scalar_tac
        by_cases h2 : k = 2#usize
        · subst h2
          by_cases hp : b.position = 0#usize
          · simp [hp]
          · have : b.position.val ≠ 0 := by intro h; apply hp; scalar_tac
            simp [hp, this]
        · have h2' : k.val ≠ 2 := by intro h; apply h2; scalar_tac
          simp only [h0, h1, h2, ↓reduceIte, spec_ok, Option.map_none]
          split <;> rw [List.getElem?_eq_none (by simp; omega)]
  | _ => first | (simp [readParts]; done) | exact (hnd (by simp [NoDepthCell])).elim

/-! ## The depth of a cell from those of its parts -/

/-- The parts of a cell all nest at most `m` deep. -/
def PartsLE (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : eval.heap.Cell)
    (m : Nat) : Prop :=
  ∀ j ∈ readParts heap c, CellDepthLE nodes heap j m

/-- The values of a table laid out by its rows (`KeyedLayout`): each stands for a value, and they
nest at most `m` deep exactly when the instances and the keys of the rows do. -/
theorem keyed_values {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : List Nat}
    {xs : List eval.heap.Row} {rl : List (Instance × List Value)} (hr : RowsRep nodes heap vs xs rl) :
    ∀ o, KeyedLayout heap o xs (vs.drop o) →
      (∀ j ∈ vs.drop o, ∃ x, ValueRep nodes heap j x) ∧
      ∀ m, ((∀ r ∈ rl, Instance.DepthLE m r.1 ∧ ∀ x ∈ r.2, Value.DepthLE m x) ↔
        ∀ j ∈ vs.drop o, CellDepthLE nodes heap j m) := by
  induction xs generalizing rl with
  | nil =>
    intro o hl
    cases hr
    simp only [KeyedLayout] at hl
    rw [hl]
    simp
  | cons r xs ih =>
    intro o hl
    cases hr with
    | @cons _ _ _ I ks rest hi hs hk hr =>
      rcases hd : vs.drop o with _ | ⟨v, ws⟩
      · rw [hd] at hl
        simp [KeyedLayout] at hl
      rw [hd] at hl
      simp only [KeyedLayout] at hl
      obtain ⟨hv, hks, hlen, hl'⟩ := hl
      have hws : ws = vs.drop (o + 1) := by
        have h1 := congrArg List.tail hd
        rw [List.tail_drop] at h1
        simpa using h1.symm
      have hrest : ws.drop r.key_len.val = vs.drop (o + 1 + r.key_len.val) := by
        rw [hws, List.drop_drop]
      have hkeys : (vs.drop r.key_start.val).take r.key_len.val = ws.take r.key_len.val := by
        rw [hks, hws]
      rw [hrest] at hl'
      obtain ⟨ihd, ihm⟩ := ih hr _ hl'
      rw [← hrest] at ihd ihm
      have hvI : ValueRep nodes heap v (.inst I) := .inst hv hi
      rw [hkeys] at hk
      have hsplit : ws = ws.take r.key_len.val ++ ws.drop r.key_len.val :=
        (List.take_append_drop _ _).symm
      refine ⟨?_, fun m => ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨_, hvI⟩
        · rw [hsplit, List.mem_append] at hj
          rcases hj with hj | hj
          · obtain ⟨x, -, hx⟩ := forall₂_mem_left hk hj
            exact ⟨x, hx⟩
          · exact ihd j hj
      · rw [hsplit]
        simp only [List.mem_cons, List.mem_append, forall_eq_or_imp]
        rw [cellDepth_value hvI, inst_depth_iff, ihm m,
          ← forall₂_all_iff hk (P := fun j => CellDepthLE nodes heap j m)
            (Q := fun x => Value.DepthLE m x) fun j x hjx => cellDepth_value hjx m]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun j hj => hj.elim (h2 j) (h3 j)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun j hj => h2 j (Or.inl hj)⟩, fun j hj => h2 j (Or.inr hj)⟩

theorem cellValid_of {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[i]? = some c) :
    CellValid heap c :=
  hw.2.2.2.2.2.2.2.2.2.2.1 i c hc

/-- The parts of a cell that stands for something stand for something, and are earlier cells. -/
theorem parts_decode {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} (hdec : CellDecodes nodes heap i) {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) :
    ∀ j ∈ readParts heap c, CellDecodes nodes heap j ∧ j < i := by
  intro j hj
  refine ⟨?_, hw.2.1 i c hc j (readParts_sub heap c j hj)⟩
  rcases hdec with ⟨v, hv⟩ | ⟨t, ht⟩ | ⟨I, hI⟩ | ⟨Φ, hΦ⟩
  · cases hv with
    | bool h | num h | amt h | radical h | pair h | text h =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp [readParts] at hj
    | range h hx hy =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [readParts, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact Or.inl ⟨_, hx⟩
      · exact Or.inl ⟨_, hy⟩
    | list h hs ht =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      obtain ⟨t, -, hjt⟩ := forall₂_mem_left ht hj
      exact Or.inr (Or.inl ⟨t, hjt⟩)
    | inst h hj' =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [readParts, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact Or.inr (Or.inr (Or.inl ⟨_, hj'⟩))
    | keyed h hs hv hr =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      have hl : KeyedLayout heap 0 _ _ := cellValid_of hw hc
      obtain ⟨x, hx⟩ := (keyed_values hr 0 (by simpa using hl)).1 j (by simpa [readParts] using hj)
      exact Or.inl ⟨x, hx⟩
  · cases ht with
    | ready h hv =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [readParts, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact Or.inl ⟨_, hv⟩
    | pending h he hf =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [readParts, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact Or.inr (Or.inr (Or.inr ⟨_, hf⟩))
  · cases hI with
    | mk h hd hp hs ha =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [readParts, List.mem_map] at hj
      obtain ⟨x, hx, rfl⟩ := hj
      obtain ⟨t, ht⟩ := instArgs_mem ha hx
      exact Or.inr (Or.inl ⟨t, ht⟩)
  · cases hΦ with
    | root h hj' ho =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [readParts, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact Or.inr (Or.inr (Or.inl ⟨_, hj'⟩))
    | @cons _ jj pp _ bb _ _ _ _ _ _ h hj' ho ht hn he hp =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [readParts] at hj
      have hj2 : j = jj.val ∨ j = pp.val ∨ j = bb.thunk.val := by
        split at hj <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        · exact hj
        · exact hj.elim Or.inl (fun h => Or.inr (Or.inl h))
      rcases hj2 with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨_, hj'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, hp⟩))
      · exact Or.inr (Or.inl ⟨_, ht⟩)

/-- A cell that stands for something nests at most `m` deep exactly when its parts do, at most one
less deep for a pending thunk. -/
theorem cellDepth_parts {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} (hdec : CellDecodes nodes heap i) {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) (m : Nat) :
    CellDepthLE nodes heap i m ↔
      if isPending c then ∃ k, m = k + 1 ∧ PartsLE nodes heap c k else PartsLE nodes heap c m := by
  rcases hdec with ⟨v, hv⟩ | ⟨t, ht⟩ | ⟨I, hI⟩ | ⟨Φ, hΦ⟩
  · rw [cellDepth_value hv]
    cases hv with
    | bool h =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts]
      exact ⟨fun _ => by simp, fun _ => .bool⟩
    | num h =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts]
      exact ⟨fun _ => by simp, fun _ => .num⟩
    | amt h =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts]
      exact ⟨fun _ => by simp, fun _ => .amt⟩
    | radical h | pair h =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts]
      exact ⟨fun _ => by simp, fun _ => .radical⟩
    | text h =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts]
      exact ⟨fun _ => by simp, fun _ => .text⟩
    | range h hx hy =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [range_depth_iff, cellDepth_value hx, cellDepth_value hy]
    | list h hs ht =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte]
      rw [list_depth_iff, ← forall₂_all_iff ht (P := fun j => CellDepthLE nodes heap j m)
        (Q := fun t => Thunk.DepthLE m t) fun j t hjt => cellDepth_thunk hjt m]
    | inst h hj =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq]
      rw [inst_depth_iff, cellDepth_instance hj]
    | keyed h hs hv hr =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      have hl : KeyedLayout heap 0 _ _ := cellValid_of hw hc
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte]
      rw [keyed_depth_iff]
      simpa using (keyed_values hr 0 (by simpa using hl)).2 m
  · rw [cellDepth_thunk ht]
    cases ht with
    | ready h hv =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq]
      rw [ready_depth_iff, cellDepth_value hv]
    | pending h he hf =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq]
      rw [pending_depth_iff]
      simp only [cellDepth_frame hf]
  · rw [cellDepth_instance hI]
    cases hI with
    | mk h hd hp hs ha =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte, List.forall_mem_map]
      rw [instance_depth_iff, instArgs_depth_iff ha m]
  · rw [cellDepth_frame hΦ]
    cases hΦ with
    | root h hj ho =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq]
      rw [root_depth_iff, cellDepth_instance hj]
    | @cons _ jj pp _ bb _ _ _ _ n _ h hj ho ht hn he hp =>
      obtain rfl := Option.some.inj (hc.symm.trans h)
      have hpos : bb.position.val = n := hn.1
      simp only [isPending, PartsLE, readParts, Bool.false_eq_true, ↓reduceIte]
      rw [cons_depth_iff, hpos]
      by_cases h0 : n = 0
      · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, false_implies, and_true]
        rw [cellDepth_instance hj, cellDepth_frame hp]
      · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, true_implies, and_assoc]
        rw [cellDepth_instance hj, cellDepth_frame hp, cellDepth_thunk ht]

theorem readParts_length {heap : eval.heap.Heap} {c : eval.heap.Cell} (hs : SpansIn heap c) :
    (readParts heap c).length ≤ Usize.max := by
  have hspan : ∀ {α : Type} (xs : List (alloc.vec.Vec α)) (s : eval.heap.Span), SpanIn xs s →
      (spanOf xs s).length ≤ Usize.max := by
    intro α xs s ⟨v, hv, hl⟩
    have := v.property
    simp only [spanOf, hv, List.length_take, List.length_drop]
    omega
  have h3 : 3 ≤ Usize.max := by scalar_tac
  cases c with
  | List s => simpa [readParts, spanIds] using hspan _ s hs
  | Keyed r v => simpa [readParts, spanIds] using hspan _ v hs
  | Instance d p s => simpa [readParts] using hspan _ s hs
  | Frame i o b p => simp only [readParts]; split <;> simp <;> omega
  | _ => simp only [readParts, List.length_cons, List.length_nil]; omega

/-! ## Reading and making the depth of a cell -/

/-- `DepthTable::new`: no entry. -/
theorem depthTable_new_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.table.DepthTable.new ⦃ d => DepthRep nodes heap d ∧ d.depths.val = [] ⦄ := by
  unfold eval.query.table.DepthTable.new
  rw [spec_ok]
  exact ⟨fun i n h => by simp at h, by simp⟩

/-- `DepthTable::known`: the depth of an entry with one. -/
theorem depthTable_known_spec (d : eval.query.table.DepthTable) {id n : Usize}
    (h : d.depths.val[id.val]? = some (some n)) :
    eval.query.table.DepthTable.known d id = ok n := by
  unfold eval.query.table.DepthTable.known
  rw [vec_index_ok h, bind_ok]

/-- An entry of the table that is made is the least depth of its cell. -/
theorem depthRep_least {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {d : eval.query.table.DepthTable} (h : DepthRep nodes heap d) {i : Nat} {n : Usize}
    (hn : d.depths.val[i]? = some (some n)) : Least (CellDepthLE nodes heap i) n.val :=
  depthIs_iff.mpr (h i n hn)

/-- The loop of `DepthTable::depth_of`, at the `k`th part: the least depth of all parts, from that
of each. -/
theorem depth_of_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (d : eval.query.table.DepthTable) {id : Usize} {c : eval.heap.Cell}
    (hc : heap.cells.val[id.val]? = some c) (hnd : ¬ NoDepthCell c) (hs : SpansIn heap c)
    (hq : ∀ j ∈ readParts heap c, ∃ n : Usize, d.depths.val[j]? = some (some n) ∧
      Least (CellDepthLE nodes heap j) n.val)
    (m k : Usize) (hk : k.val ≤ (readParts heap c).length)
    (hm : Least (fun x => ∀ j ∈ (readParts heap c).take k.val, CellDepthLE nodes heap j x) m.val) :
    eval.query.table.DepthTable.depth_of_loop d heap id m k true ⦃ r =>
      Least (PartsLE nodes heap c) r.val ⦄ := by
  have hlen := readParts_length hs
  unfold eval.query.table.DepthTable.depth_of_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize × Bool =>
      if q.2.2 then (readParts heap c).length + 1 - q.2.1.val else 0)
    (inv := fun q => (q.2.2 = true ∧ q.2.1.val ≤ (readParts heap c).length ∧
        Least (fun x => ∀ j ∈ (readParts heap c).take q.2.1.val, CellDepthLE nodes heap j x)
          q.1.val) ∨
      (q.2.2 = false ∧ Least (PartsLE nodes heap c) q.1.val))
  · rintro ⟨a, j, more⟩ hinv
    unfold eval.query.table.DepthTable.depth_of_loop.body
    rcases hinv with ⟨hmore, hj, hl⟩ | ⟨hmore, hl⟩
    · dsimp only at hmore hj hl
      subst hmore
      simp only [↓reduceIte]
      obtain ⟨o, ho, hov⟩ := spec_imp_exists (part_spec hc hnd hs j)
      rw [ho, bind_ok]
      cases o with
      | none =>
        simp only [spec_ok]
        have hjl : j.val = (readParts heap c).length := by
          by_contra hne
          have : j.val < (readParts heap c).length := by omega
          rw [List.getElem?_eq_getElem this] at hov
          simp at hov
        refine ⟨Or.inr ⟨by simp, ?_⟩, ?_⟩
        · rw [hjl, List.take_length] at hl
          exact hl
        · simp only [↓reduceIte, Bool.false_eq_true]
          omega
      | some p =>
        simp only
        have hjl : j.val < (readParts heap c).length := by
          by_contra hne
          rw [List.getElem?_eq_none (by omega)] at hov
          simp at hov
        have hpv : (readParts heap c)[j.val]? = some p.val := by rw [← hov]; rfl
        obtain ⟨n, hn, hln⟩ := hq p.val (List.mem_of_getElem? hpv)
        rw [depthTable_known_spec d hn, bind_ok]
        obtain ⟨cc, hcc, hccv⟩ := max_ok a n
        rw [hcc, bind_ok]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
        rw [hj1, bind_ok, spec_ok]
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        refine ⟨Or.inl ⟨rfl, by dsimp only; omega, ?_⟩, ?_⟩
        · dsimp only
          rw [hj1', take_succ_some hpv, hccv]
          exact least_forall_mem hl p.val hln
        · simp only [↓reduceIte]
          omega
    · dsimp only at hmore hl
      subst hmore
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hl
  · exact Or.inl ⟨rfl, hk, hm⟩

/-- `DepthTable::depth_of`: the least depth of a cell that stands for something, from the depths of
its parts, which are made. -/
theorem depth_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {d : eval.query.table.DepthTable} (hD : DepthRep nodes heap d)
    {id : Usize} (hdec : CellDecodes nodes heap id.val)
    (hmade : ∀ j ∈ partsAt heap id.val, ∃ n : Usize, d.depths.val[j]? = some (some n)) :
    eval.query.table.DepthTable.depth_of d heap id ⦃ r =>
      Least (CellDepthLE nodes heap id.val) r.val ⦄ := by
  obtain ⟨c, hc, hnd, hs⟩ := decodes_cell hdec
  rw [partsAt_of hc] at hmade
  have hq : ∀ j ∈ readParts heap c, ∃ n : Usize, d.depths.val[j]? = some (some n) ∧
      Least (CellDepthLE nodes heap j) n.val := by
    intro j hj
    obtain ⟨n, hn⟩ := hmade j hj
    exact ⟨n, hn, depthRep_least hD hn⟩
  have hiff := cellDepth_parts hw hdec hc
  unfold eval.query.table.DepthTable.depth_of
  obtain ⟨r, hr, hrl⟩ := spec_imp_exists (depth_of_loop_spec d hc hnd hs hq 0#usize 0#usize
    (by simp) (least_congr least_true fun x => by simp))
  rw [hr, bind_ok, vec_index_ok hc, bind_ok]
  cases c with
  | Pending e f =>
    have hf : ∃ Φ, FrameRep nodes heap f.val Φ := by
      rcases hdec with ⟨v, hv⟩ | ⟨t, ht⟩ | ⟨I, hI⟩ | ⟨Φ, hΦ⟩
      · cases hv <;> simp_all
      · cases ht with
        | ready h => simp_all
        | pending h he hf' =>
          obtain ⟨-, rfl⟩ := (eval.heap.Cell.Pending.injEq _ _ _ _).mp
            (Option.some.inj (hc.symm.trans h))
          exact ⟨_, hf'⟩
      · cases hI; simp_all
      · cases hΦ <;> simp_all
    obtain ⟨Φ, hΦ⟩ := hf
    have hfi := hw.2.1 _ _ hc f.val (by simp [cellParts])
    have hidl : id.val < heap.cells.val.length := (List.getElem?_eq_some_iff.mp hc).1
    have hmax : heap.cells.val.length ≤ Usize.max := heap.cells.property
    have hrf : r.val ≤ f.val := by
      refine (hrl f.val).mp ?_
      intro j hj
      simp only [readParts, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact (cellDepth_frame hΦ f.val).mpr (frame_depth_self hw.2.1 hΦ)
    obtain ⟨r1, hr1, hr1v⟩ := usize_add_ok (x := r) (y := 1#usize) (by simp; omega)
    simp only
    rw [hr1, spec_ok]
    have hr1' : r1.val = r.val + 1 := by simpa using hr1v
    rw [hr1']
    refine least_congr (least_succ hrl) fun x => ?_
    rw [hiff x]
    rfl
  | _ =>
    simp only [spec_ok]
    refine least_congr hrl fun x => ?_
    rw [hiff x]
    rfl

/-- The loop of `DepthTable::grow`. -/
theorem grow_loop_spec (d : eval.query.table.DepthTable) (n : Usize) :
    eval.query.table.DepthTable.grow_loop d n ⦃ v =>
      v.val = d.depths.val ++ List.replicate (n.val - d.depths.val.length) none ⦄ := by
  unfold eval.query.table.DepthTable.grow_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.table.DepthTable => n.val - q.depths.val.length)
    (inv := fun q => d.depths.val.length ≤ q.depths.val.length ∧
      (q.depths.val.length ≤ n.val ∨ q.depths.val.length = d.depths.val.length) ∧
      q.depths.val = d.depths.val ++
        List.replicate (q.depths.val.length - d.depths.val.length) none)
  · rintro q ⟨hge, hle, heq⟩
    unfold eval.query.table.DepthTable.grow_loop.body
    by_cases hlt : alloc.vec.Vec.len q.depths < n
    · have hlt' : q.depths.val.length < n.val := by clear heq; scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec q.depths (none : Option Usize) (by clear heq; scalar_tac))
      rw [hv, bind_ok, spec_ok]
      have hvl : v.val.length = q.depths.val.length + 1 := by rw [hvv]; simp
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [hvl, hvv]
      nth_rewrite 1 [heq]
      rw [show q.depths.val.length + 1 - d.depths.val.length =
        (q.depths.val.length - d.depths.val.length) + 1 by omega, List.replicate_succ',
        List.append_assoc]
    · have hge' : n.val ≤ q.depths.val.length := by clear heq; scalar_tac
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [heq]
      congr 2
      rcases hle with hle | hle <;> omega
  · exact ⟨le_rfl, Or.inr rfl, by simp⟩

/-- `DepthTable::grow`: an entry `none` for each of the first `n` cells that had none. -/
theorem grow_spec (d : eval.query.table.DepthTable) (n : Usize) :
    eval.query.table.DepthTable.grow d n ⦃ d' =>
      d'.depths.val = d.depths.val ++ List.replicate (n.val - d.depths.val.length) none ⦄ := by
  unfold eval.query.table.DepthTable.grow
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (grow_loop_spec d n)
  rw [hv, bind_ok, spec_ok]
  exact hvv

/-! ## The stack of `DepthTable::depth` -/

/-- The entry of the cell `j` is made. -/
def Made (ds : List (Option Usize)) (j : Nat) : Prop := ∃ n : Usize, ds[j]? = some (some n)

/-- The cell of the visit above the `i`th. -/
def above (S : List eval.query.table.Visit) (i : Nat) : Option Nat :=
  (S[i + 1]?).map (fun e => e.cell.val)

/-- A visit of the stack of `DepthTable::depth` at the position `i`: its cell stands for something
and has no depth yet, and its id plus `i` is below the number of cells; the cell above has a
smaller id; every part of the cell before its next is made or is the cell above. -/
def VisitOk (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ds : List (Option Usize))
    (S : List eval.query.table.Visit) (i : Nat) (e : eval.query.table.Visit) : Prop :=
  e.cell.val + i < heap.cells.val.length ∧ CellDecodes nodes heap e.cell.val ∧
    ds[e.cell.val]? = some none ∧ e.next.val ≤ (partsAt heap e.cell.val).length ∧
    (∀ c, above S i = some c → c < e.cell.val) ∧
    ∀ t j, t < e.next.val → (partsAt heap e.cell.val)[t]? = some j →
      Made ds j ∨ above S i = some j

/-- The visits on the stack of `DepthTable::depth`, bottom first, each `VisitOk`; the bottom cell
is the cell asked about, which is made once the stack is empty. -/
def StackOk (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ds : List (Option Usize))
    (id : Nat) (S : List eval.query.table.Visit) : Prop :=
  (∀ i e, S[i]? = some e → VisitOk nodes heap ds S i e) ∧
  (∀ e, S[0]? = some e → e.cell.val = id) ∧ (S = [] → Made ds id)

/-- The number of entries not made. -/
def unmade (ds : List (Option Usize)) : Nat := ds.countP (fun o => o.isNone)

theorem unmade_set {ds : List (Option Usize)} {x : Nat} (hx : ds[x]? = some none) (n : Usize) :
    unmade (ds.set x (some n)) + 1 = unmade ds := by
  induction ds generalizing x with
  | nil => simp at hx
  | cons a ds ih =>
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp [unmade]
    | succ x =>
      simp only [List.getElem?_cons_succ] at hx
      have := ih hx
      simp only [unmade, List.set_cons_succ, List.countP_cons] at this ⊢
      omega

theorem made_set {ds : List (Option Usize)} {x j : Nat} {n : Usize} (h : Made ds j) :
    Made (ds.set x (some n)) j := by
  obtain ⟨m, hm⟩ := h
  by_cases hxj : x = j
  · subst hxj
    exact ⟨n, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hm).1]⟩
  · exact ⟨m, by rw [List.getElem?_set_ne hxj]; exact hm⟩

/-- Below the visit at `S0.length`, the cells above are those of `S0` and that visit. -/
theorem above_below {S0 R R' : List eval.query.table.Visit} {e e' : eval.query.table.Visit}
    (hc : e.cell = e'.cell) {i : Nat} (hi : i < S0.length) :
    above (S0 ++ e :: R) i = above (S0 ++ e' :: R') i := by
  unfold above
  by_cases h : i + 1 < S0.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · have : i + 1 = S0.length := by omega
    rw [this, List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
    simp [hc]

theorem visitOk_congr {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ds : List (Option Usize)} {S S' : List eval.query.table.Visit} {i : Nat}
    {e : eval.query.table.Visit} (h : VisitOk nodes heap ds S i e) (ha : above S i = above S' i) :
    VisitOk nodes heap ds S' i e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, fun c hc => h5 c (ha ▸ hc), fun t j ht hj => ha ▸ h6 t j ht hj⟩

/-- The visits below the one at `S0.length` stay right when that visit keeps its cell and the
visits above it change. -/
theorem stackOk_below {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ds : List (Option Usize)} {id : Nat} {S0 R R' : List eval.query.table.Visit}
    {e e' : eval.query.table.Visit} (hS : StackOk nodes heap ds id (S0 ++ e :: R))
    (hc : e.cell = e'.cell) {i : Nat} (hi : i < S0.length) {a : eval.query.table.Visit}
    (ha : (S0 ++ e' :: R')[i]? = some a) : VisitOk nodes heap ds (S0 ++ e' :: R') i a := by
  rw [List.getElem?_append_left hi] at ha
  exact visitOk_congr (hS.1 i a (by rw [List.getElem?_append_left hi]; exact ha))
    (above_below hc hi)

/-- The bottom visit keeps the cell asked about when the stack below the visit at `S0.length`
stays and that visit keeps its cell. -/
theorem stackOk_bottom {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ds : List (Option Usize)} {id : Nat} {S0 R R' : List eval.query.table.Visit}
    {e e' : eval.query.table.Visit} (hS : StackOk nodes heap ds id (S0 ++ e :: R))
    (hc : e.cell = e'.cell) {a : eval.query.table.Visit} (ha : (S0 ++ e' :: R')[0]? = some a) :
    a.cell.val = id := by
  cases S0 with
  | nil =>
    simp only [List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    rw [← hc]
    exact hS.2.1 e (by simp)
  | cons b S0 =>
    simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact hS.2.1 _ (by simp)

/-- The ids of the stack fall from the bottom to the top. -/
theorem stackOk_desc {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ds : List (Option Usize)} {id : Nat} {S : List eval.query.table.Visit}
    (hS : StackOk nodes heap ds id S) {i : Nat} {a : eval.query.table.Visit}
    (ha : S[i]? = some a) : ∀ k b, S[i + k + 1]? = some b → b.cell.val < a.cell.val := by
  intro k
  induction k with
  | zero =>
    intro b hb
    exact (hS.1 i a ha).2.2.2.2.1 b.cell.val (by simp [above, hb])
  | succ k ih =>
    intro b hb
    have hl := (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨c, hc⟩ : ∃ c, S[i + k + 1]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have h1 := ih c hc
    have h2 := (hS.1 _ c hc).2.2.2.2.1 b.cell.val (by
      simp only [above]
      rw [show i + k + 1 + 1 = i + (k + 1) + 1 by omega, hb]
      rfl)
    omega

/-- The cell on top is made: the stack below it holds. -/
theorem stackOk_finish {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ds : List (Option Usize)} {id : Nat} {S0 : List eval.query.table.Visit}
    {e : eval.query.table.Visit} (hS : StackOk nodes heap ds id (S0 ++ [e])) (n : Usize) :
    StackOk nodes heap (ds.set e.cell.val (some n)) id S0 := by
  have he : (S0 ++ [e])[S0.length]? = some e := by simp
  have hex := hS.1 _ e he
  have hel : e.cell.val < ds.length := (List.getElem?_eq_some_iff.mp hex.2.2.1).1
  refine ⟨fun i a ha => ?_, fun a ha => ?_, fun h0 => ?_⟩
  · have hil : i < S0.length := (List.getElem?_eq_some_iff.mp ha).1
    have ha' : (S0 ++ [e])[i]? = some a := by rw [List.getElem?_append_left hil]; exact ha
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS.1 i a ha'
    have hne : e.cell.val ≠ a.cell.val := by
      have := stackOk_desc hS ha' (S0.length - i - 1) e (by rw [← he]; congr 1; omega)
      omega
    have hab : ∀ c, above S0 i = some c → above (S0 ++ [e]) i = some c := by
      intro c hc
      simp only [above] at hc ⊢
      rw [List.getElem?_append_left (by
        obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp hc
        exact (List.getElem?_eq_some_iff.mp hx).1)]
      exact hc
    refine ⟨h1, h2, by rw [List.getElem?_set_ne hne]; exact h3, h4, fun c hc => h5 c (hab c hc),
      fun t j ht hj => ?_⟩
    rcases h6 t j ht hj with hm | hb
    · exact Or.inl (made_set hm)
    · by_cases hi1 : i + 1 < S0.length
      · simp only [above] at hb ⊢
        rw [List.getElem?_append_left hi1] at hb
        exact Or.inr hb
      · have : i + 1 = S0.length := by omega
        simp only [above, this, he, Option.map_some, Option.some.injEq] at hb
        subst hb
        exact Or.inl ⟨n, List.getElem?_set_self hel⟩
  · have hl := (List.getElem?_eq_some_iff.mp ha).1
    exact hS.2.1 a (by rw [List.getElem?_append_left hl]; exact ha)
  · subst h0
    have := hS.2.1 e (by simp)
    rw [← this]
    exact ⟨n, List.getElem?_set_self hel⟩

/-- The visit on top moves on to its next part, which is made (`R = []`), or which is not made and
goes on top (`R = [w]`). -/
theorem stackOk_next {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ds : List (Option Usize)} {id : Nat} {S0 : List eval.query.table.Visit}
    {e : eval.query.table.Visit} (hS : StackOk nodes heap ds id (S0 ++ [e])) {j : Nat}
    (hp : (partsAt heap e.cell.val)[e.next.val]? = some j) (k : Usize)
    (hk : k.val = e.next.val + 1) (R : List eval.query.table.Visit)
    (hR : (R = [] ∧ Made ds j) ∨
      ∃ w, R = [w] ∧ w.cell.val = j ∧ j < e.cell.val ∧
        VisitOk nodes heap ds (S0 ++ { e with next := k } :: R) (S0.length + 1) w) :
    StackOk nodes heap ds id (S0 ++ { e with next := k } :: R) := by
  have he : (S0 ++ [e])[S0.length]? = some e := by simp
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hS.1 _ e he
  have hpl : e.next.val < (partsAt heap e.cell.val).length := (List.getElem?_eq_some_iff.mp hp).1
  have hnone : above (S0 ++ [e]) S0.length = none := by
    simp only [above]
    rw [List.getElem?_eq_none (by simp)]
    rfl
  have habove : above (S0 ++ { e with next := k } :: R) S0.length = R.head?.map (·.cell.val) := by
    simp only [above]
    rw [List.getElem?_append_right (by omega)]
    rw [show S0.length + 1 - S0.length = 1 by omega]
    cases R <;> simp
  refine ⟨fun i a ha => ?_, fun a ha => stackOk_bottom (e' := { e with next := k }) hS rfl ha,
    fun h0 => by simp at h0⟩
  by_cases hil : i < S0.length
  · exact stackOk_below (e' := { e with next := k }) hS rfl hil ha
  · by_cases hie : i = S0.length
    · subst hie
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at ha
      subst ha
      refine ⟨h1, h2, h3, by dsimp only; omega, fun c hc => ?_, fun t j' ht hj => ?_⟩
      · rw [habove] at hc
        rcases hR with ⟨rfl, -⟩ | ⟨w, rfl, hwj, hjl, -⟩
        · simp at hc
        · simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hc
          subst hc
          rw [hwj]
          exact hjl
      · dsimp only at ht hj
        rw [habove]
        by_cases hlt : t < e.next.val
        · rcases h6 t j' hlt hj with hm | hb
          · exact Or.inl hm
          · rw [hnone] at hb
            simp at hb
        · have : t = e.next.val := by omega
          subst this
          rw [hp] at hj
          cases hj
          rcases hR with ⟨rfl, hm⟩ | ⟨w, rfl, hwj, -, -⟩
          · exact Or.inl hm
          · exact Or.inr (by simp [hwj])
    · have hgt : S0.length < i := by omega
      rw [List.getElem?_append_right (by omega)] at ha
      obtain ⟨t, ht⟩ : ∃ t, i - S0.length = t + 1 := ⟨i - S0.length - 1, by omega⟩
      rw [ht, List.getElem?_cons_succ] at ha
      rcases hR with ⟨rfl, -⟩ | ⟨w, rfl, -, -, hw⟩
      · simp at ha
      · cases t with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          have : i = S0.length + 1 := by omega
          subst this
          exact hw
        | succ t => simp at ha

/-- A visit on top, at its first part, of a cell that stands for something and is not made. -/
theorem visitOk_top {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ds : List (Option Usize)} {S : List eval.query.table.Visit} {w : eval.query.table.Visit}
    (hl : w.cell.val + (S.length - 1) < heap.cells.val.length)
    (hd : CellDecodes nodes heap w.cell.val) (hu : ds[w.cell.val]? = some none)
    (hn : w.next.val = 0) : VisitOk nodes heap ds S (S.length - 1) w := by
  refine ⟨hl, hd, hu, by omega, fun c hc => ?_, fun t j ht _ => by omega⟩
  simp only [above] at hc
  rw [List.getElem?_eq_none (by omega)] at hc
  simp at hc

/-- The entries made in `ds0` stay in `ds`. -/
def Keeps (ds0 ds : List (Option Usize)) : Prop :=
  ∀ (j : Nat) (n : Usize), ds0[j]? = some (some n) → ds[j]? = some (some n)

/-- The invariant of the loop of `DepthTable::depth`. -/
def DepthLoopInv (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (ds0 : List (Option Usize)) (id : Nat)
    (q : alloc.vec.Vec (Option Usize) × alloc.vec.Vec eval.query.table.Visit × Usize) : Prop :=
  q.2.2.val ≤ q.2.1.val.length ∧ heap.cells.val.length ≤ q.1.val.length ∧
    DepthRep nodes heap ⟨q.1⟩ ∧ Keeps ds0 q.1.val ∧ StackOk nodes heap q.1.val id (q.2.1.val.take q.2.2.val)

/-- The measure of the loop of `DepthTable::depth`: the entries not made, the room above the
stack, and the parts left to the visit on top. -/
def depthMeasure (heap : eval.heap.Heap)
    (q : alloc.vec.Vec (Option Usize) × alloc.vec.Vec eval.query.table.Visit × Usize) :
    Nat × Nat × Nat :=
  (unmade q.1.val, heap.cells.val.length - q.2.2.val,
    match q.2.1.val[q.2.2.val - 1]? with
    | some e => if q.2.2.val = 0 then 0 else (partsAt heap e.cell.val).length - e.next.val
    | none => 0)

theorem heap_eta (heap : eval.heap.Heap) :
    eval.heap.Heap.mk heap.cells heap.ids heap.words heap.dims heap.rows heap.args heap.enclosings
      heap.types heap.index heap.lookups heap.lookup_of = heap := rfl

theorem take_set_last {α : Type} (L : List α) (i : Nat) (e e' : α)
    (h : L.take (i + 1) = L.take i ++ [e]) : (L.set i e').take (i + 1) = L.take i ++ [e'] := by
  have hl : (L.take i).length = i := by
    have := congrArg List.length h
    simp only [List.length_take, List.length_append, List.length_singleton] at this ⊢
    omega
  rw [List.take_set, h, List.set_append_right _ _ (by omega)]
  simp [hl]

theorem take_set_top {α : Type} (L : List α) (top : Nat) (w : α) (h : top < L.length) :
    (L.set top w).take (top + 1) = L.take top ++ [w] := by
  rw [take_succ_some (x := w) (by simp [List.getElem?_set_self h]), List.take_set,
    List.set_eq_of_length_le (by simp)]

theorem take_push {α : Type} (L : List α) (top : Nat) (w : α) (h : L.length = top) :
    (L ++ [w]).take (top + 1) = L.take top ++ [w] := by
  subst h
  simp

abbrev DepthState := alloc.vec.Vec (Option Usize) × alloc.vec.Vec eval.query.table.Visit × Usize

theorem DepthLoopInv.top {nodes heap ds id q} (inv : DepthLoopInv nodes heap ds id q) :
    q.2.2.val ≤ heap.cells.val.length := by
  by_contra! h
  have len : heap.cells.val.length < (q.2.1.val.take q.2.2.val).length := by
    rw [List.length_take]
    exact lt_min h (h.trans_le inv.1)
  have := (inv.2.2.2.2.1 _ _ (List.getElem?_eq_getElem len)).1
  omega

def depthBody (h : eval.heap.Heap) (s : DepthState) :=
  eval.query.table.DepthTable.depth_loop.body h.cells h.ids h.words h.dims h.rows h.args
    h.enclosings h.types h.index h.lookups h.lookup_of s.1 s.2.1 s.2.2

def DepthWalk (ns : List ir.program.Node) (h : eval.heap.Heap) (ds : List (Option Usize))
    (id : Nat) := Machine.History (depthBody h) (fun s _ => DepthLoopInv ns h ds id s)

def DepthPath (ns : List ir.program.Node) (h : eval.heap.Heap) (d : eval.query.table.DepthTable)
    (id : Usize) (y : eval.query.table.DepthTable) :=
  ∃ g, d.grow h.cells.len = ok g ∧
    ((∃ n, g.depths.val[id.val]? = some (some n) ∧ y = g) ∨
     (g.depths.val[id.val]? = some none ∧ ∃ st,
      (alloc.vec.Vec.new eval.query.table.Visit).push ⟨id,0#usize⟩ = ok st ∧
      DepthWalk ns h g.depths.val id.val (g.depths,st,1#usize) y.depths))

/-- The loop of `DepthTable::depth`: once the stack is empty the cell asked about is made, the
table holds only least depths, and the entries made before stay. -/
theorem depth_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (ds0 : List (Option Usize)) (id : Nat)
    (ds : alloc.vec.Vec (Option Usize)) (st : alloc.vec.Vec eval.query.table.Visit) (top : Usize)
    (hinv : DepthLoopInv nodes heap ds0 id (ds, st, top)) :
    eval.query.table.DepthTable.depth_loop ds heap.cells heap.ids heap.words heap.dims heap.rows
      heap.args heap.enclosings heap.types heap.index heap.lookups heap.lookup_of st top ⦃ v =>
      DepthWalk nodes heap ds0 id (ds,st,top) v ∧
      DepthRep nodes heap ⟨v⟩ ∧ heap.cells.val.length ≤ v.val.length ∧ Keeps ds0 v.val ∧
        Made v.val id ⦄ := by
  have hNmax : heap.cells.val.length ≤ Usize.max := heap.cells.property
  unfold eval.query.table.DepthTable.depth_loop
  apply QueryWorld.invariantHistoryWF (wf := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))
    (measure := depthMeasure heap) (inv := DepthLoopInv nodes heap ds0 id)
  · rintro ⟨ds, st, top⟩ ⟨htop, hN, hD, hK, hS⟩
    dsimp only at htop hN hD hK hS
    unfold eval.query.table.DepthTable.depth_loop.body
    rw [heap_eta]
    by_cases hpos : top > 0#usize
    · have hpos' : 0 < top.val := by scalar_tac
      simp only [hpos, ↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := top) (y := 1#usize) (by simp; omega)
      rw [hi1, bind_ok]
      have hi1' : i1.val = top.val - 1 := by simpa using hi1v
      obtain ⟨e, he⟩ : ∃ e, st.val[i1.val]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_index_ok he, bind_ok]
      have hsplit : st.val.take top.val = st.val.take i1.val ++ [e] := by
        rw [show top.val = i1.val + 1 by omega]
        exact take_succ_some he
      rw [hsplit] at hS
      have hS0l : (st.val.take i1.val).length = i1.val := by simp; omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS.1 (st.val.take i1.val).length e (by simp)
      obtain ⟨c, hc, hnd, hs⟩ := decodes_cell h2
      have hpa := partsAt_of hc
      have hcl : e.cell.val < heap.cells.val.length := (List.getElem?_eq_some_iff.mp hc).1
      obtain ⟨o, ho, hov⟩ := spec_imp_exists (part_spec hc hnd hs e.next)
      rw [ho, bind_ok]
      cases o with
      | none =>
        have hnext : e.next.val = (partsAt heap e.cell.val).length := by
          rw [hpa] at h4 ⊢
          by_contra hne
          rw [List.getElem?_eq_getElem (by omega)] at hov
          simp at hov
        have hnone : above (st.val.take i1.val ++ [e]) (st.val.take i1.val).length = none := by
          simp only [above]
          rw [List.getElem?_eq_none (by simp)]
          rfl
        have hmade : ∀ j ∈ partsAt heap e.cell.val, ∃ n : Usize, ds.val[j]? = some (some n) := by
          intro j hj
          obtain ⟨t, htj⟩ := List.mem_iff_getElem?.mp hj
          have htl := (List.getElem?_eq_some_iff.mp htj).1
          rcases h6 t j (by omega) htj with hm | hb
          · exact hm
          · rw [hnone] at hb
            simp at hb
        simp only
        obtain ⟨d, hd, hdl⟩ := spec_imp_exists
          (depth_of_spec hw (d := { depths := ds }) hD h2 hmade)
        rw [hd, bind_ok, vec_index_mut_ok h3, bind_ok]
        show (ok (cont (ds.set e.cell (some d), st, i1)) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        have hdsl : e.cell.val < ds.val.length := (List.getElem?_eq_some_iff.mp h3).1
        refine ⟨⟨by dsimp only; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp
          omega
        · intro i n hi
          simp only [alloc.vec.Vec.set_val_eq] at hi
          by_cases hie : e.cell.val = i
          · subst hie
            rw [List.getElem?_set_self hdsl] at hi
            cases hi
            exact depthIs_iff.mp hdl
          · rw [List.getElem?_set_ne hie] at hi
            exact hD i n hi
        · intro j n hj
          simp only [alloc.vec.Vec.set_val_eq]
          have hj' := hK j n hj
          have hne : e.cell.val ≠ j := by
            intro h
            subst h
            rw [h3] at hj'
            simp at hj'
          rw [List.getElem?_set_ne hne]
          exact hj'
        · simp only [alloc.vec.Vec.set_val_eq]
          exact stackOk_finish hS d
        · refine Prod.Lex.left _ _ ?_
          show unmade (ds.set e.cell (some d)).val < unmade ds.val
          have := unmade_set h3 d
          simp only [alloc.vec.Vec.set_val_eq]
          omega
      | some p =>
        have hpv : (partsAt heap e.cell.val)[e.next.val]? = some p.val := by
          rw [hpa, ← hov]
          rfl
        have hpl : e.next.val < (partsAt heap e.cell.val).length :=
          (List.getElem?_eq_some_iff.mp hpv).1
        have hlen := readParts_length hs
        rw [hpa] at hpl
        obtain ⟨hpd, hplt⟩ := parts_decode hw h2 hc p.val (by
          rw [← hpa]
          exact List.mem_of_getElem? hpv)
        simp only
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := e.next) (y := 1#usize) (by simp; omega)
        rw [hi2, bind_ok]
        have hi2' : i2.val = e.next.val + 1 := by simpa using hi2v
        rw [vec_index_mut_ok he, bind_ok]
        have hpN : p.val < ds.val.length := by omega
        obtain ⟨op, hop⟩ : ∃ op, ds.val[p.val]? = some op := ⟨_, List.getElem?_eq_getElem hpN⟩
        show (do
            let o1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Usize)) ds p
            if core.option.Option.is_none o1 then do
                let stack2 ←
                  if top < alloc.vec.Vec.len (st.set i1 { e with next := i2 }) then do
                    let (_, index_mut_back1) ←
                      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                        eval.query.table.Visit) (st.set i1 { e with next := i2 }) top
                    ok (index_mut_back1 { cell := p, next := 0#usize })
                  else
                    alloc.vec.Vec.push (st.set i1 { e with next := i2 })
                      ({ cell := p, next := 0#usize } : eval.query.table.Visit)
                let top1 ← top + 1#usize
                ok (cont (ds, stack2, top1))
              else ok (cont (ds, st.set i1 { e with next := i2 }, top))) ⦃ _ ⦄
        rw [vec_index_ok hop, bind_ok]
        have hlast := take_set_last st.val i1.val e { e with next := i2 }
          (by rw [← hsplit, show top.val = i1.val + 1 by omega])
        cases op with
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
          have hw' : VisitOk nodes heap ds.val
              (st.val.take i1.val ++ { e with next := i2 } :: [{ cell := p, next := 0#usize }])
              ((st.val.take i1.val).length + 1) { cell := p, next := 0#usize } := by
            have := visitOk_top (nodes := nodes) (heap := heap) (ds := ds.val)
              (S := st.val.take i1.val ++ { e with next := i2 } :: [{ cell := p, next := 0#usize }])
              (w := { cell := p, next := 0#usize }) (by simp; omega) hpd hop rfl
            simpa using this
          have hnew := stackOk_next hS hpv i2 hi2' [{ cell := p, next := 0#usize }]
            (Or.inr ⟨_, rfl, rfl, hplt, hw'⟩)
          have hstl : (st.set i1 { e with next := i2 }).val.length = st.val.length := by simp
          by_cases htl : top < alloc.vec.Vec.len (st.set i1 { e with next := i2 })
          · have htl' : top.val < st.val.length := by
              have : top.val < (alloc.vec.Vec.len (st.set i1 { e with next := i2 })).val := htl
              simpa using this
            simp only [htl, ↓reduceIte]
            obtain ⟨x, hx⟩ : ∃ x, (st.set i1 { e with next := i2 }).val[top.val]? = some x :=
              ⟨_, List.getElem?_eq_getElem (by rw [hstl]; exact htl')⟩
            rw [vec_index_mut_ok hx, bind_ok]
            obtain ⟨t1, ht1, ht1v⟩ := usize_add_ok (x := top) (y := 1#usize) (by simp; omega)
            show (do
                let stack2 ← ok (alloc.vec.Vec.set (st.set i1 { e with next := i2 }) top
                  ({ cell := p, next := 0#usize } : eval.query.table.Visit))
                let top1 ← top + 1#usize
                ok (cont (ds, stack2, top1))) ⦃ _ ⦄
            rw [bind_ok, ht1, bind_ok, spec_ok]
            have ht1' : t1.val = top.val + 1 := by simpa using ht1v
            refine ⟨⟨by simp; omega, hN, hD, hK, ?_⟩, ?_⟩
            · dsimp only
              rw [ht1', alloc.vec.Vec.set_val_eq,
                take_set_top _ _ _ (by simp; omega), alloc.vec.Vec.set_val_eq,
                show top.val = i1.val + 1 by omega, hlast]
              simpa using hnew
            · refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
              show heap.cells.val.length - t1.val < heap.cells.val.length - top.val
              omega
          · have htl' : st.val.length ≤ top.val := by
              have : ¬ top.val < (alloc.vec.Vec.len (st.set i1 { e with next := i2 })).val := htl
              simp at this
              omega
            simp only [htl, ↓reduceIte]
            obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
              (st.set i1 { e with next := i2 }) ({ cell := p, next := 0#usize } :
                eval.query.table.Visit) (by rw [hstl]; omega))
            rw [hv, bind_ok]
            obtain ⟨t1, ht1, ht1v⟩ := usize_add_ok (x := top) (y := 1#usize) (by simp; omega)
            rw [ht1, bind_ok, spec_ok]
            have ht1' : t1.val = top.val + 1 := by simpa using ht1v
            refine ⟨⟨by rw [hvv]; simp; omega, hN, hD, hK, ?_⟩, ?_⟩
            · dsimp only
              rw [ht1', hvv, take_push _ _ _ (by simp; omega), alloc.vec.Vec.set_val_eq,
                show top.val = i1.val + 1 by omega, hlast]
              simpa using hnew
            · refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
              show heap.cells.val.length - t1.val < heap.cells.val.length - top.val
              omega
        | some n =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte]
          rw [spec_ok]
          have hnew := stackOk_next hS hpv i2 hi2' [] (Or.inl ⟨rfl, ⟨n, hop⟩⟩)
          refine ⟨⟨by simp; omega, hN, hD, hK, ?_⟩, ?_⟩
          · dsimp only
            rw [alloc.vec.Vec.set_val_eq, show top.val = i1.val + 1 by omega, hlast]
            exact hnew
          · refine Prod.Lex.right _ (Prod.Lex.right _ ?_)
            show (match (st.set i1 { e with next := i2 }).val[top.val - 1]? with
                | some e => if top.val = 0 then 0 else (partsAt heap e.cell.val).length - e.next.val
                | none => 0) <
              (match st.val[top.val - 1]? with
                | some e => if top.val = 0 then 0 else (partsAt heap e.cell.val).length - e.next.val
                | none => 0)
            have hti : top.val - 1 = i1.val := by omega
            rw [hti, he, alloc.vec.Vec.set_val_eq,
              List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1]
            simp only [show top.val ≠ 0 by omega, ↓reduceIte, hpa]
            omega
    · have h0 : top.val = 0 := by scalar_tac
      simp only [hpos, ↓reduceIte, spec_ok]
      rw [h0, List.take_zero] at hS
      exact ⟨hD, hN, hK, hS.2.2 rfl⟩
  · exact hinv

/-- `DepthTable::depth`: the least depth of a cell that stands for something. The table makes it
and the depths of the cells it reaches that it lacks, holds only least depths, keeps the entries it
had, and has an entry for each cell. -/
theorem depthTable_depth_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {d : eval.query.table.DepthTable} (hD : DepthRep nodes heap d)
    {id : Usize} (hdec : CellDecodes nodes heap id.val) :
    eval.query.table.DepthTable.depth d heap id ⦃ r =>
      DepthPath nodes heap d id r.2 ∧
      Least (CellDepthLE nodes heap id.val) r.1.val ∧ DepthRep nodes heap r.2 ∧
        Keeps d.depths.val r.2.depths.val ∧ heap.cells.val.length ≤ r.2.depths.val.length ⦄ := by
  obtain ⟨c, hc, -, -⟩ := decodes_cell hdec
  have hidl : id.val < heap.cells.val.length := (List.getElem?_eq_some_iff.mp hc).1
  unfold eval.query.table.DepthTable.depth
  simp only
  obtain ⟨g, hg, hgv⟩ := spec_imp_exists (grow_spec d (alloc.vec.Vec.len heap.cells))
  rw [hg, bind_ok]
  have hglen : heap.cells.val.length ≤ g.depths.val.length := by
    rw [hgv]
    simp
    omega
  have hgD : DepthRep nodes heap g := by
    intro i n hi
    rw [hgv] at hi
    by_cases hil : i < d.depths.val.length
    · rw [List.getElem?_append_left hil] at hi
      exact hD i n hi
    · rw [List.getElem?_append_right (by omega)] at hi
      simp [List.getElem?_replicate] at hi
  have hgK : Keeps d.depths.val g.depths.val := by
    intro j n hj
    rw [hgv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  obtain ⟨o, ho⟩ : ∃ o, g.depths.val[id.val]? = some o :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [vec_index_ok ho, bind_ok]
  cases o with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    obtain ⟨st, hst, hstv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
      (alloc.vec.Vec.new eval.query.table.Visit)
      ({ cell := id, next := 0#usize } : eval.query.table.Visit)
      (by have : (0 : Nat) < Usize.max := by scalar_tac
          simpa using this))
    rw [hst, bind_ok]
    have hst1 : st.val.take (1#usize).val = [{ cell := id, next := 0#usize }] := by
      rw [hstv]
      rfl
    have hinv : DepthLoopInv nodes heap g.depths.val id.val (g.depths, st, 1#usize) := by
      have hl1 : (1#usize).val ≤ st.val.length := by
        have : st.val.length = 1 := by rw [hstv]; rfl
        rw [this]
        scalar_tac
      refine ⟨hl1, hglen, hgD, fun j n h => h, ?_⟩
      dsimp only
      rw [hst1]
      refine ⟨fun i a ha => ?_, fun a ha => ?_, fun h => by simp at h⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          have := visitOk_top (nodes := nodes) (heap := heap) (ds := g.depths.val)
            (S := [{ cell := id, next := 0#usize }]) (w := { cell := id, next := 0#usize })
            (by simp; omega) hdec ho rfl
          simpa using this
        | succ i => simp at ha
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        rfl
    obtain ⟨v, hv, trace, hD', hN', hK', hM'⟩ := spec_imp_exists
      (depth_loop_spec hw g.depths.val id.val g.depths st 1#usize hinv)
    rw [hv, bind_ok]
    obtain ⟨n, hn⟩ := hM'
    rw [depthTable_known_spec ⟨v⟩ hn, bind_ok, spec_ok]
    exact ⟨⟨g,hg,.inr ⟨ho,st,hst,trace⟩⟩,depthRep_least hD' hn, hD', fun j m h => hK' j m (hgK j m h), hN'⟩
  | some n =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [depthTable_known_spec g ho, bind_ok, spec_ok]
    exact ⟨⟨g,hg,.inl ⟨n,ho,rfl⟩⟩,depthRep_least hgD ho, hgD, hgK, hglen⟩

/-- `DepthTable::outcome_depth`: the least `n` with `Outcome.DepthLE n`. -/
theorem depthTable_outcome_depth_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {d : eval.query.table.DepthTable} (hD : DepthRep nodes heap d)
    {o : eval.outcome.Outcome} {O : Outcome} (ho : OutcomeRep nodes heap o O) :
    eval.query.table.DepthTable.outcome_depth d heap o ⦃ r =>
      (∀ m, Outcome.DepthLE m O ↔ r.1.val ≤ m) ∧ DepthRep nodes heap r.2 ∧
        Keeps d.depths.val r.2.depths.val ⦄ := by
  unfold eval.query.table.DepthTable.outcome_depth
  cases ho with
  | @val v x hx =>
    refine spec_mono (depthTable_depth_spec hw hD (Or.inl ⟨x, hx⟩)) ?_
    rintro ⟨n, d'⟩ ⟨-, hl, hD', hK', -⟩
    refine ⟨fun m => ?_, hD', hK'⟩
    rw [← hl m, cellDepth_value hx]
    rfl
  | violation hne hs =>
    simp only [spec_ok]
    refine ⟨fun m => ?_, hD, fun j n h => h⟩
    simp [Outcome.DepthLE]

/-- `DepthTable::within`: `Outcome.DepthLE limit`. -/
theorem depthTable_within_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {d : eval.query.table.DepthTable} (hD : DepthRep nodes heap d)
    {o : eval.outcome.Outcome} {O : Outcome} (ho : OutcomeRep nodes heap o O) (limit : Usize) :
    eval.query.table.DepthTable.within d heap o limit ⦃ r =>
      (r.1 = true ↔ Outcome.DepthLE limit.val O) ∧ DepthRep nodes heap r.2 ∧
        Keeps d.depths.val r.2.depths.val ⦄ := by
  unfold eval.query.table.DepthTable.within
  obtain ⟨⟨n, d'⟩, hn, hnv, hD', hK'⟩ := spec_imp_exists (depthTable_outcome_depth_spec hw hD ho)
  rw [hn, bind_ok]
  show (ok _ : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨?_, hD', hK'⟩
  rw [hnv limit.val]
  simp

end Lemma.Link.QueryTable
