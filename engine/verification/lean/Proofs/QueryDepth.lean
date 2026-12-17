module
public import Specification.Ir.QueryMeasure
public import Proofs.Bound
public import Proofs.PlacedLaw

/-! How deep thunks nest.

- D1 `answer_depth`: an outcome of an answer of `total` nests at most `Program.bound` deep. Every
  pending thunk in it is a place of the cover of the answer (`BoundProof.VC`), the places of a chain
  of nested thunks are distinct, and the cover has at most `Program.bound` places
  (`BoundProof.card_le_bound`).
- D2 `FRel.depth` is in `QueryDepthRel.lean`.

The definitions of depth are in `Specification/Ir/QueryMeasure.lean`: a frame nests as its instance
and its binders at a position other than `0` do. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepth

/-! ## Monotonicity of depth -/

mutual

theorem thunk_mono {n m : Nat} {t : Thunk} (h : Thunk.DepthLE n t) (hle : n ≤ m) :
    Thunk.DepthLE m t :=
  match h with
  | .ready h => .ready (value_mono h hle)
  | @Thunk.DepthLE.pending k _ _ h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .pending (frame_mono h (by omega))

theorem value_mono {n m : Nat} {v : Value} (h : Value.DepthLE n v) (hle : n ≤ m) :
    Value.DepthLE m v :=
  match h with
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .radical => .radical
  | .text => .text
  | .range ha hb => .range (value_mono ha hle) (value_mono hb hle)
  | .list h => .list fun t ht => thunk_mono (h t ht) hle
  | .inst h => .inst (inst_mono h hle)
  | .keyed hi hv => .keyed (fun r hr => inst_mono (hi r hr) hle)
      (fun r hr x hx => value_mono (hv r hr x hx) hle)

theorem inst_mono {n m : Nat} {i : Instance} (h : Instance.DepthLE n i) (hle : n ≤ m) :
    Instance.DepthLE m i :=
  match h with
  | .mk h => .mk fun a ha => thunk_mono (h a ha) hle

theorem frame_mono {n m : Nat} {Φ : Frame} (h : Frame.DepthLE n Φ) (hle : n ≤ m) :
    Frame.DepthLE m Φ :=
  match h with
  | .mk hi hb => .mk (inst_mono hi hle) fun b hb' hne => thunk_mono (hb b hb' hne) hle

end

theorem outcome_mono {n m : Nat} {o : Outcome} (h : o.DepthLE n) (hle : n ≤ m) : o.DepthLE m := by
  cases o with
  | val v => exact value_mono h hle
  | violation => trivial

/-! ## Inversions -/

theorem frame_inv {n : Nat} {Φ : Frame} (h : Frame.DepthLE n Φ) :
    Instance.DepthLE n Φ.instance ∧ ∀ b ∈ Φ.bound, b.1.2 ≠ 0 → Thunk.DepthLE n b.1.1 := by
  cases h with
  | mk hi hb => exact ⟨hi, hb⟩

theorem frame_of {n : Nat} {Φ : Frame} (hi : Instance.DepthLE n Φ.instance)
    (hb : ∀ b ∈ Φ.bound, Thunk.DepthLE n b.1.1) : Frame.DepthLE n Φ := by
  cases Φ with
  | mk i bs ow => exact .mk hi fun b hb' _ => hb b hb'

@[simp] theorem extend_bound (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).bound = ((t, j), op) :: Φ.bound := by
  cases Φ; rfl

@[simp] theorem extend_instance (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).instance = Φ.instance := by
  cases Φ; rfl

/-! ## D1: the depth of an answer -/

/-- Finite sets of places, one for each element of a list, gathered into one. -/
theorem gather {α : Type} (P : Place → Prop) (D : α → Nat → Prop)
    (hD : ∀ a n m, n ≤ m → D a n → D a m) :
    ∀ l : List α, (∀ a ∈ l, ∃ X : Finset Place, (∀ π ∈ X, P π) ∧ D a X.card) →
      ∃ Y : Finset Place, (∀ π ∈ Y, P π) ∧ ∀ a ∈ l, D a Y.card
  | [], _ => ⟨∅, by simp, by simp⟩
  | a :: l, h => by
    obtain ⟨X, hX, hXa⟩ := h a List.mem_cons_self
    obtain ⟨Y, hY, hYl⟩ := gather P D hD l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨X ∪ Y, fun π hπ => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_union.mp hπ with h1 | h1
      · exact hX π h1
      · exact hY π h1
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hD _ _ _ (Finset.card_le_card Finset.subset_union_left) hXa
      · exact hD _ _ _ (Finset.card_le_card Finset.subset_union_right) (hYl b hb)

theorem gather2 (P : Place → Prop) {D₁ D₂ : Nat → Prop}
    (h₁ : ∀ n m, n ≤ m → D₁ n → D₁ m) (h₂ : ∀ n m, n ≤ m → D₂ n → D₂ m)
    {X₁ X₂ : Finset Place} (hX₁ : ∀ π ∈ X₁, P π) (hX₂ : ∀ π ∈ X₂, P π) (hd₁ : D₁ X₁.card)
    (hd₂ : D₂ X₂.card) : ∃ Y : Finset Place, (∀ π ∈ Y, P π) ∧ D₁ Y.card ∧ D₂ Y.card := by
  refine ⟨X₁ ∪ X₂, fun π hπ => ?_, h₁ _ _ (Finset.card_le_card Finset.subset_union_left) hd₁,
    h₂ _ _ (Finset.card_le_card Finset.subset_union_right) hd₂⟩
  rcases Finset.mem_union.mp hπ with h | h
  · exact hX₁ π h
  · exact hX₂ π h

open BoundProof

variable {cov : Place → Prop} {mad : Instance → Prop}

theorem sizeOf_bound_lt {Φ : Frame} {b : (Thunk × Nat) × Expr} (hb : b ∈ Φ.bound) :
    sizeOf b.1.1 < sizeOf Φ := by
  cases Φ with
  | mk i bs ow =>
    have h1 := List.sizeOf_lt_of_mem hb
    simp only [Frame.bound] at hb h1
    obtain ⟨⟨t, j⟩, e⟩ := b
    simp only [Frame.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
    omega

theorem sizeOf_inst_lt (Φ : Frame) : sizeOf Φ.instance < sizeOf Φ := by
  cases Φ with
  | mk i bs ow => simp only [Frame.instance, Frame.mk.sizeOf_spec]; omega

theorem sizeOf_arg_lt {d : Nat} {p : Key} {args : List (Nat × Thunk)} {a : Nat × Thunk}
    (ha : a ∈ args) : sizeOf a.2 < sizeOf (Instance.mk d p args) := by
  have h1 := List.sizeOf_lt_of_mem ha
  obtain ⟨k, t⟩ := a
  simp only [Instance.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 ⊢
  omega

/-- The places of the pending thunks in a covered value, thunk or instance: covered places whose
frames are smaller than it, at least as many as it nests deep. -/
abbrev Holds (cov : Place → Prop) (s : Nat) (X : Finset Place) : Prop :=
  ∀ π ∈ X, cov π ∧ sizeOf π.frame < s

theorem holds_mono {s s' : Nat} {X : Finset Place} (h : Holds cov s X) (hs : s ≤ s') :
    Holds cov s' X := fun π hπ => ⟨(h π hπ).1, by have := (h π hπ).2; omega⟩

/-- The places of the pending thunks in a frame, from those of its instance and its binders. -/
theorem fc_depth {Φ : Frame}
    (hi : ∃ X : Finset Place, Holds cov (sizeOf Φ.instance) X ∧ Instance.DepthLE X.card Φ.instance)
    (hb : ∀ b ∈ Φ.bound, ∃ X : Finset Place, Holds cov (sizeOf b.1.1) X ∧ Thunk.DepthLE X.card b.1.1) :
    ∃ X : Finset Place, Holds cov (sizeOf Φ) X ∧ Frame.DepthLE X.card Φ := by
  obtain ⟨X₁, hX₁, hd₁⟩ := hi
  obtain ⟨X₂, hX₂, hd₂⟩ := gather (fun π => cov π ∧ sizeOf π.frame < sizeOf Φ)
    (fun b n => Thunk.DepthLE n b.1.1) (fun _ _ _ hle h => thunk_mono h hle) Φ.bound (fun b hb' => by
      obtain ⟨X, hX, hd⟩ := hb b hb'
      exact ⟨X, holds_mono hX (Nat.le_of_lt (sizeOf_bound_lt hb')), hd⟩)
  obtain ⟨Y, hY, h1, h2⟩ := gather2 (fun π => cov π ∧ sizeOf π.frame < sizeOf Φ)
    (D₁ := fun n => Instance.DepthLE n Φ.instance) (D₂ := fun n => ∀ b ∈ Φ.bound, Thunk.DepthLE n b.1.1)
    (fun _ _ hle h => inst_mono h hle) (fun _ _ hle h b hb => thunk_mono (h b hb) hle)
    (holds_mono hX₁ (Nat.le_of_lt (sizeOf_inst_lt Φ))) hX₂ hd₁ hd₂
  exact ⟨Y, hY, frame_of h1 h2⟩

mutual

theorem vc_depth {v : Value} (h : VC cov mad v) :
    ∃ X : Finset Place, Holds cov (sizeOf v) X ∧ Value.DepthLE X.card v :=
  match v, h with
  | _, .bool _ => ⟨∅, fun _ h => by simp at h, .bool⟩
  | _, .num _ => ⟨∅, fun _ h => by simp at h, .num⟩
  | _, .amt _ _ => ⟨∅, fun _ h => by simp at h, .amt⟩
  | _, .radical _ _ => ⟨∅, fun _ h => by simp at h, .radical⟩
  | _, .text _ => ⟨∅, fun _ h => by simp at h, .text⟩
  | .range lo hi, .range h1 h2 => by
    obtain ⟨X₁, hX₁, hd₁⟩ := vc_depth h1
    obtain ⟨X₂, hX₂, hd₂⟩ := vc_depth h2
    obtain ⟨Y, hY, hy₁, hy₂⟩ := gather2 (fun π => cov π ∧ sizeOf π.frame < sizeOf (Value.range lo hi))
      (fun n m hle h => value_mono h hle) (fun n m hle h => value_mono h hle)
      (holds_mono hX₁ (by simp; omega)) (holds_mono hX₂ (by simp)) hd₁ hd₂
    exact ⟨Y, hY, .range hy₁ hy₂⟩
  | .list ts, .list h => by
    obtain ⟨Y, hY, hy⟩ := gather (fun π => cov π ∧ sizeOf π.frame < sizeOf (Value.list ts))
      (fun t n => Thunk.DepthLE n t) (fun _ _ _ hle h => thunk_mono h hle) ts (fun t ht => by
        obtain ⟨X, hX, hd⟩ := tc_depth (h t ht)
        exact ⟨X, holds_mono hX (by have := List.sizeOf_lt_of_mem ht; simp; omega), hd⟩)
    exact ⟨Y, hY, .list hy⟩
  | .inst j, .inst h => by
    obtain ⟨X, hX, hd⟩ := ic_depth h
    exact ⟨X, holds_mono hX (by simp), .inst hd⟩
  | .keyed rows, .keyed hi hk => by
    obtain ⟨Y₁, hY₁, hy₁⟩ := gather (fun π => cov π ∧ sizeOf π.frame < sizeOf (Value.keyed rows))
      (fun r n => Instance.DepthLE n r.1) (fun _ _ _ hle h => inst_mono h hle) rows (fun r hr => by
        obtain ⟨X, hX, hd⟩ := ic_depth (hi r hr)
        refine ⟨X, holds_mono hX ?_, hd⟩
        have := List.sizeOf_lt_of_mem hr
        obtain ⟨j, ks⟩ := r
        simp only [Prod.mk.sizeOf_spec] at this
        simp; omega)
    obtain ⟨Y₂, hY₂, hy₂⟩ := gather (fun π => cov π ∧ sizeOf π.frame < sizeOf (Value.keyed rows))
      (fun r n => ∀ x ∈ r.2, Value.DepthLE n x)
      (fun _ _ _ hle h x hx => value_mono (h x hx) hle) rows (fun r hr => by
        obtain ⟨Z, hZ, hz⟩ := gather (fun π => cov π ∧ sizeOf π.frame < sizeOf (Value.keyed rows))
          (fun x n => Value.DepthLE n x) (fun _ _ _ hle h => value_mono h hle) r.2 (fun x hx => by
            obtain ⟨X, hX, hd⟩ := vc_depth (hk r hr x hx)
            refine ⟨X, holds_mono hX ?_, hd⟩
            have h1 := List.sizeOf_lt_of_mem hr
            have h2 := List.sizeOf_lt_of_mem hx
            obtain ⟨j, ks⟩ := r
            simp only [Prod.mk.sizeOf_spec] at h1 h2 ⊢
            simp; omega)
        exact ⟨Z, hZ, hz⟩)
    obtain ⟨Y, hY, h1, h2⟩ := gather2 (fun π => cov π ∧ sizeOf π.frame < sizeOf (Value.keyed rows))
      (D₁ := fun n => ∀ r ∈ rows, Instance.DepthLE n r.1)
      (D₂ := fun n => ∀ r ∈ rows, ∀ x ∈ r.2, Value.DepthLE n x)
      (fun _ _ hle h r hr => inst_mono (h r hr) hle)
      (fun _ _ hle h r hr x hx => value_mono (h r hr x hx) hle) hY₁ hY₂ hy₁ hy₂
    exact ⟨Y, hY, .keyed h1 h2⟩

theorem tc_depth {t : Thunk} (h : TC cov mad t) :
    ∃ X : Finset Place, Holds cov (sizeOf t) X ∧ Thunk.DepthLE X.card t :=
  match t, h with
  | .ready v, .ready h => by
    obtain ⟨X, hX, hd⟩ := vc_depth h
    exact ⟨X, holds_mono hX (by simp), .ready hd⟩
  | .pending e Φ, .pending hc hi hb => by
    obtain ⟨X, hX, hd⟩ := fc_depth (ic_depth hi) fun b hb' => tc_depth (hb b hb')
    have hn : (⟨Φ, e⟩ : Place) ∉ X := fun hm => by
      have := (hX _ hm).2
      simp at this
    refine ⟨insert ⟨Φ, e⟩ X, fun π hπ => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hπ with rfl | hπ
      · exact ⟨hc, by simp⟩
      · exact ⟨(hX π hπ).1, by have := (hX π hπ).2; simp; omega⟩
    · rw [Finset.card_insert_of_notMem hn]
      exact .pending hd

theorem ic_depth {j : Instance} (h : IC cov mad j) :
    ∃ X : Finset Place, Holds cov (sizeOf j) X ∧ Instance.DepthLE X.card j :=
  match j, h with
  | .mk d p args, .mk _ h => by
    obtain ⟨Y, hY, hy⟩ := gather (fun π => cov π ∧ sizeOf π.frame < sizeOf (Instance.mk d p args))
      (fun a n => Thunk.DepthLE n a.2) (fun _ _ _ hle h => thunk_mono h hle) args (fun a ha => by
        obtain ⟨X, hX, hd⟩ := tc_depth (h a ha)
        exact ⟨X, holds_mono hX (Nat.le_of_lt (sizeOf_arg_lt ha)), hd⟩)
    exact ⟨Y, hY, .mk hy⟩

end

theorem oc_depth {o : Outcome} (h : OC cov mad o) :
    ∃ X : Finset Place, (∀ π ∈ X, cov π) ∧ o.DepthLE X.card := by
  cases o with
  | val v =>
    obtain ⟨X, hX, hd⟩ := vc_depth (cov := cov) h
    exact ⟨X, fun π hπ => (hX π hπ).1, hd⟩
  | violation => exact ⟨∅, by simp, trivial⟩

end QueryDepth

open QueryDepth BoundProof

/-- **D1**: an outcome of an answer of `total` nests at most `Program.bound` deep. -/
theorem answer_depth {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ e ∈ es, e.outcome.DepthLE (c.prog.bound A L.rows) := by
  intro e he
  have hA := hT.1
  have hall := TotalLaw.placedIn hT
  have hcv := answer_cv hS hA hall e he
  have ho := memo_cv ⟨hS.planned.haccepted.hshaped, hS.agrees⟩ hA (Memo.ofEntries_of_mem hA.1 he) hcv
  obtain ⟨X, hX, hd⟩ := oc_depth ho
  have hcard : X.card ≤ c.prog.bound A L.rows :=
    card_le_bound c.prog A L.rows (Memo.ofEntries es) (answerInstances es) X
      (count_answer hS hA hall)
      (fun d D hD ro hro n hn => totals_hn (tot_answer hS hA hall) 0
        (fun q D' hq _ => count_answer hS hA hall q D' hq) d D hD (Nat.zero_le _) ro hro n hn)
      hX
  exact outcome_mono hd hcard

end Lemma.Ir
