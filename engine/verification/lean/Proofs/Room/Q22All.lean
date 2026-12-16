module
public import Proofs.Room.Q21Root
public import Proofs.Room.Q22Roots
public import Proofs.Plan.ReportsSpots

/-! `plan::room` (`query_room`), `walk_all`: the roots of every definition `p` walked with `Fr p`
frames (`Room.occW`, `Room.occD`), and the row of each definition: the `rrOne` and the families of
the first member of each label (`Room.memRF`). The environment of a root holds the tables of the
walk (`envG`); `Room.rootEnv` is the one of `member` and `argCnt`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)

/-- The environment of a root of `d` with the tables `L`, `R`, `G`. -/
def envG (L R G : Nat → Nat → Cnt) (d : Nat) : Env :=
  { d := d, ops := [], low := L, row := R, arg := G }

/-- The occurrence of a root of `d` with `F` frames in the environment `E`. -/
def rootO (E : Env) (d F : Nat) (x : Expr × Ann) : Occ := ⟨d, E, E, x.1, x.2, F, [], false⟩

/-- `Room.occD` with the environment `E d` for a root of `d`. -/
noncomputable def occDG (reg : Bool) (E : Nat → Env) (d F : Nat) : List Occ :=
  match P.definitions[d]? with
  | some D => (D.roots A d).flatMap fun x => occO P A N reg (rootO (E d) d F x)
  | none => []

/-- `Room.occW` with the environment `E d` for a root of `d`; with `skip`, without the definitions
with no frames. -/
noncomputable def occWG (reg : Bool) (E : Nat → Env) (skip : Bool) (Fr : Nat → Nat) : List Occ :=
  (List.range P.definitions.length).flatMap fun d =>
    if skip && Fr d == 0 then [] else occDG P A N reg E d (Fr d)

section
variable [policy : ReadPolicy P]

/-- The `rrOne` and the families of a member of `d` as a root with `F` frames. -/
noncomputable def memV (E : Nat → Env) (d F : Nat) (m : MemberDecl) : Nat :=
  (rootO (E d) d F (m.expr, A.member d m.label)).rrOne P A N +
    (cnt P A N (E d) m.expr (A.member d m.label)).fa

/-- `Room.memRF` with the environment `E d` and `Fr d` frames for a root of `d`. -/
noncomputable def memG (E : Nat → Env) (Fr : Nat → Nat) (d l : Nat) : Nat :=
  match (P.definitions[d]?).bind (·.member l) with
  | some m => memV P A N E d (Fr d) m
  | none => 0

end

theorem rootEnv_eq (d : Nat) :
    rootEnv P A N d = envG (member P A N) (member P A N) (argCnt P A N (member P A N)) d := rfl

theorem occD_eq (reg : Bool) (d F : Nat) : occD P A N reg d F = occDG P A N reg (rootEnv P A N) d F := by
  unfold occD occDG
  cases P.definitions[d]? with
  | none => rfl
  | some D =>
    simp only [Definition.roots, List.flatMap_map]
    rfl

theorem occW_eq (reg : Bool) (Fr : Nat → Nat) :
    occW P A N reg Fr = occWG P A N reg (rootEnv P A N) false Fr := by
  unfold occW occWG
  apply List.flatMap_congr
  intro d _
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact occD_eq P A N reg d (Fr d)

theorem memRF_eq [policy : ReadPolicy P] (d l : Nat) : memRF P A N d l = memG P A N (rootEnv P A N) (P.framesOf A N) d l := by
  unfold memRF memG
  cases h : (P.definitions[d]?).bind (·.member l) with
  | none => rfl
  | some m =>
    obtain ⟨D, -, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl : m.label = l := by
      have := List.find?_some hm
      simpa using this
    simp only [memV, rootOcc, rootO, hl]

/-! ## The roots of a definition -/

theorem rootsOf_member (dl : Nat) (D : Definition) (r : Nat) (h : r < D.members.length) :
    (D.rootsOf A dl)[r]? = some (some D.members[r].label, D.members[r].expr,
      A.member dl D.members[r].label) := by
  unfold Definition.rootsOf
  rw [List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem rootsOf_table (dl : Nat) (D : Definition) (r : Nat) (h : D.members.length ≤ r)
    (x : Option Nat × Expr × Ann) (hx : (D.rootsOf A dl)[r]? = some x) : x.1 = none := by
  unfold Definition.rootsOf at hx
  rw [List.getElem?_append_right (by simpa using h)] at hx
  have hm := List.mem_of_getElem? hx
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hm
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rfl

theorem rootsOf_has (dl : Nat) (D : Definition) (hD : D ∈ P.definitions)
    (x : Option Nat × Expr × Ann) (hx : x ∈ D.rootsOf A dl) : P.HasExpr x.2.1 := by
  unfold Definition.rootsOf at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨D, hD, Or.inl ⟨m, hm, Relation.ReflTransGen.refl⟩⟩
  · obtain ⟨t, ht, hx'⟩ := List.mem_flatMap.mp h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx'
    exact ⟨D, hD, Or.inr ⟨t, ht, u, hu, Or.inl Relation.ReflTransGen.refl⟩⟩

theorem rootsOf_length (dl : Nat) (D : Definition) : D.members.length ≤ (D.rootsOf A dl).length := by
  unfold Definition.rootsOf
  simp

/-! ## The rows of the members -/

theorem rfind_append_one {β : Type} (v : List (Usize × β)) (x : Usize × β) (l : Nat) :
    rfind (v ++ [x]) l = match rfind v l with
      | some y => some y
      | none => if x.1.val = l then some x.2 else none := by
  unfold rfind
  rw [List.find?_append]
  cases h : List.find? (fun p => decide (p.1.val = l)) v with
  | some y => rfl
  | none =>
    simp only [Option.none_or, Option.map_none]
    by_cases hx : x.1.val = l <;> simp [List.find?, hx]

/-- A member that is not the first with its label has an earlier one with it. -/
theorem find_take_of_not_first {α : Type} (xs : List α) (p : α → Bool) (r : Nat)
    (hr : r < xs.length) (hp : p xs[r] = true) (hn : xs.findIdx? p ≠ some r) :
    (xs.take r).find? p ≠ none := by
  intro h
  apply hn
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hr, hp, fun j hj hpj => ?_⟩
  have hm : xs[j] ∈ xs.take r := by
    have hjl : j < (xs.take r).length := by simp; omega
    have := List.getElem_mem hjl
    rwa [List.getElem_take] at this
  exact (List.find?_eq_none.mp h) _ hm hpj

variable [policy : ReadPolicy P]

/-- The row of a definition after the roots `0..r`: the first member of each label among them. -/
def RowOK (E : Nat → Env) (d F : Nat) (D : Definition) (row : List (Usize × U128)) (r : Nat) :
    Prop :=
  ∀ l, (rfind row l).map (·.val) =
    ((D.members.take r).find? (·.label = l)).map fun m => cl (memV P A N E d F m)

theorem rowOK_zero (E : Nat → Env) (d F : Nat) (D : Definition) : RowOK P A N E d F D [] 0 := by
  intro l
  simp [rfind]

theorem rowOK_same (E : Nat → Env) (d F : Nat) (D : Definition) (row : List (Usize × U128)) (r : Nat)
    (h : RowOK P A N E d F D row r) (ht : D.members.length ≤ r) : RowOK P A N E d F D row (r + 1) := by
  intro l
  rw [h l, List.take_of_length_le ht, List.take_of_length_le (by omega)]

theorem rowOK_skip (E : Nat → Env) (d F : Nat) (D : Definition) (row : List (Usize × U128)) (r : Nat)
    (h : RowOK P A N E d F D row r) (hr : r < D.members.length)
    (hn : D.members.findIdx? (fun y => decide (y.label = D.members[r].label)) ≠ some r) :
    RowOK P A N E d F D row (r + 1) := by
  intro l
  rw [h l, List.take_add_one, List.getElem?_eq_getElem hr]
  simp only [Option.toList_some, List.find?_append]
  have hne := find_take_of_not_first D.members _ r hr (by simp) hn
  by_cases hl : D.members[r].label = l
  · subst hl
    cases hf : List.find? (fun m => decide (m.label = D.members[r].label)) (List.take r D.members) with
    | none => exact (hne hf).elim
    | some y => rfl
  · simp [List.find?, hl]

theorem rowOK_push (E : Nat → Env) (d F : Nat) (D : Definition) (row : List (Usize × U128)) (r : Nat)
    (h : RowOK P A N E d F D row r) (hr : r < D.members.length)
    (lu : Usize) (hlu : lu.val = D.members[r].label) (v : U128)
    (hv : v.val = cl (memV P A N E d F D.members[r])) :
    RowOK P A N E d F D (row ++ [(lu, v)]) (r + 1) := by
  intro l
  rw [rfind_append_one, List.take_add_one, List.getElem?_eq_getElem hr]
  simp only [Option.toList_some, List.find?_append]
  have hl := h l
  cases hfr : rfind row l with
  | some y =>
    rw [hfr] at hl
    cases hft : List.find? (fun m => decide (m.label = l)) (List.take r D.members) with
    | none => rw [hft] at hl; simp at hl
    | some z => rw [hft] at hl; simpa using hl
  | none =>
    rw [hfr] at hl
    cases hft : List.find? (fun m => decide (m.label = l)) (List.take r D.members) with
    | some z => rw [hft] at hl; simp at hl
    | none =>
      simp only [Option.none_or]
      by_cases hll : D.members[r].label = l
      · simp [List.find?, hll, hlu, hv]
      · simp [List.find?, hll, hlu]

end Lemma.Link.RoomQ
