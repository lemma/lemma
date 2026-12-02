module
public import Proofs.Defined
public import Proofs.Explains

/-! Package M (the machine): the rule of a place reads its places one after the other, and what it
reads next depends on the outcomes of what it read before. Two memos that agree on
the places the rule has read so far make it read the same next place. -/

@[expose] public section

namespace Lemma.Ir

/-- `M'` has every outcome that `M` has. -/
def Memo.Le (M M' : Memo) : Prop := ∀ x v, M x = some v → M' x = some v

/-- The reads of two rules of one place from two memos: they are equal, or they have a common
prefix on which the two memos differ. -/
def ReadsDiv (M1 M2 : Memo) (rs1 rs2 : List Place) : Prop :=
  rs1 = rs2 ∨ ∃ w a b, rs1 = w ++ a ∧ rs2 = w ++ b ∧ ∃ x ∈ w, M1 x ≠ M2 x

namespace ReadsDiv

variable {M1 M2 : Memo}

theorem refl {rs : List Place} : ReadsDiv M1 M2 rs rs := Or.inl rfl

/-- The two memos differ on the first place. -/
theorem diff_cons {x : Place} (h : M1 x ≠ M2 x) (a b : List Place) :
    ReadsDiv M1 M2 (x :: a) (x :: b) :=
  Or.inr ⟨[x], a, b, rfl, rfl, x, by simp, h⟩

theorem cons (x : Place) {a b : List Place} (h : ReadsDiv M1 M2 a b) :
    ReadsDiv M1 M2 (x :: a) (x :: b) := by
  rcases h with rfl | ⟨w, a', b', ha, hb, y, hy, hne⟩
  · exact refl
  · exact Or.inr ⟨x :: w, a', b', by simp [ha], by simp [hb], y, List.mem_cons_of_mem _ hy, hne⟩

/-- One place is read in both, and what is read after depends on its outcome. -/
theorem read {x : Place} {o1 o2 : Outcome} {a b : List Place} (h1 : M1 x = some o1)
    (h2 : M2 x = some o2) (h : o1 = o2 → ReadsDiv M1 M2 a b) : ReadsDiv M1 M2 (x :: a) (x :: b) := by
  by_cases he : o1 = o2
  · exact cons x (h he)
  · exact diff_cons (by rw [h1, h2]; intro hh; exact he (Option.some.inj hh)) a b

theorem append_left (p : List Place) {a b : List Place} (h : ReadsDiv M1 M2 a b) :
    ReadsDiv M1 M2 (p ++ a) (p ++ b) := by
  induction p with
  | nil => exact h
  | cons x p ih => exact cons x ih

theorem append {a1 a2 b1 b2 : List Place} (h : ReadsDiv M1 M2 a1 a2)
    (hb : a1 = a2 → ReadsDiv M1 M2 b1 b2) : ReadsDiv M1 M2 (a1 ++ b1) (a2 ++ b2) := by
  rcases h with rfl | ⟨w, a, b, ha, hb', x, hx, hne⟩
  · exact append_left a1 (hb rfl)
  · exact Or.inr ⟨w, a ++ b1, b ++ b2, by simp [ha], by simp [hb'], x, hx, hne⟩

/-- The memos agree on a common prefix of the reads, or differ on it. -/
theorem of_prefix {A b1 b2 : List Place} (h : (∀ x ∈ A, M1 x = M2 x) → b1 = b2) :
    ReadsDiv M1 M2 (A ++ b1) (A ++ b2) := by
  by_cases hA : ∀ x ∈ A, M1 x = M2 x
  · rw [h hA]; exact refl
  · push Not at hA
    obtain ⟨x, hx, hne⟩ := hA
    exact Or.inr ⟨A, b1, b2, rfl, rfl, x, hx, hne⟩

/-- As `append`, when the second reads are equal only where the memos agree on the first. -/
theorem append' {a1 a2 b1 b2 : List Place} (h : ReadsDiv M1 M2 a1 a2)
    (hb : a1 = a2 → (∀ x ∈ a1, M1 x = M2 x) → ReadsDiv M1 M2 b1 b2) :
    ReadsDiv M1 M2 (a1 ++ b1) (a2 ++ b2) := by
  rcases h with rfl | ⟨w, a, b, ha, hb', x, hx, hne⟩
  · by_cases hA : ∀ x ∈ a1, M1 x = M2 x
    · exact append_left a1 (hb rfl hA)
    · push Not at hA
      obtain ⟨x, hx, hne⟩ := hA
      exact Or.inr ⟨a1, b1, b2, rfl, rfl, x, hx, hne⟩
  · exact Or.inr ⟨w, a ++ b1, b ++ b2, by simp [ha], by simp [hb'], x, hx, hne⟩

theorem prefix_branch {A b1 b2 : List Place} (h : (∀ x ∈ A, M1 x = M2 x) → ReadsDiv M1 M2 b1 b2) :
    ReadsDiv M1 M2 (A ++ b1) (A ++ b2) := by
  by_cases hA : ∀ x ∈ A, M1 x = M2 x
  · exact append_left A (h hA)
  · push Not at hA
    obtain ⟨x, hx, hne⟩ := hA
    exact Or.inr ⟨A, b1, b2, rfl, rfl, x, hx, hne⟩

end ReadsDiv

theorem Memo.Agree.refl' (M : Memo) : M.Agree M := fun _ o o' h h' => by rw [h] at h'; cases h'; rfl

theorem Forces.reads_eq {M1 M2 : Memo} {t : Thunk} {r1 r2 : List Place} {o1 o2 : Outcome}
    (h1 : Forces M1 t r1 o1) (h2 : Forces M2 t r2 o2) : r1 = r2 := by
  cases h1 with
  | ready => cases h2; rfl
  | pending _ => cases h2; rfl

theorem Forces.out_eq {M1 M2 : Memo} {t : Thunk} {r1 r2 : List Place} {o1 o2 : Outcome}
    (h1 : Forces M1 t r1 o1) (h2 : Forces M2 t r2 o2) (hag : ∀ x ∈ r1, M1 x = M2 x) : o1 = o2 := by
  cases h1 with
  | ready => cases h2; rfl
  | pending hm =>
    cases h2 with
    | pending hm' =>
      have := hag _ (List.mem_singleton_self _)
      rw [hm, hm'] at this
      exact Option.some.inj this

theorem GetJunction.div {M1 M2 : Memo} {b : Bool} {ps rs1 rs2 : List Place} {os1 os2 : List Outcome}
    (h1 : GetJunction M1 b ps rs1 os1) (h2 : GetJunction M2 b ps rs2 os2) :
    ReadsDiv M1 M2 rs1 rs2 := by
  induction h1 generalizing rs2 os2 with
  | nil => cases h2; exact ReadsDiv.refl
  | hit hm hd =>
    cases h2 with
    | hit _ _ => exact ReadsDiv.refl
    | next hm' hd' _ =>
      exact ReadsDiv.read hm hm' (fun he => by subst he; rw [hd] at hd'; cases hd')
  | next hm hd _ ih =>
    cases h2 with
    | hit hm' hd' =>
      exact ReadsDiv.read hm hm' (fun he => by subst he; rw [hd] at hd'; cases hd')
    | next hm' hd' hr' => exact ReadsDiv.read hm hm' (fun _ => ih hr')

theorem Chooses.div {M1 M2 : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs1 rs2 : List Place} {o1 o2 : Outcome} (h1 : Chooses M1 Φ bs d rs1 o1)
    (h2 : Chooses M2 Φ bs d rs2 o2) : ReadsDiv M1 M2 rs1 rs2 := by
  induction h1 generalizing rs2 o2 with
  | default hm => cases h2; exact ReadsDiv.refl
  | isTrue hc hb =>
    cases h2 with
    | isTrue hc' hb' => exact ReadsDiv.refl
    | isFalse hc' _ =>
      exact ReadsDiv.read hc hc' (fun he => by cases he)
    | other hc' hn => exact ReadsDiv.read hc hc' (fun he => (hn _ he.symm).elim)
  | isFalse hc hr ih =>
    cases h2 with
    | isTrue hc' hb' => exact ReadsDiv.read hc hc' (fun he => by cases he)
    | isFalse hc' hr' => exact ReadsDiv.read hc hc' (fun _ => ih hr')
    | other hc' hn => exact ReadsDiv.read hc hc' (fun he => (hn _ he.symm).elim)
  | other hc hn =>
    cases h2 with
    | isTrue hc' hb' => exact ReadsDiv.read hc hc' (fun he => (hn _ he).elim)
    | isFalse hc' _ => exact ReadsDiv.read hc hc' (fun he => (hn _ he).elim)
    | other hc' hn' => exact ReadsDiv.refl

theorem Finds.div {c : Ctx} {op : Expr} {M1 M2 : Memo} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs1 rs2 : List Place} {o1 o2 : Outcome}
    (h1 : Finds c M1 op Φ cond k ts rs1 o1) (h2 : Finds c M2 op Φ cond k ts rs2 o2) :
    ReadsDiv M1 M2 rs1 rs2 := by
  induction h1 generalizing rs2 o2 with
  | nil => cases h2; exact ReadsDiv.refl
  | isTrue hc hf =>
    cases h2 with
    | isTrue hc' hf' =>
      exact ReadsDiv.read hc hc' (fun _ => by rw [Forces.reads_eq hf hf']; exact ReadsDiv.refl)
    | isFalse hc' _ => exact ReadsDiv.read hc hc' (fun he => by cases he)
    | other hc' hn => exact ReadsDiv.read hc hc' (fun he => (hn _ he.symm).elim)
  | isFalse hc hr ih =>
    cases h2 with
    | isTrue hc' hf' => exact ReadsDiv.read hc hc' (fun he => by cases he)
    | isFalse hc' hr' => exact ReadsDiv.read hc hc' (fun _ => ih hr')
    | other hc' hn => exact ReadsDiv.read hc hc' (fun he => (hn _ he.symm).elim)
  | other hc hn =>
    cases h2 with
    | isTrue hc' hf' => exact ReadsDiv.read hc hc' (fun he => (hn _ he).elim)
    | isFalse hc' _ => exact ReadsDiv.read hc hc' (fun he => (hn _ he).elim)
    | other hc' hn' => exact ReadsDiv.refl

theorem Keys.div {c : Ctx} {M1 M2 : Memo} {ts : List Thunk} {rs1 rs2 : List Place}
    {os1 os2 : List Outcome} (h1 : Keys c M1 ts rs1 os1) (h2 : Keys c M2 ts rs2 os2) :
    ReadsDiv M1 M2 rs1 rs2 := by
  induction h1 generalizing rs2 os2 with
  | nil => cases h2; exact ReadsDiv.refl
  | cons hf hp hk hr ih =>
    cases h2 with
    | cons hf' hp' hk' hr' =>
      have hrt := Forces.reads_eq hf hf'
      subst hrt
      rw [List.append_assoc, List.append_assoc]
      refine ReadsDiv.prefix_branch (fun hag => ?_)
      have := Forces.out_eq hf hf' hag
      cases this
      rw [hp] at hp'
      cases hp'
      exact ReadsDiv.append_left _ (ih hr')
    | none hf' hn' hr' =>
      have hrt := Forces.reads_eq hf hf'
      subst hrt
      rw [List.append_assoc]
      refine ReadsDiv.prefix_branch (fun hag => ?_)
      exact ((hn' _ (Forces.out_eq hf hf' hag).symm).elim)
  | none hf hn hr ih =>
    cases h2 with
    | cons hf' hp' hk' hr' =>
      have hrt := Forces.reads_eq hf hf'
      subst hrt
      rw [List.append_assoc]
      refine ReadsDiv.prefix_branch (fun hag => ?_)
      exact ((hn _ (Forces.out_eq hf hf' hag)).elim)
    | none hf' hn' hr' =>
      have hrt := Forces.reads_eq hf hf'
      subst hrt
      exact ReadsDiv.append_left _ (ih hr')

end Lemma.Ir
