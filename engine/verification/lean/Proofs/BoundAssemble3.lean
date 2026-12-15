module
public import Proofs.BoundAssemble2
public import Proofs.FramesSited

/-! The length bound of the answer (`Program.bound`), the assembly, the third part: two instances of
an answer at a site with one path are one instance (`paths` of `Tot`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

theorem extend_bound_ne (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).bound ≠ [] := by
  simp [Frame.extend, Frame.bound]

theorem bodyFrames_bound (M : Memo) (op l : Expr) (S : Finset Frame) :
    ∀ Φ ∈ bodyFrames M op l S, Φ.bound ≠ [] := by
  intro Φ hΦ
  unfold bodyFrames at hΦ
  obtain ⟨Φ0, h0, hΦ⟩ := Finset.mem_biUnion.mp hΦ
  split at hΦ
  · split at hΦ
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp hΦ)
      exact extend_bound_ne _ _ _ _
    · simp at hΦ
  · simp at hΦ

theorem kids_bound {M : Memo} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool × Finset Frame} (h : c ∈ Expr.kids M S F b a e) :
    (c.2.2.2.1 = b ∧ c.2.2.2.2 = S) ∨ (c.2.2.2.1 = true ∧ ∀ Φ ∈ c.2.2.2.2, Φ.bound ≠ []) := by
  unfold Expr.kids at h
  split at h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, bodyFrames_bound _ _ _ _⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨rfl, rfl⟩

theorem occS_true_bound (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann)
    (e : Expr), (b = true → ∀ Φ ∈ S, Φ.bound ≠ []) →
    ∀ n ∈ Expr.occS M k S F b a e, n.2.2.1 = true → ∀ Φ ∈ n.2.2.2.2, Φ.bound ≠ []
  | 0, S, F, b, a, e, _, n, h => by simp [Expr.occS] at h
  | k + 1, S, F, b, a, e, hb, n, h => by
    rw [Expr.occS] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact fun hf => hb hf
    · obtain ⟨c, hc, hn⟩ := List.mem_flatMap.mp h
      refine occS_true_bound M k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1 ?_ n hn
      intro hf
      rcases kids_bound hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        exact hb (h1 ▸ hf)
      · exact h2

theorem rootNode_flag (M : Memo) (I : Finset Instance) (F0 : Nat) (ro : Option Nat × Expr × Ann)
    (ν : Nd) (hν : ν ∈ rootNodes M I F0 ro) (Φ : Frame) (hΦ : Φ ∈ ν.2.2.2.2) (hb : Φ.bound = []) :
    ν.2.2.1 = false ∧ Φ ∈ rootFrames I ro.1 := by
  have hf : ν.2.2.1 = false := by
    by_contra hne
    have ht : ν.2.2.1 = true := by simpa using hne
    exact occS_true_bound M _ _ _ _ _ _ (by simp) ν hν ht Φ hΦ hb
  refine ⟨hf, ?_⟩
  have := occS_flag_false M _ _ _ _ _ ν hν hf
  rw [← this]
  exact hΦ

theorem rootNode_occ_flag (M : Memo) (I : Finset Instance) (F0 : Nat) (ro : Option Nat × Expr × Ann)
    (ν : Nd) (hν : ν ∈ rootNodes M I F0 ro) :
    ∃ o ∈ Expr.occ 0 ro.2.2 ro.2.1, o.1 = ν.1 ∧ o.2.2.1 = ν.2.2.1 := by
  have h : (ν.1, ν.2.1, ν.2.2.1, ν.2.2.2.1) ∈ Expr.occFuel (SizeOf.sizeOf ro.2.1 + 1) F0 false ro.2.2 ro.2.1 := by
    rw [← occS_map M (SizeOf.sizeOf ro.2.1 + 1) (rootFrames I ro.1) F0 false ro.2.2 ro.2.1]
    exact List.mem_map.mpr ⟨ν, hν, rfl⟩
  have h2 := occFuel_Fmap (SizeOf.sizeOf ro.2.1 + 1) F0 0 false ro.2.2 ro.2.1
  have h3 : (ν.1, ν.2.2.1, ν.2.2.2.1) ∈
      (Expr.occFuel (SizeOf.sizeOf ro.2.1 + 1) F0 false ro.2.2 ro.2.1).map (fun o => (o.1, o.2.2)) :=
    List.mem_map.mpr ⟨_, h, rfl⟩
  rw [h2] at h3
  obtain ⟨o, ho, h4⟩ := List.mem_map.mp h3
  simp only [Prod.mk.injEq] at h4
  exact ⟨o, ho, h4.1, congrArg Prod.fst h4.2⟩

section

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

theorem app_evidence (hS : Setup c A L)
    (hX : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A L.rows (Memo.ofEntries es) (answerInstances es) ∨
      e.place ∈ sizeOfPlaces c.prog (answerInstances es))
    {e : Entry} (he : e ∈ es) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hp : e.place = ⟨Φ, .apply f n args⟩) (hb : Φ.bound = []) :
    c.evidence.application Φ.instance.definition n = some (Φ.owner, .apply f n args) := by
  rcases hX e he with h | h
  · rw [hp] at h
    obtain ⟨p, D, ro, ν, hD, hro, hν, Φ', hΦ', hπ⟩ := mem_rootPlaces.mp h
    simp only [Place.mk.injEq] at hπ
    obtain ⟨hΦeq, hν1⟩ := hπ
    rw [← hΦeq] at hΦ'
    obtain ⟨hfl, hfr⟩ := rootNode_flag _ _ _ ro ν hν Φ hΦ' hb
    obtain ⟨i, hi, hΦi⟩ := Finset.mem_image.mp hfr
    have hdef := (mem_answerInstances.mp hi).1
    obtain ⟨o, ho, ho1, ho2⟩ := rootNode_occ_flag _ _ _ ro ν hν
    have hagr := (hS.agrees.2.2 p n ro.1 (.apply f n args)).mpr
      ⟨D, hD, ro, hro, rfl, o, ho, by rw [ho2, hfl], by rw [ho1, hν1.symm], f, args, rfl⟩
    rw [← hΦi]
    simp only [Frame.instance, Frame.owner]
    rw [hdef]
    exact hagr
  · rw [hp] at h
    obtain ⟨d1, D1, j1, t1, r1, h1, h2, h3, h4, hπ⟩ := mem_sizeOfPlaces.mp h
    simp at hπ

theorem made_cases {i : Instance} (h : Made c es i) :
    i = c.rootInstance ∨
    (∃ (e : Entry) (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)), e ∈ es ∧
      e.place = ⟨Φ, .apply f n args⟩ ∧ i = applyInst f n args Φ) ∨
    ∃ (dd : Nat) (P : Key) (l j0 : Nat), i = .mk dd (P ++ [.label l, .position (j0 + 1)]) [] := by
  cases h with
  | root => exact Or.inl rfl
  | apply he hp => exact Or.inr (Or.inl ⟨_, _, _, _, _, he, hp, rfl⟩)
  | row hi he hp hb hD hm hty hr hj => exact Or.inr (Or.inr ⟨_, _, _, _, rfl⟩)

theorem list_cases {α : Type} (l : List α) : l = [] ∨ ∃ l0 x, l = l0 ++ [x] := by
  rcases List.eq_nil_or_concat l with h | ⟨l0, x, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l0, x, by simpa using h⟩

theorem app_path_eq {P p : Key} {n n0 : Nat} {ps : List Nat}
    (h : P ++ [.application n] ++ ps.map Segment.position = p ++ [.application n0]) :
    ps = [] ∧ P = p ∧ n = n0 := by
  rcases list_cases ps with rfl | ⟨ps0, x, rfl⟩
  · simp only [List.map_nil, List.append_nil] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
    simp only [List.cons.injEq, Segment.application.injEq, and_true] at h2
    exact ⟨rfl, h1, h2⟩
  · have e : P ++ [.application n] ++ (ps0 ++ [x]).map Segment.position =
        (P ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] := by simp
    rw [e] at h
    obtain ⟨-, h2⟩ := List.append_inj' h (by simp)
    simp at h2

theorem app_path_ne_row {P p : Key} {n l j : Nat} {ps : List Nat}
    (h : P ++ [.application n] ++ ps.map Segment.position = p ++ [.label l, .position j]) : False := by
  have e2 : p ++ [Segment.label l, Segment.position j] = (p ++ [Segment.label l]) ++ [Segment.position j] := by
    simp
  rw [e2] at h
  rcases list_cases ps with rfl | ⟨ps0, x, rfl⟩
  · simp only [List.map_nil, List.append_nil] at h
    obtain ⟨-, h2⟩ := List.append_inj' h (by simp)
    simp at h2
  · have e : P ++ [.application n] ++ (ps0 ++ [x]).map Segment.position =
        (P ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] := by simp
    rw [e] at h
    obtain ⟨h1, -⟩ := List.append_inj' h (by simp)
    rcases list_cases ps0 with rfl | ⟨ps1, y, rfl⟩
    · simp only [List.map_nil, List.append_nil] at h1
      obtain ⟨-, h3⟩ := List.append_inj' h1 (by simp)
      simp at h3
    · have e' : P ++ [.application n] ++ (ps1 ++ [y]).map Segment.position =
          (P ++ [.application n] ++ ps1.map Segment.position) ++ [Segment.position y] := by simp
      rw [e'] at h1
      obtain ⟨-, h3⟩ := List.append_inj' h1 (by simp)
      simp at h3

theorem app_path_ne_nil {P : Key} {n : Nat} {ps : List Nat}
    (h : P ++ [.application n] ++ ps.map Segment.position = []) : False := by
  simp at h

theorem row_path_ne_app {P p : Key} {l j n : Nat}
    (h : P ++ [.label l, .position j] = p ++ [.application n]) : False := by
  have e2 : P ++ [Segment.label l, Segment.position j] = (P ++ [Segment.label l]) ++ [Segment.position j] := by
    simp
  rw [e2] at h
  obtain ⟨-, h2⟩ := List.append_inj' h (by simp)
  simp at h2

end

end BoundProof

end Lemma.Ir
