module
public import Proofs.QueryTwoMergeBase

/-! Part F1 of the finite world (`sim_plan.md` section F), the merge of two runs of a supplied
value (`ReadsSup`): the paths that an amount names are read alike in both runs (the premise `hq`,
which the world gives by pinning the places on a path), so the merge reads them as the first run
does; the sizes and the parts of a range or a list keep the outcomes of the first run or have no
value. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

/-- The paths of an amount, read alike in both runs, are read in the merge as in the first run. -/
theorem pathsReadW_merge {c : Ctx} {N₁ N₂ M : Memo} {w : Outcome} {ks : List Key}
    {os₁ : List Outcome} {rj₁ : List Place} (h₁ : PathsReadW c N₁ w ks os₁ rj₁) :
    ∀ {os₂ : List Outcome} {rj₂ : List Place}, PathsReadW c N₂ w ks os₂ rj₂ →
    (∀ q o o' r r', PathRead c N₁ q o r → PathRead c N₂ q o' r' → (∀ x ∈ r, x ∈ rj₁) →
      (∀ x ∈ r', x ∈ rj₂) → N₁.EqOn M r) →
    PathsReadW c M w ks os₁ rj₁ := by
  induction h₁ with
  | nil => intro _ _ _ _; exact PathsReadW.nil
  | read hok hp hr ih =>
    intro os₂ rj₂ h₂ hq
    cases h₂ with
    | read hok' hp' hr' =>
      refine PathsReadW.read hok (hp.congr (hq _ _ _ _ _ hp hp' (fun x hx => by simp [hx])
        (fun x hx => by simp [hx]))) (ih hr' fun q o o' r r' p₁ p₂ s₁ s₂ =>
          hq q o o' r r' p₁ p₂ (fun x hx => by simp [s₁ x hx]) (fun x hx => by simp [s₂ x hx]))
    | wrong hw _ => exact absurd hok hw
  | wrong hw hr ih =>
    intro os₂ rj₂ h₂ hq
    cases h₂ with
    | read hok' _ _ => exact absurd hok' hw
    | wrong _ hr' => exact PathsReadW.wrong hw (ih hr' hq)

mutual

/-- Two runs of a supplied value: the merge reads it, to the outcome of the first run or one with no
value. -/
theorem readsSup_merge {c : Ctx} {N₁ N₂ M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rr₁ rr₂ : List Place} {o₁ o₂ : Outcome}
    (h₁ : ReadsSup c N₁ Φ i l Tm T rv rr₁ o₁) (h₂ : ReadsSup c N₂ Φ i l Tm T rv rr₂ o₂)
    (hk : Keeps N₁ M rr₁)
    (hq : ∀ q o o' r r', PathRead c N₁ q o r → PathRead c N₂ q o' r' → (∀ x ∈ r, x ∈ rr₁) →
      (∀ x ∈ r', x ∈ rr₂) → N₁.EqOn M r) :
    ∃ rr₃ o₃, ReadsSup c M Φ i l Tm T rv rr₃ o₃ ∧ Near o₃ o₁ :=
  match h₁, h₂ with
  | .wrong hs, _ => ⟨_, _, .wrong hs, Or.inl rfl⟩
  | .bool, _ => ⟨_, _, .bool, Or.inl rfl⟩
  | .num hf, _ => ⟨_, _, .num hf, Or.inl rfl⟩
  | .text hs, _ => ⟨_, _, .text hs, Or.inl rfl⟩
  | .ratio hs ho, _ => ⟨_, _, .ratio hs ho, Or.inl rfl⟩
  | .rowsInst hS, _ => ⟨_, _, .rowsInst hS, Or.inl rfl⟩
  | .rowsRow, _ => ⟨_, _, .rowsRow, Or.inl rfl⟩
  | .amount hs _ _ _, .wrong hs' => absurd hs hs'
  | .range hs _ _ _, .wrong hs' => absurd hs hs'
  | .list hs _ _, .wrong hs' => absurd hs hs'
  | .amount hs hj hg ho, .amount _ hj' _ _ => by
    have hjM := pathsReadW_merge hj hj' fun q o o' r r' p₁ p₂ s₁ s₂ =>
      hq q o o' r r' p₁ p₂ (fun x hx => List.mem_append_left _ (s₁ x hx))
        (fun x hx => List.mem_append_left _ (s₂ x hx))
    obtain ⟨osS, hgM, hf⟩ := gets_keep hg (hk.sub fun x hx => List.mem_append_right _ hx)
    obtain ⟨o₃, ho₃, hn⟩ := strict_near (os' := _ ++ osS) ho (fun hv => by
      simp only [List.all_append, Bool.and_eq_true] at hv
      rw [near_all hf hv.2])
    exact ⟨_, _, .amount hs hjM hgM ho₃, hn⟩
  | .range hs ha hb ho, .range _ ha' hb' _ => by
    obtain ⟨ra, oa, hra, hna⟩ := readsSup_merge ha ha'
      (hk.sub fun x hx => List.mem_append_left _ hx)
      (fun q o o' r r' p₁ p₂ s₁ s₂ => hq q o o' r r' p₁ p₂
        (fun x hx => List.mem_append_left _ (s₁ x hx)) (fun x hx => List.mem_append_left _ (s₂ x hx)))
    obtain ⟨rb, ob, hrb, hnb⟩ := readsSup_merge hb hb'
      (hk.sub fun x hx => List.mem_append_right _ hx)
      (fun q o o' r r' p₁ p₂ s₁ s₂ => hq q o o' r r' p₁ p₂
        (fun x hx => List.mem_append_right _ (s₁ x hx)) (fun x hx => List.mem_append_right _ (s₂ x hx)))
    obtain ⟨o₃, ho₃, hn⟩ := strict_near ho (near_all (List.Forall₂.cons hna (List.Forall₂.cons hnb List.Forall₂.nil)))
    exact ⟨_, _, .range hs hra hrb ho₃, hn⟩
  | .list hs h ho, .list _ h' _ => by
    obtain ⟨rs₃, os₃, hr₃, hf⟩ := readsItems_merge h h' hk hq
    obtain ⟨o₃, ho₃, hn⟩ := strict_near ho (near_all hf)
    exact ⟨_, _, .list hs hr₃ ho₃, hn⟩
termination_by structural h₁

/-- Two runs of the items of a supplied list. -/
theorem readsItems_merge {c : Ctx} {N₁ N₂ M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {items : List ReqVal} {rr₁ rr₂ : List Place} {os₁ os₂ : List Outcome}
    (h₁ : ReadsItems c N₁ Φ i l Tm e items rr₁ os₁) (h₂ : ReadsItems c N₂ Φ i l Tm e items rr₂ os₂)
    (hk : Keeps N₁ M rr₁)
    (hq : ∀ q o o' r r', PathRead c N₁ q o r → PathRead c N₂ q o' r' → (∀ x ∈ r, x ∈ rr₁) →
      (∀ x ∈ r', x ∈ rr₂) → N₁.EqOn M r) :
    ∃ rr₃ os₃, ReadsItems c M Φ i l Tm e items rr₃ os₃ ∧ List.Forall₂ Near os₃ os₁ :=
  match h₁, h₂ with
  | .nil, .nil => ⟨_, _, .nil, List.Forall₂.nil⟩
  | .cons hx hr, .cons hx' hr' => by
    obtain ⟨r₃, o₃, hx₃, hn⟩ := readsSup_merge hx hx'
      (hk.sub fun x hx => List.mem_append_left _ hx)
      (fun q o o' r r' p₁ p₂ s₁ s₂ => hq q o o' r r' p₁ p₂
        (fun x hx => List.mem_append_left _ (s₁ x hx)) (fun x hx => List.mem_append_left _ (s₂ x hx)))
    obtain ⟨rs₃, os₃, hr₃, hf⟩ := readsItems_merge hr hr'
      (hk.sub fun x hx => List.mem_append_right _ hx)
      (fun q o o' r r' p₁ p₂ s₁ s₂ => hq q o o' r r' p₁ p₂
        (fun x hx => List.mem_append_right _ (s₁ x hx)) (fun x hx => List.mem_append_right _ (s₂ x hx)))
    exact ⟨_, _, .cons hx₃ hr₃, List.Forall₂.cons hn hf⟩
termination_by structural h₁

end

end QueryTwo

end QueryDepthW

end Lemma.Ir
