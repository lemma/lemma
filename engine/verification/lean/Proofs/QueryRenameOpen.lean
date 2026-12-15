module
public import Proofs.QueryRenameAInst

/-! The global reads of `openReads` under the swap of two roots of one class (design A.7,
revision 3): the swap maps the set that a `given` of the regions reads onto the set that the
renamed `given` reads (`openRead_swap`). Three facts make it so: the units that `Shape` allows are
the same below either root (`shape_swap`, `key_shift`); the way to an instance below one root is a
way below the other (`aInst_swap`), as `reached` holds for both or neither; and a way that passes
through neither root reads only places that the swap fixes (`aInst_closed`). So `MayRead'` of a
place of the regions is renamed with it, both ways (`mayRead_iff`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

section Swap

variable {R1 R2 : Key}

theorem swap_comm (hinc : R1 = R2 ∨ (¬ R1 <+: R2 ∧ ¬ R2 <+: R1)) (k : Key) :
    swapK R1 R2 k = swapK R2 R1 k := by
  rcases hinc with rfl | ⟨h12, h21⟩
  · rfl
  by_cases h1 : R1 <+: k
  · by_cases h2 : R2 <+: k
    · rcases prefix_cases h1 h2 with h | h
      · exact (h12 h).elim
      · exact (h21 h).elim
    · rw [swap_one h1, swap_two h2 h1]
  · by_cases h2 : R2 <+: k
    · rw [swap_two h1 h2, swap_one h2]
    · rw [swap_none h1 h2, swap_none h2 h1]

theorem below_comm : Below R1 R2 = Below R2 R1 := by
  funext k
  exact propext or_comm

/-- The swap fixes a prefix of a key that has neither root as a prefix. -/
theorem swap_pre {κ : Key} (h1 : ¬ R1 <+: κ) (h2 : ¬ R2 <+: κ) :
    ∀ k, Pre κ k → swapK R1 R2 k = k :=
  fun _ hk => swap_none (fun h => h1 (h.trans hk)) (fun h => h2 (h.trans hk))

/-- The swap fixes a shorter prefix of a root. -/
theorem swap_spre (hinc : R1 = R2 ∨ (¬ R1 <+: R2 ∧ ¬ R2 <+: R1)) :
    ∀ k, SPre R1 k → swapK R1 R2 k = k := by
  intro k hk
  have hl := hk.2
  refine swap_none (fun h => ?_) (fun h => ?_)
  · have := h.length_le
    omega
  · have hp := h.trans hk.1
    rcases hinc with rfl | ⟨-, h21⟩
    · have := h.length_le
      omega
    · exact h21 hp

theorem swap_root : swapK R1 R2 R1 = R2 := by
  rw [swap_one (List.prefix_refl R1), List.drop_length, List.append_nil]

theorem swap_below (x : Key) : swapK R1 R2 (R1 ++ x) = R2 ++ x := by
  rw [swap_one (List.prefix_append R1 x), List.drop_left]

end Swap

section Class

variable {w : World} {A : Annotations} {L : Limits}

open QueryDepthW.Rank in
/-- **The instance at a root is the row with no arguments of the definition of the root.** -/
theorem root_inst (H : QueryDepthW.TS.Hyp w A L) {R : Key} {dd : Nat} (hR : IsRoot w R dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {i : Instance} {rs : List Place}
    (h : AInstanceAt w R i rs) : i = .mk dd R [] := by
  obtain ⟨q, l, hq⟩ := hR.shape
  have hargs := (aInst_closed H h).2.2 q l 0 hq
  have hpath := h.path_eq
  obtain ⟨k0, -, hm, hs⟩ := root_site hR hO
  have hdef := (aInstR H h _ _ hm hs).2.1
  cases i with
  | mk d p args =>
    simp only [Instance.arguments] at hargs
    simp only [Instance.path] at hpath
    simp only [Instance.definition] at hdef
    rw [hargs, hpath, hdef]

/-- A key that matches a key below one root matches, with the same part below, a key below the
other root, at a site of the same definition for every part after it. -/
theorem key_shift {Ra Rb : Key} {dd : Nat} (ha : IsRoot w Ra dd) (hb : IsRoot w Rb dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {x k : Key}
    (hm : Key.Matches (Ra ++ x) k) :
    ∃ k', Key.Matches (Rb ++ x) k' ∧
      ∀ y d, w.ctx.evidence.site (k ++ y) = some d → w.ctx.evidence.site (k' ++ y) = some d := by
  obtain ⟨a, b, rfl, hma, hmb⟩ := matches_append hm
  obtain ⟨k0, -, hm0, hs0⟩ := root_site hb hO
  refine ⟨(k0 ++ [.position 1]) ++ b, matches_join hm0 hmb, fun y d hs => ?_⟩
  obtain ⟨j, hj⟩ := matches_last hma ha.last
  have hsr := Ctx.sitesRight w.ctx
  rw [List.append_assoc] at hs ⊢
  obtain ⟨d0, hd0⟩ := site_prefix _ (b ++ y) (le_refl _) hj ((hsr _ _).mp hs)
  have hd0' : d0 = dd := root_ms ha a hma d0 ((hsr _ _).mpr hd0)
  subst hd0'
  exact site_shift_ev hj hs ((hsr _ _).mpr hd0) hs0

/-- **The way to an instance below one root, renamed, is a way below the other root**, when the
roots are of one class: the part on the way to the root is fixed by the swap, and the part below it
is renamed. -/
theorem aInst_swap (H : QueryDepthW.TS.Hyp w A L) {Ra Rb : Key} {dd : Nat}
    (hW : WLaws w (swapK Ra Rb) (Below Ra Rb)) (hc : OneClass w Ra Rb dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {x : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w (Ra ++ x) i rs) :
    ∃ rs0 rs1 rs2, rs = rs0 ++ rs1 ∧ (∀ ρ ∈ rs0, rP (swapK Ra Rb) ρ = ρ) ∧
      (∀ ρ ∈ rs1, oP (Below Ra Rb) ρ) ∧ oI (Below Ra Rb) i ∧
      AInstanceAt w (Rb ++ x) (rI (swapK Ra Rb) i) (rs2 ++ rs1.map (rP (swapK Ra Rb))) := by
  obtain ⟨q, l, hq⟩ := hc.root1.shape
  have hsplit := aInst_split (q := q) (l0 := l) (k0 := 0) h (by rw [← hq]; exact List.prefix_append _ _)
  rw [← hq] at hsplit
  obtain ⟨i0, rs0, rs1, h0, h1, rfl⟩ := hsplit
  have hi0 := root_inst H hc.root1 hO h0
  subst hi0
  obtain ⟨rs2, h2⟩ := hc.reached.mp ⟨rs0, h0⟩
  have hK0 : oI (Below Ra Rb) (.mk dd Ra []) :=
    (oI_mk _ _ _ _).2 ⟨Or.inl (List.prefix_refl _), by simp⟩
  obtain ⟨hiK, hrs1, h1'⟩ := aRel_ren hW hK0 (rfl : (Instance.mk dd Ra []).path = Ra) h1
  have hroot : rI (swapK Ra Rb) (.mk dd Ra []) = .mk dd Rb [] := by
    simp [rI, rArgs, swap_root]
  rw [hroot] at h1'
  simp only [Instance.path] at h1'
  rw [swap_root, swap_below] at h1'
  refine ⟨rs0, rs1, rs2, rfl, fun ρ hρ => ?_, hrs1, hiK, aInst_compose h2 h1'⟩
  exact oP_fix (swap_spre (incomparable hc)) ((aInst_closed H h0).2.1 ρ hρ)

/-- The member that reading a unit along a path below a root reads is read below the other. -/
theorem rowsRead_ren {fk : Key → Key} {K : Key → Prop} (hW : WLaws w fk K) {i : Instance}
    (hi : oI K i) {l : Nat} {m : MemberDecl} (hr : w.RowsRead i l m) :
    w.RowsRead (rI fk i) l m := by
  have hpK := oI_path K hi
  have hreq : w.ctx.req (i.path ++ [.label l]) = none := hW.laws.req _ _ hpK
  refine ⟨by rw [rI_argument, hr.1]; rfl, ?_⟩
  rcases hr.2 with ⟨n, hn⟩ | hg
  · rw [hreq] at hn; cases hn
  · exact Or.inr hg

/-- What reading the size of a unit below one root reads, renamed, is what reading it at the
shifted key below the other root reads. -/
theorem size_below (H : QueryDepthW.TS.Hyp w A L) {Ra Rb : Key} {dd : Nat}
    (hW : WLaws w (swapK Ra Rb) (Below Ra Rb)) (hc : OneClass w Ra Rb dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {f : Key × Nat × Nat × Int}
    {x : Key} {i : Instance} {rsκ : List Place} (hm : Key.Matches (Ra ++ x) f.1)
    (hi : AInstanceAt w (Ra ++ x) i rsκ) {ρ : Place}
    (hρ : ρ ∈ rsκ ++ [⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩]) :
    ∃ f' rs', UnitReads w f' rs' ∧ rP (swapK Ra Rb) ρ ∈ rs' ∧ f'.2 = f.2 ∧
      ∀ d, w.ctx.evidence.site f.1 = some d → w.ctx.evidence.site f'.1 = some d := by
  obtain ⟨rs0, rs1, rs2, rfl, hfix, -, -, hi'⟩ := aInst_swap H hW hc hO hi
  obtain ⟨k', hm', hs'⟩ := key_shift hc.root1 hc.root2 hO hm
  have hsite : ∀ d, w.ctx.evidence.site f.1 = some d → w.ctx.evidence.site k' = some d :=
    fun d h => by simpa using hs' [] d (by simpa using h)
  have hu' := UnitReads.size (f := (k', f.2)) hm' hi'
  rcases List.mem_append.mp hρ with hρ' | hρ'
  · rcases List.mem_append.mp hρ' with hρ0 | hρ1
    · rw [hfix ρ hρ0]
      exact ⟨f, _, .size hm hi, hρ, rfl, fun _ h => h⟩
    · exact ⟨_, _, hu', List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hρ1)),
        rfl, hsite⟩
  · simp only [List.mem_singleton] at hρ'
    subst hρ'
    exact ⟨_, _, hu', by simp [rP], rfl, hsite⟩

/-- What reading a unit along a path below one root reads, renamed, is what reading it at the
shifted key below the other root reads. -/
theorem list_below (H : QueryDepthW.TS.Hyp w A L) {Ra Rb : Key} {dd : Nat}
    (hW : WLaws w (swapK Ra Rb) (Below Ra Rb)) (hc : OneClass w Ra Rb dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {f : Key × Nat × Nat × Int}
    {x q rest : Key} {i : Instance} {rsκ : List Place} {l j : Nat} {D : Definition}
    {m : MemberDecl} (hq : f.1 = q ++ [.label l, .position j] ++ rest)
    (hm : Key.Matches (Ra ++ x) q) (hi : AInstanceAt w (Ra ++ x) i rsκ)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
    (hr : w.RowsRead i l m) {ρ : Place} (hρ : ρ ∈ rsκ ++ [⟨i.frame l, m.expr⟩]) :
    ∃ f' rs', UnitReads w f' rs' ∧ rP (swapK Ra Rb) ρ ∈ rs' ∧ f'.2 = f.2 ∧
      ∀ d, w.ctx.evidence.site f.1 = some d → w.ctx.evidence.site f'.1 = some d := by
  obtain ⟨rs0, rs1, rs2, rfl, hfix, -, hiK, hi'⟩ := aInst_swap H hW hc hO hi
  obtain ⟨k', hm', hs'⟩ := key_shift hc.root1 hc.root2 hO hm
  have hr' := rowsRead_ren hW hiK hr
  have hsite : ∀ d, w.ctx.evidence.site f.1 = some d →
      w.ctx.evidence.site (k' ++ [.label l, .position j] ++ rest) = some d := by
    intro d h
    rw [hq, List.append_assoc] at h
    rw [List.append_assoc]
    exact hs' _ d h
  have hu' := UnitReads.list (f := (k' ++ [.label l, .position j] ++ rest, f.2)) rfl hm' hi'
    (by rw [rI_definition]; exact hD) hmm hr'
  rcases List.mem_append.mp hρ with hρ' | hρ'
  · rcases List.mem_append.mp hρ' with hρ0 | hρ1
    · rw [hfix ρ hρ0]
      exact ⟨f, _, .list hq hm hi hD hmm hr, hρ, rfl, fun _ h => h⟩
    · exact ⟨_, _, hu', List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hρ1)),
        rfl, hsite⟩
  · simp only [List.mem_singleton] at hρ'
    subst hρ'
    exact ⟨_, _, hu', by simp [rP], rfl, hsite⟩

/-- **The swap maps what reading a unit reads onto what reading a unit reads**, at a unit with the
same name in a table at a site of the same definition. -/
theorem unitRead_swap (H : QueryDepthW.TS.Hyp w A L) {R1 R2 : Key} {dd : Nat}
    (hW : WLaws w (swapK R1 R2) (Below R1 R2)) (hc : OneClass w R1 R2 dd)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {f : Key × Nat × Nat × Int}
    {rs : List Place} (hu : UnitReads w f rs) {ρ : Place} (hρ : ρ ∈ rs) :
    ∃ f' rs', UnitReads w f' rs' ∧ rP (swapK R1 R2) ρ ∈ rs' ∧ f'.2 = f.2 ∧
      ∀ d, w.ctx.evidence.site f.1 = some d → w.ctx.evidence.site f'.1 = some d := by
  have hinc := incomparable hc
  have he : swapK R2 R1 = swapK R1 R2 := funext fun k => (swap_comm hinc k).symm
  have hW' : WLaws w (swapK R2 R1) (Below R2 R1) := by
    rw [he, below_comm (R1 := R2) (R2 := R1)]; exact hW
  have hfixed : ∀ κ i rsκ, AInstanceAt w κ i rsκ → ¬ R1 <+: κ → ¬ R2 <+: κ →
      ∀ x, (x ∈ rsκ ∨ oP (Pre κ) x) → rP (swapK R1 R2) x = x := by
    intro κ i rsκ hi h1 h2 x hx
    rcases hx with hx | hx
    · exact oP_fix (fun k hk => swap_pre h1 h2 k hk.1) ((aInst_closed H hi).2.1 x hx)
    · exact oP_fix (swap_pre h1 h2) hx
  cases hu with
  | @size _ κ i rsκ hm hi =>
    by_cases h1 : R1 <+: κ
    · obtain ⟨x, rfl⟩ := h1
      exact size_below H hW hc hO hm hi hρ
    by_cases h2 : R2 <+: κ
    · obtain ⟨x, rfl⟩ := h2
      have := size_below H hW' hc.symm hO hm hi hρ
      rwa [he] at this
    · refine ⟨f, _, .size hm hi, ?_, rfl, fun _ h => h⟩
      rw [hfixed κ i rsκ hi h1 h2 ρ ?_]
      · exact hρ
      rcases List.mem_append.mp hρ with hρ' | hρ'
      · exact Or.inl hρ'
      · simp only [List.mem_singleton] at hρ'
        subst hρ'
        exact Or.inr (oI_sizeFrame _ (aInst_closed H hi).1)
  | @list _ κ q rest i rsκ l j D m hq hm hi hD hmm hr =>
    by_cases h1 : R1 <+: κ
    · obtain ⟨x, rfl⟩ := h1
      exact list_below H hW hc hO hq hm hi hD hmm hr hρ
    by_cases h2 : R2 <+: κ
    · obtain ⟨x, rfl⟩ := h2
      have := list_below H hW' hc.symm hO hq hm hi hD hmm hr hρ
      rwa [he] at this
    · refine ⟨f, _, .list hq hm hi hD hmm hr, ?_, rfl, fun _ h => h⟩
      rw [hfixed κ i rsκ hi h1 h2 ρ ?_]
      · exact hρ
      rcases List.mem_append.mp hρ with hρ' | hρ'
      · exact Or.inl hρ'
      · simp only [List.mem_singleton] at hρ'
        subst hρ'
        exact Or.inr (oI_frame _ (aInst_closed H hi).1 l)

end Class

end Ren

end Lemma.Ir
