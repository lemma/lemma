module
public import Proofs.PassedReads

/-! Theorem 4, provenance (`CORE.md` 12), the sources of a supplied value: the sources of the
outcome of reading a supplied value are those that all needed selects of the sources it reads, with
those it raises put in, anywhere, among them. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A source that reading the supplied value `rv` of type `T` raises: of the subject of the frame,
and of a requirement that fails on it (7.8). -/
def SupQ (c : Ctx) (M : Memo) (Φ : Frame) (d l : Nat) (Tm T : Ty) (rv : ReqVal) (s : Source) :
    Prop :=
  s.subject = c.subject Φ ∧ SuppliedFails c M Φ d l Tm T rv s.requirement

/-- The sources `X` are those that all needed selects of a list of sources, that holds those read
`ss`, and, but for those that are of `Q`, nothing else and in their order. -/
def SupInv (Q : Source → Prop) (ss X : List Source) : Prop :=
  ∃ L' : List Source, X = Sources.nd L' ∧ (∀ x ∈ ss, x ∈ L') ∧
    ∀ p : Source → Bool, (∀ x, Q x → p x = false) → L'.filter p = ss.filter p

/-- The same for the sources of operands, which all needed selects from. -/
def ItemsInv (Q : Source → Prop) (ss X : List Source) : Prop :=
  ∃ L' : List Source, Sources.nd X = Sources.nd L' ∧ (∀ x ∈ ss, x ∈ L') ∧
    ∀ p : Source → Bool, (∀ x, Q x → p x = false) → L'.filter p = ss.filter p

theorem SupInv.mono {Q Q' : Source → Prop} {ss X : List Source} (hQ : ∀ x, Q x → Q' x)
    (h : SupInv Q ss X) : SupInv Q' ss X := by
  obtain ⟨L', h1, h2, h3⟩ := h
  exact ⟨L', h1, h2, fun p hp => h3 p (fun x hx => hp x (hQ x hx))⟩

theorem SupInv.of_noreads {Q : Source → Prop} {ss : List Source} {o : Outcome} (hP : o.Pure)
    (hT : o.Tidy) (hss : ss = []) (hQ : ∀ s ∈ o.sources, Q s) : SupInv Q ss o.sources := by
  refine ⟨o.sources, (Sources.nd_self hP hT).symm, by simp [hss], ?_⟩
  intro p hp
  rw [hss, List.filter_nil, List.filter_eq_nil_iff]
  intro x hx
  simp [hp x (hQ x hx)]

theorem SupInv.ss_nil {Q : Source → Prop} {ss : List Source} (h : SupInv Q ss []) : ss = [] := by
  obtain ⟨L', h1, h2, _⟩ := h
  have hL : L' = [] := Sources.nd_eq_nil h1.symm
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  have := h2 x hx
  rw [hL] at this
  simp at this

theorem SupInv.of_ss_nil {Q : Source → Prop} {ss : List Source} (hss : ss = []) :
    SupInv Q ss [] := by
  refine ⟨[], Sources.nd_nil.symm, by simp [hss], ?_⟩
  intro p _
  simp [hss]

theorem ItemsInv.nil_of {ss X L' : List Source} (h1 : Sources.nd X = Sources.nd L')
    (h2 : ∀ x ∈ ss, x ∈ L') (hX : X = []) : ss = [] := by
  have hL : L' = [] := Sources.nd_eq_nil (by rw [← h1, hX]; exact Sources.nd_nil)
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  have := h2 x hx
  rw [hL] at this
  simp at this

mutual

/-- The sources of a supplied value that is read. -/
theorem ReadsSup.inv {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) :
    SupInv (SupQ c M Φ i.definition l Tm T rv) (M.sourcesOf rs) o.sources := by
  have hP := h.tidy
  have hP' := ReadsSup.pure h
  have hsrc : ∀ s ∈ o.sources, M.Reads rs s ∨ SupQ c M Φ i.definition l Tm T rv s :=
    fun s hs => h.sources hs
  cases h with
  | wrong hn =>
    refine SupInv.of_noreads hP' hP rfl ?_
    intro s hs
    rw [raise_sources hs]
    exact ⟨rfl, SuppliedFails.wrong hn⟩
  | bool => exact SupInv.of_noreads hP' hP rfl (by simp [Outcome.sources])
  | num hf => exact SupInv.of_noreads hP' hP rfl (by simp [Outcome.sources])
  | text hs => exact SupInv.of_noreads hP' hP rfl (by simp [Outcome.sources])
  | rowsInst hS => exact SupInv.of_noreads hP' hP rfl (by simp [Outcome.sources])
  | rowsRow => exact SupInv.of_noreads hP' hP rfl (by simp [Outcome.sources])
  | ratio hs ho =>
    refine SupInv.of_noreads hP' hP rfl ?_
    intro s hs'
    rcases hsrc s hs' with hr | hq
    · exact absurd hr Memo.Reads.nil
    · exact hq
  | amount hs hj hg ho =>
    rename_i M' n fs os osS rj
    rcases strict_split ho with ⟨hall, hsrcs⟩ | ⟨hall, vs, hvs, hf⟩
    · refine ⟨_, hsrcs, ?_, ?_⟩
      · intro x hx
        rw [Memo.sourcesOf_append, hg.sourcesOf] at hx
        rw [List.flatMap_append]
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ ((hj.filter (fun _ => false) (fun _ y _ => rfl)).2 x hx)
        · exact List.mem_append_right _ hx
      · intro p hp
        rw [Memo.sourcesOf_append, hg.sourcesOf, List.flatMap_append, List.filter_append,
          List.filter_append]
        rw [(hj.filter p ?_).1]
        rintro ⟨q, hq, hn⟩ x hx
        have hx' := raise_sources hx
        subst hx'
        apply hp
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        exact ⟨rfl, SuppliedFails.path hs ⟨f, hf, hn⟩⟩
    · have h0 := Outcome.all_val_sources hall
      rw [List.flatMap_append, List.append_eq_nil_iff] at h0
      have hss : M.sourcesOf (rj ++ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) = [] := by
        rw [Memo.sourcesOf_append, hg.sourcesOf, h0.2]
        have h2 := (hj.filter (fun _ => false) (fun _ y _ => rfl)).2
        have : M.sourcesOf rj = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro x hx
          have := h2 x hx
          rw [h0.1] at this
          simp at this
        rw [this]
        rfl
      refine SupInv.of_noreads hP' hP hss ?_
      intro s hs'
      rcases hsrc s hs' with hr | hq
      · exact absurd (hss ▸ Memo.mem_sourcesOf.mpr hr) (by simp)
      · exact hq
  | range hs ha hb ho =>
    rename_i r a b ra rb oa ob
    have ia := (ha.inv).mono (Q' := SupQ c M Φ i.definition l Tm (.elem (.range r)) (.range a b))
      (fun x hx => ⟨hx.1, SuppliedFails.rangeLo hs hx.2⟩)
    have ib := (hb.inv).mono (Q' := SupQ c M Φ i.definition l Tm (.elem (.range r)) (.range a b))
      (fun x hx => ⟨hx.1, SuppliedFails.rangeHi hs hx.2⟩)
    rcases strict_split ho with ⟨hall, hsrcs⟩ | ⟨hall, vs, hvs, hf⟩
    · obtain ⟨La, ha1, ha2, ha3⟩ := ia
      obtain ⟨Lb, hb1, hb2, hb3⟩ := ib
      refine ⟨La ++ Lb, ?_, ?_, ?_⟩
      · rw [hsrcs]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [ha1, hb1, Sources.nd_append_left, Sources.nd_append_right]
      · intro x hx
        rw [Memo.sourcesOf_append] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (ha2 x hx)
        · exact List.mem_append_right _ (hb2 x hx)
      · intro p hp
        rw [Memo.sourcesOf_append, List.filter_append, List.filter_append, ha3 p hp, hb3 p hp]
    · have hnil : o.sources = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro s hs'
        exact rangeOut_sources hf hs'
      rw [hnil]
      have h0 := Outcome.all_val_sources hall
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_eq_nil_iff] at h0
      rw [h0.1] at ia
      rw [h0.2] at ib
      rw [Memo.sourcesOf_append, ia.ss_nil, ib.ss_nil]
      exact SupInv.of_ss_nil rfl
  | list hs hi ho =>
    rename_i e items os
    obtain ⟨L', hL1, hL2, hL3⟩ := hi.inv (SupQ c M Φ i.definition l Tm (.list e) (.list items))
      (fun x hx s hq => ⟨hq.1, SuppliedFails.list hs hx hq.2⟩)
    rcases strict_split ho with ⟨hall, hsrcs⟩ | ⟨hall, vs, hvs, hf⟩
    · exact ⟨L', by rw [hsrcs, hL1], hL2, hL3⟩
    · have hnil : o.sources = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro s hs'
        simp only [Option.some.injEq] at hf
        subst hf
        simp [Outcome.sources] at hs'
      rw [hnil]
      have h0 := Outcome.all_val_sources hall
      exact SupInv.of_ss_nil (ItemsInv.nil_of hL1 hL2 h0)

/-- The sources of the items of a supplied list that are read. -/
theorem ReadsItems.inv {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome} (Q : Source → Prop)
    (hQ : ∀ x ∈ xs, ∀ s, SupQ c M Φ i.definition l Tm (.elem e) x s → Q s)
    (h : ReadsItems c M Φ i l Tm e xs rs os) :
    ItemsInv Q (M.sourcesOf rs) (os.flatMap Outcome.sources) := by
  cases h with
  | nil => exact ⟨[], rfl, by simp [Memo.sourcesOf_nil], by simp [Memo.sourcesOf_nil]⟩
  | cons hx hrest =>
    have i1 := (hx.inv).mono (hQ _ (List.mem_cons_self ..))
    obtain ⟨L2, h2, h3, h4⟩ := hrest.inv Q (fun y hy => hQ y (List.mem_cons_of_mem _ hy))
    obtain ⟨L1, h1, h1', h1''⟩ := i1
    refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons]
      rw [h1, Sources.nd_append_left, ← Sources.nd_append_right, h2, Sources.nd_append_right]
    · intro y hy
      rw [Memo.sourcesOf_append] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (h1' y hy)
      · exact List.mem_append_right _ (h3 y hy)
    · intro p hp
      rw [Memo.sourcesOf_append, List.filter_append, List.filter_append, h1'' p hp, h4 p hp]

end

end Lemma.Ir
