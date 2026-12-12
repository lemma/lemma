module

public import Proofs.Query.RustSearchLoopBase
public import Proofs.QueryAbsStep

/-! sl-run-8, determinism of `abstract_step`: the base facts.

`abstract_step` at a place `π` is given the sets of the places `gs` as records. Whether it ends `Err`
depends on the sets of the places given, not on how a record lists them:

- two exact records of a place have the same witnesses in every mode, as sets
  (`witnesses_mem_iff`): an exact record fixes its shape (`top` exactly when the place may be
  present, `single r` exactly at the one rigid outcome `r`, `plain f` with `f` exactly when a
  violation without a `present` source is an outcome) and the values of its parts (`partOuts_char`);
- the tree of a search over records exact for the places given has the same missed places for any
  two such sets of records (`missed_records_iff`): a node of one tree has a node of the other with the same
  entries, frame by frame (the same place, the same witness taken, maybe at another index). -/

@[expose] public section

namespace Lemma.Link.QuerySearch

open Lemma.Ir Lemma.Ir.AbsStep

/-! ## Witnesses of exact records -/

/-- **The values of the parts of an exact record**, by the outcomes of its place: instances, lists
when the place may not be present, and values neither rigid, nor lists, nor instances. -/
theorem partOuts_char {w : World} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) (o : Outcome) :
    o ∈ partOuts a.rep.parts ↔ ∃ v, o = .val v ∧ MayOut w ρ (.val v) ∧
      ((∃ j, v = .inst j) ∨ (v.IsListLike ∧ ¬ ∃ p, a.rep = .top p) ∨
        (¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j)) := by
  constructor
  · intro ho
    obtain ⟨v, rfl, hv⟩ := partOuts_cases ho
    rcases hv with ⟨j, rfl, hj⟩ | hv | hv
    · exact ⟨_, rfl, (h.insts j).mpr hj, Or.inl ⟨j, rfl⟩⟩
    · have hl := h.listsLike v hv
      have hnt : ¬ ∃ p, a.rep = .top p := by
        rintro ⟨p, hp⟩
        have := h.topLists p hp
        rw [hp] at hv
        simp [ARep.parts, this] at hv
      refine ⟨v, rfl, (h.lists v hl).mpr ?_, Or.inr (Or.inl ⟨hl, hnt⟩)⟩
      rcases hrep : a.rep with p | r | ⟨f, p⟩
      · exact absurd ⟨p, hrep⟩ hnt
      · rw [hrep] at hv
        simp [ARep.parts, AParts.empty] at hv
      · rw [hrep] at hv
        exact hv
    · obtain ⟨hr, hl, hi⟩ := h.otherKind v hv
      exact ⟨v, rfl, (h.other v hr hl hi).mpr hv, Or.inr (Or.inr ⟨hr, hl, hi⟩)⟩
  · rintro ⟨v, rfl, hm, ⟨j, rfl⟩ | ⟨hl, hnt⟩ | ⟨hr, hl, hi⟩⟩
    · exact inst_mem ((h.insts j).mp hm)
    · have hL := (h.lists v hl).mp hm
      rcases hrep : a.rep with p | r | ⟨f, p⟩
      · exact absurd ⟨p, hrep⟩ hnt
      · rw [hrep] at hL
        exact hL.elim
      · rw [hrep] at hL
        exact list_mem hL
    · exact other_mem ((h.other v hr hl hi).mp hm)

/-- **Two exact records of a place have the same witnesses in every mode**, as sets. -/
theorem witnesses_mem_iff {w : World} {ρ : Place} {a a' : ARec} (h : ARec.Rep w ρ a)
    (h' : ARec.Rep w ρ a') (c : Ctx) (m : Mode) (o : Outcome) :
    o ∈ witnesses c ρ a.rep m ↔ o ∈ witnesses c ρ a'.rep m := by
  have htop : (∃ p, a.rep = .top p) ↔ ∃ p, a'.rep = .top p := h.top.trans h'.top.symm
  have hP : ∀ o, o ∈ partOuts a.rep.parts ↔ o ∈ partOuts a'.rep.parts := by
    intro o
    rw [partOuts_char h, partOuts_char h', htop]
  rcases ha : a.rep with p | r | ⟨f, p⟩ <;> rcases ha' : a'.rep with p' | r' | ⟨f', p'⟩
  · rw [ha, ha'] at hP
    simp only [ARep.parts] at hP
    cases m <;> simp [witnesses, hP]
  · exact absurd (htop.mp ⟨p, ha⟩) (by rw [ha']; rintro ⟨_, h⟩; cases h)
  · exact absurd (htop.mp ⟨p, ha⟩) (by rw [ha']; rintro ⟨_, h⟩; cases h)
  · exact absurd (htop.mpr ⟨p', ha'⟩) (by rw [ha]; rintro ⟨_, h⟩; cases h)
  · have hr' : Outcome.val r' = .val r :=
      ((h.single r ha).2 (.val r')).mp (((h'.single r' ha').2 (.val r')).mpr rfl)
    cases hr'
    rfl
  · obtain ⟨hr, hm⟩ := h.single r ha
    exact absurd ((hm _).mpr rfl) ((h'.plain f' p' ha').1 r hr)
  · exact absurd (htop.mpr ⟨p', ha'⟩) (by rw [ha]; rintro ⟨_, h⟩; cases h)
  · obtain ⟨hr, hm⟩ := h'.single r' ha'
    exact absurd ((hm _).mpr rfl) ((h.plain f p ha).1 r' hr)
  · have hf : f = f' := by
      have e1 := (h.plain f p ha).2
      have e2 := (h'.plain f' p' ha').2
      cases f <;> cases f' <;> simp_all
    subst hf
    rw [ha, ha'] at hP
    simp only [ARep.parts] at hP
    cases m <;> simp [witnesses, hP]

/-! ## The missed places of a search do not depend on the exact records -/

section Bisim

variable {c : Ctx} {R R' : Place → ARec} {ps : List Place} {m : Mode} {S : List Entry → SRes}
  {fixedL : List Entry}

/-- The entries of the frames, without the fixed ones. -/
def frameEntries (fs : List LFrame) : List Entry := fs.filterMap chosenE

theorem frameEntries_append (fs gs : List LFrame) :
    frameEntries (fs ++ gs) = frameEntries fs ++ frameEntries gs := by
  simp [frameEntries, List.filterMap_append]

/-- **A node of one tree has a node of the other with the same entries**, when the witnesses of
every place given are the same sets. -/
theorem reachFrom_transfer
    (hW : ∀ q ∈ ps, ∀ o, o ∈ witnesses c q (R q).rep m ↔ o ∈ witnesses c q (R' q).rep m) :
    ∀ {pre fs : List LFrame}, ReachFrom (kindOf c R ps m S fixedL) pre fs →
      ∀ pre', frameEntries pre = frameEntries pre' →
        ∃ fs', ReachFrom (kindOf c R' ps m S fixedL) pre' fs' ∧
          frameEntries (pre ++ fs) = frameEntries (pre' ++ fs') := by
  intro pre fs h
  induction h with
  | nil pre =>
    intro pre' he
    exact ⟨[], .nil _, by simpa using he⟩
  | @cons pre f fs hk ht _ ih =>
    intro pre' he
    obtain ⟨hS, hq, hws, hne⟩ := kindOf_branch hk
    have hoin : f.ws[f.t] ∈ witnesses c f.p (R' f.p).rep m := by
      rw [← hW _ hq, ← hws]
      exact List.getElem_mem ht
    obtain ⟨t', ht', hget⟩ := List.getElem_of_mem hoin
    have hS' : S (nodeEntries fixedL pre') = .need f.p := by
      rw [nodeEntries, ← frameEntries, ← he]
      exact hS
    have hne' : witnesses c f.p (R' f.p).rep m ≠ [] := List.ne_nil_of_mem hoin
    have hk' : kindOf c R' ps m S fixedL pre' = .branch f.p (witnesses c f.p (R' f.p).rep m) := by
      unfold kindOf
      rw [hS']
      simp [hq, hne']
    let f' : LFrame := ⟨f.p, witnesses c f.p (R' f.p).rep m, t'⟩
    have hce : chosenE f = chosenE f' := by
      simp only [chosenE, f', List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht', hget]
    have he2 : frameEntries (pre ++ [f]) = frameEntries (pre' ++ [f']) := by
      rw [frameEntries_append, frameEntries_append, he]
      simp only [frameEntries]
      rw [List.filterMap_cons, List.filterMap_cons, hce]
    obtain ⟨fs', hr', hfe⟩ := ih (pre' ++ [f']) he2
    refine ⟨f' :: fs', .cons hk' ht' hr', ?_⟩
    simpa using hfe

/-- A leaf that misses `q` in one tree has one in the other. -/
theorem missed_transfer
    (hW : ∀ q ∈ ps, ∀ o, o ∈ witnesses c q (R q).rep m ↔ o ∈ witnesses c q (R' q).rep m)
    {q : Place}
    (h : Missed (kindOf c R ps m S fixedL)
      (fun gs => Reach (kindOf c R ps m S fixedL) gs ∧ (kindOf c R ps m S fixedL gs).IsLeaf) q) :
    Missed (kindOf c R' ps m S fixedL)
      (fun gs => Reach (kindOf c R' ps m S fixedL) gs ∧ (kindOf c R' ps m S fixedL gs).IsLeaf) q := by
  obtain ⟨gs, ⟨hr, -⟩, hk⟩ := h
  obtain ⟨gs', hr', he⟩ := reachFrom_transfer hW hr [] rfl
  have hk' : kindOf c R' ps m S fixedL gs' = .leaf (.miss q) := by
    unfold kindOf at hk ⊢
    have hE : nodeEntries fixedL gs' = nodeEntries fixedL gs := by
      simp only [nodeEntries]
      congr 1
      simpa [frameEntries] using he.symm
    rw [hE]
    split at hk
    · cases hk
    · rename_i q' _
      by_cases hp : q' ∈ ps
      · simp only [hp, ↓reduceIte] at hk
        split at hk <;> cases hk
      · simp only [hp, ↓reduceIte] at hk ⊢
        exact hk
  exact ⟨gs', ⟨hr', by rw [hk']; trivial⟩, hk'⟩

end Bisim

/-- **The missed places of a search are the same for any two sets of records exact for the places
given.** -/
theorem missed_records_iff {w : World} {c : Ctx} {R R' : Place → ARec} {ps : List Place} {m : Mode}
    {S : List Entry → SRes} {fixedL : List Entry}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ ps, ARec.Rep w ρ (R' ρ)) (q : Place) :
    Missed (kindOf c R ps m S fixedL)
      (fun gs => Reach (kindOf c R ps m S fixedL) gs ∧ (kindOf c R ps m S fixedL gs).IsLeaf) q ↔
    Missed (kindOf c R' ps m S fixedL)
      (fun gs => Reach (kindOf c R' ps m S fixedL) gs ∧ (kindOf c R' ps m S fixedL gs).IsLeaf) q :=
  ⟨missed_transfer fun q hq o => witnesses_mem_iff (hA q hq) (hA' q hq) c m o,
    missed_transfer fun q hq o => witnesses_mem_iff (hA' q hq) (hA q hq) c m o⟩

end Lemma.Link.QuerySearch
