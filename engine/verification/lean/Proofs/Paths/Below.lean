module
public import Proofs.Paths.Facts

/-! The facts of a path from those of the path above it (`Paths::below`), and the facts of any path
(`Paths::at`), which holds the facts of every path on the way to it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Ir

/-- A position with the position `0` made `1` is a position from 1. -/
theorem Segment.one_position (j : Nat) : ∃ j', (Segment.position j).one = .position j' ∧ 1 ≤ j' := by
  cases j with
  | zero => exact ⟨1, rfl, Nat.le_refl 1⟩
  | succ n => exact ⟨n + 1, rfl, Nat.succ_le_succ (Nat.zero_le n)⟩

/-- A path that ends in a label once every position `0` is made `1` ends in that label. -/
theorem Key.one_eq_snoc_label {k p' : Key} {l : Nat} (h : Key.one k = p' ++ [Segment.label l]) :
    ∃ p, k = p ++ [Segment.label l] := by
  rcases List.eq_nil_or_concat' k with rfl | ⟨L, b, rfl⟩
  · simp [Key.one] at h
  · rw [Key.one_append] at h
    have h2 := (List.append_inj' h rfl).2
    simp only [Key.one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
    rw [Segment.one_eq_label h2]
    exact ⟨L, rfl⟩

/-- A position after a path that does not end in a label is not at an instance. -/
theorem Run.not_lone {P : Program} {ev : Evidence} {d q j : Nat} {kp : Key}
    (hp : ¬ ∃ p' l, kp = p' ++ [Segment.label l]) :
    ¬ Run P ev d (Key.one (kp ++ [Segment.position j])) q := by
  intro h
  rw [Key.one_append] at h
  obtain ⟨j', hj, -⟩ := Segment.one_position j
  have h' : Run P ev d (Key.one kp ++ [Segment.position j']) q := by
    rw [← hj]; exact h
  obtain ⟨p', l, hpl⟩ := Run.snoc_position h'
  obtain ⟨p, hk⟩ := Key.one_eq_snoc_label hpl
  exact hp ⟨p, l, hk⟩

theorem Key.one_row (kq : Key) (l j : Nat) :
    Key.one (kq ++ [Segment.label l] ++ [Segment.position j]) =
      Key.one kq ++ [Segment.label l, (Segment.position j).one] := by
  simp [Key.one, Segment.one]

end Lemma.Ir

namespace Lemma.Link.PathsSpec

open Lemma.Ir Lemma.Link Lemma.Link.Encode Lemma.Link.HeapSpec

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {c : Ctx} {paths : eval.paths.Paths} {ps : List Usize}

/-- The class of a path holds of the path with a part after it, when a made path stays made. -/
theorem classRep_snoc {cl : eval.given.PathClass} {p : Key} (s : Segment)
    (h : ClassRep c heap cl p)
    (hm : cl = .Made → c.PathMade p → c.PathMade (p ++ [s])) : ClassRep c heap cl (p ++ [s]) := by
  cases cl with
  | Made => exact hm rfl h
  | Pending b lb =>
    obtain ⟨q', l, j, rest, hq, hl, hk, hmade, hreq, hpend⟩ := h
    exact ⟨q', l, j, rest ++ [s], hq, hl, by rw [hk]; simp, hmade, hreq, hpend.snoc s⟩
  | Wrong => exact Ctx.wrong_snoc h s

/-- The facts of a path from those of the path above it. -/
theorem factsRep_step {a : eval.paths.PathFacts} {kp : Key} {g : Segment} {before : Usize}
    (ha : FactsRep c heap a kp) (hbz : before = 0#usize ↔ kp = [])
    {st : Option Usize} {cl : eval.given.PathClass}
    (hsite : match st with
      | none => ∀ q, ¬ Run c.prog c.evidence c.prog.root (Key.one (kp ++ [g])) q
      | some d => Run c.prog c.evidence c.prog.root (Key.one (kp ++ [g])) d.val)
    (hcls : ClassRep c heap cl (kp ++ [g])) :
    FactsRep c heap (eval.paths.PathFacts.mk (a.zero || decide (g = .position 0))
      (a.possible || (decide (before = 0#usize) && decide (g = .position 0))) st cl)
      (kp ++ [g]) where
  zero := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton, ha.zero]
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr h.symm
    · rintro (h | h)
      · exact .inl h
      · exact .inr h.symm
  possible := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ha.possible, hbz]
    constructor
    · rintro (⟨rest, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rest ++ [g], by simp⟩
      · exact ⟨[], rfl⟩
    · rintro ⟨rest, h⟩
      cases kp with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact .inr ⟨rfl, h.1⟩
      | cons x kp' =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact .inl ⟨kp', by rw [h.1]⟩
  site := hsite
  cls := hcls

/-- `Paths::below`: the facts of the path with the part `s` after the path `before`, whose facts
are held at `k`. -/
theorem below_spec (E : PEnv nodes ctx heap c) (I : PathsInv ctx heap c paths ps)
    (k before : Usize) (s : eval.heap.Seg) (kp : Key) (g : Segment)
    (hk : ps[k.val]? = some before) (hb : PathRep heap before.val kp) (hs : SegRep s g) :
    eval.paths.Paths.below paths ctx heap k before s ⦃ f => FactsRep c heap f (kp ++ [g]) ⦄ := by
  unfold eval.paths.Paths.below
  have hi : k.val < paths.facts.val.length := by
    rw [I.len]; exact (List.getElem?_eq_some_iff.mp hk).1
  rw [vec_index_ok (List.getElem?_eq_getElem hi), bind_ok]
  have ha : FactsRep c heap (paths.facts.val[k.val]) kp :=
    I.facts k.val before _ hk (List.getElem?_eq_getElem hi) kp hb
  generalize paths.facts.val[k.val] = a at ha ⊢
  have hbin : before ∈ ps := List.mem_of_getElem? hk
  have hbz : before = 0#usize ↔ kp = [] := by
    constructor
    · intro h
      subst h
      exact pathRep_zero E.hw.1 (by simpa using hb)
    · intro h
      subst h
      exact UScalar.eq_of_val_eq (pathRep_nil_zero E.hw hb)
  refine spec_bind (Pₘ := fun r => r = (s, a.zero || decide (g = .position 0))) ?_ ?_
  · by_cases hz : a.zero = true
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      cases s <;> cases g <;> simp only [SegRep] at hs
      · simp
      · simp
      · rename_i i j
        obtain ⟨hij, -⟩ := hs
        subst hij
        simp only [Segment.position.injEq]
        rcases hv : i.val with _ | n <;> simp
  rintro _ rfl
  refine spec_bind (Pₘ := fun r => r = (s, a.possible ||
    (decide (before = 0#usize) && decide (g = .position 0)))) ?_ ?_
  · by_cases hz : a.possible = true
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      by_cases hb0 : before = 0#usize
      · simp only [hb0, ↓reduceIte, decide_true, Bool.true_and]
        cases s <;> cases g <;> simp only [SegRep] at hs
        · simp
        · simp
        · rename_i i j
          obtain ⟨hij, -⟩ := hs
          subst hij
          simp only [Segment.position.injEq]
          rcases hv : i.val with _ | n <;> simp
      · simp [hb0]
  rintro _ rfl
  cases s with
  | Label u =>
    cases g <;> simp only [SegRep] at hs
    rename_i l
    show (ok _ : Result _) ⦃ _ ⦄
    simp only [spec_ok]
    refine factsRep_step ha hbz (st := none) ?_
      (classRep_snoc _ ha.cls (fun _ h => (Ctx.pathMade_snoc (by simp)).mpr h))
    intro q h
    rw [Key.one_append] at h
    exact Run.not_snoc_label h
  | Application n =>
    cases g <;> simp only [SegRep] at hs
    rename_i m
    obtain ⟨rfl, -⟩ := hs
    have hcls : ClassRep c heap a.class (kp ++ [Segment.application n.val]) :=
      classRep_snoc _ ha.cls (fun _ h => (Ctx.pathMade_snoc (by simp)).mpr h)
    have hsa := ha.site
    rcases hfs : a.site with _ | d
    · rw [hfs] at hsa
      show (ok _ : Result _) ⦃ _ ⦄
      simp only [spec_ok]
      exact factsRep_step (g := Segment.application n.val) ha hbz (st := none) (by
        intro q h
        rw [Key.one_append] at h
        obtain ⟨d1, l, args, h1, -⟩ := Run.snoc_app.mp h
        exact hsa d1 h1) hcls
    · rw [hfs] at hsa
      simp only at hsa
      refine spec_bind (applied_definition_agree ctx d n E.agree.prog E.agree.tables
        E.agree.shaped E.agree.wf) ?_
      rintro o ⟨hn, hsm⟩
      simp only [spec_ok]
      refine factsRep_step ha hbz (st := o) ?_ hcls
      cases o with
      | none =>
        intro q h
        rw [Key.one_append] at h
        obtain ⟨d1, l, args, h1, h2⟩ := Run.snoc_app.mp h
        obtain rfl := h1.det hsa
        exact hn rfl l _ h2
      | some f =>
        obtain ⟨l, args, h2⟩ := hsm f rfl
        show Run _ _ _ (Key.one (kp ++ [Segment.application n.val])) _
        rw [Key.one_append]
        exact Run.snoc_app.mpr ⟨d.val, l, args, hsa, h2⟩
  | Position j =>
    cases g <;> simp only [SegRep] at hs
    rename_i j'
    obtain ⟨rfl, -⟩ := hs
    cases hb with
    | nil hn =>
      show (Aeneas.Std.bind _ _) ⦃ _ ⦄
      rw [given_index_cell heap before _ hn, bind_ok]
      simp only [spec_ok]
      have hlone : ¬ ∃ p' l, ([] : Key) = p' ++ [Segment.label l] := by
        rintro ⟨p', l, h⟩; simp at h
      exact factsRep_step ha hbz (st := none) (fun q => Run.not_lone hlone)
        (classRep_snoc _ ha.cls (fun _ h => (Ctx.pathMade_snoc_lone hlone).mpr h))
    | @push _ owner s3 kq g2 hn hpp hs2 =>
      show (Aeneas.Std.bind _ _) ⦃ _ ⦄
      rw [given_index_cell heap before _ hn, bind_ok]
      have hnolabel : (∀ l, g2 ≠ Segment.label l) →
          FactsRep c heap (eval.paths.PathFacts.mk
            (a.zero || decide (Segment.position j.val = .position 0))
            (a.possible || (decide (before = 0#usize) &&
              decide (Segment.position j.val = .position 0)))
            none a.class) (kq ++ [g2] ++ [Segment.position j.val]) := by
        intro hg
        have hlone : ¬ ∃ p' l, kq ++ [g2] = p' ++ [Segment.label l] := by
          rintro ⟨p', l, h⟩
          exact hg l (by simpa using (List.append_inj' h rfl).2)
        exact factsRep_step ha hbz (st := none) (fun q => Run.not_lone hlone)
          (classRep_snoc _ ha.cls (fun _ h => (Ctx.pathMade_snoc_lone hlone).mpr h))
      cases s3 with
      | Application n =>
        simp only [spec_ok]
        refine hnolabel ?_
        rintro l rfl
        simp [SegRep] at hs2
      | Position n =>
        simp only [spec_ok]
        refine hnolabel ?_
        rintro l rfl
        simp [SegRep] at hs2
      | Label l =>
        cases g2 <;> simp only [SegRep] at hs2
        rename_i l'
        have hl : NatRep l l.val := by
          obtain ⟨h1, h2⟩ := hs2
          exact ⟨rfl, by rw [h1]; exact h2⟩
        obtain rfl : l.val = l' := hs2.1
        have hown : owner ∈ ps ∨ owner = 0#usize := parent_held E I (.inl hbin) owner _ hn
        simp only
        refine spec_bind (known_spec E I owner kq hpp hown) ?_
        intro o ho
        obtain ⟨j', hj', hj1⟩ := Segment.one_position j.val
        refine spec_bind (Pₘ := fun o1 => match o1 with
          | none => ∀ q, ¬ Run c.prog c.evidence c.prog.root
              (Key.one (kq ++ [Segment.label l.val] ++ [Segment.position j.val])) q
          | some d => Run c.prog c.evidence c.prog.root
              (Key.one (kq ++ [Segment.label l.val] ++ [Segment.position j.val])) d.val) ?_ ?_
        · have hos := ho.site
          rcases hfs : o.site with _ | d
          · rw [hfs] at hos
            simp only [spec_ok]
            intro q h
            rw [Key.one_row, hj'] at h
            obtain ⟨d1, D, m, h1, -⟩ := Run.snoc_row.mp h
            exact hos d1 h1
          · rw [hfs] at hos
            simp only at hos ⊢
            refine spec_mono (row_site_agree E.agree d l) ?_
            rintro o1 ⟨hn1, hs1⟩
            cases o1 with
            | none =>
              intro q h
              rw [Key.one_row, hj'] at h
              obtain ⟨d1, D, m, h1, hD, hm, hg, ht, -⟩ := Run.snoc_row.mp h
              obtain rfl := h1.det hos
              exact hn1 rfl q D m hD hm hg ht
            | some f =>
              obtain ⟨D, md, hD, hm, hg, ht⟩ := hs1 f rfl
              show Run _ _ _ (Key.one (kq ++ [Segment.label l.val] ++ [Segment.position j.val])) _
              rw [Key.one_row, hj']
              exact Run.snoc_row.mpr ⟨d.val, D, md, hos, hD, hm, hg, ht, hj1⟩
        intro o1 ho1
        have hcl := ha.cls
        cases hc : a.class with
        | Made =>
          rw [hc] at hcl
          simp only [bind_ok, ↓reduceIte]
          refine spec_bind (row_class_spec E I owner l before j kq hpp hown
            (.push hn hpp hl) hl hcl) ?_
          intro pc hpc
          simp only [spec_ok]
          exact factsRep_step ha hbz ho1 (by simpa using hpc)
        | Pending pb pl =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
          have := factsRep_step (g := Segment.position j.val) ha hbz ho1
            (classRep_snoc _ hcl (fun h _ => by rw [hc] at h; cases h))
          rw [hc] at this
          exact this
        | Wrong =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
          have := factsRep_step (g := Segment.position j.val) ha hbz ho1
            (classRep_snoc _ hcl (fun h _ => by rw [hc] at h; cases h))
          rw [hc] at this
          exact this

end Lemma.Link.PathsSpec
