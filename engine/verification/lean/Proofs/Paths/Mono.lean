module
public import Proofs.Paths.At
public import Proofs.Steps.GivenPathRead

/-! The facts of paths in a heap that grows: the facts held stay those of their paths
(`PathsInv.mono`), and a key has one set of facts (`FactsRep.unique`), so that the facts of a path
are the same whenever they are made. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.PathsSpec

open Lemma.Ir Lemma.Link

theorem ClassRep.mono {c : Ctx} {h h' : eval.heap.Heap} (he : HeapExtends h h')
    {cl : eval.given.PathClass} {k : Key} (hc : ClassRep c h cl k) : ClassRep c h' cl k := by
  cases cl with
  | Made => exact hc
  | Wrong => exact hc
  | Pending b lb =>
    obtain ⟨q', l, j, rest, hb, hl, hk, hm, hr, hp⟩ := hc
    exact ⟨q', l, j, rest, Lemma.Link.HeapSpec.pathRep_mono he hb, hl, hk, hm, hr, hp⟩

theorem FactsRep.mono {c : Ctx} {h h' : eval.heap.Heap} (he : HeapExtends h h')
    {f : eval.paths.PathFacts} {k : Key} (hf : FactsRep c h f k) : FactsRep c h' f k :=
  ⟨hf.zero, hf.possible, hf.site, ClassRep.mono he hf.cls⟩

/-- A key has one class. -/
theorem ClassRep.unique {nodes : List ir.program.Node} {c : Ctx} {h : eval.heap.Heap}
    (hw : WfHeap nodes h) {a b : eval.given.PathClass} {k : Key} (ha : ClassRep c h a k)
    (hb : ClassRep c h b k) : a = b := by
  cases a with
  | Made =>
    cases b with
    | Made => rfl
    | Wrong => exact absurd (Or.inl ha) hb
    | Pending b' lb' =>
      obtain ⟨q', l, j, rest, -, -, hk, -, hr, -⟩ := hb
      obtain ⟨n, hn, -⟩ := ha _ _ _ _ hk
      rw [hr] at hn
      cases hn
  | Wrong =>
    cases b with
    | Made => exact absurd (Or.inl hb) ha
    | Wrong => rfl
    | Pending b' lb' => exact absurd (Or.inr hb.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2) ha
  | Pending a' la' =>
    obtain ⟨q', l, j, rest, hpa, hla, hk, hm, hr, hp⟩ := ha
    cases b with
    | Made =>
      obtain ⟨n, hn, -⟩ := hb _ _ _ _ hk
      rw [hr] at hn
      cases hn
    | Wrong => exact absurd (Or.inr hp) hb
    | Pending b' lb' =>
      obtain ⟨q'', l', j', rest', hpb, hlb, hk', hm', hr', -⟩ := hb
      obtain ⟨rfl, rfl, -⟩ := gv_pending_unique (hk.symm.trans hk') hm hm' hr hr'
      have e1 : a' = b' := UScalar.eq_of_val_eq (hw.2.2.1 _ _ _ hpa hpb)
      have e2 : la' = lb' := UScalar.eq_of_val_eq (hla.1.trans hlb.1.symm)
      rw [e1, e2]

/-- A key has one set of facts. -/
theorem FactsRep.unique {nodes : List ir.program.Node} {c : Ctx} {h : eval.heap.Heap}
    (hw : WfHeap nodes h) {f g : eval.paths.PathFacts} {k : Key} (hf : FactsRep c h f k)
    (hg : FactsRep c h g k) : f = g := by
  obtain ⟨fz, fp, fs, fc⟩ := f
  obtain ⟨gz, gp, gs, gc⟩ := g
  have e1 : fz = gz := by
    have := hf.zero; have := hg.zero
    simp only at *
    cases fz <;> cases gz <;> simp_all
  have e2 : fp = gp := by
    have := hf.possible; have := hg.possible
    simp only at *
    cases fp <;> cases gp <;> simp_all
  have e3 : fs = gs := by
    have h1 := hf.site; have h2 := hg.site
    simp only at h1 h2
    cases fs with
    | none =>
      cases gs with
      | none => rfl
      | some d => exact absurd h2 (h1 _)
    | some d =>
      cases gs with
      | none => exact absurd h1 (h2 _)
      | some d' =>
        have := Run.det h1 h2
        rw [UScalar.eq_of_val_eq this]
  have e4 : fc = gc := ClassRep.unique hw hf.cls hg.cls
  rw [e1, e2, e3, e4]

/-- The facts held are those of their paths in a heap that extends the heap. -/
theorem PathsInv.mono {ctx : eval.context.Ctx} {h h' : eval.heap.Heap} {c : Ctx}
    {paths : eval.paths.Paths} {ps : List Usize} (he : HeapExtends h h')
    (I : PathsInv ctx h c paths ps) : PathsInv ctx h' c paths ps := by
  refine ⟨I.root, I.ix, I.len, I.zero, ?_, ?_, ?_⟩
  · intro i p f hp hf k hk
    obtain ⟨k0, hk0⟩ := I.rep p (List.mem_of_getElem? hp)
    obtain rfl := Lists.pathFun (Lemma.Link.HeapSpec.pathRep_mono he hk0) _ hk
    exact (I.facts i p f hp hf _ hk0).mono he
  · intro p hp before s hc
    obtain ⟨k0, hk0⟩ := I.rep p hp
    have hlt := Lemma.Link.PathRep.lt hk0
    obtain ⟨t, ht⟩ := he.1
    rw [← ht, List.getElem?_append_left hlt] at hc
    exact I.closed p hp before s hc
  · intro p hp
    obtain ⟨k0, hk0⟩ := I.rep p hp
    exact ⟨k0, Lemma.Link.HeapSpec.pathRep_mono he hk0⟩

end Lemma.Link.PathsSpec
