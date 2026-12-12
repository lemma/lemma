module
public import Proofs.Query.RustCloseGlobalsEdges

/-! Part C10a of goal 5, run 3: **`Machine::globals`**: the four loops together, and what they give
the closure: every place of the global reads that the closure follows is a place of a node at the
end of a walk from node 0 along the path that the edges spell for its innermost root, so it is
`unfoldP` of a place of a node (the field `globals` of `ClosedCore`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Ir.Closure

/-- **One class node per root**: two nodes with no entry and the same nonempty root are one
(`classes` of the machine, and one path id per key). -/
theorem class_unique {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {M : eval.query.machine.Machine} {a : AClosed}
    (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) {n n' : Nat} (hn : n < a.nodes)
    (hn' : n' < a.nodes) (he : a.entry n = none) (he' : a.entry n' = none)
    (hb : a.base n = a.base n') (h0 : a.base n ≠ []) : n = n' := by
  obtain ⟨-, hb0, -⟩ := node0 h hw
  have hnz : n ≠ 0 := fun e => h0 (by rw [e, hb0])
  have hnz' : n' ≠ 0 := fun e => h0 (by rw [hb, e, hb0])
  have hl : n < M.out.contexts.val.length := by rw [h.out.nodes]; exact hn
  have hl' : n' < M.out.contexts.val.length := by rw [h.out.nodes]; exact hn'
  obtain ⟨x, hx⟩ : ∃ x, M.out.contexts.val[n]? = some x := ⟨_, List.getElem?_eq_getElem hl⟩
  obtain ⟨x', hx'⟩ : ∃ x, M.out.contexts.val[n']? = some x := ⟨_, List.getElem?_eq_getElem hl'⟩
  obtain ⟨h1, -, h3⟩ := h.out.ctx n x hx
  obtain ⟨h1', -, h3'⟩ := h.out.ctx n' x' hx'
  have hxe : x.entry = none := by
    rw [he] at h3; cases hxe : x.entry <;> simp_all [EntryRep]
  have hxe' : x'.entry = none := by
    rw [he'] at h3'; cases hxe : x'.entry <;> simp_all [EntryRep]
  rw [hb] at h1
  have hid : x.base.val = x'.base.val := hw.2.2.1 _ _ _ h1 h1'
  have k1 := h.classesAll n x hnz hx hxe
  have k2 := h.classesAll n' x' hnz' hx' hxe'
  rw [hid, k2] at k1
  exact (Option.some.inj k1).symm

/-- **The walks of the spelled roots**: a root that the edges `E` spell with the path `C`, empty
or needed, is the root of a class node at the end of a walk from node 0 along `C`, when every
needed edge is a class edge, the roots an edge to a needed root comes from are empty or needed,
and class nodes are one per root. -/
theorem spells_walk {a : AClosed} {E : List (Key × Key × Key)} (Need : Key → Prop)
    (hmade : ∀ k ∈ E, Need k.2.2 → ClassEdge a k.1 k.2.1 k.2.2)
    (hclosed : ∀ k ∈ E, Need k.2.2 → k.1 = [] ∨ Need k.1)
    (hne : ∀ k ∈ E, k.2.2 ≠ [])
    (huniq : ∀ n n', n < a.nodes → n' < a.nodes → a.entry n = none → a.entry n' = none →
      a.base n = a.base n' → a.base n ≠ [] → n = n')
    (h0 : 0 < a.nodes ∧ a.base 0 = [] ∧ a.entry 0 = none) {T C : Key} (hs : Spells E T C)
    (hT : T = [] ∨ Need T) :
    ∃ es m, CWalk a 0 es m C ∧ m < a.nodes ∧ a.base m = T ∧ a.entry m = none ∧
      (T = [] → m = 0) := by
  induction hs with
  | nil => exact ⟨[], 0, CWalk.nil 0, h0.1, h0.2.1, h0.2.2, fun _ => rfl⟩
  | @edge F rel T' C' hsF he ih =>
    have hNT : Need T' := hT.resolve_left (hne _ he)
    obtain ⟨f, t, hm, hf, ht, hbf, hbt, hef, het, h0f, h0t⟩ := hmade _ he hNT
    obtain ⟨es, m1, hw1, hm1, hb1, he1, h01⟩ := ih (hclosed _ he hNT)
    have hmf : m1 = f := by
      by_cases hF : F = []
      · rw [h01 hF, h0f hF]
      · exact huniq m1 f hm1 hf he1 hef (by rw [hb1, hbf]) (by rw [hb1]; exact hF)
    subst hmf
    exact ⟨es ++ [(m1, rel, t)], t, CWalk.snoc hw1 hm, ht, hbt, het, h0t⟩

/-- **The places of the global reads that the closure follows, at the end of `globals`**: each is
a place of the class node of its innermost root, at the end of a walk from node 0 along any path
that the edges spell for that root. -/
theorem globals_walks {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {w : World} {kind : ClosureKind} {heap : eval.heap.Heap} {ps ps1 : List Place}
    {M : eval.query.machine.Machine} {a a1 a' : AClosed} (hM : MachRep vals heap ps1 M a')
    (hw : WfHeap nodes heap) {P : List Nat} {Es : List (Key × Key × Key)}
    (hEW : EdgesWf w Es) (v : List (Usize × Usize × Usize))
    (hv : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2) v Es)
    {met : List (Usize × Usize)} {ms : List (Key × Place)} (hm : MetRep heap ps1 met ms)
    {needed needed1 : List Usize} (hnd : NeededOf met needed) (hpre : needed <+: needed1)
    (hcl : NeedClosed v needed1)
    (hGE : GEdge a Es (NdOf v needed1) Es.length a1) (hGM : GMeet a1 ms a')
    (hmo : ∀ m ∈ ms, MetOf w kind ps P m)
    (hcmp : ∀ x ∈ P, ∀ π, ps[x]? = some π → Closure.Follows w kind π → ∃ m ∈ ms, m.2 = π)
    {x : Nat} (hx : x ∈ P) {π : Place} (hπ : ps[x]? = some π) (hf : Closure.Follows w kind π)
    {n : Nat} (hn : Innermost (Place.path π) n) {C : Key}
    (hs : Spells Es ((Place.path π).take n) C) :
    ∃ es m, CWalk a' 0 es m C ∧ π ∈ a'.places m ∧ a'.base m = (Place.path π).take n ∧
      a'.entry m = none ∧ ((Place.path π).take n = [] → m = 0) := by
  have huniq : ∀ n n', n < a'.nodes → n' < a'.nodes → a'.entry n = none → a'.entry n' = none →
      a'.base n = a'.base n' → a'.base n ≠ [] → n = n' :=
    fun _ _ h1 h2 h3 h4 h5 h6 => class_unique hM hw h1 h2 h3 h4 h5 h6
  have h0 := node0 hM hw
  let Need : Key → Prop := fun K => ∃ i ∈ needed1, PathRep heap i.val K
  have hidx : ∀ k ∈ Es, ∃ j y, v[j]? = some y ∧ Es[j]? = some k ∧ j < Es.length ∧
      PathRep heap y.1.val k.1 ∧ PathRep heap y.2.2.val k.2.2 := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hk
    have hjv : j < v.length := by rw [hv.length_eq]; exact hj
    have := List.Forall₂.get hv hjv hj
    simp only [List.get_eq_getElem] at this
    rw [hjk] at this
    exact ⟨j, _, List.getElem?_eq_getElem hjv, by rw [List.getElem?_eq_getElem hj, hjk], hj,
      this.1, this.2.2⟩
  have hid : ∀ {i i' : Usize} {K : Key}, PathRep heap i.val K → PathRep heap i'.val K → i = i' :=
    fun h1 h2 => usize_ext (hw.2.2.1 _ _ _ h1 h2)
  have hmade : ∀ k ∈ Es, Need k.2.2 → ClassEdge a' k.1 k.2.1 k.2.2 := by
    intro k hk ⟨i, hi, hiK⟩
    obtain ⟨j, y, hy, hjk, hj, -, hyT⟩ := hidx k hk
    have hyi : y.2.2 = i := hid hyT hiK
    have hc := hGE.made j k hj hjk ⟨y, hy, by rw [hyi]; exact hi⟩
    refine classEdge_mono hc hGM.old.1 (fun n hn => ⟨(hGM.old.2 n hn).1, (hGM.old.2 n hn).2.1⟩) ?_
    rw [hGM.same.1]
  have hclosed : ∀ k ∈ Es, Need k.2.2 → k.1 = [] ∨ Need k.1 := by
    intro k hk ⟨i, hi, hiK⟩
    obtain ⟨j, y, hy, -, -, hyF, hyT⟩ := hidx k hk
    have hyi : y.2.2 = i := hid hyT hiK
    by_cases hy0 : y.1 = 0#usize
    · exact Or.inl ((root_zero_iff hw hyF).mp hy0)
    · exact Or.inr ⟨y.1, hcl i hi y (List.mem_of_getElem? hy) hyi hy0, hyF⟩
  have hne : ∀ k ∈ Es, k.2.2 ≠ [] := by
    intro k hk
    obtain ⟨-, dd, hoc⟩ := hEW.1 k.1 k.2.1 k.2.2 hk
    exact isRoot_ne_nil hoc.root2
  obtain ⟨m0, hm0, hm0π⟩ := hcmp x hx π hπ hf
  obtain ⟨x', -, n', -, hinn', hR, -⟩ := hmo m0 hm0
  rw [hm0π] at hinn' hR
  have hnn : n' = n := innermost_unique hinn' hn
  subst hnn
  obtain ⟨mm, hmm, hbm, hem, h0m, hπm⟩ := hGM.met m0 hm0
  rw [hm0π] at hπm
  rw [hR] at hbm h0m
  have hNeed : (Place.path π).take n' = [] ∨ Need ((Place.path π).take n') := by
    by_cases hR0 : (Place.path π).take n' = []
    · exact Or.inl hR0
    · right
      obtain ⟨i, hi, hiR⟩ : ∃ y ∈ met, PathRep heap y.1.val m0.1 := by
        obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm0
        have hjm' : j < met.length := by rw [hm.length_eq]; exact hj
        have := List.Forall₂.get hm hjm' hj
        simp only [List.get_eq_getElem] at this
        rw [hjm] at this
        exact ⟨_, List.getElem_mem hjm', this.1⟩
      rw [hR] at hiR
      have hi0 : i.1 ≠ 0#usize := fun e => hR0 ((root_zero_iff hw hiR).mp e)
      exact ⟨i.1, hpre.subset ((hnd.2 i.1).mpr ⟨hi0, i.2, hi⟩), hiR⟩
  obtain ⟨es, m, hwk, hml, hbml, heml, h0ml⟩ :=
    spells_walk Need hmade hclosed hne huniq h0 hs hNeed
  have hmm' : m = mm := by
    by_cases hR0 : (Place.path π).take n' = []
    · rw [h0ml hR0, h0m hR0]
    · exact huniq m mm hml hmm heml hem (by rw [hbml, hbm]) (by rw [hbml]; exact hR0)
  subst hmm'
  exact ⟨es, m, hwk, hπm, hbml, heml, h0ml⟩

end Lemma.Link.QueryClose
