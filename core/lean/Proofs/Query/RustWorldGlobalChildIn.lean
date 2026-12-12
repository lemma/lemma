module
public import Proofs.Query.RustWorldGlobalMembers
public import Proofs.Query.RustWorldGlobalSteps
public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.QueryDemandRegionDem

/-! Part C9d of goal 5: the children of `global_children` are what `global_steps` asks of them
(`ChildIn`): an instance that `AInstanceAt` reaches one part below the parent, at a site, on the
way to a unit that a value of the shape of the member names, reading ids decided in `canon`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.RoomUnit Lemma.Ir.Hnf

/-- A key that matches `q`, with an application after both. -/
theorem matches_app {a q : Key} (h : Key.Matches a q) (n : Nat) :
    Key.Matches (a ++ [.application n]) (q ++ [.application n]) :=
  List.rel_append h (.cons (by simp [Segment.Matches]) .nil)

/-- The position of a row matches a position of at least 1. -/
theorem position_matches (j : Nat) : ∃ j', Segment.Matches (.position j) (.position j') ∧ 1 ≤ j' := by
  rcases j with _ | j
  · exact ⟨1, ⟨1, rfl, le_refl _⟩, le_refl _⟩
  · exact ⟨j + 1, rfl, by omega⟩

/-- The ids a state reads, all finished, are decided in `canon` (`WorldRep.finCanon`). -/
theorem decided_of_readsFin {W : eval.query.world.World}
    (hfc : ∀ i : Nat, W.finished.val[i]? = some true → ∃ j : Usize, W.canon.val[i]? = some (some j))
    {ps : List Place} {y : eval.query.table.IdSet} (hro : ReadsOk ps y) (hf : ReadsFin W y) :
    ∃ xs, IdSetRep y xs ∧ ∀ x ∈ xs, ∃ j : Usize, W.canon.val[x]? = some (some j) := by
  obtain ⟨xs, hxs, -⟩ := hro
  exact ⟨xs, hxs, fun x hx => hfc x (hf x (by rw [idsOf_eq hxs]; exact hx))⟩

/-- **A child of `global_children` is what `global_steps` asks of it** (`ChildIn`), when its parent
`I` is reached by `AInstanceAt` at a sited key, `leads` are the marks of `leads_to_units` for the
units of the member `l` of `d` (`named_of_lead`), and the child reads finished places of a world
whose finished places are decided. -/
theorem childIn_of_gchild {A : Annotations} {L : Limits} {nodes : List ir.program.Node}
    {w : World} (E : Demand.Env w A L) {d l : Nat}
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ []) {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    {I : Instance} {rs0 : List Place} (hpar : AInstanceAt w I.path I rs0) (hsit : Sited w I.path)
    {D : Definition} (hD : w.ctx.prog.definitions[I.definition]? = some D)
    {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    (hfc : ∀ i : Nat, W.finished.val[i]? = some true → ∃ j : Usize, W.canon.val[i]? = some (some j))
    {atSite : Bool} {y : eval.query.world.Reached} (hy : GChild nodes w leads atSite D I heap ps y)
    (hro : ReadsOk ps y.reads) (hf : ReadsFin W y.reads) :
    ChildIn nodes w d l I.path heap W y := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨q0, dd, hm0, hs0⟩ := hsit
  have hMS := (region_inst (aInst_region E hpar ⟨q0, dd, hm0, hs0⟩).1).1
  have hdd : dd = I.definition := hMS q0 hm0 dd hs0
  subst hdd
  have hS0 := (hsr q0 _).mp hs0
  obtain ⟨xs, hxs, hdec⟩ := decided_of_readsFin hfc hro hf
  rcases hy with ⟨J, n, hJ, ⟨la, f, args, happ, hlf⟩, ⟨l', e, happ', hmo, hp⟩, -⟩ |
    ⟨mm, ⟨mi, -, hmi, hgo⟩, J, hJ, ⟨D', m, t, hD', hm, hrr, hel, hfo, j, hp, -⟩, -⟩
  · rw [happ] at happ'
    simp only [Option.some.injEq, Prod.mk.injEq] at happ'
    obtain ⟨rfl, rfl⟩ := happ'
    have hq : w.ctx.evidence.site (q0 ++ [.application n]) = some f :=
      (hsr _ _).mpr (.app hS0 ⟨la, happ⟩)
    have hmJ : Key.Matches J.path (q0 ++ [.application n]) := by
      rw [hp]; exact matches_app hm0 n
    refine ⟨J, rs0 ++ [⟨I.frameOf la, .apply f n args⟩], xs, hJ, ?_, ⟨_, f, hmJ, hq⟩,
      .inl ⟨n, hp⟩, named_of_lead hok hall hu hne hleads hlf hmJ hq, hxs, hdec⟩
    rw [hp]
    exact .app hpar happ hmo hp
  · rw [hD] at hD'
    cases hD'
    have hmm := member_of_memGo hmi hgo
    rw [hm] at hmm
    cases hmm
    obtain ⟨-, ⟨fr, hty, hlf, hgv⟩, -⟩ := hgo
    obtain ⟨j', hjm, hj1⟩ := position_matches j
    have hq : w.ctx.evidence.site (q0 ++ [.label mm.label, .position j']) = some fr :=
      (hsr _ _).mpr (.row hS0 hD hm hgv hty hj1)
    have hp' : J.path = I.path ++ [.label mm.label, .position j] := by rw [hp]; simp
    have hmJ : Key.Matches J.path (q0 ++ [.label mm.label, .position j']) := by
      rw [hp']
      exact List.rel_append hm0 (.cons rfl (.cons hjm .nil))
    refine ⟨J, rs0 ++ [⟨I.frame mm.label, mm.expr⟩] ++ t.reads, xs, hJ, ?_, ⟨_, fr, hmJ, hq⟩,
      .inr ⟨mm.label, j, hp'⟩, named_of_lead hok hall hu hne hleads hlf hmJ hq, hxs, hdec⟩
    rw [hp']
    exact .row hpar hD hm hrr hel hfo hp'

end Lemma.Link.QueryWorld
