module
public import Proofs.Query.RustWorldGlobalSizes
public import Proofs.Query.RustWorldGlobalReq
public import Proofs.Steps.GivenSizeNodes

/-! Part C9d of goal 5: the target of the global reads of `world.rs` (`global_reads_of`,
`global_walk`, `global_children`, `global_steps`): what a `Globals` of the Rust stands for
(`GlobalsHold`), and the global reads of a member in the world of the model (`GlobalRead`, the
places of `OpenRead` but its premises on the frame). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## The global reads of a member in the world (`GlobalRead`, in `RustWorldGlobalMemo`) -/

/-- **`OpenRead` is `GlobalRead` at an open `given`.** -/
theorem openRead_iff_global (w : World) (Φ : Frame) (l : Nat) (fb : Option Expr) (ρ : Place) :
    OpenRead w ⟨Φ, .given l fb⟩ ρ ↔
      OpenGiven w ⟨Φ, .given l fb⟩ ∧ GlobalRead w Φ.instance.definition l ρ := by
  constructor
  · rintro ⟨Φ', l', fb', D, m, rv, f, rs, he, ha, hD, hm, hs, hsh, hf, hu, hρ⟩
    simp only [Place.mk.injEq, Expr.given.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨⟨Φ, l, fb, D, m, rfl, ha, hD, hm, hs⟩, D, m, rv, f, rs, hD, hm, hsh, hf, hu, hρ⟩
  · rintro ⟨⟨Φ', l', fb', D, m, he, ha, hD, hm, hs⟩, D', m', rv, f, rs, hD', hm', hsh, hf, hu, hρ⟩
    simp only [Place.mk.injEq, Expr.given.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact ⟨Φ, l, fb, D, m, rv, f, rs, rfl, ha, hD, hm, hs, hsh, hf, hu, hρ⟩

/-! ## The target of `global_reads_of` (`GlobalsHold`, `GlobalsRep` in `RustWorldGlobalMemo`) -/

variable {w : World}

/-- What the global walk of the member `l` of `d` demands: the places on the walk for the key of a
unit that a value of its shape names (`WalkDem` along `ToUnit`). The walks of `class_root` to the
roots it meets are among them (`toRoot_demands`). -/
def GlobalDem (w : World) (d l : Nat) (σ : Place) : Prop :=
  ∃ f, NamedUnit w d l f ∧ WalkDem w (ToUnit f.1) σ

/-- A unit named by the shape of an open `given` is one that it reads. -/
theorem unitKey_of_named {c : Place} {f : Key × Nat × Nat × Int} {Φ : Frame} {l : Nat}
    {fb : Option Expr} (he : c = ⟨Φ, .given l fb⟩) (hg : OpenGiven w c)
    (hf : NamedUnit w Φ.instance.definition l f) : UnitKey w c f := by
  obtain ⟨Φ', l', fb', D, m, he', ha, hD, hm, hs⟩ := hg
  rw [he] at he'
  simp only [Place.mk.injEq, Expr.given.injEq] at he'
  obtain ⟨rfl, rfl, rfl⟩ := he'
  obtain ⟨D', m', rv, hD', hm', hsh, hn⟩ := hf
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  exact ⟨Φ, l, fb, D, m, rv, he, ha, hD, hm, hsh, hn, Or.inr hs⟩

/-- **What the global walk of an open `given` demands, the `given` demands.** -/
theorem demands_of_globalDem {c σ : Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (he : c = ⟨Φ, .given l fb⟩) (hg : OpenGiven w c)
    (h : GlobalDem w Φ.instance.definition l σ) : Demands w c σ :=
  let ⟨_, hf, hw⟩ := h
  .unit (unitKey_of_named he hg hf) hw

/-- **The walk of `class_root` to a root that the global walk meets is demanded by the walk.** -/
theorem globalDem_toRoot {d l : Nat} {T : List Key} {R : Key} {σ : Place}
    (h : GlobalRootAt w d l T R) (hw : WalkDem w (ToRoot R) σ) : GlobalDem w d l σ := by
  obtain ⟨f, κ, i, rs, n, hf, -, -, -, hu, -, rfl⟩ := h
  exact ⟨f, hf, walkDem_mono (fun _ hk => toUnit_of_toRoot hu hk) hw⟩

/-- **A root that the global walk of the `given` of the canonical place of a place asked for meets
is a step of the run** (`Run.global`). -/
theorem run_global {Ask : List Key → Place → Prop} {T : List Key} {ρ c : Place} {Φ : Frame}
    {l : Nat} {fb : Option Expr} {R : Key} (hT : Demand.Run w Ask T) (hρ : Ask T ρ) (hd : Done w T ρ c)
    (he : c = ⟨Φ, .given l fb⟩) (hg : OpenGiven w c)
    (h : GlobalRootAt w Φ.instance.definition l T R) : Demand.Run w Ask (ins w T R) := by
  obtain ⟨f, κ, i, rs, n, hf, hi, hs, hn, hu, hfx, rfl⟩ := h
  exact Demand.Run.global hT hρ hd (unitKey_of_named he hg hf) hi hs hn hu hfx

/-- **The Lean target of `World::global_reads_of`**: from a world of the model whose roots met `T`
are of `G`, at the member `l` of the definition `d` of the program, with room `F` of the size of the
world, when `G` takes in every root that the global walk of the member meets (`GlobalRootAt`): an
`Ok` is a `Globals` that stands for exactly the global reads of the member (`GlobalRead`), and an
`Err` names a place that the global walk demands (`GlobalDem`), not finished. The keys of the
edges of an `Ok` are `EdgesWf` (of the walk, no empty path; C10a's facts (a), (b)) and go to first roots under the
roots met after the call (`EdgesFirstMet`, C10a's `EdgesFirst`). The roots met grow
within `G` (`GrowPost`): `canonical_child` calls `class_root` (c9_split.md, C9d run 7, the
finding on `GlobalReadsOfSpec`). -/
def GlobalReadsOfSpec (nodes : List ir.program.Node) (w : World) (wid : Bool) (F : Nat → Nat)
    (G : List Key → Prop) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (d l : Usize) (D : Definition) (m : MemberDecl),
    WCtx nodes W.ctx w → WHeap nodes W.ctx heap w → WfHeap nodes heap → CellsSmall heap →
    WorldRep nodes heap W w wid ps T → G T → RequestRep heap W.ctx.request w.ctx.req →
    w.ctx.prog.definitions[d.val]? = some D → D.member l.val = some m →
    (∀ T' R, G T' → GlobalRootAt w d.val l.val T' R → G (ins w T' R)) →
    F (wq W heap ps T) + 2 ≤ Usize.max →
    eval.query.world.World.global_reads_of W heap d l ⦃ q =>
      GrowPost nodes w wid G T F W heap ps
        (fun heap' ps' T' (G' : eval.query.world.Globals) => ∃ P E, GlobalsRep heap' G' P E ∧
          EdgesWf w E ∧ PlacesWf w ps' T' P E ∧ EdgesFirstMet w T' E ∧
          ∀ ρ, GlobalRead w d.val l.val ρ ↔ GlobalsHold ps' P E ρ)
        (GlobalDem w d.val l.val) q ⦄

/-! ## The units a value of a shape names -/

/-- **A site has no position `0`** (`Site.row` is at a position of at least 1). -/
theorem site_no_zero {P : Program} {ev : Evidence} {q : Key} {d : Nat} (h : Site P ev q d) :
    Segment.position 0 ∉ q := by
  induction h with
  | root => simp
  | app _ _ ih => simpa using ih
  | row _ _ _ _ _ hj ih =>
    simp only [List.mem_append, List.mem_cons, Segment.position.injEq, List.not_mem_nil,
      or_false, not_or]
    refine ⟨ih, by simp, by omega⟩

/-- **A unit that a value of a shape names is at a site of a definition with its size.** -/
theorem shape_names_site {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal}
    (h : Shape c d l T rv) {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    ∃ dd e, c.evidence.site f.1 = some dd ∧
      (c.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e := by
  induction h generalizing f with
  | amount _ _ hu _ =>
    cases hf with
    | amount hf =>
      obtain ⟨dd, e, hs, he, -⟩ := hu f hf
      exact ⟨dd, e, hs, he⟩
  | range _ _ iha ihb =>
    cases hf with
    | rangeLo h => exact iha h
    | rangeHi h => exact ihb h
  | list _ _ ih =>
    cases hf with
    | item hx h => exact ih _ hx h
  | _ => cases hf

/-- **The key of a unit that a value of a shape names has no position `0`** (the premise `hz` of
`unit_reads_of_spec`). -/
theorem shape_names_no_zero {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal}
    (h : Shape c d l T rv) {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    Segment.position 0 ∉ f.1 := by
  obtain ⟨dd, -, hs, -⟩ := shape_names_site h hf
  exact site_no_zero ((Ctx.sitesRight c f.1 dd).mp hs)

/-- **The program has the `sizeOf` node of a unit that a value of a shape names** (the premise
`hex` of `unit_reads_of_spec`): the unit has a size in the definition of its site
(`shape_names_site`), and `ProgramRep` has the `sizeOf` node of every unit of a table
(`sizeNodes_of_program`). -/
theorem shape_names_sizeNode {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World}
    (hc : WCtx nodes ctx w) {d l : Nat} {T : Ty} {rv : ReqVal} (h : Shape w.ctx d l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    ∃ i, ExprRep nodes i (.sizeOf f.2.1 f.2.2.1) := by
  obtain ⟨dd, e, -, hsz⟩ := shape_names_site h hf
  obtain ⟨D, hD, hs⟩ := Option.bind_eq_some_iff.mp hsz
  obtain ⟨i, mU, uU, hi, hm, hu⟩ :=
    sizeNodes_of_program (c := w.ctx) hc.agree.prog dd D f.2.1 f.2.2.1 e hD hs
  exact ⟨i, hc.nodes ▸ .sizeOf hi hm hu⟩

end Lemma.Link.QueryWorld
