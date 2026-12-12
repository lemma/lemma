module

public import Proofs.Query.RustAStepCount
public import Proofs.Query.RustSearchTreeMono

/-! sl-run-10, decision B, item 3: **the nodes of the search of one run, in the world**.

`asTree w π` is the full tree of branching `asWitMax` and height `asDem`: exponential in the places
`π` demands whatever the tree. A run of the search at `π` visits the nodes of its real tree
(`LoopEnv.T = tsize`, sl-run-7). `asT w π m` is the most nodes the real tree of a run at `π` in the
mode `m` may have: over every set of distinct places `π` demands (`gs`) with exact records (`R`) whose
parts hold each value once (`RunGiven`, what the reps of the Rust give). It depends on the world
only.

- `tsize_le_asTree`: the real tree is within the full one, so `asT ≤ asTree` (`asT_le_asTree`).
- `searchEnv_T_le_asT`, `foldEnv_T_le_asT`: the tree a run searches is within `asT`.
- With `tsize_kindOf_mono`, the tree over the places given is within the tree over every place
  `π` demands, for the same records (`tsize_le_all`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.Demand Lemma.Link.QuerySearch

/-- **The places and records given to a run at `π`**: distinct places that `π` demands, exact
records whose parts hold each value once. -/
def RunGiven (w : World) (π : Place) (R : Place → ARec) (gs : List Place) : Prop :=
  gs.Nodup ∧ (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) ∧ (∀ ρ ∈ gs, Demands w π ρ) ∧
    ∀ ρ ∈ gs, (R ρ).rep.parts.lists.Nodup ∧ (R ρ).rep.parts.insts.Nodup ∧
      (R ρ).rep.parts.other.Nodup

/-- The sizes of the real trees of the runs at `π` in the mode `m`. -/
def runTrees (w : World) (π : Place) (m : Mode) : Set Nat :=
  {n | ∃ (R : Place → ARec) (gs : List Place), RunGiven w π R gs ∧
    n = tsize (SK w.ctx R gs m π) [] gs.length}

/-- **The most nodes of the real tree of a run of the search at `π`** in the mode `m`. -/
noncomputable def asT (w : World) (π : Place) (m : Mode) : Nat := sSup (runTrees w π m)

/-- **The real tree of a run is within the full tree of the counts.** -/
theorem tsize_le_asTree {w : World} {π : Place} {m : Mode} {R : Place → ARec} {gs : List Place}
    (hfin : {ρ | Demands w π ρ}.Finite) (h : RunGiven w π R gs) :
    tsize (SK w.ctx R gs m π) [] gs.length ≤ asTree w π := by
  obtain ⟨hnd, hA, hd, hpn⟩ := h
  have hB : tsize (SK w.ctx R gs m π) [] gs.length ≤ treeSize (asWitMax w π) gs.length :=
    tsize_le_treeSize gs.length [] fun fs q ws _ hk => by
      obtain ⟨-, hq, rfl, -⟩ := kindOf_branch (by simpa using hk)
      exact (witnesses_le_asWit (hA q hq) (hpn q hq) w.ctx m).trans (asWit_le_max hfin (hd q hq))
  exact hB.trans (treeSize_mono_D _ (gs_le_asDem hfin hnd hd))

theorem runTrees_bdd {w : World} {π : Place} (m : Mode) (hfin : {ρ | Demands w π ρ}.Finite) :
    BddAbove (runTrees w π m) :=
  ⟨asTree w π, fun _ ⟨_, _, h, hn⟩ => hn ▸ tsize_le_asTree hfin h⟩

/-- **`asT` is within `asTree`.** -/
theorem asT_le_asTree {w : World} {π : Place} (m : Mode) (hfin : {ρ | Demands w π ρ}.Finite) :
    asT w π m ≤ asTree w π :=
  csSup_le' fun _ ⟨_, _, h, hn⟩ => hn ▸ tsize_le_asTree hfin h

/-- **The real tree of a run is within `asT`.** -/
theorem tsize_le_asT {w : World} {π : Place} {m : Mode} {R : Place → ARec} {gs : List Place}
    (hfin : {ρ | Demands w π ρ}.Finite) (h : RunGiven w π R gs) :
    tsize (SK w.ctx R gs m π) [] gs.length ≤ asT w π m :=
  le_csSup (runTrees_bdd m hfin) ⟨R, gs, h, rfl⟩

/-- The places and records that the Rust gives to a run are `RunGiven`. -/
theorem runGiven_of {nodes : List ir.program.Node} {heap : eval.heap.Heap} {w : World} {π : Place}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (hw : WfHeap nodes heap) (hrr : ReadRepsRep nodes heap rr gs R)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hd : ∀ ρ ∈ gs, Demands w π ρ) : RunGiven w π R gs :=
  ⟨hrr.1.2.1, hA, hd, fun ρ hρ => by
    obtain ⟨r, hr⟩ := repRep_of_mem hrr hρ
    exact repRep_parts_nodup hw hr⟩

/-- **The tree of the search of a rule at `π` is within `asT`**, whatever the heap. -/
theorem searchEnv_T_le_asT {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {w : World} {π : Place}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {Ob : List RoomLedger.SObj} (Cr Cost : Nat)
    (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) :
    (searchEnv ctx heap w R gs π Cr Cost Ob).T ≤ asT w π (modeOf π.expr) :=
  tsize_le_asT hfin (runGiven_of hw hrr hA hd)

/-- **The tree of the search of a fold at `π` is within `asT` in the mode `values`.** -/
theorem foldEnv_T_le_asT {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {w : World} {π : Place}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec} (πs : List Place)
    (Cost : Nat) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) :
    (foldEnv ctx heap w R gs π πs Cost).T ≤ asT w π .values :=
  tsize_le_asT hfin (runGiven_of hw hrr hA hd)

/-- **The tree over the places given is within the tree over all the places `π` demands**, for the
same records (`tsize_kindOf_mono`): to bound `asT`, it is enough to bound the trees over every
place `π` demands. -/
theorem tsize_le_all {w : World} {π : Place} {m : Mode} {R : Place → ARec} {gs all : List Place}
    (hsub : ∀ ρ ∈ gs, ρ ∈ all) (hlen : gs.length ≤ all.length) :
    tsize (SK w.ctx R gs m π) [] gs.length ≤ tsize (SK w.ctx R all m π) [] all.length :=
  tsize_kindOf_mono hsub hlen []

end Lemma.Link.QueryAStep
