module
public import Proofs.Query.RustCloseVisitLoop
public import Proofs.Query.RustCloseMet
public import Proofs.Query.RustCloseGiven
public import Proofs.Query.RustCloseEnsure

/-! Part C10a of goal 5, run 5: **`Machine::visit` of a place met that reads no global reads.**

The place `π` of the id `c`, met in the node `node` and finished, has its record (`record_finL`),
its `given` added when no argument binds it (`visit_given_specL`, its premise `hz` from
`met_noZero`), and each of its reads followed and routed (`visit_loop_specL`). Its reads are asked
for (`hreads`) and below the root of `node` (`read_below`). When `π` reads no global reads
(`¬ OpenGiven w π`) the branch of the global reads is not taken, and every read of `π`
(`MayRead'`) is one of its record, so each that follows is routed (`RoutedR`).

The places met satisfy the premises of this theorem (`GoodP`, `NoZ`, `Region`, the root of the node
its innermost root and a prefix of its path): `canon_facts` and `asked_noZ` of `RustCloseMet`. The
branch of the global reads (`World::global_reads`, `Machine::globals`) is not composed here. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Ir.Ren
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool} {G : List Key → Prop}

theorem f2_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {x : α} (hx : x ∈ l) : ∃ y ∈ l', R x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, r⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

theorem f2_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {y : β} (hy : y ∈ l') : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, r⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, r⟩

end Lemma.Link.QueryClose
