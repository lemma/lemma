module

public import Proofs.Query.JunctionOutput
public import Proofs.Query.JunctionScan

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (from_halt)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem junction_results_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    {reps : Slice eval.query.table.Rep} {sc : List Place} {R : Place → ARec}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val (sc.map fun ρ => (R ρ).rep))
    {w : Late.World} (he : ∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ))
    {g : eval.query.astep.Gathered} {A : ARep} {rs : List Place} {any : Bool}
    {m : Usize} {b : Bool} (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = m.val)
    (hl : sc.length ≤ πs.length) (room : rs.length + πs.length + 2 ≤ Usize.max)
    (hg : GatheredRep nodes heap g A rs any) {T : Outcome → Prop} (hA : Exact (Clo T) A)
    (cells : heap.cells.val.length + 3 ≤ Usize.max)
    (sz : A.size + 2 ≤ Usize.max) :
    eval.query.astep.lists.junction_results directBool directIds directJPlace heap ps reps m b g ()
      ⦃ r => r.1 = .Ok () ∧ Grew nodes heap r.2.1 (πs.length + 1) ∧
        ∃ C, GatheredRep nodes r.2.1 r.2.2.1 C (readsAdd rs (πs.take m.val)) r.2.2.1.any ∧
        Exact (Clo (Union T (JRust w b R sc πs.length))) C ∧ C.size ≤ A.size ∧
        (r.2.2.1.any = true ↔ any = true ∨ ∃ o, JRust w b R sc πs.length o) ⦄ := by
  have bound : m.val ≤ sc.length := by
    have := junctionReads_le (b := b) (sc.map fun ρ => (R ρ).rep)
    rwa [hm,List.length_map] at this
  unfold eval.query.astep.lists.junction_results eval.query.astep.lists.junction_results_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.astep.Gathered × Unit × Usize × Bool × Bool × Bool × Bool × Bool =>
       m.val - x.2.2.1.val)
    (inv := fun ⟨g',_,k,h,e,v,f,t⟩ =>
      k.val ≤ m.val ∧ GatheredRep nodes heap g' A (readsAdd rs (πs.take k.val)) any ∧
      JunctionFlags w b R sc πs.length m.val k.val h e v f t)
  · rintro ⟨g',⟨⟩,k,h,e,v,f,t⟩ ⟨le,rep,flags⟩
    dsimp only at le rep flags ⊢
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · obtain ⟨g1,k1,h1,e1,v1,f1,t1,call,inc,rep1,flags1⟩ :=
        junction_scan_step hn hw hp hr he lt bound hl room rep flags directBool
      rw [call,spec_ok]
      exact ⟨⟨by dsimp only; omega,rep1,flags1⟩,by dsimp only; omega⟩
    · have hkm : k = m := by scalar_tac
      subst k
      obtain ⟨h1,g1,C,call,grow,rep1,x,s,a⟩ :=
        junction_done hw rep hA cells sz flags hl hm ps reps
      rw [call,spec_ok]
      exact ⟨rfl,grow,C,rep1,x,s,a⟩
  · have length : (Slice.len ps).val = πs.length := (Slice.len_val ps).trans hp.length_eq
    refine ⟨Nat.zero_le _,?_,?_⟩
    · simpa [readsAdd] using hg
    · have eq : decide (m = Slice.len ps) = decide (m.val = πs.length) := by
        rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,← length]
        constructor <;> intro hx <;> scalar_tac
      rw [eq]
      exact JunctionFlags.start _ _ _ _ _ _

end Lemma.Link.QueryLists
