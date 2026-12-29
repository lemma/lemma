module
public import Proofs.Query.RustRecord
public import Proofs.QueryLateAbs

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.QueryTable

/-- A reference keeps its own outcomes and dependency edges. Only the elements
and the families which supply them come from the producer. -/
def fromProducer (reference producer : ARec) : ARec :=
  { reference with elems := producer.elems, families := producer.families }

/-- Sharing the elements across a forwarding read preserves the exact abstract
record, including coverage of forced ready elements and reachability of families. -/
theorem fromProducer_rep {w : Late.World} {π ρ : Place} {reference producer : ARec}
    (own : Late.ARec.Rep w π reference) (source : Late.ARec.Rep w ρ producer)
    (read : Late.MayReadOwn w π ρ)
    (forward : ∀ t, Late.ElemFrom w π t ↔ Late.ElemFrom w ρ t) :
    Late.ARec.Rep w π (fromProducer reference producer) where
  top := own.top
  single := own.single
  plain := own.plain
  lists := own.lists
  listsLike := own.listsLike
  topLists := own.topLists
  insts := own.insts
  other := own.other
  otherKind := own.otherKind
  elems t := (forward t).trans (source.elems t)
  families := source.families
  reads := own.reads
  global := own.global
  readsOwn := own.readsOwn
  readyCovered wide x h := source.readyCovered wide x ((forward _).mp h)
  familiesRead wide σ h := (Relation.ReflTransGen.single read).trans (source.familiesRead wide σ h)

/-- The producer may have different reads, ways and global dependencies.
None of these enters the reconstructed reference or its size charge. -/
theorem fromProducer_record {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ps : List Place} {ws : eval.query.ways.Ways} {r p : eval.query.table.Record}
    {a b : ARec} (hr : RecordRep nodes heap ps ws r a)
    (hp : RecordRep nodes heap ps ws p b) :
    let out := { r with elems := p.elems, families := p.families }
    RecordRep nodes heap ps ws out (fromProducer a b) ∧
    recSize out (fromProducer a b) ≤ recSize r a + recSize p b := by
  refine ⟨⟨hr.1, hp.2.1, hp.2.2.1, hr.2.2.2⟩, ?_⟩
  simp only [recSize, fromProducer, ARec.size]
  omega

/-- A name with one local read and the same fixed list outcomes as its source
can share the source's families and elements, including pending thunks. -/
theorem name_fromProducer {w : Late.World} {Φ : Frame} {l : Nat} {ρ : Place}
    {a b : ARec} {f g : Bool} {p q : AParts}
    (wide : ¬ w.cut) (own : Late.ARec.Rep w ⟨Φ, .name l⟩ a) (source : Late.ARec.Rep w ρ b)
    (reads : ∀ σ, σ ∈ a.reads ↔ σ = ρ) (localOnly : a.global = false)
    (left : a.rep = .plain f p) (right : b.rep = .plain g q)
    (same : p.lists = q.lists) :
    Late.ARec.Rep w ⟨Φ, .name l⟩ (fromProducer a b) := by
  have one : ∀ σ, Late.MayRead' w ⟨Φ, .name l⟩ σ ↔ σ = ρ := by
    intro σ
    rw [own.reads, reads σ, localOnly]
    simp
  apply fromProducer_rep own source (own.readsOwn ρ ((reads ρ).mpr rfl))
  intro t
  constructor
  · intro h
    cases h with
    | list h hv ht _ =>
      have mem := (own.lists _ ⟨_,hv⟩).mp h
      rw [left, Late.ARep.Lists, same] at mem
      exact .list ((source.lists _ ⟨_,hv⟩).mpr (by rw [right, Late.ARep.Lists]; exact mem)) hv ht (fun h => (wide h).elim)
    | pass hr _ ht => exact (one _).mp hr ▸ ht
    | picked hx => cases hx
    | latePicked hc => exact (wide hc).elim
  · exact .pass ((one ρ).mpr rfl) (by trivial)

/-- The physical guard compares the single list id. It does not compare
outcome flags, allocations, or the identities of the surrounding frames. -/
theorem name_fromProducer_id {w : Late.World} {Φ : Frame} {l : Nat} {ρ : Place}
    {a b : ARec} {f g : Bool} {p q : eval.query.table.Parts}
    {nodes : List ir.program.Node} {heap : eval.heap.Heap} {id : Usize}
    (wide : ¬ w.cut) (own : Late.ARec.Rep w ⟨Φ, .name l⟩ a) (source : Late.ARec.Rep w ρ b)
    (reads : ∀ σ, σ ∈ a.reads ↔ σ = ρ) (localOnly : a.global = false)
    (left : RepRep nodes heap (.Plain f p) a.rep)
    (right : RepRep nodes heap (.Plain g q) b.rep)
    (hp : p.lists.items.val = [id]) (hq : q.lists.items.val = [id]) :
    Late.ARec.Rep w ⟨Φ, .name l⟩ (fromProducer a b) := by
  obtain ⟨P, leftEq, ⟨ids, hi, values⟩, -⟩ := repRep_plain left
  obtain ⟨Q, rightEq, ⟨js, hj, targets⟩, -⟩ := repRep_plain right
  apply name_fromProducer wide own source reads localOnly leftEq rightEq
  rw [← hi.1, hp, List.map_cons, List.map_nil] at values
  rw [← hj.1, hq, List.map_cons, List.map_nil] at targets
  generalize P.lists = xs at values ⊢
  generalize Q.lists = ys at targets ⊢
  cases values with
  | cons hv tail =>
    cases tail
    cases targets with
    | cons ht rest =>
      cases rest
      rw [valueRep_fun' _ _ _ hv ht]

end Lemma.Link.QueryTable
