module
public import Proofs.Query.HostSpaceGraph

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size
open Lemma.Machine (maxOf le_maxOf)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {g : GraphAbi} {s : InferenceLayout}

open RoomUnit Meas QueryHnf Hnf

/-- The same planner vectors are used for strict evaluation and unit discovery. -/
structure InferenceVectors (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop where
  copyWord : s.word.val = s.copies.sizes.word
  dimensions : ∃ stride : Usize, stride.val = s.copies.sizes.dimension ∧
    QueryVector (Usize × I64) host m live stride
  keys : ∃ stride : Usize, stride.val = s.copies.sizes.key ∧
    QueryVector ir.syntax.KeyPart host m live stride
  binders : ∃ stride : Usize, stride.val = s.copies.sizes.binder ∧
    QueryVector ir.syntax.Ty host m live stride
  rows : QueryVector (alloc.vec.Vec (Usize × plan.measures.Wide)) host m live s.row
  names : QueryVector (Usize × plan.typing.Scope) host m live s.resolution
  terms : QueryVector (Usize × plan.measures.Wide) host m live s.term
  ranking : QueryVector plan.ranking.Item host m live s.rankingItem

theorem InferenceVectors.observed (p : InferenceVectors host m live s)
    (width : m.bits = Usize.numBits) (words : QueryVector Usize host m live s.word)
    (limbs : FreshHost U32 host m live 4#usize)
    (pairs : FreshHost (Usize × Usize) host m live s.rankPair) :
    ObservedHost host m live s := by
  obtain ⟨d,hd,dims⟩ := p.dimensions
  obtain ⟨k,hk,keys⟩ := p.keys
  obtain ⟨t,ht,tys⟩ := p.binders
  have copies : BinderHost host m live s.copies :=
    ⟨⟨s.word,p.copyWord,words.fresh⟩,⟨d,hd,dims.fresh⟩,⟨k,hk,keys.fresh⟩,⟨t,ht,tys.fresh⟩⟩
  exact ⟨⟨width,words.fresh,copies,limbs,p.rows.fresh,pairs⟩,
    fun q here => p.names.batch here q q.val.length,
    fun q here => p.terms.batch here q q.val.length,
    fun q here => words.batch here q q.val.length,
    fun q here => p.ranking.batch here q q.val.length⟩

/-- Only the measured strides of the borrowed planner layout matter to
    this call. The evaluator supplies the word, header and limb vectors. -/
structure MeasureVectors (b : DependencyMachine host m live) (g : GraphAbi)
    (s : InferenceLayout) : Prop extends InferenceVectors host m live s where
  word : s.word = b.strict.word
  pair : s.rankPair = g.pair
  row : s.row = b.strict.header
  words : QueryVector Usize host m live b.strict.word
  headers : QueryVector (alloc.vec.Vec query.hnf.Integer) host m live b.strict.header
  coefficients : ∃ stride : Usize, stride.val ≤ 48 ∧ QueryVector query.hnf.Integer host m live stride
  pivots : ∃ stride : Usize, stride.val ≤ 48 ∧ QueryVector query.hnf.Pivot host m live stride

theorem MeasureVectors.observed (p : MeasureVectors b g s) (h : GraphVectors b g) :
    ObservedHost host m live s := by
  exact p.toInferenceVectors.observed b.width (p.word.symm ▸ p.words)
    b.strict.magnitudes.fresh (p.pair.symm ▸ h.stack.fresh)

theorem DependencyMachine.columns (b : DependencyMachine host m live) :
    ColumnHost host m live b.strict.word measureLimit := by
  refine ⟨b.width,b.strict.merge.ids,?_,
    measure_vector_room b.width le_rfl (b.strict.merge.wordSize.trans (by decide))⟩
  have fit := measure_vector_room (count := measureLimit) (stride := 48) b.width le_rfl le_rfl
  have lim : Usize.max = 2 ^ m.bits - 1 := by simp [b.width,Usize.max,Usize.numBits]
  have sizes : m.bits = 32 ∨ m.bits = 64 := by
    rw [b.width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  rcases sizes with eq | eq <;> rw [eq] at fit lim <;> omega

end Lemma.Ir.Execution
