module

public import Proofs.Query.SizeAStepAt
public import Proofs.Query.WorldCompute
public import Mathlib.Data.Set.Card.Arithmetic

/-! What the records of made places hold is below caps that the world gives: the instances of a set of
outcomes are made (`MadeI`), a set that is no `Top` has at most one list, as long as the rules are followed
with, and the elements are those of made places (`Element`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.FrameHold
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure
open Lemma.Link.QueryLists Lemma.Ir.Record

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}

/-- What a world bounds: the places, the instances, and the rules (`RuleBounds`). A place that has no
violation `present` has one outcome. -/
structure Bounds (w₀ : World) (A : Annotations) (S : Start) (P I N W L C : Nat) : Prop
    extends RuleBounds w₀ A S N W L C where
  places : {π | MadeP w₀ A S π}.Finite ∧ {π | MadeP w₀ A S π}.ncard ≤ P
  insts : {i | MadeI w₀ A S i}.Finite ∧ {i | MadeI w₀ A S i}.ncard ≤ I
  pinned : ∀ {π o o'}, MadeP w₀ A S π → ¬ MayBePresent w₀ π → MayOut w₀ π o → MayOut w₀ π o' → o = o'

variable {P I N W L C : Nat}

/-! ## The elements -/

theorem listed_finite (B : Bounds w₀ A S P I N W L C) {π : Place} (h : MadeP w₀ A S π) :
    {t | Listed w₀ π t}.Finite ∧ {t | Listed w₀ π t}.ncard ≤ L := by
  by_cases hex : ∃ v ts, MayOut w₀ π (.val v) ∧ v.asList? = some ts ∧ ¬ MayBePresent w₀ π
  · obtain ⟨v, ts, hv, hts, hp⟩ := hex
    have hsub : {t | Listed w₀ π t} ⊆ (ts.toFinset : Set Thunk) := by
      rintro t ⟨-, v', ts', hv', hts', ht⟩
      cases B.pinned h hp hv hv'
      cases hts.symm.trans hts'
      simpa using ht
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (List.toFinset_card_le ts).trans ?_
    have := B.list (π := π) h (.inl ⟨hp, .inl ⟨v, rfl, hv⟩⟩)
    refine le_trans (le_of_eq ?_) this
    cases v <;> cases hts <;> simp [Outcome.listLen]
  · have : {t | Listed w₀ π t} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, v, ts, hv, hts, -⟩
      exact hex ⟨v, ts, hv, hts, hp⟩
    rw [this]
    simp

theorem element_finite (B : Bounds w₀ A S P I N W L C) :
    {t | Element w₀ A S t}.Finite ∧ {t | Element w₀ A S t}.ncard ≤ P + I + P * L := by
  have e : {t | Element w₀ A S t} = ((fun π : Place => Thunk.pending π.expr π.frame) ''
      {π | MadeP w₀ A S π} ∪ (fun i => Thunk.ready (.inst i)) '' {i | MadeI w₀ A S i}) ∪
      ⋃ π ∈ B.places.1.toFinset, {t | Listed w₀ π t} := by
    ext t
    simp only [Element, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_iUnion,
      Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro (⟨π, h, rfl⟩ | ⟨i, h, rfl⟩ | h)
      · exact .inl (.inl ⟨π, h, rfl⟩)
      · exact .inl (.inr ⟨i, h, rfl⟩)
      · exact .inr h
    · rintro ((⟨π, h, rfl⟩ | ⟨i, h, rfl⟩) | h)
      · exact .inl ⟨π, h, rfl⟩
      · exact .inr (.inl ⟨i, h, rfl⟩)
      · exact .inr (.inr h)
  have h1 := B.places.1.image fun π : Place => Thunk.pending π.expr π.frame
  have h2 := B.insts.1.image fun i => Thunk.ready (.inst i)
  have h3 : (⋃ π ∈ B.places.1.toFinset, {t | Listed w₀ π t}).Finite :=
    B.places.1.toFinset.finite_toSet.biUnion fun π hπ =>
      (listed_finite B (by simpa using hπ)).1
  have c3 : (⋃ π ∈ B.places.1.toFinset, {t | Listed w₀ π t}).ncard ≤ P * L := by
    refine (Finset.set_ncard_biUnion_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ L fun π hπ => (listed_finite B (by simpa using hπ)).2).trans ?_
    rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ B.places.1]
    exact Nat.mul_le_mul_right _ B.places.2
  rw [e]
  refine ⟨(h1.union h2).union h3, ?_⟩
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_union_le _ _).trans ?_) c3)
  exact Nat.add_le_add ((Set.ncard_image_le B.places.1).trans B.places.2)
    ((Set.ncard_image_le B.insts.1).trans B.insts.2)

/-- A place has at most as many elements as the world counts. -/
theorem Bounds.elements (B : Bounds w₀ A S P I N W L C) {π : Place} (hm : MadeP w₀ A S π) :
    (w₀.elements A S π).Finite ∧ (w₀.elements A S π).ncard ≤ w₀.elems A S := by
  have hf := (element_finite B).1
  have hs : ∀ σ, w₀.elements A S σ ⊆ {t | Element w₀ A S t} := fun _ _ h => h.2
  refine ⟨hf.subset (hs π), le_csSup ⟨P + I + P * L, ?_⟩ ⟨π, hm, rfl⟩⟩
  rintro n ⟨σ, -, rfl⟩
  exact (Set.ncard_le_ncard (hs σ) hf).trans (element_finite B).2

/-- A place has at most as many instances as the world counts. -/
theorem Bounds.forms (B : Bounds w₀ A S P I N W L C) {π : Place} (hm : MadeP w₀ A S π) :
    {i | MayOut w₀ π (.val (.inst i)) ∧ MadeI w₀ A S i}.Finite ∧
      {i | MayOut w₀ π (.val (.inst i)) ∧ MadeI w₀ A S i}.ncard ≤ w₀.forms A S := by
  have hs : ∀ σ, {i | MayOut w₀ σ (.val (.inst i)) ∧ MadeI w₀ A S i} ⊆ {i | MadeI w₀ A S i} := fun _ _ h => h.2
  refine ⟨B.insts.1.subset (hs π), le_csSup ⟨I, ?_⟩ ⟨π, hm, rfl⟩⟩
  rintro n ⟨σ, -, rfl⟩
  exact (Set.ncard_le_ncard (hs σ) B.insts.1).trans B.insts.2

/-- The elements of the record that `compute` builds at a made place. -/
theorem elements_of_sourced (F : FamWorld w A) (hs : Seen w w₀ A S) {π : Place} {a : ARec}
    {R E : Place → ARec} (hm : Late.MadeP w A S π) (ha : Late.ARec.Rep w π a)
    (hR : ∀ ρ, ∀ t ∈ (R ρ).elems, Element w₀ A S t)
    (hE : w.cut → ∀ ρ, ∀ t ∈ (E ρ).elems, Element w₀ A S t) (h : Sourced w R E a) :
    ∀ t ∈ a.elems, Element w₀ A S t := by
  intro t ht
  have K := Late.kept_of F.ranked hs.table
  have he := (ha.elems t).mpr (.inl ht)
  cases t with
  | pending e Ψ => exact .inl ⟨⟨Ψ, e⟩, hs.made (K.elem hm he), rfl⟩
  | ready v =>
    by_cases hv : ∃ i, v = .inst i
    · obtain ⟨i, rfl⟩ := hv
      cases K.thunk hm he with
      | ready h => exact .inr (.inl ⟨i, hs.inst (HoldV.inst_inv h).holds, rfl⟩)
    · rcases h _ ht with ⟨ρ, h⟩ | ⟨hc, ρ, h⟩ | h | ⟨u, hu, ts, hts, hmem⟩
      · exact hR ρ _ h
      · exact hE hc ρ _ h
      · exact absurd (h v rfl) hv
      · refine .inr (.inr ⟨π, hs.made hm, fun hp => ?_, u, ts, hs.out hm.1 ?_, hts, hmem⟩)
        · obtain ⟨p, hp⟩ := ha.top.mpr ((hs.top hm.1).mpr hp)
          rw [hp] at hu
          cases hu
        · have hl := ha.listsLike u
          have hlu := ha.lists u
          rcases hr : a.rep with p | r | ⟨f, p⟩ <;> rw [hr] at hu hl hlu
          · cases hu
          · cases hu
          · exact (hlu (hl hu)).mpr hu

/-! ## The caps -/

/-- Distinct ids of things of a finite set are at most its number. -/
theorem ids_le {α : Type} {r : Nat → α → Prop} (hinj : ∀ i j a, r i a → r j a → i = j) {xs : List Nat}
    {ys : List α} (h : List.Forall₂ r xs ys) (hn : xs.Nodup) {T : Set α} {n : Nat}
    (hT : T.Finite ∧ T.ncard ≤ n) (hm : ∀ a ∈ ys, a ∈ T) : xs.length ≤ n := by
  have hd := nodup_forall₂_inj hinj h hn
  rw [h.length_eq, ← List.toFinset_card_of_nodup hd, ← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun a ha => hm a (by simpa using ha)) hT.1).trans hT.2

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem elems_le (hs : Seen w w₀ A S) (B : Bounds w₀ A S P I N W L C) (hw : WfHeap nodes heap) {π : Place}
    {a : ARec} (hm : Late.MadeP w A S π) (ha : Late.ARec.Rep w π a) {s : eval.query.table.IdSet}
    {ts : List Nat} (h : IdSetRep s ts)
    (hr : List.Forall₂ (fun i t => ThunkRep nodes heap i t) ts a.elems)
    (he : ∀ t ∈ a.elems, Element w₀ A S t) : s.items.val.length ≤ w₀.elems A S := by
  rw [idSetRep_length h]
  exact ids_le (fun i j t => hw.2.2.2.2.1 i j t) hr h.2.1 (B.elements (hs.made hm)) fun t ht =>
    ⟨hs.elem hm.1 ((ha.elems t).mpr (.inl ht)), he t ht⟩

/-- **The set of outcomes of a made place**, which is exact. -/
theorem exact_caps (F : FamWorld w A) (hs : Seen w w₀ A S) (B : Bounds w₀ A S P I N W L C)
    (hw : WfHeap nodes heap) {π : Place} {a : ARep} (hm : Late.MadeP w A S π)
    (ha : RecordJoin.Exact (Late.MayOut w π) a) {r : eval.query.table.Rep}
    (hr : RepOf nodes heap r a) : RepIn L heap.cells.val (w₀.forms A S) 1 r := by
  have K := Late.kept_of F.ranked hs.table
  obtain ⟨b, hr, hb⟩ := hr
  have hi : ∀ j ∈ b.parts.insts, Late.MayOut w π (.val (.inst j)) := fun j hj => by
    refine (ha.insts j).mpr ?_
    cases a <;> cases b <;> simp only [ARep.Same, AParts.Same] at hb <;>
      simp_all [ARep.parts, AParts.empty]
  have insts : ∀ {p : eval.query.table.Parts} {q : AParts}, PartsRep nodes heap p q → b.parts = q →
      p.insts.items.val.length ≤ w₀.forms A S := by
    rintro p q ⟨-, ⟨is, hj, hjf⟩, -⟩ rfl
    rw [idSetRep_length hj]
    exact ids_le (instRep_inj hw) hjf hj.2.1 (B.forms (hs.made hm)) fun j hj =>
      ⟨hs.out hm.1 (hi j hj), hs.inst (HoldV.inst_inv (K.out hm (hi j hj))).holds⟩
  rcases b with q | s | ⟨f, q⟩ <;> cases r <;> try exact hr.elim
  · exact insts hr rfl
  · trivial
  rename_i g p
  obtain ⟨rfl, hp⟩ := hr
  refine ⟨insts hp rfl, ?_⟩
  rcases a with q' | s | ⟨f', q'⟩ <;> try exact hb.elim
  obtain ⟨rfl, hb, -⟩ := hb
  have hnt : ¬ Late.MayBePresent w π := fun h => by
    obtain ⟨q', hq⟩ := ha.top.mpr h
    cases hq
  obtain ⟨⟨ls, hl, hlf⟩, -⟩ := hp
  have hmem : ∀ v ∈ q.lists, Late.MayOut w π (.val v) := fun v hv =>
    (ha.lists _ _ rfl v (ha.listsLike v ((hb v).mp hv))).mpr ((hb v).mp hv)
  constructor
  · rw [idSetRep_length hl, hlf.length_eq]
    have hnd := nodup_forall₂_inj (valueRep_inj hw) hlf hl.2.1
    rcases hq : q.lists with _ | ⟨x, _ | ⟨y, zs⟩⟩
    · simp
    · simp
    · exfalso
      rw [hq] at hnd hmem
      have := Family.pinned F hm.1 hnt (hmem x (by simp)) (hmem y (by simp))
      cases this
      simp at hnd
  · intro v hv
    have hv' : v.val ∈ ls := by rw [← hl.1]; exact List.mem_map_of_mem hv
    obtain ⟨x, hx, hrx⟩ := QuerySearch.forall₂_mem_left hlf hv'
    refine ⟨hrx.lt, ?_⟩
    have ho : OutcomeRep nodes heap (.Val v) (.val x) := .val hrx
    refine (outLen_le ho).trans (B.list (π := π) (hs.made hm) (.inl
      ⟨fun h => hnt ((hs.top hm.1).mpr h), .inl ⟨x, rfl, hs.out hm.1 (hmem x hx)⟩⟩))

/-- The set of outcomes of the record of a made place. -/
theorem rep_caps (F : FamWorld w A) (hs : Seen w w₀ A S) (B : Bounds w₀ A S P I N W L C)
    (hw : WfHeap nodes heap) {π : Place} {a : ARec} (hm : Late.MadeP w A S π)
    (ha : Late.ARec.Rep w π a) {r : eval.query.table.Rep} (hr : RepRep nodes heap r a.rep) :
    RepIn L heap.cells.val (w₀.forms A S) 1 r :=
  exact_caps F hs B hw hm (RecordJoin.rep_exact ha) ⟨_, hr, ARep.Same.refl _⟩

end Lemma.Size
