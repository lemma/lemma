module
public import Proofs.Query.RustIdSet
public import Proofs.Steps.ListsHeapFun
public import Specification.Link.Plan

/-! The parts, reps and records of `engine/src/core/eval/query/table.rs`: every function
of `Parts`, `Rep` and `Record` returns `ok` and refines `PartsRep`, `RepRep` and `RecordRep`. A set of ids holds each id once, so a join of the Rust stands for the join of the
Lean up to the members of its lists (`AParts.Same`, `ARep.Same`, `ARec.Same`): the Lean lists of
`AParts.join` may repeat a value, the Rust sets do not. `Parts::at_top` is exact. The comparisons
(`same`) decide `Same` on a heap whose ids are one to one (`WfHeap`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Ir

/-! ## Lists of the Lean with the same members -/

/-- Two parts have the same values. -/
def AParts.Same (a b : AParts) : Prop :=
  (∀ v, v ∈ a.lists ↔ v ∈ b.lists) ∧ (∀ j, j ∈ a.insts ↔ j ∈ b.insts) ∧
    ∀ v, v ∈ a.other ↔ v ∈ b.other

/-- Two reps stand for the same sets of outcomes: the same kind, the same rigid value, the same flag
and parts with the same values. -/
def ARep.Same : ARep → ARep → Prop
  | .top p, .top q => AParts.Same p q
  | .single r, .single s => r = s
  | .plain f p, .plain g q => f = g ∧ AParts.Same p q
  | _, _ => False

/-- Two records are the same but for the order and repeats of their lists. -/
def ARec.Same (a b : ARec) : Prop :=
  ARep.Same a.rep b.rep ∧ (∀ t, t ∈ a.elems ↔ t ∈ b.elems) ∧
    (∀ σ, σ ∈ a.families ↔ σ ∈ b.families) ∧ (∀ σ, σ ∈ a.reads ↔ σ ∈ b.reads) ∧
    a.global = b.global

/-- The number of values of parts: the room their sets of ids need. -/
def AParts.size (p : AParts) : Nat := p.lists.length + p.insts.length + p.other.length

theorem AParts.Same.refl (p : AParts) : AParts.Same p p :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem AParts.Same.atTop {p q : AParts} (h : AParts.Same p q) :
    AParts.Same p.atTop q.atTop :=
  ⟨fun _ => Iff.rfl, h.2.1, h.2.2⟩

theorem AParts.Same.isEmpty {p q : AParts} (h : AParts.Same p q) : p.isEmpty = q.isEmpty := by
  have e : ∀ {α : Type} (l m : List α), (∀ v, v ∈ l ↔ v ∈ m) → l.isEmpty = m.isEmpty := by
    intro α l m hm
    cases l with
    | nil => cases m with
      | nil => rfl
      | cons y m => exact absurd ((hm y).mpr (by simp)) (by simp)
    | cons x l => cases m with
      | nil => exact absurd ((hm x).mp (by simp)) (by simp)
      | cons y m => rfl
  simp only [AParts.isEmpty, e _ _ h.1, e _ _ h.2.1, e _ _ h.2.2]

end Lemma.Ir

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Ir

/-! ## The values of sets of ids -/

/-- The values of the union of two lists of ids are the values of either list. -/
theorem forall₂_idUnion {α : Type} {R : Nat → α → Prop} (hfun : ∀ i a b, R i a → R i b → a = b)
    {xs ys : List Nat} {A B : List α} (hx : List.Forall₂ R xs A) (hy : List.Forall₂ R ys B) :
    ∃ C, List.Forall₂ R (idUnion xs ys) C ∧ ∀ v, v ∈ C ↔ v ∈ A ∨ v ∈ B := by
  have key : ∀ (ys : List Nat) (B : List α), List.Forall₂ R ys B → ∃ C',
      List.Forall₂ R (ys.filter fun y => decide (y ∉ xs)) C' ∧ (∀ v ∈ C', v ∈ B) ∧
        ∀ v ∈ B, v ∈ C' ∨ v ∈ A := by
    intro ys B h
    induction h with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | @cons i b ys' B' hr _ ih =>
      obtain ⟨C', hC, h1, h2⟩ := ih
      by_cases hi : i ∈ xs
      · refine ⟨C', by simpa [List.filter_cons, hi] using hC,
          fun v hv => List.mem_cons_of_mem _ (h1 v hv), ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · obtain ⟨a, ha, hra⟩ := forall₂_mem_left hx hi
          exact Or.inr (hfun i _ _ hra hr ▸ ha)
        · exact h2 v hv
      · refine ⟨b :: C', by simpa [List.filter_cons, hi] using List.Forall₂.cons hr hC, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h1 v hv)
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inl List.mem_cons_self
          · rcases h2 v hv with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr h
  obtain ⟨C', hC, h1, h2⟩ := key ys B hy
  refine ⟨A ++ C', List.rel_append hx hC, fun v => ?_⟩
  simp only [List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (h1 v h)
  · rintro (h | h)
    · exact Or.inl h
    · rcases h2 v h with h | h
      · exact Or.inr h
      · exact Or.inl h

/-- Lists of ids whose values are one to one have the same ids exactly when they have the same
values. -/
theorem same_ids_values {α : Type} {R : Nat → α → Prop} (hfun : ∀ i a b, R i a → R i b → a = b)
    (hinj : ∀ i j a, R i a → R j a → i = j) {xs ys : List Nat} {A B : List α}
    (hx : List.Forall₂ R xs A) (hy : List.Forall₂ R ys B) :
    (∀ i, i ∈ xs ↔ i ∈ ys) ↔ ∀ v, v ∈ A ↔ v ∈ B := by
  constructor
  · intro h v
    constructor
    · intro hv
      obtain ⟨i, hi, hri⟩ := forall₂_mem_right hx hv
      obtain ⟨b, hb, hrb⟩ := forall₂_mem_left hy ((h i).mp hi)
      exact hfun i _ _ hrb hri ▸ hb
    · intro hv
      obtain ⟨i, hi, hri⟩ := forall₂_mem_right hy hv
      obtain ⟨a, ha, hra⟩ := forall₂_mem_left hx ((h i).mpr hi)
      exact hfun i _ _ hra hri ▸ ha
  · intro h i
    constructor
    · intro hi
      obtain ⟨a, ha, hra⟩ := forall₂_mem_left hx hi
      obtain ⟨j, hj, hrj⟩ := forall₂_mem_right hy ((h a).mp ha)
      exact hinj i j a hra hrj ▸ hj
    · intro hi
      obtain ⟨b, hb, hrb⟩ := forall₂_mem_left hy hi
      obtain ⟨j, hj, hrj⟩ := forall₂_mem_right hx ((h b).mpr hb)
      exact hinj i j b hrb hrj ▸ hj

/-- An instance value of a cell is one instance. -/
theorem instRep_fun {nodes : List ir.program.Node} {heap : eval.heap.Heap} (i : Nat)
    (a b : Instance) (ha : ValueRep nodes heap i (.inst a)) (hb : ValueRep nodes heap i (.inst b)) :
    a = b := by
  have := Lists.valueFun ha _ hb
  injection this

theorem valueRep_fun' {nodes : List ir.program.Node} {heap : eval.heap.Heap} (i : Nat) (a b : Value)
    (ha : ValueRep nodes heap i a) (hb : ValueRep nodes heap i b) : a = b :=
  Lists.valueFun ha _ hb

theorem thunkRep_fun' {nodes : List ir.program.Node} {heap : eval.heap.Heap} (i : Nat) (a b : Thunk)
    (ha : ThunkRep nodes heap i a) (hb : ThunkRep nodes heap i b) : a = b :=
  Lists.thunkFun ha _ hb

/-! ## Parts -/

/-- `Parts::empty`: no value. -/
theorem parts_empty_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.table.Parts.empty ⦃ p => PartsRep nodes heap p AParts.empty ⦄ := by
  rw [Lemma.Link.QueryTable.empty_parts]
  obtain ⟨s, hs, hsr⟩ := spec_imp_exists idSet_new_spec
  simp only [hs, bind_ok, spec_ok]
  exact ⟨⟨[], hsr, .nil⟩, ⟨[], hsr, .nil⟩, ⟨[], hsr, .nil⟩⟩

theorem isEmpty_forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : l.isEmpty = m.isEmpty := by
  cases h <;> rfl

/-- `Parts::is_empty`: whether the parts have no value. -/
theorem parts_is_empty_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q) :
    eval.query.table.Parts.is_empty p ⦃ b => b = q.isEmpty ⦄ := by
  obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := h
  unfold eval.query.table.Parts.is_empty
  obtain ⟨b, hb, hbv⟩ := spec_imp_exists (idSet_is_empty_spec hl)
  rw [hb, bind_ok]
  simp only [AParts.isEmpty, ← isEmpty_forall₂ hlf, ← isEmpty_forall₂ hif, ← isEmpty_forall₂ hof,
    ← hbv]
  cases b with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    obtain ⟨c, hc, hcv⟩ := spec_imp_exists (idSet_is_empty_spec hi)
    rw [hc, bind_ok, ← hcv]
    cases c with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      exact idSet_is_empty_spec ho

/-- `Parts::copy`: the same values. -/
theorem parts_copy_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q)
    (hroom : q.size + 2 ≤ Usize.max) :
    eval.query.table.Parts.copy p ⦃ r => PartsRep nodes heap r q ⦄ := by
  obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := h
  have e1 := hlf.length_eq
  have e2 := hif.length_eq
  have e3 := hof.length_eq
  unfold AParts.size at hroom
  obtain ⟨a, ha, har⟩ := spec_imp_exists (idSet_copy_spec hl (by omega))
  obtain ⟨b, hb, hbr⟩ := spec_imp_exists (idSet_copy_spec hi (by omega))
  obtain ⟨c, hc, hcr⟩ := spec_imp_exists (idSet_copy_spec ho (by omega))
  have ca := direct_copy_result (call := eval.query.table.IdSet.try_copy directIds p.lists ()) ha
  have cb := direct_copy_result (call := eval.query.table.IdSet.try_copy directIds p.insts ()) hb
  have cc := direct_copy_result (call := eval.query.table.IdSet.try_copy directIds p.other ()) hc
  simp only [eval.query.table.Parts.copy,eval.query.table.Parts.try_copy,ca,cb,cc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied,spec_ok]
  exact ⟨⟨ls, har, hlf⟩, ⟨is, hbr, hif⟩, ⟨os, hcr, hof⟩⟩

/-- `Parts::at_top`: the parts of a `Top` set, exactly `AParts.atTop`. -/
theorem parts_at_top_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q)
    (hroom : q.size + 2 ≤ Usize.max) :
    ∃ r, eval.query.table.Parts.at_top directIds p () = ok (.Ok r, ()) ∧
      PartsRep nodes heap r q.atTop := by
  obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := h
  have e2 := hif.length_eq
  have e3 := hof.length_eq
  unfold AParts.size at hroom
  obtain ⟨a, ha, har⟩ := spec_imp_exists idSet_new_spec
  obtain ⟨b, hb, hbr⟩ := spec_imp_exists (idSet_copy_spec hi (by omega))
  obtain ⟨c, hc, hcr⟩ := spec_imp_exists (idSet_copy_spec ho (by omega))
  have cb := direct_copy_result (call := eval.query.table.IdSet.try_copy directIds p.insts ()) hb
  have cc := direct_copy_result (call := eval.query.table.IdSet.try_copy directIds p.other ()) hc
  refine ⟨⟨a,b,c⟩, ?_, ⟨[], har, .nil⟩, ⟨is, hbr, hif⟩, ⟨os, hcr, hof⟩⟩
  simp only [eval.query.table.Parts.at_top,direct_new_ids,ha,cb,cc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- `Parts::join`: the values of both parts. -/
theorem parts_join_spec (top : Bool) {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p q : eval.query.table.Parts} {P Q : AParts} (hp : PartsRep nodes heap p P)
    (hq : PartsRep nodes heap q Q) (hroom : P.size + Q.size + 2 ≤ Usize.max) :
    ∃ r, eval.query.table.Parts.join directIds p q top () = ok (.Ok r, ()) ∧
      ∃ C, PartsRep nodes heap r C ∧ AParts.Same C (if top then (P.join Q).atTop else P.join Q) ∧
        C.size ≤ P.size + Q.size := by
  obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := hp
  obtain ⟨⟨ls', hl', hlf'⟩, ⟨is', hi', hif'⟩, ⟨os', ho', hof'⟩⟩ := hq
  have e1 := hlf.length_eq
  have e2 := hif.length_eq
  have e3 := hof.length_eq
  have e1' := hlf'.length_eq
  have e2' := hif'.length_eq
  have e3' := hof'.length_eq
  unfold AParts.size at hroom
  obtain ⟨b, hb, hbr⟩ := spec_imp_exists (idSet_union_spec hi hi' (by omega))
  obtain ⟨c, hc, hcr⟩ := spec_imp_exists (idSet_union_spec ho ho' (by omega))
  have cb := direct_copy_result (call := eval.query.table.IdSet.try_union directIds p.insts q.insts ()) hb
  have cc := direct_copy_result (call := eval.query.table.IdSet.try_union directIds p.other q.other ()) hc
  obtain ⟨L, hL, hLm⟩ := forall₂_idUnion valueRep_fun' hlf hlf'
  obtain ⟨I, hI, hIm⟩ := forall₂_idUnion instRep_fun hif hif'
  obtain ⟨O, hO, hOm⟩ := forall₂_idUnion valueRep_fun' hof hof'
  have u1 := @idUnion_length ls ls'
  have u2 := @idUnion_length is is'
  have u3 := @idUnion_length os os'
  have f1 := hL.length_eq
  have f2 := hI.length_eq
  have f3 := hO.length_eq
  cases top
  · obtain ⟨a, ha, har⟩ := spec_imp_exists (idSet_union_spec hl hl' (by omega))
    have ca := direct_copy_result (call := eval.query.table.IdSet.try_union directIds p.lists q.lists ()) ha
    refine ⟨⟨a,b,c⟩, ?_, ⟨L,I,O⟩, ⟨⟨_,har,hL⟩, ⟨_,hbr,hI⟩, ⟨_,hcr,hO⟩⟩, ⟨?_,?_,?_⟩, ?_⟩
    · simp only [eval.query.table.Parts.join,Bool.false_eq_true,↓reduceIte,ca,cb,cc,uncurry,
        bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    · simpa [AParts.join] using hLm
    · simpa [AParts.join] using hIm
    · simpa [AParts.join] using hOm
    · simp only [AParts.size]; omega
  · obtain ⟨a, ha, har⟩ := spec_imp_exists idSet_new_spec
    refine ⟨⟨a,b,c⟩, ?_, ⟨[],I,O⟩, ⟨⟨[],har,.nil⟩, ⟨_,hbr,hI⟩, ⟨_,hcr,hO⟩⟩, ⟨?_,?_,?_⟩, ?_⟩
    · simp only [eval.query.table.Parts.join,↓reduceIte,direct_new_ids,ha,cb,cc,uncurry,
        bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    · simp [AParts.atTop]
    · simpa [AParts.atTop, AParts.join] using hIm
    · simpa [AParts.atTop, AParts.join] using hOm
    · simp only [AParts.size,List.length_nil]; omega

/-- `IdSet::same` of two sets whose ids stand for values one to one: whether they have the same
values. -/
theorem idSet_same_values {α : Type} {R : Nat → α → Prop} (hfun : ∀ i a b, R i a → R i b → a = b)
    (hinj : ∀ i j a, R i a → R j a → i = j) {s t : eval.query.table.IdSet} {xs ys : List Nat}
    {A B : List α} (hs : IdSetRep s xs) (ht : IdSetRep t ys) (hx : List.Forall₂ R xs A)
    (hy : List.Forall₂ R ys B) :
    eval.query.table.IdSet.same s t ⦃ r => r = true ↔ ∀ v, v ∈ A ↔ v ∈ B ⦄ :=
  spec_mono (idSet_same_spec hs ht) fun _ hr => hr.trans (same_ids_values hfun hinj hx hy)

theorem valueRep_inj {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (i j : Nat) (v : Value) (hi : ValueRep nodes heap i v)
    (hj : ValueRep nodes heap j v) : i = j :=
  hw.2.2.2.1 i j v hi hj

theorem instRep_inj {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (i j : Nat) (I : Instance) (hi : ValueRep nodes heap i (.inst I))
    (hj : ValueRep nodes heap j (.inst I)) : i = j :=
  hw.2.2.2.1 i j _ hi hj

/-- `Parts::same` on a heap whose ids are one to one: whether the parts have the same values. -/
theorem parts_same_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {p q : eval.query.table.Parts} {P Q : AParts}
    (hp : PartsRep nodes heap p P) (hq : PartsRep nodes heap q Q) :
    eval.query.table.Parts.same p q ⦃ r => r = true ↔ AParts.Same P Q ⦄ := by
  obtain ⟨⟨ls, hl, hlf⟩, ⟨is, hi, hif⟩, ⟨os, ho, hof⟩⟩ := hp
  obtain ⟨⟨ls', hl', hlf'⟩, ⟨is', hi', hif'⟩, ⟨os', ho', hof'⟩⟩ := hq
  unfold eval.query.table.Parts.same
  obtain ⟨a, ha, hav⟩ := spec_imp_exists
    (idSet_same_values valueRep_fun' (valueRep_inj hw) hl hl' hlf hlf')
  rw [ha, bind_ok]
  cases a with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
    exact fun h => absurd (hav.mpr h.1) (by simp)
  | true =>
    simp only [↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := spec_imp_exists
      (idSet_same_values instRep_fun (instRep_inj hw) hi hi' hif hif')
    rw [hb, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
      exact fun h => absurd (hbv.mpr h.2.1) (by simp)
    | true =>
      simp only [↓reduceIte]
      refine spec_mono (idSet_same_values valueRep_fun' (valueRep_inj hw) ho ho' hof hof') ?_
      intro r hr
      rw [hr]
      exact ⟨fun h => ⟨hav.mp rfl, hbv.mp rfl, h⟩, fun h => h.2.2⟩

end Lemma.Link.QueryTable
