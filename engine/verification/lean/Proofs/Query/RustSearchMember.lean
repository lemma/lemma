module

public import Proofs.Query.RustSearchFold
public import Proofs.Query.WorldRecall
public import Proofs.Machine.Roots
public import Proofs.Steps.GivenContext
public import Proofs.Steps.GivenAccess

/-! `abstract_member` of `astep.rs`, the rule
`AStep.member` at a projection.

- `join_parts_sub`, `forall₂_valueRep_nodup`, `repRep_parts_nodup`, `same_join_size`: the rep that
  `Rep::join` gives has at most the ids of both reps (the room of the next join).
- `member_join_spec`: the last loop of `abstract_member` joins the reps of the member places that
  have an outcome and reads the operand and those places: the rep is exact for the closure of the
  outcomes of the member places. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin Lemma.Ir.AbsStep
open Lemma.Link.WorldEnsure (Fit from_halt table_room_spec)

/-! ## The size of a rep -/

/-- Distinct ids, each a cell below `n`, are at most `n`. -/
theorem forall₂_ids_le {α : Type} {P : Nat → α → Prop} {xs : List Nat} {ys : List α}
    (hnd : xs.Nodup) (h : List.Forall₂ P xs ys) {n : Nat} (hlt : ∀ i x, P i x → i < n) :
    ys.length ≤ n := by
  rw [← h.length_eq]
  exact HeapSpec.nodup_length_le_of_lt hnd fun i hi => by
    obtain ⟨b, -, hb⟩ := forall₂_mem_left h hi
    exact hlt _ _ hb

/-- **A rep has at most three ids per cell of the heap**: its lists, instances and
other values are distinct cells each. So the room of a join of two reps of the heap comes from the
cells, not from the sizes of the reps it joins. -/
theorem repRep_size_le_cells {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rp : eval.query.table.Rep} {q : ARep} (h : RepRep nodes heap rp q) :
    q.size ≤ 3 * heap.cells.val.length := by
  have parts : ∀ {p : eval.query.table.Parts} {P : AParts}, PartsRep nodes heap p P →
      P.size ≤ 3 * heap.cells.val.length := by
    intro p P hp
    obtain ⟨⟨ls, a1, a2⟩, ⟨is, a3, a4⟩, ⟨os, a5, a6⟩⟩ := hp
    have := forall₂_ids_le a1.2.1 a2 (fun _ _ h => h.lt)
    have := forall₂_ids_le a3.2.1 a4 (fun _ _ h => h.lt)
    have := forall₂_ids_le a5.2.1 a6 (fun _ _ h => h.lt)
    unfold AParts.size
    omega
  cases rp <;> cases q <;> simp only [RepRep] at h
  · exact parts h
  · simp [ARep.size, ARep.parts, AParts.empty, AParts.size]
  · exact parts h.2

/-- The instances of a rep are distinct cells. -/
theorem repRep_insts_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rp : eval.query.table.Rep} {q : ARep} (h : RepRep nodes heap rp q) :
    q.parts.insts.length ≤ heap.cells.val.length := by
  have parts : ∀ {p : eval.query.table.Parts} {P : AParts}, PartsRep nodes heap p P →
      P.insts.length ≤ heap.cells.val.length := by
    rintro p P ⟨-, ⟨is, a3, a4⟩, -⟩
    exact forall₂_ids_le a3.2.1 a4 (fun _ _ h => h.lt)
  cases rp <;> cases q <;> simp only [RepRep] at h
  · exact parts h
  · simp [ARep.parts, AParts.empty]
  · exact parts h.2

/-! ## The size of a join -/

/-- The parts of a join are parts of one of the two reps. -/
theorem join_parts_sub (eqv : Value → Value → Bool) (A B : ARep) :
    (∀ v ∈ (ARep.join eqv A B).parts.lists, v ∈ A.parts.lists ++ B.parts.lists) ∧
    (∀ j ∈ (ARep.join eqv A B).parts.insts, j ∈ A.parts.insts ++ B.parts.insts) ∧
    (∀ v ∈ (ARep.join eqv A B).parts.other, v ∈ A.parts.other ++ B.parts.other) := by
  cases A <;> cases B <;> simp only [ARep.join] <;> (try split) <;>
    simp (config := { contextual := true }) [ARep.parts, AParts.join, AParts.atTop, AParts.empty]

theorem forall₂_mem_right' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {b : β}, b ∈ l2 → ∃ a ∈ l1, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h t, _, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right' t hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- Distinct cells stand for distinct values in a well-formed heap. -/
theorem forall₂_valueRep_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {α : Type} {f : α → Value} :
    ∀ {ls : List Nat} {vs : List α},
      List.Forall₂ (fun i v => ValueRep nodes heap i (f v)) ls vs → ls.Nodup → vs.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _, _, .cons h t, hn => by
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun hv => ?_, forall₂_valueRep_nodup hw t hn.2⟩
    obtain ⟨i', hi', hr⟩ := forall₂_mem_right' t hv
    exact hn.1 (valueRep_inj hw _ _ _ hr h ▸ hi')

/-- The parts of a rep of the Rust have each value once. -/
theorem repRep_parts_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {r : eval.query.table.Rep} {C : ARep} (h : RepRep nodes heap r C) :
    C.parts.lists.Nodup ∧ C.parts.insts.Nodup ∧ C.parts.other.Nodup := by
  have hp : ∀ {p : eval.query.table.Parts} {q : AParts}, PartsRep nodes heap p q →
      q.lists.Nodup ∧ q.insts.Nodup ∧ q.other.Nodup := by
    rintro p q ⟨⟨ls, hls, hl⟩, ⟨is, his, hi⟩, ⟨os, hos, ho⟩⟩
    exact ⟨forall₂_valueRep_nodup (f := id) hw hl hls.2.1,
      forall₂_valueRep_nodup (f := Value.inst) hw hi his.2.1,
      forall₂_valueRep_nodup (f := id) hw ho hos.2.1⟩
  rcases r with p | v | ⟨f, p⟩ <;> rcases C with q | s | ⟨g, q⟩ <;> simp only [RepRep] at h
  · exact hp h
  · simp [ARep.parts, AParts.empty]
  · exact hp h.2

theorem same_parts : ∀ {C D : ARep}, ARep.Same C D → AParts.Same C.parts D.parts
  | .top _, .top _, h => h
  | .single _, .single _, _ => AParts.Same.refl _
  | .plain _ _, .plain _ _, h => h.2

/-- **The size of a join** of the Rust: at most the ids of both reps. -/
theorem same_join_size {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {r : eval.query.table.Rep} {C : ARep} (hC : RepRep nodes heap r C)
    (eqv : Value → Value → Bool) {A B : ARep} (hs : ARep.Same C (ARep.join eqv A B)) :
    C.size ≤ A.size + B.size := by
  obtain ⟨n1, n2, n3⟩ := repRep_parts_nodup hw hC
  obtain ⟨s1, s2, s3⟩ := same_parts hs
  obtain ⟨j1, j2, j3⟩ := join_parts_sub eqv A B
  have l1 := (n1.subperm (fun v hv => j1 v ((s1 v).mp hv))).length_le
  have l2 := (n2.subperm (fun v hv => j2 v ((s2 v).mp hv))).length_le
  have l3 := (n3.subperm (fun v hv => j3 v ((s3 v).mp hv))).length_le
  simp only [List.length_append] at l1 l2 l3
  simp only [ARep.size, AParts.size]
  omega

/-! ## The join of the member places -/

/-- The outcomes of the member places `l`. -/
def MemT (w : Late.World) (l : List Place) (o : Outcome) : Prop := ∃ ρ ∈ l, Late.MayOut w ρ o

/-- The reads of `AStep.member` over the member places `l` and the operand `σ`: the operand and a
member place, when the member place may have an outcome. -/
def MemR (w : Late.World) (σ : Place) (l : List Place) (ρ : Place) : Prop :=
  ∃ ρ' ∈ l, (∃ o, Late.MayOut w ρ' o) ∧ (ρ = σ ∨ ρ = ρ')

theorem isNone_iff (a : ARep) : a.isNone = true ↔ ∃ P, a = .plain false P ∧ P.isEmpty = true := by
  rcases a with p | r | ⟨f, p⟩
  · simp [ARep.isNone]
  · simp [ARep.isNone]
  · cases f <;> simp [ARep.isNone]

open Classical in
theorem mem_addRead (rs : List Place) (π ρ : Place) :
    ρ ∈ (if π ∈ rs then rs else rs ++ [π]) ↔ ρ ∈ rs ∨ ρ = π := by
  by_cases h : π ∈ rs
  · simp only [h, ↓reduceIte]
    constructor
    · exact Or.inl
    · rintro (h' | rfl)
      · exact h'
      · exact h
  · simp [h]

open Classical in
theorem length_addRead (rs : List Place) (π : Place) :
    (if π ∈ rs then rs else rs ++ [π]).length ≤ rs.length + 1 := by
  split <;> simp

theorem sum_take_le (f : Place → Nat) (l : List Place) (n : Nat) :
    ((l.take n).map f).sum ≤ (l.map f).sum := by
  conv_rhs => rw [← List.take_append_drop n l]
  simp only [List.map_append, List.sum_append]
  omega

open Classical in
/-- **The last loop of `abstract_member`**: the reps of the member places `πs` that have an
outcome are joined, and the operand `σ` and those places are read. -/
theorem member_join_spec {w : Late.World} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) {fr ex : Usize} {σ : Place}
    (hσ : PlaceRep nodes heap { frame := fr, expr := ex } σ)
    {mps : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (hm : List.Forall₂ (PlaceRep nodes heap) mps.val πs) (hin : ∀ ρ ∈ πs, ρ ∈ ps)
    (hroom : 6 * heap.cells.val.length + 2 ≤ Usize.max)
    (hroomr : 2 * πs.length + 2 ≤ Usize.max)
    {g : eval.query.astep.Gathered} (hg : GatheredRep nodes heap g ARep.empty [] false) :
    eval.query.astep.abstract_member_loop2 rr fr ex mps g 0#usize ⦃ g' =>
      ∃ C rs, RepRep nodes heap g'.rep C ∧ Exact (Clo (MemT w πs)) C ∧
        List.Forall₂ (PlaceRep nodes heap) g'.reads.val rs ∧ rs.Nodup ∧
        (∀ ρ, ρ ∈ rs ↔ MemR w σ πs ρ) ∧ C.size ≤ (πs.map fun ρ => (R ρ).rep.size).sum ∧
        rs.length ≤ 2 * πs.length ⦄ := by
  have hlen : mps.val.length = πs.length := hm.length_eq
  have heqv : ∀ r s : Value, r.Rigid → s.Rigid →
      ((fun x y => @decide (x = y) (Classical.propDecidable _)) r s = true ↔ r = s) :=
    fun r s _ _ => by simp
  unfold eval.query.astep.abstract_member_loop2
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.astep.Gathered × Usize => πs.length - x.2.val)
    (inv := fun x => x.2.val ≤ πs.length ∧ ∃ C rs, RepRep nodes heap x.1.rep C ∧
      Exact (Clo (MemT w (πs.take x.2.val))) C ∧
      C.size ≤ ((πs.take x.2.val).map fun ρ => (R ρ).rep.size).sum ∧
      SeenRep nodes heap x.1.reads.val x.1.seen rs ∧ rs.length ≤ 2 * x.2.val ∧
      ∀ ρ, ρ ∈ rs ↔ MemR w σ (πs.take x.2.val) ρ)
  · rintro ⟨g1, k⟩ ⟨hk, C, rs, hC, hx, hsz, hs, hl, hr⟩
    dsimp only at hk hC hx hsz hs hl hr ⊢
    unfold eval.query.astep.abstract_member_loop2.body
    by_cases hlt : k < alloc.vec.Vec.len mps
    · have hlt' : k.val < πs.length := by
        have := alloc.vec.Vec.len_val mps
        rw [← hlen]; scalar_tac
      obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hp, hpr⟩ := Lists.forall₂_getElem?_right hm hρ
      have hρm : ρ ∈ πs := List.mem_of_getElem? hρ
      have hρA := hA ρ (hin ρ hρm)
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρ]; rfl
      have hsum : ((πs.take k.val).map fun ρ => (R ρ).rep.size).sum + (R ρ).rep.size ≤
          (πs.map fun ρ => (R ρ).rep.size).sum := by
        have := sum_take_le (fun ρ => (R ρ).rep.size) πs (k.val + 1)
        rw [htake, List.map_append, List.sum_append] at this
        simpa using this
      simp only [hlt, ↓reduceIte, vec_index_ok hp, bind_ok]
      obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hpr)
      rw [ho, bind_ok]
      obtain ⟨x, rfl⟩ : ∃ x, o = some x :=
        Option.ne_none_iff_exists'.mp (fun h' => (hon.mp h') (hin ρ hρm))
      obtain ⟨-, hxr⟩ := hos x rfl
      simp only
      obtain ⟨b, hb, hbr⟩ := spec_imp_exists (rep_is_empty_spec hxr)
      rw [hb, bind_ok]
      have hnone : (R ρ).rep.isNone = b := by
        cases b with
        | true => exact (isNone_iff _).mpr (hbr.mp rfl)
        | false =>
          cases hi : (R ρ).rep.isNone
          · rfl
          · exact absurd (hbr.mpr ((isNone_iff _).mp hi)) (by simp)
      have hex := exact_isNone (rep_exact hρA)
      cases b with
      | true =>
        have hno : ∀ o, ¬ Late.MayOut w ρ o := hex.mp hnone
        simp only [↓reduceIte, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        dsimp only
        refine ⟨⟨by omega, C, rs, hC, ?_, ?_, hs, by omega, fun ρ' => ?_⟩, by omega⟩
        · rw [hk1', htake]
          refine exact_congr (clo_congr (fun o => ?_)) hx
          simp only [MemT, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨ρ', h1, h2⟩
            exact ⟨ρ', Or.inl h1, h2⟩
          · rintro ⟨ρ', h1 | rfl, h2⟩
            · exact ⟨ρ', h1, h2⟩
            · exact absurd h2 (hno o)
        · rw [hk1', htake, List.map_append, List.sum_append]
          omega
        · rw [hr ρ', hk1', htake]
          simp only [MemR, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨ρ'', h1, h2⟩
            exact ⟨ρ'', Or.inl h1, h2⟩
          · rintro ⟨ρ'', h1 | rfl, ⟨o, h2⟩, h3⟩
            · exact ⟨ρ'', h1, ⟨o, h2⟩, h3⟩
            · exact absurd h2 (hno o)
      | false =>
        have hsome : ∃ o, Late.MayOut w ρ o := by
          by_contra hc
          push Not at hc
          rw [hex.mpr hc] at hnone
          cases hnone
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rj, hrj, C', hC', hCs⟩ := spec_imp_exists (rep_join_spec_wf hw hC hxr
          (by have := repRep_size_le_cells hC; have := repRep_size_le_cells hxr; omega))
        have hsz' := same_join_size hw hC' _ hCs
        have hjx : Exact (Clo (Union (MemT w (πs.take k.val)) (Late.MayOut w ρ)))
            (ARep.join (fun x y => @decide (x = y) (Classical.propDecidable _)) C (R ρ).rep) :=
          join_exact_clo heqv hx (exact_clo (rep_exact hρA))
        have hgr : GatheredRep nodes heap { g1 with rep := rj } C' rs g1.any :=
          ⟨hC', hs, rfl⟩
        obtain ⟨g2, hg2e, hg2, hg2r⟩ := spec_imp_exists (gathered_read_spec hn hw hgr hσ (by omega))
        obtain ⟨g3, hg3e, hg3, hg3r⟩ := spec_imp_exists (gathered_read_spec hn hw hg2 hpr
          (by have := length_addRead rs σ; omega))
        simp only [hrj, hg2e, hg3e, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        dsimp only
        have l1 := length_addRead rs σ
        have l2 := length_addRead (if σ ∈ rs then rs else rs ++ [σ]) ρ
        refine ⟨⟨by omega, C', _, hg3.1, ?_, ?_, hg3.2.1, by omega, fun ρ' => ?_⟩, by omega⟩
        · rw [hk1', htake]
          refine exact_same (aRep_same_symm hCs) (exact_congr (clo_congr (fun o => ?_)) hjx)
          simp only [RecordJoin.Union, MemT, List.mem_append, List.mem_singleton]
          constructor
          · rintro (⟨ρ', h1, h2⟩ | h2)
            · exact ⟨ρ', Or.inl h1, h2⟩
            · exact ⟨ρ, Or.inr rfl, h2⟩
          · rintro ⟨ρ', h1 | rfl, h2⟩
            · exact Or.inl ⟨ρ', h1, h2⟩
            · exact Or.inr h2
        · rw [hk1', htake, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        · rw [mem_addRead, mem_addRead, hr ρ', hk1', htake]
          simp only [MemR, List.mem_append, List.mem_singleton]
          constructor
          · rintro ((⟨ρ'', h1, h2⟩ | h) | h)
            · exact ⟨ρ'', Or.inl h1, h2⟩
            · exact ⟨ρ, Or.inr rfl, hsome, Or.inl h⟩
            · exact ⟨ρ, Or.inr rfl, hsome, Or.inr h⟩
          · rintro ⟨ρ'', h1 | rfl, h2, h3 | h3⟩
            · exact Or.inl (Or.inl ⟨ρ'', h1, h2, Or.inl h3⟩)
            · exact Or.inl (Or.inl ⟨ρ'', h1, h2, Or.inr h3⟩)
            · exact Or.inl (Or.inr h3)
            · exact Or.inr h3
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ k.val := by
        have := alloc.vec.Vec.len_val mps
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hx hr hsz
      exact ⟨C, rs, hC, hx, hs.1, hs.2.1, hr, hsz, by omega⟩
  · refine ⟨by simp, ARep.empty, [], hg.1, ?_, by simp [ARep.size, ARep.parts, ARep.empty, AParts.empty,
      AParts.size], hg.2.1, by simp, fun ρ => ?_⟩
    · refine exact_congr (clo_congr (fun o => ?_)) exact_empty
      simp [MemT]
    · simp [MemR]

/-! ## The copies of the loops -/

theorem member_loop4_eq :
    eval.query.astep.abstract_member_loop4 = eval.query.astep.abstract_member_loop2 := by
  funext rr i i1 ps g k
  unfold eval.query.astep.abstract_member_loop4 eval.query.astep.abstract_member_loop2
  rfl

theorem member_loop7_eq :
    eval.query.astep.abstract_member_loop7 = eval.query.astep.abstract_member_loop2 := by
  funext rr i i1 ps g k
  unfold eval.query.astep.abstract_member_loop7 eval.query.astep.abstract_member_loop2
  rfl

theorem member_loop5_eq :
    eval.query.astep.abstract_member_loop5 = eval.query.astep.abstract_member_loop0 := by
  funext parts v i
  unfold eval.query.astep.abstract_member_loop5 eval.query.astep.abstract_member_loop0
  rfl

theorem member_loop3_eq :
    eval.query.astep.abstract_member_loop3 = eval.query.astep.abstract_member_loop1 := by
  funext v v1 v2 v3 i a t r heap l insts ps i1
  unfold eval.query.astep.abstract_member_loop3 eval.query.astep.abstract_member_loop1
  rfl

theorem member_loop6_eq :
    eval.query.astep.abstract_member_loop6 = eval.query.astep.abstract_member_loop1 := by
  funext v v1 v2 v3 i a t r heap l insts ps i1
  unfold eval.query.astep.abstract_member_loop6 eval.query.astep.abstract_member_loop1
  rfl

/-! ## The instances of the operand -/

/-- The first loop of `abstract_member`: the instances of the parts, in order. -/
theorem member_insts_spec (parts : eval.query.table.Parts) :
    eval.query.astep.abstract_member_loop0 parts (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val = parts.insts.items.val ⦄ := by
  unfold eval.query.astep.abstract_member_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => parts.insts.items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.insts.items.val.length ∧
      q.1.val = parts.insts.items.val.take q.2.val)
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    dsimp only at hj hv ⊢
    unfold eval.query.astep.abstract_member_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len parts.insts.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < parts.insts.items.val.length := by scalar_tac
      have hmax := parts.insts.items.property
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
        parts.insts.items.val[j.val] (by rw [hv]; simp [List.length_take]; scalar_tac))
      rw [hv1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show j1.val ≤ _
        omega
      · show v1.val = _
        rw [hv1v, hv, hj1', List.take_succ_eq_append_getElem hlt']
      · show _ - j1.val < _ - j.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : parts.insts.items.val.length ≤ j.val := by scalar_tac
      rw [hv, List.take_of_length_le hge]
  · exact ⟨by simp, by simp⟩

/-! ## The member places -/

/-- The place of the member `l` of the instance `j`, when its definition has the member. -/
def memberPlace (P : Program) (l : Nat) (j : Instance) : Option Place :=
  (P.definitions[j.definition]?).bind fun D => (D.member l).map fun m => ⟨j.frame l, m.expr⟩

/-- The second loop of `abstract_member`: the place of the member of each instance, in order. -/
theorem member_places_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {l : Usize} {lab : Nat} (hl : NatRep l lab)
    {insts : alloc.vec.Vec Usize} {js : List Instance}
    (hi : List.Forall₂ (fun i j => ValueRep ctx.program.exprs.nodes.val heap i.val (.inst j))
      insts.val js)
    (hmem : ∀ j ∈ js, ∃ ρ, memberPlace P lab j = some ρ)
    (hroom : heap.cells.val.length + js.length + 2 ≤ Usize.max) :
    eval.query.astep.abstract_member_loop1 ctx.program.exprs.nodes ctx.program.exprs.slots
      ctx.program.definitions ctx.program.measures ctx.program.root ctx.annotations ctx.tables
      ctx.request heap l insts (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ r =>
      HeapExtends heap r.1 ∧ WfHeap ctx.program.exprs.nodes.val r.1 ∧ CellsSmall r.1 ∧
        r.1.cells.val.length ≤ heap.cells.val.length + js.length ∧
        ∃ πs, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.1) r.2.val πs ∧
          List.Forall₂ (fun j ρ => memberPlace P lab j = some ρ) js πs ⦄ := by
  have hlen : insts.val.length = js.length := hi.length_eq
  have hctx : (⟨⟨⟨ctx.program.exprs.nodes, ctx.program.exprs.slots⟩, ctx.program.definitions,
      ctx.program.measures, ctx.program.root⟩, ctx.annotations, ctx.tables, ctx.request⟩ :
      eval.context.Ctx) = ctx := rfl
  unfold eval.query.astep.abstract_member_loop1
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize =>
      js.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ js.length ∧ HeapExtends heap q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      q.1.cells.val.length ≤ heap.cells.val.length + q.2.2.val ∧
      ∃ πs, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1) q.2.1.val πs ∧
        List.Forall₂ (fun j ρ => memberPlace P lab j = some ρ) (js.take q.2.2.val) πs)
  · rintro ⟨h1, v, k⟩ ⟨hk, hx, hw1, hcs1, hl1, πs, hv, hπs⟩
    dsimp only at hk hx hw1 hcs1 hl1 hv hπs ⊢
    unfold eval.query.astep.abstract_member_loop1.body
    by_cases hlt : k < alloc.vec.Vec.len insts
    · have hlt' : k.val < js.length := by
        have := alloc.vec.Vec.len_val insts
        rw [← hlen]; scalar_tac
      obtain ⟨j, hj⟩ : ∃ j, js[k.val]? = some j := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x, hxe, hxr⟩ := Lists.forall₂_getElem?_right hi hj
      have hxr1 := gv_valueRep_ext hx hxr
      simp only [hlt, ↓reduceIte, vec_index_ok hxe, bind_ok]
      obtain ⟨o, ho, J, rfl, hJ⟩ := spec_imp_exists (gv_instance_of_value hxr1)
      rw [ho, bind_ok]
      simp only
      obtain ⟨d, hd, hdr⟩ := spec_imp_exists (gv_instance_definition hJ)
      rw [hd, bind_ok]
      obtain ⟨ρ, hρ⟩ := hmem j (List.mem_of_getElem? hj)
      obtain ⟨r, hr, hrr⟩ := spec_imp_exists (given_member hp hT d l)
      rw [hctx, hr, bind_ok]
      simp only [memberPlace, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hρ
      obtain ⟨D, hD, m, hm, rfl⟩ := hρ
      rw [hdr.1, hD] at hrr
      simp only [hl.1, hm] at hrr
      obtain ⟨mr, rfl, hmr⟩ := hrr
      simp only
      obtain ⟨⟨pl, h2⟩, hpl, hx2, hl2, hw2, hcs2, hpr⟩ := spec_imp_exists
        (Lemma.Machine.member_place_spec hI hw1 (by omega) hcs1 hJ hl hmr.2.2.2)
      dsimp only at hx2 hl2 hw2 hcs2 hpr
      simp only [hpl, bind_ok, Std.uncurry_apply_pair]
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v pl (by
        have e1 := hv.length_eq
        have e2 := hπs.length_eq
        simp only [List.length_take] at e2
        omega))
      rw [hv1, bind_ok]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hk1, bind_ok, spec_ok]
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      have htake : js.take (k.val + 1) = js.take k.val ++ [j] := by
        rw [List.take_add_one, hj]; rfl
      dsimp only
      refine ⟨⟨by omega, heapExtends_trans hx hx2, hw2, hcs2, by omega,
        πs ++ [⟨j.frame lab, m.expr⟩], ?_, ?_⟩, by omega⟩
      · rw [hv1v]
        exact List.rel_append (hv.imp fun _ _ hq => ⟨Lists.frameMono hx2 hq.1, hq.2⟩)
          (.cons hpr .nil)
      · rw [hk1', htake]
        refine List.rel_append hπs (.cons ?_ .nil)
        simp [memberPlace, hD, hm]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : js.length ≤ k.val := by
        have := alloc.vec.Vec.len_val insts
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hπs
      exact ⟨hx, hw1, hcs1, by omega, πs, hv, hπs⟩
  · exact ⟨by simp, heapExtends_refl heap, hw, hcs, by simp, [], by simp, by simp⟩

/-! ## `need_all` -/

open Classical in
/-- The first loop of `need_all`: the places of `ps` without a set, in order. -/
theorem need_all_loop0_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) :
    eval.query.astep.need_all_loop0 rr ps (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ r =>
      List.Forall₂ (PlaceRep nodes heap) r.val (πs.filter fun π => π ∉ qs) ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  unfold eval.query.astep.need_all_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × Usize => πs.length - q.2.val)
    (inv := fun q => q.2.val ≤ πs.length ∧
      List.Forall₂ (PlaceRep nodes heap) q.1.val ((πs.take q.2.val).filter fun π => π ∉ qs))
  · rintro ⟨v, k⟩ ⟨hk, hv⟩
    dsimp only at hk hv ⊢
    unfold eval.query.astep.need_all_loop0.body
    by_cases hlt : k < Slice.len ps
    · have hlt' : k.val < πs.length := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpe, hpr⟩ := Lists.forall₂_getElem?_right hp hρ
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρ]; rfl
      have hvl : v.val.length ≤ k.val := by
        have := hv.length_eq
        have := List.length_filter_le (fun π => decide (π ∉ qs)) (πs.take k.val)
        simp only [List.length_take] at this
        omega
      simp only [hlt, ↓reduceIte, Lists.slice_index_ok _ _ _ hpe, bind_ok]
      obtain ⟨b, hb, hbr⟩ := spec_imp_exists (readReps_has_spec hn hw h hpr)
      rw [hb, bind_ok]
      cases b with
      | true =>
        simp only [↓reduceIte, bind_ok]
        have hv' : List.Forall₂ (PlaceRep nodes heap) v.val
            ((πs.take (k.val + 1)).filter fun π => π ∉ qs) := by
          rw [htake, List.filter_append]
          have hin : ρ ∈ qs := hbr.mp rfl
          simpa [hin] using hv
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        dsimp only
        rw [hk1']
        exact ⟨⟨by omega, hv'⟩, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v p (by
          have := hp.length_eq
          have := ps.property
          scalar_tac))
        rw [hv1, bind_ok]
        have hv' : List.Forall₂ (PlaceRep nodes heap) v1.val
            ((πs.take (k.val + 1)).filter fun π => π ∉ qs) := by
          rw [htake, List.filter_append, hv1v]
          have hin : ρ ∉ qs := fun h' => absurd (hbr.mpr h') (by simp)
          simpa [hin] using List.rel_append hv (.cons hpr .nil)
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        dsimp only
        rw [hk1']
        exact ⟨⟨by omega, hv'⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ k.val := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hv
      exact hv
  · exact ⟨by simp, by simp⟩

/-- The second loop of `need_all`: the places without a set after the first go to `more`. -/
theorem need_all_loop1_spec (more missing : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + missing.val.length ≤ Usize.max) :
    eval.query.astep.need_all_loop1 more missing 1#usize ⦃ r =>
      r.val = more.val ++ missing.val.drop 1 ⦄ := by
  unfold eval.query.astep.need_all_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × Usize =>
      missing.val.length + 1 - q.2.val)
    (inv := fun q => 1 ≤ q.2.val ∧ q.2.val ≤ missing.val.length + 1 ∧
      q.1.val = more.val ++ (missing.val.take q.2.val).drop 1)
  · rintro ⟨v, j⟩ ⟨hj1, hj, hv⟩
    dsimp only at hj1 hj hv ⊢
    unfold eval.query.astep.need_all_loop1.body
    by_cases hlt : j < alloc.vec.Vec.len missing
    · have hlt' : j.val < missing.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
        missing.val[j.val] (by rw [hv]; simp [List.length_take]; omega))
      rw [hv1, bind_ok]
      obtain ⟨j1, hj1e, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1e, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · show 1 ≤ j1.val
        omega
      · show j1.val ≤ _
        omega
      · show v1.val = _
        rw [hv1v, hv, hj1', List.take_succ_eq_append_getElem hlt',
          List.drop_append_of_le_length (by simp; omega), List.append_assoc]
      · show _ - j1.val < _ - j.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : missing.val.length ≤ j.val := by scalar_tac
      rw [hv, List.take_of_length_le hge]
  · exact ⟨by simp, by simp, by simp⟩

open Classical in
/-- **`need_all`**: `Ok` exactly when every place of `ps` has a set; otherwise the first place
without one is the error and the others without one go to `more`, in order. -/
theorem need_all_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (more : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + πs.length ≤ Usize.max) :
    eval.query.astep.need_all rr ps more ⦃ r =>
      ∃ miss : List eval.outcome.Place,
        List.Forall₂ (PlaceRep nodes heap) miss (πs.filter fun π => π ∉ qs) ∧
        (r.1 = .Ok () ↔ miss = []) ∧ (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧
        (∀ s, r.1 ≠ .Err (.Stop s)) ∧
        r.2.val = more.val ++ miss.drop 1 ⦄ := by
  unfold eval.query.astep.need_all
  refine spec_bind (need_all_loop0_spec hn hw h hp) ?_
  intro missing hm
  have hml : missing.val.length ≤ πs.length := by
    have := hm.length_eq
    have := List.length_filter_le (fun π => decide (π ∉ qs)) πs
    omega
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  by_cases he : missing.val.length = 0
  · have hnil : missing.val = [] := List.eq_nil_of_length_eq_zero he
    simp only [he, decide_true, ↓reduceIte, spec_ok]
    exact ⟨[], by rw [← hnil]; exact hm, by simp, fun q => by simp, by simp, by simp⟩
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine spec_bind (need_all_loop1_spec more missing (by omega)) ?_
    intro more1 hmore
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, missing.val = x :: xs := by
      cases hc : missing.val with
      | nil => exact absurd (by rw [hc]; rfl) he
      | cons x xs => exact ⟨x, xs, rfl⟩
    rw [vec_index_ok (by rw [hxs]; rfl : missing.val[(0#usize).val]? = some x), bind_ok, spec_ok]
    refine ⟨missing.val, hm, by simp [hxs], fun q => ?_, by simp, hmore⟩
    simp [hxs]

/-! ## `need_in_order` -/

/-- **`given_empty`**: none for a place not given; for a place given, whether its set is empty. -/
theorem given_empty_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.query.astep.given_empty rr p ⦃ o => (o = none ↔ π ∉ qs) ∧
      ∀ b, o = some b → π ∈ qs ∧ b = (R π).rep.isEmptyB ⦄ := by
  unfold eval.query.astep.given_empty
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hp)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨by simpa using hon.mp rfl, fun b hb => by cases hb⟩
  | some x =>
    obtain ⟨hin, hx⟩ := hos x rfl
    obtain ⟨b, hb, hbv⟩ := spec_imp_exists (rep_isEmptyB_spec hx)
    simp only [hb, bind_ok, spec_ok]
    exact ⟨⟨fun h => (nomatch h), fun h => absurd hin h⟩, fun b' hb' => by
      cases hb'
      exact ⟨hin, hbv⟩⟩

open Classical in
/-- The state of the loop of `need_in_order` after the places `πs.take k`: the first place not
given, the places without a set after it in `more`, and whether a place given with an empty set
stopped it. -/
def InOrderInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (qs : List Place)
    (R : Place → ARec) (πs : List Place) (more : alloc.vec.Vec eval.outcome.Place)
    (x : alloc.vec.Vec eval.outcome.Place × Usize × Bool × Usize) : Prop :=
  x.2.2.2.val ≤ πs.length ∧
  (x.2.2.1 = true → readPrefix qs R πs = πs.take x.2.2.2.val ∧
    ∃ ρ ∈ πs.take x.2.2.2.val, Stops qs R ρ) ∧
  (x.2.2.1 = false → ∀ π ∈ πs.take x.2.2.2.val, ¬ Stops qs R π) ∧
  (x.2.1.val = πs.length → ∀ π ∈ πs.take x.2.2.2.val, π ∈ qs) ∧
  (x.2.1.val ≠ πs.length → x.2.1.val < x.2.2.2.val ∧ ∃ σ, πs[x.2.1.val]? = some σ ∧ σ ∉ qs ∧
    ((πs.take x.2.2.2.val).filter fun π => π ∉ qs).head? = some σ ∧
    ∀ j < x.2.1.val, ∀ π, πs[j]? = some π → π ∈ qs ∧ (R π).rep.isEmptyB = false) ∧
  ∃ X, x.1.val = more.val ++ X ∧
    List.Forall₂ (PlaceRep nodes heap) X (((πs.take x.2.2.2.val).filter fun π => π ∉ qs).drop 1)

open Classical in
/-- **The loop of `need_in_order`**: it reads the places in order up to and with the first place
given with an empty set (`readPrefix`). -/
theorem need_in_order_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (more : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + πs.length ≤ Usize.max) :
    eval.query.astep.need_in_order_loop rr ps more (Slice.len ps) false 0#usize ⦃ r =>
      ∃ k : Usize, InOrderInv nodes heap qs R πs more (r.1, r.2.1, r.2.2, k) ∧
        readPrefix qs R πs = πs.take k.val ∧
        (r.2.2 = false → k.val = πs.length) ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  have hlenv : (Slice.len ps).val = πs.length := by
    have := Slice.len_val ps
    rw [← hlen]; scalar_tac
  unfold eval.query.astep.need_in_order_loop
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.outcome.Place × Usize × Bool × Usize =>
      πs.length + 1 - x.2.2.2.val)
    (inv := InOrderInv nodes heap qs R πs more)
  · rintro ⟨mo, first, empty, k⟩ ⟨hk, hE, hNE, hF, hNF, X, hX, hXr⟩
    dsimp only at hk hE hNE hF hNF hX hXr ⊢
    unfold eval.query.astep.need_in_order_loop.body
    cases empty with
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨k, ⟨hk, hE, hNE, hF, hNF, X, hX, hXr⟩, (hE rfl).1, fun h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hns := hNE rfl
      by_cases hlt : k < Slice.len ps
      · have hlt' : k.val < πs.length := by
          have := Slice.len_val ps
          rw [← hlen]; scalar_tac
        obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
        obtain ⟨p, hpe, hpr⟩ := Lists.forall₂_getElem?_right hp hρ
        have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
          rw [List.take_add_one, hρ]; rfl
        simp only [hlt, ↓reduceIte, Lists.slice_index_ok _ _ _ hpe, bind_ok]
        obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (given_empty_spec hn hw h hpr)
        rw [ho, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        have hXl : X.length ≤ k.val := by
          have h1 := hXr.length_eq
          have h2 := List.length_filter_le (fun π => decide (π ∉ qs)) (πs.take k.val)
          simp only [List.length_take, List.length_drop] at h1 h2
          omega
        cases o with
        | some e =>
          obtain ⟨hin, he⟩ := hos e rfl
          simp only [bind_ok, hk1, Std.uncurry_apply_pair, spec_ok]
          unfold InOrderInv
          dsimp only
          have hfil : ((πs.take k1.val).filter fun π => π ∉ qs) =
              ((πs.take k.val).filter fun π => π ∉ qs) := by
            rw [hk1', htake, List.filter_append]
            simp [hin]
          refine ⟨⟨by omega, fun he1 => ⟨?_, ?_⟩, fun he1 => ?_, fun hf => ?_, fun hf => ?_,
            X, hX, by rw [hfil]; exact hXr⟩, by omega⟩
          · rw [hk1', htake]
            conv_lhs => rw [← List.take_append_drop (k.val + 1) πs, htake, List.append_assoc]
            exact readPrefix_append_stop hns ⟨hin, by rw [← he]; exact he1⟩ _
          · exact ⟨ρ, by rw [hk1', htake]; simp, hin, by rw [← he]; exact he1⟩
          · rw [hk1', htake]
            intro π hπ
            rcases List.mem_append.mp hπ with h' | h'
            · exact hns π h'
            · rw [List.mem_singleton.mp h']
              intro hs
              rw [hs.2] at he
              rw [he] at he1
              cases he1
          · rw [hk1', htake]
            intro π hπ
            rcases List.mem_append.mp hπ with h' | h'
            · exact hF hf π h'
            · rw [List.mem_singleton.mp h']
              exact hin
          · obtain ⟨hlt1, σ, hσ, hσq, hhd, hpre⟩ := hNF hf
            exact ⟨by omega, σ, hσ, hσq, by rw [hfil]; exact hhd, hpre⟩
        | none =>
          have hnin : ρ ∉ qs := hon.mp rfl
          have hfil : ((πs.take k1.val).filter fun π => π ∉ qs) =
              ((πs.take k.val).filter fun π => π ∉ qs) ++ [ρ] := by
            rw [hk1', htake, List.filter_append]
            simp [hnin]
          have hns1 : ∀ π ∈ πs.take k1.val, ¬ Stops qs R π := by
            rw [hk1', htake]
            intro π hπ
            rcases List.mem_append.mp hπ with h' | h'
            · exact hns π h'
            · rw [List.mem_singleton.mp h']
              exact fun hs => hnin hs.1
          by_cases hfe : first = Slice.len ps
          · have hfv : first.val = πs.length := by rw [hfe, hlenv]
            have hall := hF hfv
            have hnil : ((πs.take k.val).filter fun π => π ∉ qs) = [] := by
              rw [List.filter_eq_nil_iff]
              intro π hπ
              simpa using hall π hπ
            rw [hnil] at hXr
            have hX0 : X = [] := by
              cases hXr
              rfl
            simp only [hfe, ↓reduceIte, bind_ok, hk1, Std.uncurry_apply_pair, spec_ok]
            unfold InOrderInv
            dsimp only
            refine ⟨⟨by omega, fun h => (by cases h), fun _ => hns1, fun hf' => ?_, fun _ => ?_,
              [], by rw [hX, hX0], by rw [hfil, hnil]; exact .nil⟩, by omega⟩
            · exact absurd hf' (by omega)
            · refine ⟨by omega, ρ, hρ, hnin, by rw [hfil, hnil]; rfl, fun j hj π hπ => ?_⟩
              have hm : π ∈ πs.take k.val :=
                List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hπ)
              refine ⟨hall π hm, ?_⟩
              cases hb : (R π).rep.isEmptyB
              · rfl
              · exact absurd ⟨hall π hm, hb⟩ (hns π hm)
          · have hfv : first.val ≠ πs.length := fun h' => hfe (by
              apply UScalar.eq_of_val_eq
              rw [h', hlenv])
            obtain ⟨hlt1, σ, hσ, hσq, hhd, hpre⟩ := hNF hfv
            simp only [hfe, ↓reduceIte]
            obtain ⟨m1, hm1, hm1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec mo p (by
              rw [hX]; simp; omega))
            simp only [hm1, bind_ok, hk1, Std.uncurry_apply_pair, spec_ok]
            unfold InOrderInv
            dsimp only
            have hne : ((πs.take k.val).filter fun π => π ∉ qs) ≠ [] := by
              intro h0
              rw [h0] at hhd
              cases hhd
            refine ⟨⟨by omega, fun h => (by cases h), fun _ => hns1, fun hf' => absurd hf' hfv,
              fun _ => ⟨by omega, σ, hσ, hσq, ?_, hpre⟩, X ++ [p], ?_, ?_⟩, by omega⟩
            · rw [hfil]
              obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
              rw [hy] at hhd ⊢
              exact hhd
            · rw [hm1v, hX, List.append_assoc]
            · rw [hfil]
              obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
              rw [hy] at hXr ⊢
              simpa using List.rel_append hXr (.cons hpr .nil)
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hge : πs.length ≤ k.val := by
          have := Slice.len_val ps
          rw [← hlen]; scalar_tac
        have hkl : k.val = πs.length := by omega
        refine ⟨k, ⟨hk, hE, hNE, hF, hNF, X, hX, hXr⟩, ?_, fun _ => hkl⟩
        rw [List.take_of_length_le hge] at hns ⊢
        exact readPrefix_self hns
  · unfold InOrderInv
    dsimp only
    refine ⟨Nat.zero_le _, fun h => (by cases h), fun _ π hπ => (by simp at hπ),
      fun _ π hπ => (by simp at hπ), fun h => absurd hlenv h, [], by simp, ?_⟩
    simp

open Classical in
/-- **`need_in_order`**: the places a strict rule reads in order, up to and with the first place
given with an empty set (`readPrefix`). `Ok true` when every place is given with a set that is not
empty; `Ok false` when a place given has an empty set and every place before it is given; else the
first place without a set is the error, every place before it given with a set that is not empty,
and the later ones without a set, up to the first empty set, go to `more`, in order. -/
theorem need_in_order_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (more : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + πs.length ≤ Usize.max) :
    eval.query.astep.need_in_order rr ps more ⦃ r =>
      ∃ miss : List eval.outcome.Place,
        List.Forall₂ (PlaceRep nodes heap) miss ((readPrefix qs R πs).filter fun π => π ∉ qs) ∧
        (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧ (∀ s, r.1 ≠ .Err (.Stop s)) ∧
        (∀ q, r.1 = .Err (.Need q) → ∃ k : Nat, ps.val[k]? = some q ∧ FirstMissing qs πs k ∧
          ∀ j < k, ∀ ρ, πs[j]? = some ρ → (R ρ).rep.isEmptyB = false) ∧
        (r.1 = .Ok true → ∀ ρ ∈ πs, ρ ∈ qs ∧ (R ρ).rep.isEmptyB = false) ∧
        (r.1 = .Ok false → ∃ ρ ∈ πs, Stops qs R ρ) ∧
        r.2.val = more.val ++ miss.drop 1 ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  have hlenv : (Slice.len ps).val = πs.length := by
    have := Slice.len_val ps
    rw [← hlen]; scalar_tac
  unfold eval.query.astep.need_in_order
  refine spec_bind (need_in_order_loop_spec hn hw h hp more hroom) ?_
  rintro ⟨mo, first, empty⟩ ⟨k, ⟨hk, hE, hNE, hF, hNF, X, hX, hXr⟩, hrp, hkl⟩
  dsimp only at hk hE hNE hF hNF hX hXr hrp hkl
  simp only [Std.uncurry_apply_pair]
  rw [← hrp] at hXr
  by_cases hlt : first < Slice.len ps
  · have hfv : first.val ≠ πs.length := by
      have : first.val < (Slice.len ps).val := hlt
      omega
    obtain ⟨hlt1, σ, hσ, hσq, hhd, hpre⟩ := hNF hfv
    rw [← hrp] at hhd
    obtain ⟨q, hqe, hqr⟩ := Lists.forall₂_getElem?_right hp hσ
    simp only [hlt, ↓reduceIte, Lists.slice_index_ok _ _ _ hqe, bind_ok, spec_ok]
    obtain ⟨y, ys, hy⟩ : ∃ y ys, ((readPrefix qs R πs).filter fun π => π ∉ qs) = y :: ys := by
      cases hc : ((readPrefix qs R πs).filter fun π => π ∉ qs) with
      | nil => rw [hc] at hhd; cases hhd
      | cons y ys => exact ⟨y, ys, rfl⟩
    rw [hy] at hhd hXr
    cases hhd
    refine ⟨q :: X, by rw [hy]; exact .cons hqr hXr, fun q' => ?_, by simp, fun q' hq' => ?_,
      fun h' => (by cases h'), fun h' => (by cases h'), by rw [hX]; rfl⟩
    · simp only [core.result.Result.Err.injEq, eval.query.table.Halt.Need.injEq, List.head?_cons,
        Option.some.injEq]
    · cases hq'
      exact ⟨first.val, hqe, ⟨⟨σ, hσ, hσq⟩, fun j hj π hπ => (hpre j hj π hπ).1⟩,
        fun j hj π hπ => (hpre j hj π hπ).2⟩
  · have hfv : first.val = πs.length := by
      have : ¬ first.val < (Slice.len ps).val := hlt
      have h1 : first.val = πs.length ∨ first.val < k.val := by
        by_cases hh : first.val = πs.length
        · exact Or.inl hh
        · exact Or.inr (hNF hh).1
      omega
    have hall := hF hfv
    rw [← hrp] at hall
    have hnil : ((readPrefix qs R πs).filter fun π => π ∉ qs) = [] := by
      rw [List.filter_eq_nil_iff]
      intro π hπ
      simpa using hall π hπ
    rw [hnil] at hXr
    have hX0 : X = [] := by
      cases hXr
      rfl
    simp only [hlt, ↓reduceIte, spec_ok]
    refine ⟨[], by rw [hnil]; exact .nil, fun q => (by simp), (by simp), fun q hq => (by cases hq), fun h' => ?_, fun h' => ?_,
      by rw [hX, hX0]; rfl⟩
    · have he : empty = false := by
        simp only [core.result.Result.Ok.injEq, decide_eq_true_eq] at h'
        cases empty
        · rfl
        · exact absurd h' (by simp)
      have hk' := hkl he
      have hns := hNE he
      rw [hrp] at hall
      rw [List.take_of_length_le (by omega)] at hns hall
      intro ρ hρ
      refine ⟨hall ρ hρ, ?_⟩
      cases hb : (R ρ).rep.isEmptyB
      · rfl
      · exact absurd ⟨hall ρ hρ, hb⟩ (hns ρ hρ)
    · have he : empty = true := by
        simp only [core.result.Result.Ok.injEq] at h'
        cases empty
        · exact absurd h' (by simp)
        · rfl
      obtain ⟨-, ρ, hρ, hs⟩ := hE he
      exact ⟨ρ, List.mem_of_mem_take hρ, hs⟩

/-! ## `abstract_member` -/

/-- The member places of the instances of a rep, in order. -/
def memberPlaces (P : Program) (l : Nat) (a : ARep) : List Place :=
  a.parts.insts.filterMap (memberPlace P l)

theorem forall₂_filterMap {f : Instance → Option Place} :
    ∀ {js : List Instance} {πs : List Place}, List.Forall₂ (fun j ρ => f j = some ρ) js πs →
      πs = js.filterMap f
  | _, _, .nil => rfl
  | _, _, .cons h t => by
    rw [List.filterMap_cons, h]
    exact congrArg _ (forall₂_filterMap t)

theorem mem_memberPlaces {w : Late.World} {σ : Place} {a : ARec} (hR : Late.ARec.Rep w σ a) (l : Nat)
    (ρ : Place) :
    ρ ∈ memberPlaces w.ctx.prog l a.rep ↔ ∃ j D m, Late.MayOut w σ (.val (.inst j)) ∧
      w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
      ρ = ⟨j.frame l, m.expr⟩ := by
  simp only [memberPlaces, List.mem_filterMap, memberPlace, Option.bind_eq_some_iff,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hj, D, hD, m, hm, rfl⟩
    exact ⟨j, D, m, (hR.insts j).mpr hj, hD, hm, rfl⟩
  · rintro ⟨j, D, m, hj, hD, hm, rfl⟩
    exact ⟨j, (hR.insts j).mp hj, D, hD, m, hm, rfl⟩

theorem memR_iff {w : Late.World} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {a : ARec} (hR : Late.ARec.Rep w ⟨Φ, e⟩ a) (ρ : Place) :
    MemR w ⟨Φ, e⟩ (memberPlaces w.ctx.prog l a.rep) ρ ↔
      MemberRead w ⟨Φ, .project e l ds ty⟩ ρ := by
  constructor
  · rintro ⟨ρ', hρ', ⟨o, ho⟩, h⟩
    obtain ⟨j, D, m, hj, hD, hm, rfl⟩ := (mem_memberPlaces hR l ρ').mp hρ'
    exact ⟨Φ, e, l, ds, ty, j, D, m, o, rfl, hj, hD, hm, ho, h⟩
  · rintro ⟨Φ', e', l', ds', ty', j, D, m, o, he, hj, hD, hm, ho, h⟩
    cases he
    exact ⟨_, (mem_memberPlaces hR l _).mpr ⟨j, D, m, hj, hD, hm, rfl⟩, ⟨o, ho⟩, h⟩

theorem memT_exact {w : Late.World} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {a : ARec} (hR : Late.ARec.Rep w ⟨Φ, e⟩ a) {C : ARep}
    (h : Exact (Clo (MemT w (memberPlaces w.ctx.prog l a.rep))) C) :
    Exact (Clo (MemberOut w ⟨Φ, .project e l ds ty⟩)) C := by
  refine exact_congr (clo_congr (fun o => ?_)) h
  rw [memberOut_iff (mem_memberPlaces hR l)]
  rfl

open Classical in
/-- The place that `abstract_member` needs: the operand when it has no set; else the first member
place with none, and the others with none are added to `more`. -/
def MemberNeeds (nodes : List ir.program.Node) (w : Late.World) (qs : List Place) (R : Place → ARec)
    (Φ : Frame) (e : Expr) (lab : Nat) (heap' : eval.heap.Heap)
    (more more' : alloc.vec.Vec eval.outcome.Place) (q : eval.outcome.Place) : Prop :=
  (⟨Φ, e⟩ ∉ qs ∧ PlaceRep nodes heap' q ⟨Φ, e⟩ ∧ more'.val = more.val) ∨
    (⟨Φ, e⟩ ∈ qs ∧ ∃ miss : List eval.outcome.Place,
      List.Forall₂ (PlaceRep nodes heap') miss
        ((memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter fun π => π ∉ qs) ∧
      miss.head? = some q ∧ more'.val = more.val ++ miss.drop 1)

open Classical in
/-- **`abstract_member`** (the representation premises for `AStep.member`): when the operand has no set it is the
error; when some member places have none, the first is the error and the others go to `more`;
otherwise the rep is exact for the closure of the outcomes of `AStep.member` and the reads, each
once, are those of `AStep.member`. -/
theorem abstract_member_spec {w : Late.World} {ctx : eval.context.Ctx}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hp : ProgramRep ctx.program w.ctx.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {rr : eval.query.astep.ReadReps} {qs : List Place} {R : Place → ARec}
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr qs R)
    (hA : ∀ ρ ∈ qs, Late.ARec.Rep w ρ (R ρ)) {place : eval.outcome.Place} {Φ : Frame} {e : Expr}
    {lab : Nat} {ds : Finset Nat} {ty : Ty}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .project e lab ds ty⟩)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hmem : ∀ j, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∃ ρ, memberPlace w.ctx.prog lab j = some ρ)
    (hfit : Fit heap 5) (hroomm : more.val.length ≤ Usize.max / 8) :
    eval.query.astep.abstract_member ctx heap rr place more ⦃ r =>
      Kept ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ q, r.1 = .Err (.Need q) → MemberNeeds ctx.program.exprs.nodes.val w qs R Φ e lab r.2.1 more
        r.2.2 q) ∧
      (∀ s, r.1 = .Err (.Stop s) → s = .Index) ∧
      ∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧ Fit r.2.1 0 ∧
        ∃ C rs, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep C ∧
        Exact (Clo (MemberOut w ⟨Φ, .project e lab ds ty⟩)) C ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rs ∧ rs.Nodup ∧
        (∀ ρ, ρ ∈ rs ↔ MemberRead w ⟨Φ, .project e lab ds ty⟩ ρ) ∧
        rs.length ≤ Usize.max / 4 ⦄ := by
  obtain ⟨hfr, hex⟩ := hpl
  cases hex with
  | project hnode he hl hs ht =>
  rename_i j u dsv t
  unfold eval.query.astep.abstract_member
  rw [s1_node_index ctx place _ hnode, bind_ok]
  simp only
  have hσ : PlaceRep ctx.program.exprs.nodes.val heap { place with expr := j } ⟨Φ, e⟩ :=
    ⟨hfr, he⟩
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hσ)
  rw [ho, bind_ok]
  by_cases hin : (⟨Φ, e⟩ : Place) ∈ qs
  swap
  · have : o = none := hon.mpr hin
    subst this
    simp only [spec_ok]
    exact ⟨Kept.refl hw hcs, fun q hq => by cases hq; exact Or.inl ⟨hin, hσ, rfl⟩,
      fun s hs => (nomatch hs), fun res hres => (nomatch hres)⟩
  obtain ⟨x, rfl⟩ : ∃ x, o = some x := Option.ne_none_iff_exists'.mp (fun h' => (hon.mp h') hin)
  obtain ⟨-, hxr⟩ := hos x rfl
  have hσA := hA _ hin
  have hbig : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hinsts : (R ⟨Φ, e⟩).rep.parts.insts.length ≤ heap.cells.val.length := repRep_insts_le hxr
  unfold Fit at hfit
  have hπl : (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).length ≤
      (R ⟨Φ, e⟩).rep.parts.insts.length := List.length_filterMap_le _ _
  rcases x with parts | sv | ⟨fl, parts⟩
  on_goal 1 =>
    obtain ⟨P, hP, hPr⟩ := repRep_top hxr
    obtain ⟨v, hve, hvv⟩ := spec_imp_exists (member_insts_spec parts)
    simp only [hve, bind_ok]
    obtain ⟨is, his, hf⟩ := hPr.2.1
    have hv : List.Forall₂ (fun i j => ValueRep ctx.program.exprs.nodes.val heap i.val (.inst j))
        v.val (R ⟨Φ, e⟩).rep.parts.insts := by
      rw [hvv, hP]
      rw [← his.1] at hf
      exact List.forall₂_map_left_iff.mp hf
  on_goal 2 =>
    obtain ⟨r0, hP, -⟩ := repRep_single hxr
    simp only
    rw [member_loop3_eq, member_loop4_eq]
    have hv : List.Forall₂ (fun i j => ValueRep ctx.program.exprs.nodes.val heap i.val (.inst j))
        (alloc.vec.Vec.new Usize).val (R ⟨Φ, e⟩).rep.parts.insts := by
      rw [hP]
      exact .nil
    generalize alloc.vec.Vec.new Usize = v at hv ⊢
  on_goal 3 =>
    obtain ⟨P, hP, hPr⟩ := repRep_plain hxr
    rw [member_loop5_eq]
    obtain ⟨v, hve, hvv⟩ := spec_imp_exists (member_insts_spec parts)
    simp only [hve, bind_ok]
    obtain ⟨is, his, hf⟩ := hPr.2.1
    have hv : List.Forall₂ (fun i j => ValueRep ctx.program.exprs.nodes.val heap i.val (.inst j))
        v.val (R ⟨Φ, e⟩).rep.parts.insts := by
      rw [hvv, hP]
      rw [← his.1] at hf
      exact List.forall₂_map_left_iff.mp hf
    rw [member_loop6_eq, member_loop7_eq]
  all_goals
    obtain ⟨⟨heap1, mps⟩, hl1e, hx1, hw1, hcs1, hcl1, πs, hπ1, hπs⟩ := spec_imp_exists
      (member_places_spec hp hT hI hw hcs hl hv (fun j hj => hmem j ((hσA.insts j).mpr hj))
        (by omega))
    simp only [hl1e, bind_ok, Std.uncurry_apply_pair]
    obtain rfl : πs = memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep := forall₂_filterMap hπs
    dsimp only at hx1 hw1 hcs1 hcl1 hπ1
    have hk1 : Kept ctx.program.exprs.nodes.val heap heap1 := ⟨hx1, hw1, hcs1⟩
    obtain ⟨rr1, hrr1, hrm⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap1.cells))
    rw [hrr1, bind_ok]
    cases rr1 with
    | Err hh =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      dsimp only at hrm
      subst hrm
      exact ⟨hk1, fun q hq => (nomatch hq), fun s hs => by cases hs; rfl,
        fun res hres => (nomatch hres)⟩
    | Ok u0 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hfit1 : heap1.cells.val.length ≤ Usize.max / 8 := by simpa using hrm
    have h1 := readRepsRep_mono hx1 h
    have hπ1' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1)
        (alloc.vec.Vec.deref mps).val (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep) := by
      rw [s1_deref_val]
      exact hπ1
    obtain ⟨⟨r1, more1⟩, hne, miss, hmiss, hok, herr, hns, hmore⟩ := spec_imp_exists
      (need_all_spec hn hw1 h1 hπ1' more (by omega))
    simp only [hne, bind_ok, uncurry]
    dsimp only at hok herr hns hmore
    cases r1 with
    | Err hh =>
      cases hh with
      | Stop s => exact absurd rfl (hns s)
      | Need q =>
      simp only [bind_ok, from_halt, spec_ok]
      exact ⟨hk1, fun q' hq' => by
          cases hq'; exact Or.inr ⟨hin, miss, hmiss, (herr q).mp rfl, hmore⟩,
        fun s hs => (nomatch hs), fun res hres => (nomatch hres)⟩
    | Ok u =>
      simp only [bind_ok]
      have hmn : miss = [] := hok.mp rfl
      subst hmn
      have hall : ∀ ρ ∈ memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep, ρ ∈ qs := by
        have hnil := List.forall₂_nil_left_iff.mp hmiss
        intro ρ hρ
        by_contra hc
        have : ρ ∈ (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter fun π => π ∉ qs :=
          List.mem_filter.mpr ⟨hρ, by simpa using hc⟩
        rw [hnil] at this
        cases this
      obtain ⟨g0, hg0, hg0r⟩ := spec_imp_exists
        (gathered_new_spec ctx.program.exprs.nodes.val heap1)
      rw [hg0, bind_ok]
      refine spec_bind (member_join_spec hn hw1 h1 hA (fr := place.frame) (ex := j) (σ := ⟨Φ, e⟩)
        ⟨Lists.frameMono hx1 hfr, he⟩ hπ1 hall (by omega) (by omega) hg0r) ?_
      rintro g1 ⟨C, rs, hC, hCx, hrs, hnd, hrr, -, hrl⟩
      simp only [eval.query.astep.Gathered.into_result, bind_ok, spec_ok]
      refine ⟨hk1, fun q hq => (nomatch hq), fun s hs => (nomatch hs), fun res hres => ?_⟩
      cases hres
      refine ⟨by simpa using hmore, by simpa [Fit] using hfit1, C, rs, hC, memT_exact hσA hCx, hrs,
        hnd, fun ρ => (hrr ρ).trans (memR_iff hσA ρ), ?_⟩
      have := hx1.1.length_le
      omega

end Lemma.Link.QuerySearch
