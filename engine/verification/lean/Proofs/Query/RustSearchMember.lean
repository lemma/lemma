module
public import Proofs.Query.DirectOperators

public import Proofs.Query.DirectListOps
public import Proofs.Query.RustSearchFold
public import Proofs.Query.WorldRecall
public import Proofs.Machine.Roots
public import Proofs.Steps.GivenContext
public import Proofs.Steps.GivenAccess
public import Proofs.Common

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

/-- Distinct cells stand for distinct values in a well-formed heap. -/
theorem forall₂_valueRep_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {α : Type} {f : α → Value} :
    ∀ {ls : List Nat} {vs : List α},
      List.Forall₂ (fun i v => ValueRep nodes heap i (f v)) ls vs → ls.Nodup → vs.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _, _, .cons h t, hn => by
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun hv => ?_, forall₂_valueRep_nodup hw t hn.2⟩
    obtain ⟨i', hi', hr⟩ := Lemma.Ir.FFold.forall₂_right_mem t hv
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

/-- **The size of a join** of the Rust: at most the ids of both reps. -/
theorem same_join_size {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {r : eval.query.table.Rep} {C : ARep} (hC : RepRep nodes heap r C)
    (eqv : Value → Value → Bool) {A B : ARep} (hs : ARep.Same C (ARep.join eqv A B)) :
    C.size ≤ A.size + B.size := by
  obtain ⟨n1, n2, n3⟩ := repRep_parts_nodup hw hC
  obtain ⟨s1, s2, s3⟩ := Lemma.Ir.ARep.Same.parts hs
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
/-- **The projection join**: the reps of the member places `πs` that have an
outcome are joined, and the operand `σ` and those places are read. -/
theorem member_join_spec {w : Late.World} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) {fr ex : Usize} {σ : Place}
    (hσ : PlaceRep nodes heap { frame := fr, expr := ex } σ)
    {mps : Slice eval.outcome.Place} {πs : List Place}
    (hm : List.Forall₂ (PlaceRep nodes heap) mps.val πs) (hin : ∀ ρ ∈ πs, ρ ∈ ps)
    (hroom : 6 * heap.cells.val.length + 2 ≤ Usize.max)
    (hroomr : 2 * πs.length + 2 ≤ Usize.max)
    {g : eval.query.astep.Gathered} (hg : GatheredRep nodes heap g ARep.empty [] false)
    {M : Type} (ix : eval.table.IndexBuffer M) (slots : plan.typing.Slot M eval.outcome.Place)
    (state : M) (active : M → Prop) (denied : M → eval.storage.Stop → Prop) (start : active state)
    (join : ∀ s g A rs r B dst, active s → GatheredRep nodes heap g A rs g.any →
      RepRep nodes heap r B → eval.query.table.Rep.join g.rep r = ok dst →
      ∃ next, (eval.query.astep.Gathered.try_join_rep ix g r s =
        ok (.Ok (),{g with rep := dst,any := true},next) ∧ active next) ∨
        ∃ reason discarded, eval.query.astep.Gathered.try_join_rep ix g r s =
          ok (.Err reason,discarded,next) ∧ denied next reason)
    (read : ∀ s g A rs p ρ dst, active s → GatheredRep nodes heap g A rs true →
      PlaceRep nodes heap p ρ → rs.length < 2 * πs.length →
      Lemma.Link.QueryLists.directRead g p = ok dst →
      ∃ next, (eval.query.astep.Gathered.try_read ix slots g p s = ok (.Ok (),dst,next) ∧
        active next) ∨ ∃ reason discarded, eval.query.astep.Gathered.try_read ix slots g p s =
          ok (.Err reason,discarded,next) ∧ denied next reason) :
    eval.query.astep.project_results_loop ix slots rr ⟨fr,ex⟩ mps state g 0#usize ⦃ r =>
      (active r.2 ∧ eval.query.astep.project_results_loop directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ⟨fr,ex⟩ mps () g 0#usize = ok (r.1,()) ∧ ∃ g' : eval.query.astep.AResult, r.1 = .Ok g' ∧
      ∃ C rs, RepRep nodes heap g'.rep C ∧ Exact (Clo (MemT w πs)) C ∧
        List.Forall₂ (PlaceRep nodes heap) g'.reads.val rs ∧ rs.Nodup ∧
        (∀ ρ, ρ ∈ rs ↔ MemR w σ πs ρ) ∧ C.size ≤ (πs.map fun ρ => (R ρ).rep.size).sum ∧
        rs.length ≤ 2 * πs.length) ∨ ∃ reason, r.1 = .Err reason ∧ denied r.2 reason ⦄ := by
  have hlen : mps.val.length = πs.length := hm.length_eq
  have heqv : ∀ r s : Value, r.Rigid → s.Rigid →
      ((fun x y => @decide (x = y) (Classical.propDecidable _)) r s = true ↔ r = s) :=
    fun r s _ _ => by simp
  generalize first : eval.query.astep.project_results_loop directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ⟨fr,ex⟩ mps () g 0#usize = direct
  unfold eval.query.astep.project_results_loop
  apply loop.spec_decr_nat
    (measure := fun x : M × eval.query.astep.Gathered × Usize => πs.length - x.2.2.val)
    (inv := fun x => active x.1 ∧ eval.query.astep.project_results_loop directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ⟨fr,ex⟩ mps () x.2.1 x.2.2 = direct ∧ x.2.2.val ≤ πs.length ∧ ∃ C rs, RepRep nodes heap x.2.1.rep C ∧
      Exact (Clo (MemT w (πs.take x.2.2.val))) C ∧
      C.size ≤ ((πs.take x.2.2.val).map fun ρ => (R ρ).rep.size).sum ∧
      SeenRep nodes heap x.2.1.reads.val x.2.1.seen rs ∧ rs.length ≤ 2 * x.2.2.val ∧
      ∀ ρ, ρ ∈ rs ↔ MemR w σ (πs.take x.2.2.val) ρ)
  · rintro ⟨s,g1,k⟩ ⟨ready,same,hk, C, rs, hC, hx, hsz, hs, hl, hr⟩
    dsimp only at hk hC hx hsz hs hl hr ⊢
    unfold eval.query.astep.project_results_loop.body
    unfold eval.query.astep.project_results_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.project_results_loop.body] at same
    by_cases hlt : ¬ k ≥ Slice.len mps
    · have hlt' : k.val < πs.length := by
        have := Slice.len_val mps
        rw [← hlen]; scalar_tac
      obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hp, hpr⟩ := Lemma.Link.forall₂_getElem?' hm hρ
      have hρm : ρ ∈ πs := List.mem_of_getElem? hρ
      have hρA := hA ρ (hin ρ hρm)
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρ]; rfl
      have hsum : ((πs.take k.val).map fun ρ => (R ρ).rep.size).sum + (R ρ).rep.size ≤
          (πs.map fun ρ => (R ρ).rep.size).sum := by
        have := sum_take_le (fun ρ => (R ρ).rep.size) πs (k.val + 1)
        rw [htake, List.map_append, List.sum_append] at this
        simpa using this
      simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hp, bind_ok]
      obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hpr)
      rw [ho, bind_ok]
      obtain ⟨x, rfl⟩ : ∃ x, o = some x :=
        Option.ne_none_iff_exists'.mp (fun h' => (hon.mp h') (hin ρ hρm))
      obtain ⟨-, hxr⟩ := hos x rfl
      simp only
      obtain ⟨b, hb, hbr⟩ := spec_imp_exists (rep_is_empty_spec hxr)
      rw [hb, bind_ok]
      simp only [hlt,↓reduceIte,Lemma.Link.typ_slice_index _ _ _ hp,bind_ok,ho,hb] at same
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
        simp only [↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        dsimp only
        simp only [↓reduceIte,hk1,bind_ok] at same
        refine ⟨⟨ready,same,by omega, C, rs, hC, ?_, ?_, hs, by omega, fun ρ' => ?_⟩, by omega⟩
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
          (by have := Lemma.Link.WorldEnsure.repRep_size hC; have := Lemma.Link.WorldEnsure.repRep_size hxr; omega))
        have hsz' := same_join_size hw hC' _ hCs
        have hjx : Exact (Clo (Union (MemT w (πs.take k.val)) (Late.MayOut w ρ)))
            (ARep.join (fun x y => @decide (x = y) (Classical.propDecidable _)) C (R ρ).rep) :=
          join_exact_clo heqv hx (exact_clo (rep_exact hρA))
        have hgr : GatheredRep nodes heap { g1 with rep := rj, any := true } C' rs true :=
          ⟨hC', hs, rfl⟩
        obtain ⟨g2, hg2e, hg2, hg2r⟩ := spec_imp_exists (gathered_read_spec hn hw hgr hσ (by omega))
        obtain ⟨g3, hg3e, hg3, hg3r⟩ := spec_imp_exists (gathered_read_spec hn hw hg2 hpr
          (by have := length_addRead rs σ; omega))
        obtain ⟨s1,⟨write1,ready1⟩ | ⟨reason,discarded,write1,stop⟩⟩ :=
          join s g1 C rs x _ rj ready ⟨hC,hs,rfl⟩ hxr hrj
        case inr =>
          simp [write1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,spec_ok,stop]
        simp only [write1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨s2,⟨write2,ready2⟩ | ⟨reason,discarded,write2,stop⟩⟩ :=
          read s1 _ _ _ _ _ _ ready1 hgr hσ (by omega) hg2e
        case inr =>
          simp [write2,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,spec_ok,stop]
        simp only [write2,uncurry,bind_ok]
        obtain ⟨s3,⟨write3,ready3⟩ | ⟨reason,discarded,write3,stop⟩⟩ :=
          read s2 _ _ _ _ _ _ ready2 hg2 hpr (by have := length_addRead rs σ; omega) hg3e
        case inr =>
          simp [write3,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,spec_ok,stop]
        simp only [write3,uncurry,bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        dsimp only
        have l1 := length_addRead rs σ
        have l2 := length_addRead (if σ ∈ rs then rs else rs ++ [σ]) ρ
        have joined := direct_copy_result (call := eval.query.table.Rep.try_join directIds g1.rep x ()) hrj
        simp only [Bool.false_eq_true,↓reduceIte,eval.query.astep.Gathered.try_join_rep,joined,
          bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,direct_read,hg2e,hg3e,hk1] at same
        refine ⟨⟨ready3,same,by omega, C', _, hg3.1, ?_, ?_, hg3.2.1, by omega, fun ρ' => ?_⟩, by omega⟩
        · rw [hk1', htake]
          refine exact_same (Lemma.Ir.ARep.Same.symm' hCs) (exact_congr (clo_congr (fun o => ?_)) hjx)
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
    · simp only [not_not.mp hlt,↓reduceIte,eval.query.astep.Gathered.into_result,bind_ok,spec_ok]
      have hge : πs.length ≤ k.val := by
        have := Slice.len_val mps
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hx hr hsz
      simp only [not_not.mp hlt,↓reduceIte,eval.query.astep.Gathered.into_result,bind_ok] at same
      exact .inl ⟨ready,same.symm,_,rfl,C, rs, hC, hx, hs.1, hs.2.1, hr, hsz, by omega⟩
  · refine ⟨start,first,by simp, ARep.empty, [], hg.1, ?_, by simp [ARep.size, ARep.parts, ARep.empty, AParts.empty,
      AParts.size], hg.2.1, by simp, fun ρ => ?_⟩
    · refine exact_congr (clo_congr (fun o => ?_)) exact_empty
      simp [MemT]
    · simp [MemR]

/-! ## The member places -/

/-- The place of the member `l` of the instance `j`, when its definition has the member. -/
def memberPlace (P : Program) (l : Nat) (j : Instance) : Option Place :=
  (P.definitions[j.definition]?).bind fun D => (D.member l).map fun m => ⟨j.frame l, m.expr⟩

/-- Projection: the place of the member of each instance, in order. -/
theorem member_places_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {l : Usize} {lab : Nat} (hl : NatRep l lab)
    {insts : Slice Usize} {js : List Instance}
    (hi : List.Forall₂ (fun i j => ValueRep ctx.program.exprs.nodes.val heap i.val (.inst j))
      insts.val js)
    (hmem : ∀ j ∈ js, ∃ ρ, memberPlace P lab j = some ρ)
    (hroom : heap.cells.val.length + js.length + 2 ≤ Usize.max)
    {M : Type} (buf : eval.cells.FrameBuffer M) (state : M)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (start : active state)
    (write : ∀ s (h : eval.heap.Heap) j id dst, active s → h.cells.val.length < heap.cells.val.length + js.length →
      eval.cells.make_frame h j (some l) = ok (id,dst) →
      ∃ next, (buf.frame s h j (some l) = ok (.Ok id,next,dst) ∧ active next) ∨
        ∃ reason h', buf.frame s h j (some l) = ok (.Err reason,next,h') ∧ denied next reason) :
    eval.query.astep.project_places_loop buf ctx.program ctx.annotations ctx.tables
      ctx.request heap l insts state (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ r =>
      (active r.2.2 ∧ eval.query.astep.project_places_loop plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer ctx.program ctx.annotations ctx.tables ctx.request heap l insts () (alloc.vec.Vec.new eval.outcome.Place) 0#usize = ok (r.1,r.2.1,()) ∧ HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧
        CellsSmall r.2.1 ∧ r.2.1.cells.val.length ≤ heap.cells.val.length + js.length ∧
        ∃ v πs, r.1 = .Ok v ∧ List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) v.val πs ∧
          List.Forall₂ (fun j ρ => memberPlace P lab j = some ρ) js πs) ∨
      ∃ reason, r.1 = .Err reason ∧ denied r.2.2 reason ⦄ := by
  have hlen : insts.val.length = js.length := hi.length_eq
  have hctx : (⟨ctx.program,ctx.annotations,ctx.tables,ctx.request⟩ : eval.context.Ctx) = ctx := rfl
  generalize first : eval.query.astep.project_places_loop plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer ctx.program ctx.annotations ctx.tables ctx.request heap l insts () (alloc.vec.Vec.new eval.outcome.Place) 0#usize = direct
  unfold eval.query.astep.project_places_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × M × alloc.vec.Vec eval.outcome.Place × Usize =>
      js.length - q.2.2.2.val)
    (inv := fun q => active q.2.1 ∧ eval.query.astep.project_places_loop plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer ctx.program ctx.annotations ctx.tables ctx.request q.1 l insts () q.2.2.1 q.2.2.2 = direct ∧ q.2.2.2.val ≤ js.length ∧ HeapExtends heap q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      q.1.cells.val.length ≤ heap.cells.val.length + q.2.2.2.val ∧
      ∃ πs, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1) q.2.2.1.val πs ∧
        List.Forall₂ (fun j ρ => memberPlace P lab j = some ρ) (js.take q.2.2.2.val) πs)
  · rintro ⟨h1, s, v, k⟩ ⟨ready,same,hk, hx, hw1, hcs1, hl1, πs, hv, hπs⟩
    dsimp only at hk hx hw1 hcs1 hl1 hv hπs ⊢
    unfold eval.query.astep.project_places_loop.body
    unfold eval.query.astep.project_places_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.project_places_loop.body] at same
    by_cases hlt : ¬ k ≥ Slice.len insts
    · have hlt' : k.val < js.length := by
        have := Slice.len_val insts
        rw [← hlen]; scalar_tac
      obtain ⟨j, hj⟩ : ∃ j, js[k.val]? = some j := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x, hxe, hxr⟩ := Lemma.Link.forall₂_getElem?' hi hj
      have hxr1 := gv_valueRep_ext hx hxr
      simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hxe, bind_ok]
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
      obtain ⟨id,h2,frame,hx2,hl2,hw2,hfr,hcs2⟩ :=
        Lemma.Machine.make_frame_small hI hw1 (by omega) hcs1 hJ
          (o := some l) (ol := some lab) hl
      obtain ⟨next,⟨call,live⟩ | ⟨reason,h',call,stop⟩⟩ :=
        write s h1 J id h2 ready (by omega) frame
      case inr =>
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,spec_ok,stop]
      simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      let pl : eval.outcome.Place := ⟨id,mr.expr⟩
      have hpr : PlaceRep ctx.program.exprs.nodes.val h2 pl ⟨j.frame lab,m.expr⟩ :=
        ⟨hfr,hmr.2.2.2.1⟩
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v pl (by
        have e1 := hv.length_eq
        have e2 := hπs.length_eq
        simp only [List.length_take] at e2
        omega))
      unfold pl at hv1
      rw [hv1, bind_ok]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hk1, bind_ok, spec_ok]
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      have htake : js.take (k.val + 1) = js.take k.val ++ [j] := by
        rw [List.take_add_one, hj]; rfl
      dsimp only
      simp only [hlt,↓reduceIte,Lemma.Link.typ_slice_index _ _ _ hxe,bind_ok,ho,hd,hctx,hr,
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,frame,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,hv1,hk1] at same
      refine ⟨⟨live,same,by omega, heapExtends_trans hx hx2, hw2, hcs2, by omega,
        πs ++ [⟨j.frame lab, m.expr⟩], ?_, ?_⟩, by omega⟩
      · rw [hv1v]
        exact List.rel_append (hv.imp fun _ _ hq => ⟨Lemma.Link.HeapSpec.heapExtends_frame hx2 hq.1, hq.2⟩)
          (.cons hpr .nil)
      · rw [hk1', htake]
        refine List.rel_append hπs (.cons ?_ .nil)
        simp [memberPlace, hD, hm]
    · simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have hge : js.length ≤ k.val := by
        have := Slice.len_val insts
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hπs
      simp only [not_not.mp hlt,↓reduceIte,bind_ok] at same
      exact .inl ⟨ready,same.symm,hx,hw1,hcs1,by omega,v,πs,rfl,hv,hπs⟩
  · exact ⟨start,first,by simp, heapExtends_refl heap, hw, hcs, by simp, [], by simp, by simp⟩

/-! ## `need_all` -/

open Classical in
/-- A projection carries its first missing place in the loop state.
Only later misses grow the caller's vector. The logical list records
all occurrences, even when several rows project the same member. -/
theorem projection_misses {M : Type} (b : plan.typing.Slot M eval.outcome.Place) {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (more : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + πs.length ≤ Usize.max)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (write : ∀ s (v : alloc.vec.Vec eval.outcome.Place) p dst, active s →
      v.val.length < more.val.length + πs.length → v.push p = ok dst →
      ∃ next, (b.store s v p = ok (.Ok (),next,dst) ∧ active next) ∨
        ∃ reason, b.store s v p = ok (.Err reason,next,v) ∧ denied next reason)
    (state : M) (start : active state) :
    eval.query.astep.try_need_all b rr ps more state ⦃ r =>
      (active r.2.2 ∧ eval.query.astep.try_need_all (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ps more () = ok (r.1,r.2.1,()) ∧ ∃ miss : List eval.outcome.Place,
        List.Forall₂ (PlaceRep nodes heap) miss (πs.filter fun π => π ∉ qs) ∧
        (r.1 = .Ok () ↔ miss = []) ∧ (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧
        (∀ s, r.1 ≠ .Err (.Stop s)) ∧ r.2.1.val = more.val ++ miss.drop 1) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2 reason ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  generalize firstCall : eval.query.astep.try_need_all (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ps more () = direct
  unfold eval.query.astep.try_need_all eval.query.astep.try_need_all_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × M × Option eval.outcome.Place × Usize =>
      πs.length - q.2.2.2.val)
    (inv := fun q => active q.2.1 ∧ eval.query.astep.try_need_all_loop (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ps q.1 () q.2.2.1 q.2.2.2 = direct ∧ q.2.2.2.val ≤ πs.length ∧ ∃ miss,
      List.Forall₂ (PlaceRep nodes heap) miss ((πs.take q.2.2.2.val).filter fun π => π ∉ qs) ∧
      q.2.2.1 = miss.head? ∧ q.1.val = more.val ++ miss.drop 1)
  · rintro ⟨v,s,first,k⟩ ⟨ready,same,hk,miss,hv,rfl,tail⟩
    dsimp only at ready hk hv tail ⊢
    unfold eval.query.astep.try_need_all_loop.body
    unfold eval.query.astep.try_need_all_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.try_need_all_loop.body] at same
    by_cases hlt : ¬ k ≥ Slice.len ps
    · have hlt' : k.val < πs.length := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpe, hpr⟩ := Lemma.Link.forall₂_getElem?' hp hρ
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρ]; rfl
      simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hpe, bind_ok]
      obtain ⟨found,hb,hbr⟩ := spec_imp_exists (readReps_has_spec hn hw h hpr)
      obtain ⟨k1,hk1,hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have next : k1.val = k.val + 1 := by simpa using hk1v
      rw [hb,bind_ok]
      simp only [hlt,↓reduceIte,Lemma.Link.typ_slice_index _ _ _ hpe,bind_ok,hb] at same
      cases found with
      | true =>
        have hin : ρ ∈ qs := hbr.mp rfl
        simp only [↓reduceIte,hk1,bind_ok,spec_ok,next]
        simp only [↓reduceIte,hk1,bind_ok] at same
        refine ⟨⟨ready,same,by omega,miss,?_,rfl,tail⟩,by omega⟩
        simpa [htake,hin] using hv
      | false =>
        have hin : ρ ∉ qs := fun h' => absurd (hbr.mpr h') (by simp)
        have rel : List.Forall₂ (PlaceRep nodes heap) (miss ++ [p])
            ((πs.take (k.val + 1)).filter fun π => π ∉ qs) := by
          simpa [htake,hin] using List.rel_append hv (.cons hpr .nil)
        have size : v.val.length < more.val.length + πs.length := by
          have := hv.length_eq
          have le := List.length_filter_le (fun π => decide (π ∉ qs)) (πs.take k.val)
          simp only [List.length_take] at le
          rw [tail,List.length_append,List.length_drop]
          omega
        cases miss with
        | nil =>
          simp only [List.head?_nil,core.option.Option.is_none,Option.isNone_none,Bool.false_eq_true,↓reduceIte,
            hk1,bind_ok,spec_ok,next]
          simp only [List.head?_nil,core.option.Option.is_none,Option.isNone_none,Bool.false_eq_true,↓reduceIte,hk1,bind_ok] at same
          exact ⟨⟨ready,same,by omega,[p],rel,rfl,tail⟩,by omega⟩
        | cons x xs =>
          obtain ⟨dst,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v p (by omega))
          obtain ⟨out,⟨call,live⟩ | ⟨reason,call,stop⟩⟩ := write s v p dst ready size push
          case inr =>
            simp [core.option.Option.is_none,call,uncurry,eval.query.astep.lists.allocated,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,spec_ok,stop]
          simp only [List.head?_cons,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
            call,bind_ok,uncurry,eval.query.astep.lists.allocated,
            core.result.Result.Insts.CoreOpsTry.branch,hk1,spec_ok,next]
          simp only [List.head?_cons,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
            plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push,bind_ok,uncurry,
            eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,hk1] at same
          refine ⟨⟨live,same,by omega,(x :: xs) ++ [p],rel,rfl,?_⟩,by omega⟩
          simp [eq,tail]
    · have hge : πs.length ≤ k.val := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hv
      cases miss with
      | nil =>
        simp only [not_not.mp hlt,↓reduceIte,List.head?_nil,spec_ok]
        simp only [not_not.mp hlt,↓reduceIte,List.head?_nil,bind_ok] at same
        exact .inl ⟨ready,same.symm,[],hv,by simp,by simp,by simp,tail⟩
      | cons x xs =>
        simp only [not_not.mp hlt,↓reduceIte,List.head?_cons,spec_ok]
        simp only [not_not.mp hlt,↓reduceIte,List.head?_cons,bind_ok] at same
        exact .inl ⟨ready,same.symm,x :: xs,hv,by simp,by simp,by simp,tail⟩
  · exact ⟨start,firstCall,by simp,[],by simp,rfl,by simp⟩

/-- After a search, retain the missing places that follow the first. -/
theorem needs_tail {M : Type} (b : plan.typing.Slot M eval.outcome.Place)
    (more missing : alloc.vec.Vec eval.outcome.Place)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (write : ∀ s (v : alloc.vec.Vec eval.outcome.Place) p dst, active s →
      v.val.length < more.val.length + missing.val.length → v.push p = ok dst →
      ∃ next, (b.store s v p = ok (.Ok (),next,dst) ∧ active next) ∨
        ∃ reason, b.store s v p = ok (.Err reason,next,v) ∧ denied next reason)
    (hroom : more.val.length + missing.val.length ≤ Usize.max)
    (state : M) (start : active state) :
    eval.query.astep.remaining_needs b (alloc.vec.Vec.deref missing) more state ⦃ r =>
      match r.1 with
      | .Ok _ => active r.2.2 ∧ r.2.1.val = more.val ++ missing.val.drop 1
      | .Err reason => denied r.2.2 reason ⦄ := by
  unfold eval.query.astep.remaining_needs eval.query.astep.remaining_needs_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × M × Usize =>
      missing.val.length + 1 - q.2.2.val)
    (inv := fun q => active q.2.1 ∧ 1 ≤ q.2.2.val ∧ q.2.2.val ≤ missing.val.length + 1 ∧
      q.1.val = more.val ++ (missing.val.take q.2.2.val).drop 1)
  · rintro ⟨v, s, j⟩ ⟨ready,hj1, hj, hv⟩
    dsimp only at ready hj1 hj hv ⊢
    unfold eval.query.astep.remaining_needs_loop.body
    by_cases hlt : ¬ j ≥ Slice.len (alloc.vec.Vec.deref missing)
    · have hlt' : j.val < missing.val.length := by simp at hlt; scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [show Slice.index_usize (alloc.vec.Vec.deref missing) j = ok missing.val[j.val] by
        simp [Slice.index_usize,hlt'], bind_ok]
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
        missing.val[j.val] (by rw [hv]; simp [List.length_take]; omega))
      obtain ⟨next,⟨call,live⟩ | ⟨reason,call,stop⟩⟩ :=
        write s v _ v1 ready (by rw [hv]; simp [List.length_take]; omega) hv1
      case inr =>
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,spec_ok,stop]
      simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨j1, hj1e, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1e, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨live,?_, ?_, ?_⟩, ?_⟩
      · show 1 ≤ j1.val
        omega
      · show j1.val ≤ _
        omega
      · show v1.val = _
        rw [hv1v, hv, hj1', List.take_succ_eq_append_getElem hlt',
          List.drop_append_of_le_length (by simp; omega), List.append_assoc]
      · show _ - j1.val < _ - j.val
        omega
    · simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      refine ⟨ready,?_⟩
      have hge : missing.val.length ≤ j.val := by simp at hlt; scalar_tac
      rw [hv, List.take_of_length_le hge]
  · exact ⟨start,by simp, by simp, by simp⟩

theorem remaining_needs_spec (more missing : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + missing.val.length ≤ Usize.max) :
    eval.query.astep.remaining_needs
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      (alloc.vec.Vec.deref missing) more () ⦃ r =>
      ∃ dst, r = (.Ok (),dst,()) ∧ dst.val = more.val ++ missing.val.drop 1 ⦄ := by
  refine spec_mono (needs_tail
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
    more missing (fun _ => True) (fun _ _ => False) ?_ hroom () trivial) ?_
  · intro s row p dst _ _ push
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push],trivial⟩⟩
  · rintro ⟨r,dst,⟨⟩⟩ h
    cases r with
    | Ok u => exact ⟨dst,rfl,h.2⟩
    | Err reason => exact False.elim h

open Classical in
/-- **`need_all`**: `Ok` exactly when every place of `ps` has a set; otherwise the first place
without one is the error and the others without one go to `more`, in order. -/
theorem need_all_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (more : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + πs.length ≤ Usize.max) :
    eval.query.astep.try_need_all
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      rr ps more () ⦃ r =>
      ∃ miss : List eval.outcome.Place,
        List.Forall₂ (PlaceRep nodes heap) miss (πs.filter fun π => π ∉ qs) ∧
        (r.1 = .Ok () ↔ miss = []) ∧ (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧
        (∀ s, r.1 ≠ .Err (.Stop s)) ∧
        r.2.1.val = more.val ++ miss.drop 1 ⦄ := by
  refine spec_mono (projection_misses
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
    hn hw h hp more hroom (fun _ => True) (fun _ _ => False) ?_ () trivial) ?_
  · intro s row p dst _ _ push
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push],trivial⟩⟩
  · rintro ⟨r,dst,⟨⟩⟩ (⟨_,_,miss,post⟩ | ⟨_,_,bad⟩)
    · exact ⟨miss,post⟩
    · exact False.elim bad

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
/-- Stop after the first empty operand. A refused write has no continuation. -/
theorem ordered_misses {M : Type} (b : plan.typing.Slot M eval.outcome.Place)
    {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {qs : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr qs R)
    {ps : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) (more : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + πs.length ≤ Usize.max)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (write : ∀ s (v : alloc.vec.Vec eval.outcome.Place) p dst, active s →
      v.val.length < more.val.length + πs.length → v.push p = ok dst →
      ∃ next, (b.store s v p = ok (.Ok (),next,dst) ∧ active next) ∨
        ∃ reason, b.store s v p = ok (.Err reason,next,v) ∧ denied next reason)
    (state : M) (start : active state) :
    eval.query.astep.try_need_in_order b rr ps more state ⦃ r =>
      (active r.2.2 ∧
      ∃ miss : List eval.outcome.Place,
        List.Forall₂ (PlaceRep nodes heap) miss ((readPrefix qs R πs).filter fun π => π ∉ qs) ∧
        (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧ (∀ s, r.1 ≠ .Err (.Stop s)) ∧
        (∀ q, r.1 = .Err (.Need q) → ∃ k : Nat, ps.val[k]? = some q ∧ FirstMissing qs πs k ∧
          ∀ j < k, ∀ ρ, πs[j]? = some ρ → (R ρ).rep.isEmptyB = false) ∧
        (r.1 = .Ok true → ∀ ρ ∈ πs, ρ ∈ qs ∧ (R ρ).rep.isEmptyB = false) ∧
        (r.1 = .Ok false → ∃ ρ ∈ πs, Stops qs R ρ) ∧
        r.2.1.val = more.val ++ miss.drop 1) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2 reason ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  have hlenv : (Slice.len ps).val = πs.length := by
    have := Slice.len_val ps
    rw [← hlen]; scalar_tac
  unfold eval.query.astep.try_need_in_order eval.query.astep.try_need_in_order_loop
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.outcome.Place × M × Usize × Bool × Usize =>
      πs.length + 1 - x.2.2.2.2.val)
    (inv := fun x => active x.2.1 ∧ InOrderInv nodes heap qs R πs more (x.1,x.2.2))
  · rintro ⟨mo,s,first,empty,k⟩ ⟨ready,hk,hE,hNE,hF,hNF,X,hX,hXr⟩
    dsimp only at ready hk hE hNE hF hNF hX hXr ⊢
    unfold eval.query.astep.try_need_in_order_loop.body
    by_cases exit : empty = true ∨ k ≥ Slice.len ps
    · have hkl : empty = false → k.val = πs.length := by
        intro no
        have ge := exit.resolve_left (by simp [no])
        have : πs.length ≤ k.val := by rw [← hlen]; scalar_tac
        omega
      have hrp : readPrefix qs R πs = πs.take k.val := by
        cases empty with
        | true => exact (hE rfl).1
        | false =>
          have hns := hNE rfl
          rw [List.take_of_length_le (hkl rfl).ge] at hns ⊢
          exact readPrefix_self hns
      have exit_eq {α : Type} (x y : α) : (if empty then x else if k ≥ Slice.len ps then x else y) = x := by
        rcases exit with h | h <;> simp [h]
      simp only [exit_eq]
      rw [← hrp] at hXr
      by_cases hlt : first < Slice.len ps
      · have hfv : first.val ≠ πs.length := by
          have : first.val < (Slice.len ps).val := hlt
          omega
        obtain ⟨hlt1, σ, hσ, hσq, hhd, hpre⟩ := hNF hfv
        rw [← hrp] at hhd
        obtain ⟨q, hqe, hqr⟩ := Lemma.Link.forall₂_getElem?' hp hσ
        simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hqe, bind_ok, spec_ok]
        refine Or.inl ⟨ready,?_⟩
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
        refine Or.inl ⟨ready,?_⟩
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
    · obtain ⟨he,hlt⟩ := not_or.mp exit
      have emp : empty = false := Bool.eq_false_iff.mpr he
      subst empty
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hns := hNE rfl
      · have hlt' : k.val < πs.length := by
          have := Slice.len_val ps
          rw [← hlen]; scalar_tac
        obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
        obtain ⟨p, hpe, hpr⟩ := Lemma.Link.forall₂_getElem?' hp hρ
        have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
          rw [List.take_add_one, hρ]; rfl
        simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hpe, bind_ok]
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
          simp only [bind_ok, hk1, spec_ok]
          unfold InOrderInv
          dsimp only
          have hfil : ((πs.take k1.val).filter fun π => π ∉ qs) =
              ((πs.take k.val).filter fun π => π ∉ qs) := by
            rw [hk1', htake, List.filter_append]
            simp [hin]
          refine ⟨⟨ready,by omega, fun he1 => ⟨?_, ?_⟩, fun he1 => ?_, fun hf => ?_, fun hf => ?_,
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
            simp only [hfe, ↓reduceIte, bind_ok, hk1, spec_ok]
            unfold InOrderInv
            dsimp only
            refine ⟨⟨ready,by omega, fun h => (by cases h), fun _ => hns1, fun hf' => ?_, fun _ => ?_,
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
            obtain ⟨out,⟨call,live⟩ | ⟨reason,call,stop⟩⟩ := write s mo p m1 ready (by rw [hX]; simp; omega) hm1
            case inr =>
              simp [call,uncurry,eval.query.astep.lists.allocated,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from,spec_ok,stop]
            simp only [call,bind_ok,uncurry,eval.query.astep.lists.allocated,
              core.result.Result.Insts.CoreOpsTry.branch,hk1,spec_ok]
            unfold InOrderInv
            dsimp only
            have hne : ((πs.take k.val).filter fun π => π ∉ qs) ≠ [] := by
              intro h0
              rw [h0] at hhd
              cases hhd
            refine ⟨⟨live,by omega, fun h => (by cases h), fun _ => hns1, fun hf' => absurd hf' hfv,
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
  · unfold InOrderInv
    dsimp only
    refine ⟨start,Nat.zero_le _, fun h => (by cases h), fun _ π hπ => (by simp at hπ),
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
    Lemma.Link.QueryLists.directNeed rr ps more ⦃ r =>
      ∃ miss : List eval.outcome.Place,
        List.Forall₂ (PlaceRep nodes heap) miss ((readPrefix qs R πs).filter fun π => π ∉ qs) ∧
        (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧ (∀ s, r.1 ≠ .Err (.Stop s)) ∧
        (∀ q, r.1 = .Err (.Need q) → ∃ k : Nat, ps.val[k]? = some q ∧ FirstMissing qs πs k ∧
          ∀ j < k, ∀ ρ, πs[j]? = some ρ → (R ρ).rep.isEmptyB = false) ∧
        (r.1 = .Ok true → ∀ ρ ∈ πs, ρ ∈ qs ∧ (R ρ).rep.isEmptyB = false) ∧
        (r.1 = .Ok false → ∃ ρ ∈ πs, Stops qs R ρ) ∧
        r.2.val = more.val ++ miss.drop 1 ⦄ := by
  unfold Lemma.Link.QueryLists.directNeed
  refine spec_bind (ordered_misses (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
    hn hw h hp more hroom (fun _ => True) (fun _ _ => False) ?_ () trivial) ?_
  · intro s row p dst _ _ push
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push],trivial⟩⟩
  · rintro ⟨r,dst,⟨⟩⟩ (⟨_,miss,post⟩ | ⟨_,_,bad⟩)
    · exact (spec_ok _).mpr ⟨miss,post⟩
    · exact False.elim bad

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

theorem borrowed_instances {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {x : eval.query.table.Rep} {rep : ARep} (hxr : RepRep nodes heap x rep) :
    ∃ v, eval.query.table.Rep.instances x = ok v ∧
      List.Forall₂ (fun i j => ValueRep nodes heap i.val (.inst j))
        v.val rep.parts.insts := by
    rcases x with parts | sv | ⟨fl, parts⟩
    · obtain ⟨P,hP,hPr⟩ := repRep_top hxr
      obtain ⟨is,his,hf⟩ := hPr.2.1
      refine ⟨_,rfl,?_⟩
      rw [hP,Lemma.Proofs.deref_val]
      rw [← his.1] at hf
      exact List.forall₂_map_left_iff.mp hf
    · obtain ⟨r0,hP,-⟩ := repRep_single hxr
      rw [hP]
      exact ⟨_,rfl,.nil⟩
    · obtain ⟨P,hP,hPr⟩ := repRep_plain hxr
      obtain ⟨is,his,hf⟩ := hPr.2.1
      refine ⟨_,rfl,?_⟩
      rw [hP,Lemma.Proofs.deref_val]
      rw [← his.1] at hf
      exact List.forall₂_map_left_iff.mp hf

open Classical in
/-- Projection calls share the same ordered phases. A denied operation
returns before the next phase can access its output. -/
theorem member_with_storage {w : Late.World} {ctx : eval.context.Ctx}
    (hn : WfExprs ctx.program.exprs.nodes.val)
    {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {rr : eval.query.astep.ReadReps} {qs : List Place} {R : Place → ARec}
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr qs R)
    (hA : ∀ ρ ∈ qs, Late.ARec.Rep w ρ (R ρ)) {place : eval.outcome.Place} {Φ : Frame} {e : Expr}
    {lab : Nat} {ds : Finset Nat} {ty : Ty}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .project e lab ds ty⟩)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hmem : ∀ j, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∃ ρ, memberPlace w.ctx.prog lab j = some ρ)
    (hfit : Fit heap 5) (hroomm : more.val.length ≤ heapRoom)
    {M : Type} (frame : eval.cells.FrameBuffer M)
    (buf : plan.premises.TableBuffer M eval.outcome.Place) (ix : eval.table.IndexBuffer M)
    (slots : plan.typing.Slot M eval.outcome.Place) (state : M)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop) (start : active state)
    (places : ∀ (u : Usize) (v : Slice Usize) (js : List Instance), NatRep u lab →
      List.Forall₂ (fun i j => ValueRep ctx.program.exprs.nodes.val heap i.val (.inst j)) v.val js →
      (∀ j ∈ js, ∃ ρ, memberPlace w.ctx.prog lab j = some ρ) →
      js.length ≤ heap.cells.val.length → heap.cells.val.length + js.length + 2 ≤ Usize.max →
      eval.query.astep.project_places frame buf ctx heap u v state ⦃ r =>
        (active r.2.2 ∧ eval.query.astep.project_places plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer eval.outcome.Place) ctx heap u v () = ok (r.1,r.2.1,()) ∧ HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧
          CellsSmall r.2.1 ∧ r.2.1.cells.val.length ≤ heap.cells.val.length + js.length ∧
          ∃ v πs, r.1 = .Ok v ∧ List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) v.val πs ∧
            List.Forall₂ (fun j ρ => memberPlace w.ctx.prog lab j = some ρ) js πs) ∨
        ∃ reason, r.1 = .Err reason ∧ denied r.2.2 reason ⦄)
    (needs : ∀ mid dst (v : Slice eval.outcome.Place) (πs : List Place), active mid →
      WfHeap ctx.program.exprs.nodes.val dst → ReadRepsRep ctx.program.exprs.nodes.val dst rr qs R →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val dst) v.val πs →
      πs.length ≤ heap.cells.val.length → more.val.length + πs.length ≤ Usize.max →
      eval.query.astep.try_need_all slots rr v more mid ⦃ r =>
        (active r.2.2 ∧ eval.query.astep.try_need_all (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr v more () = ok (r.1,r.2.1,()) ∧ ∃ miss : List eval.outcome.Place,
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val dst) miss (πs.filter fun π => π ∉ qs) ∧
          (r.1 = .Ok () ↔ miss = []) ∧ (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧
          (∀ s, r.1 ≠ .Err (.Stop s)) ∧ r.2.1.val = more.val ++ miss.drop 1) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2 reason ⦄)
    (results : ∀ mid (dst : eval.heap.Heap) j (v : Slice eval.outcome.Place) (πs : List Place),
      active mid → WfHeap ctx.program.exprs.nodes.val dst →
      ReadRepsRep ctx.program.exprs.nodes.val dst rr qs R →
      PlaceRep ctx.program.exprs.nodes.val dst {place with expr := j} ⟨Φ,e⟩ →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val dst) v.val πs →
      (∀ ρ ∈ πs, ρ ∈ qs) → πs.length ≤ heap.cells.val.length →
      dst.cells.val.length ≤ 2 * heap.cells.val.length →
      6 * dst.cells.val.length + 2 ≤ Usize.max → 2 * πs.length + 2 ≤ Usize.max →
      eval.query.astep.project_results ix slots rr {place with expr := j} v mid ⦃ r =>
        (active r.2 ∧ eval.query.astep.project_results directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr {place with expr := j} v () = ok (r.1,()) ∧ ∃ a : eval.query.astep.AResult, r.1 = .Ok a ∧
          ∃ C rs, RepRep ctx.program.exprs.nodes.val dst a.rep C ∧ Exact (Clo (MemT w πs)) C ∧
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val dst) a.reads.val rs ∧ rs.Nodup ∧
            (∀ ρ, ρ ∈ rs ↔ MemR w ⟨Φ,e⟩ πs ρ) ∧ C.size ≤ (πs.map fun ρ => (R ρ).rep.size).sum ∧
            rs.length ≤ 2 * πs.length) ∨ ∃ reason, r.1 = .Err reason ∧ denied r.2 reason ⦄) :
    eval.query.astep.try_abstract_member frame buf ix slots ctx heap rr place more state ⦃ r =>
      (active r.2.2.2 ∧
      Lemma.Link.QueryLists.directMember ctx heap rr place more = ok (r.1,r.2.1,r.2.2.1) ∧
      Kept ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ q, r.1 = .Err (.Need q) → MemberNeeds ctx.program.exprs.nodes.val w qs R Φ e lab r.2.1 more
        r.2.2.1 q) ∧
      (∀ s, r.1 = .Err (.Stop s) → s = .Index) ∧
      ∀ res, r.1 = .Ok res → r.2.2.1.val = more.val ∧ Fit r.2.1 0 ∧
        ∃ C rs, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep C ∧
        Exact (Clo (MemberOut w ⟨Φ, .project e lab ds ty⟩)) C ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rs ∧ rs.Nodup ∧
        (∀ ρ, ρ ∈ rs ↔ MemberRead w ⟨Φ, .project e lab ds ty⟩ ρ) ∧
        rs.length ≤ Usize.max / 4 ∧ rs.length ≤ 2 * heap.cells.val.length ∧
        r.2.1.cells.val.length ≤ 2 * heap.cells.val.length) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄ := by
  obtain ⟨hfr, hex⟩ := hpl
  cases hex with
  | project hnode he hl hs ht =>
  rename_i j u dsv t
  generalize normal : Lemma.Link.QueryLists.directMember ctx heap rr place more = direct
  unfold Lemma.Link.QueryLists.directMember eval.query.astep.try_abstract_member at normal
  rw [s1_node_index ctx place _ hnode,bind_ok] at normal
  unfold eval.query.astep.try_abstract_member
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
    simp only [ho,bind_ok,uncurry] at normal
    exact .inl ⟨start,normal.symm,Kept.refl hw hcs, fun q hq => by cases hq; exact Or.inl ⟨hin, hσ, rfl⟩,
      fun s hs => (nomatch hs), fun res hres => (nomatch hres)⟩
  obtain ⟨x, rfl⟩ : ∃ x, o = some x := Option.ne_none_iff_exists'.mp (fun h' => (hon.mp h') hin)
  obtain ⟨-, hxr⟩ := hos x rfl
  have hσA := hA _ hin
  have hbig : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hinsts : (R ⟨Φ, e⟩).rep.parts.insts.length ≤ heap.cells.val.length := repRep_insts_le hxr
  unfold Fit at hfit
  have hπl : (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).length ≤
      (R ⟨Φ, e⟩).rep.parts.insts.length := List.length_filterMap_le _ _
  obtain ⟨v,hve,hv⟩ := borrowed_instances hxr
  obtain ⟨⟨res,heap1,mid⟩,hl1e,post⟩ := spec_imp_exists
    (places u v _ hl hv (fun j hj => hmem j ((hσA.insts j).mpr hj)) hinsts (by omega))
  rcases post with ⟨ready,placeEq,hx1,hw1,hcs1,hcl1,mps,πs,rfl,hπ1,hπs⟩ | ⟨reason,rfl,bad⟩
  case inr =>
    simp [hve,hl1e,eval.query.astep.lists.allocated,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok,bad]
  · simp only [hve,hl1e,eval.query.astep.lists.allocated,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
    obtain rfl : πs = memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep := forall₂_filterMap hπs
    dsimp only at hx1 hw1 hcs1 hcl1 hπ1
    have hk1 : Kept ctx.program.exprs.nodes.val heap heap1 := ⟨hx1, hw1, hcs1⟩
    obtain ⟨rr1, hrr1, hrm⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap1.cells))
    rw [hrr1, bind_ok]
    dsimp only at placeEq
    simp only [ho,hve,placeEq,bind_ok,uncurry,eval.query.astep.lists.allocated,
      core.result.Result.Insts.CoreOpsTry.branch,hrr1] at normal
    cases rr1 with
    | Err hh =>
      simp only [bind_ok, from_halt, spec_ok]
      dsimp only at hrm
      subst hrm
      simp only [bind_ok,from_halt,uncurry] at normal
      exact .inl ⟨ready,normal.symm,hk1, fun q hq => (nomatch hq), fun s hs => by cases hs; rfl,
        fun res hres => (nomatch hres)⟩
    | Ok u0 =>
    simp only [bind_ok]
    have hfit1 : heap1.cells.val.length ≤ heapRoom := by simpa using hrm
    have h1 := readRepsRep_mono hx1 h
    have hπ1' : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1)
        (alloc.vec.Vec.deref mps).val (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep) := by
      rw [Lemma.Proofs.deref_val]
      exact hπ1
    obtain ⟨⟨r1,more1,next⟩,hne,post⟩ := spec_imp_exists
      (needs mid heap1 _ _ ready hw1 h1 hπ1' (by omega) (by omega))
    rcases post with ⟨live,needsEq,miss,hmiss,hok,herr,hns,hmore⟩ | ⟨reason,rfl,bad⟩
    case inr => simp [hne,uncurry,from_halt,spec_ok,bad]
    simp only [hne, bind_ok, uncurry]
    dsimp only at needsEq
    simp only [bind_ok,needsEq,uncurry] at normal
    dsimp only at hok herr hns hmore
    cases r1 with
    | Err hh =>
      cases hh with
      | Stop s => exact absurd rfl (hns s)
      | Need q =>
      simp only [bind_ok, from_halt, spec_ok]
      simp only [bind_ok,from_halt,uncurry] at normal
      exact .inl ⟨live,normal.symm,hk1, fun q' hq' => by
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
      obtain ⟨⟨out,last⟩,joined,post⟩ := spec_imp_exists
        (results next heap1 j _ _ live hw1 h1 ⟨heapExtends_frame hx1 hfr,he⟩ hπ1' hall
          (by omega) (by omega) (by omega) (by omega))
      rcases post with ⟨done,resultEq,g1,rfl,C,rs,hC,hCx,hrs,hnd,hrr,-,hrl⟩ | ⟨reason,rfl,bad⟩
      case inr => simp [joined,uncurry,spec_ok,bad]
      simp only [joined,uncurry,bind_ok,spec_ok]
      dsimp only at resultEq
      simp only [bind_ok,resultEq,uncurry] at normal
      refine .inl ⟨done,normal.symm,hk1, fun q hq => (nomatch hq), fun s hs => (nomatch hs), fun res hres => ?_⟩
      cases hres
      refine ⟨by simpa using hmore, by simpa [Fit] using hfit1, C, rs, hC, memT_exact hσA hCx, hrs,
        hnd, fun ρ => (hrr ρ).trans (memR_iff hσA ρ), ?_⟩
      have := hx1.1.length_le
      exact ⟨by omega,by omega,by omega⟩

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
    (hfit : Fit heap 5) (hroomm : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directMember ctx heap rr place more ⦃ r =>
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
  unfold Lemma.Link.QueryLists.directMember
  refine spec_bind (member_with_storage hn hw hcs h hA hpl more hmem hfit hroomm
    _ _ _ _ () (fun _ => True) (fun _ _ => False) trivial ?_ ?_ ?_) ?_
  · intro l v js hl hv present _ room
    simp only [eval.query.astep.project_places,
      plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact member_places_spec hp hT hI hw hcs hl hv present room plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer () (fun _ => True) (fun _ _ => False) trivial (by
      intro s h j id dst _ _ frame
      exact ⟨(),.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
        frame],trivial⟩⟩)
  · intro mid dst v πs _ valid read rep _ room
    cases mid
    obtain ⟨⟨ans,v,⟨⟩⟩,call,post⟩ := spec_imp_exists (need_all_spec hn valid read rep more room)
    rw [call,spec_ok]
    exact .inl ⟨trivial,rfl,post⟩
  · intro mid dst j v πs _ valid read rep rel hall _ _ cap len
    cases mid
    obtain ⟨g0,hg0,hg0r⟩ := spec_imp_exists (gathered_new_spec ctx.program.exprs.nodes.val dst)
    simp only [eval.query.astep.project_results,direct_gather,hg0,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact member_join_spec hn valid read hA rep rel hall cap len hg0r directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) () (fun _ => True) (fun _ _ => False) trivial (by
      intro s g A rs r B dst _ _ _ hr
      have call := direct_copy_result (call := eval.query.table.Rep.try_join directIds g.rep r ()) hr
      exact ⟨(),.inl ⟨by cases s; simp [eval.query.astep.Gathered.try_join_rep,call,
        core.result.Result.Insts.CoreOpsTry.branch],trivial⟩⟩) (by
      intro s g A rs p ρ dst _ _ _ _ hr
      exact ⟨(),.inl ⟨by cases s; simp [direct_read,hr],trivial⟩⟩)
  · rintro ⟨r,dst,out,⟨⟩⟩ (⟨_,_,ok⟩ | ⟨_,_,bad⟩)
    · refine (spec_ok _).mpr ⟨ok.1,ok.2.1,ok.2.2.1,?_⟩
      intro res eq
      obtain ⟨same,fit,C,rs,rep,exactC,reads,nd,keys,few,_⟩ := ok.2.2.2 res eq
      exact ⟨same,fit,C,rs,rep,exactC,reads,nd,keys,few⟩
    · exact False.elim bad

end Lemma.Link.QuerySearch
