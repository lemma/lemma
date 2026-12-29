module
public import Proofs.Query.TopRead
public import Proofs.Query.DirectChildren
public import Proofs.Query.DirectInputs
public import Proofs.Query.WalkCalls

public import Proofs.Query.WorldInsts
public import Proofs.Query.WorldStage
public import Proofs.Steps.KeyedPlaces
public import Proofs.ProgressKeyed

/-! **The keys of the elements of a list that may be present**: `key_rules` of `world.rs`, for
`unique` and `index`. It reads each pending element and the key places of every instance that an
element may force to. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open plan.occurrences.Direct.Insts
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The typing of the keys -/

/-- An instance that an element of the list of a good `unique` or `index` may force to has the places
of its key. -/
theorem keyPlaces_of_elem {w : Late.World} {An : Annotations} (F : FamWorld w An) {Φ : Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hg : Late.GoodP w An ⟨Φ, x⟩) {t : Thunk} {j : Instance}
    (ht : Late.ElemFrom w ⟨Φ, l⟩ t) (hj : Late.ForceOut w t (.val (.inst j))) :
    ∃ qs, keyPlaces w.ctx.prog j = some qs := by
  obtain ⟨d, Γ, a, hP⟩ := Family.good_placeTyW hg
  obtain ⟨T0, hT0⟩ := TS.typedP_of F.hyp hP (by rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
  obtain ⟨pa, hpa⟩ := TS.occ_part F.hyp hP.1 (p := l) (by rcases hx with rfl | rfl <;> rfl)
    (by rcases hx with rfl | rfl <;> simp [Expr.IsGiven])
    (by rcases hx with rfl | rfl <;> simp [Expr.parts])
  obtain ⟨E, s, ks, hlT, hs, hk⟩ : ∃ E s ks, Typed w.ctx.prog Γ l (.list E) ∧
      E.instDefs = some s ∧ KeyParts w.ctx.prog s ks := by
    rcases hx with rfl | rfl
    · cases hT0 with
      | unique hlT hs hk => exact ⟨_, _, _, hlT, hs, hk⟩
    · cases hT0 with
      | index hlT hs hk _ => exact ⟨_, _, _, hlT, hs, hk⟩
  have hel : ThunkTyW w.ctx.prog An Φ t (.elem E) :=
    TS.elemFrom_ok F.hyp (ht.sound F.sound) d Γ pa ⟨hpa, hP.2⟩ _ hlT
  obtain ⟨-, hds⟩ := TS.inst_fact (TS.forceOut_ok F.hyp (hj.sound F.sound) _ rfl
    (fun h0 => Value.Rigid.ne_inst h0 j rfl) Φ _ hel)
  obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ (hds s hs)
  exact Lemma.Ir.QueryDepthW.TS.keyPlaces_some hD hkpD

/-! ## Places added to a set -/

/-- **`World::try_insert_id`**: the id of a place added to a set. -/
theorem insert_id_spec (A : At nodes c w R E id.val π pi W heap ps) {q : eval.outcome.Place}
    {ρ : Place} (hq : PlaceRep nodes heap q ρ) {into : eval.query.table.IdSet} {S : Place → Prop}
    (hi : PlacesOf ps into S) :
    Lemma.Link.WorldStorage.directInsert W q into ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        PlacesOf ps' r.2.2 fun σ => S σ ∨ σ = ρ ⦄ := by
  rw [Lemma.Link.WorldStorage.insert_eq]
  refine spec_bind (rule_id_spec A hq) ?_
  rintro ⟨r, W1⟩ hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr.err
  | Ok i =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, n, M, K, h⟩ := hr
    refine spec_bind ((hi.mono M.step.places).insert K.core.placesRoom h) ?_
    rintro ⟨_, into1⟩ h1
    exact (spec_ok _).mpr ⟨ps1, n, M, K, h1⟩

/-- **`World::try_insert_ids`**: the ids of places added to a set. -/
theorem insert_ids_spec (A : At nodes c w R E id.val π pi W heap ps) {qs : Slice eval.outcome.Place}
    {sr : List Place} (hq : List.Forall₂ (PlaceRep nodes heap) qs.val sr)
    {into : eval.query.table.IdSet} {S : Place → Prop} (hi : PlacesOf ps into S) :
    eval.query.world.try_insert_ids plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer W qs into () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        PlacesOf ps' r.2.2.1 fun σ => S σ ∨ σ ∈ sr ⦄ := by
  unfold eval.query.world.try_insert_ids eval.query.world.try_insert_ids_loop
  apply loop.spec_decr_nat
    (measure := fun x => qs.val.length - x.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.val ≤ qs.val.length ∧
      Move nodes c w id.val W heap ps x.1 heap ps1 n ∧ Known nodes c w R E id.val x.1 heap ps1 ∧
      PlacesOf ps1 x.2.1 fun σ => S σ ∨ σ ∈ sr.take x.2.2.2.val)
  · rintro ⟨W1, into1, ⟨⟩, i⟩ ⟨ps1, n, hi1, M, K, h⟩
    dsimp only at hi1 M K h ⊢
    unfold eval.query.world.try_insert_ids_loop.body
    by_cases hlt : i < Slice.len qs
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < qs.val.length := by simpa using hlt
      have hix : Slice.index_usize qs i = ok qs.val[i.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hlt']
      obtain ⟨ρ, hρ, hp⟩ := Lemma.Ir.forall₂_getElem? hq (List.getElem?_eq_getElem hlt')
      rw [hix, bind_ok, Lemma.Link.WorldStorage.try_insert_eq, Std.bind_assoc]
      refine spec_bind (insert_id_spec (A.next M K) hp h) ?_
      rintro ⟨r, W2, into2⟩ hr
      simp only [uncurry]
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, uncurry, spec_ok]
        exact hr.err.after M
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry]
        obtain ⟨ps2, m, M2, K2, h2⟩ := hr
        have hmax : qs.val.length ≤ Usize.max := by scalar_tac
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        rw [hi2, bind_ok, spec_ok]
        refine ⟨⟨ps2, _, by dsimp only; omega, M.trans M2, K2, h2.congr fun σ => ?_⟩, by dsimp only; omega⟩
        rw [hi2', List.take_add_one, hρ]
        simp [or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : sr.length ≤ i.val := by
        have : ¬ i.val < qs.val.length := by simpa using hlt
        rw [← hq.length_eq]; omega
      rw [List.take_of_length_le hge] at h
      exact ⟨ps1, n, M, K, h⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, hi.congr fun σ => by simp⟩

/-- **`World::pending_read`**: the place of a pending element added to the reads. -/
theorem pending_read_spec (A : At nodes c w R E id.val π pi W heap ps) {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ) {reads : eval.query.table.IdSet} {S : Place → Prop}
    (hr : PlacesOf ps reads S) :
    eval.query.world.World.pending_read Lemma_irEvalQueryWorldRecordBuffer W heap t reads () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        PlacesOf ps' r.2.2.1 fun σ => S σ ∨ σ ∈ (pendingPlace τ).toList ⦄ := by
  unfold eval.query.world.World.pending_read
  refine spec_bind (pending_place_spec ht) ?_
  rintro o ⟨ho1, ho2⟩
  cases τ with
  | ready v =>
    rw [ho1 v rfl]
    simp only [spec_ok]
    exact A.ok (hr.congr fun σ => by simp [pendingPlace])
  | pending e Ψ =>
    obtain ⟨p, rfl, hp⟩ := ho2 e Ψ rfl
    simp only
    have ins := insert_id_spec A hp hr
    rw [WorldStorage.try_insert_eq]
    refine spec_bind ins ?_
    rintro ⟨r,w,s⟩ h
    simp only [uncurry,spec_ok]
    exact h.mono fun _ _ h => h.congr fun σ => by simp [pendingPlace]

/-! ## The keys -/

/-- **`World::key_places`**: the places of the key of an instance added to the reads. -/
theorem key_places_spec (A : At nodes c w R E id.val π pi W heap ps) {j : Usize} {J : Instance}
    (hJ : InstanceRep nodes heap j.val J) {qs : List Place}
    (hk : keyPlaces w.ctx.prog J = some qs)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S) :
    eval.query.world.World.key_places Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalCellsFrameBuffer W heap j reads () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 fun σ => S σ ∨ σ ∈ qs ⦄ := by
  have hN := A.known.core.nodesEq
  have hP : ProgramRep W.ctx.program w.ctx.prog := A.known.core.ctx.1
  have hT := A.known.core.wfCtx.2.2.2.2
  unfold eval.query.world.World.key_places
  refine spec_bind (kd_key_len_spec W.ctx heap _ hP j J (hN ▸ hJ)
    (by rw [Lemma.Ir.ListKeysProof.keyPlaces_length hk]; rfl)) ?_
  intro n hn
  rw [Lemma.Ir.ListKeysProof.keyPlaces_length hk] at hn
  have hn : n.val = qs.length := (Option.some.inj hn).symm
  unfold eval.query.world.World.key_places_loop
  apply loop.spec_decr_nat
    (measure := fun x => n.val - x.2.2.2.2.val)
    (inv := fun x => ∃ ps1 k, x.2.2.2.2.val ≤ n.val ∧
      Move nodes c w id.val W heap ps x.1 x.2.1 ps1 k ∧ Known nodes c w R E id.val x.1 x.2.1 ps1 ∧
      PlacesOf ps1 x.2.2.1 fun σ => S σ ∨ σ ∈ qs.take x.2.2.2.2.val)
  · rintro ⟨W1, heap1, reads1, ⟨⟩, q⟩ ⟨ps1, k, hq, M, K, hrd⟩
    dsimp only at hq M K hrd ⊢
    have A1 := A.next M K
    unfold eval.query.world.World.key_places_loop.body
    by_cases hlt : q < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : q.val < qs.length := by have : q.val < n.val := hlt; omega
      refine spec_bind (table_room_spec _) ?_
      intro r0 hr0
      cases r0 with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        subst hr0
        rfl
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hfit1 : Fit heap1 0 := by unfold Fit; simpa using hr0
      have hkp := key_place_grew (ctx := W.ctx) (heap := heap1) (i := j) (m := q) hP hT
        (hN.symm ▸ K.wf) (hfit1.room (by omega))
        (hN.symm ▸ gv_instanceRep_ext M.step.heap hJ) hk hlt'
      obtain ⟨⟨kp, heap2⟩, direct, hg, hp⟩ := spec_imp_exists hkp
      rw [hN] at hg hp
      unfold eval.keyed.key_place at direct
      obtain ⟨⟨r,after,⟨⟩⟩,run,res⟩ := (bind_eq_ok ..).mp direct
      cases r <;> simp only [uncurry,fail_not_ok,ok.injEq,Prod.mk.injEq] at res
      obtain ⟨rfl,rfl⟩ := res
      simp only [run,bind_ok,uncurry,eval.query.astep.lists.allocated,WorldStorage.try_insert_eq,
        Std.bind_assoc]
      obtain ⟨M2, A2⟩ := A1.grew hg
      refine spec_bind (insert_id_spec A2 hp (hrd.mono M2.step.places)) ?_
      rintro ⟨r, W2, reads2⟩ hr1
      simp only
      cases r with
      | Err h =>
        simp only [bind_ok, from_halt, spec_ok]
        exact (hr1.err.after M2).after M
      | Ok i =>
        simp only [bind_ok]
        obtain ⟨ps2, m, M3, K3, hrd2⟩ := hr1
        dsimp only at M3 K3 hrd2
        obtain ⟨q1, hq1, hq1v⟩ := usize_add_ok (x := q) (y := 1#usize) (by
          have : qs.length ≤ Usize.max := by rw [← hn]; scalar_tac
          simp; omega)
        have hq1' : q1.val = q.val + 1 := by simpa using hq1v
        simp only [hq1, bind_ok, spec_ok]
        refine ⟨⟨ps2, _, by omega, (M.trans M2).trans M3, K3, hrd2.congr fun σ => ?_⟩, by omega⟩
        rw [hq1', List.take_succ_eq_append_getElem hlt', List.mem_append, List.mem_singleton, or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : qs.length ≤ q.val := by
        have : ¬ q.val < n.val := hlt
        omega
      rw [List.take_of_length_le hge] at hrd
      exact ⟨ps1, k, M, K, hrd⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, hr.congr fun σ => by simp⟩

/-- **`World::key_reads`**: what `unique` and `index` read at one element (`keyReadsOf`). -/
theorem key_reads_spec (A : At nodes c w R E id.val π pi W heap ps) {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ, e⟩)
    (hk : ∀ J, Late.ForceOut w τ (.val (.inst J)) →
      ∃ qs, keyPlaces w.ctx.prog J = some qs)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S) :
    eval.query.world.World.key_reads Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W heap t reads () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => S σ ∨ σ ∈ keyReadsOf w R τ) ∧
        ∀ e Ψ, τ = .pending e Ψ → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  unfold eval.query.world.World.key_reads
  simp only [WorldStorage.try_forced_eq,Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind (forced_insts_spec A ht hb) ?_
  rintro ⟨r, W1, heap1⟩ ⟨hh, h1⟩
  dsimp only at hh h1
  subst hh
  simp only
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact h1.err
  | Ok fs =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, n1, M1, K1, hfs, hrec⟩ := h1
  have A1 := A.next M1 K1
  refine spec_bind (pending_read_spec A1 ht (hr.mono M1.step.places)) ?_
  rintro ⟨r, W2, reads2, ⟨⟩⟩ h2
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact h2.err.after M1
  | Ok u =>
  simp only [bind_ok]
  obtain ⟨ps2, n2, M2, K2, hrd2⟩ := h2
  have M02 := M1.trans M2
  have hkey : ∀ J ∈ forcedInsts R τ, ∃ qs, keyPlaces w.ctx.prog J = some qs :=
    fun J hJ => hk J ((forcedInsts_force hrec).mp hJ)
  have hmax := alloc.vec.Vec.len_ineq fs
  unfold eval.query.world.World.key_reads_loop
  apply loop.spec_decr_nat
    (measure := fun x => fs.val.length - x.2.2.2.2.val)
    (inv := fun x => ∃ ps3 k, x.2.2.2.2.val ≤ fs.val.length ∧
      Move nodes c w id.val W heap1 ps x.1 x.2.1 ps3 k ∧ Known nodes c w R E id.val x.1 x.2.1 ps3 ∧
      PlacesOf ps3 x.2.2.1 fun σ => S σ ∨ σ ∈ (pendingPlace τ).toList ++
        ((forcedInsts R τ).take x.2.2.2.2.val).flatMap fun j =>
          (keyPlaces w.ctx.prog j).getD [])
  · rintro ⟨W3, heap3, reads3, ⟨⟩, j⟩ ⟨ps3, k, hj, M, K, hrd⟩
    dsimp only at hj M K hrd ⊢
    unfold eval.query.world.World.key_reads_loop.body
    by_cases hlt : j < alloc.vec.Vec.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < fs.val.length := by simpa using hlt
      obtain ⟨⟨i, o⟩, hx⟩ : ∃ x, fs.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨J, hJ, hi⟩ := Lemma.Ir.forall₂_getElem? hfs.insts hx
      obtain ⟨qs, hqs⟩ := hkey J (List.mem_of_getElem? hJ)
      rw [vec_index_ok hx, bind_ok]
      simp only [uncurry]
      refine spec_bind (key_places_spec (A.next M K) (gv_instanceRep_ext M.step.heap hi) hqs hrd) ?_
      rintro ⟨r, W4, heap4, reads4, ⟨⟩⟩ h4
      simp only [uncurry]
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact h4.err.after M
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨ps4, m, M4, K4, hrd4⟩ := h4
        obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
        have hj2' : j2.val = j.val + 1 := by simpa using hj2v
        rw [hj2, bind_ok, spec_ok]
        refine ⟨⟨ps4, _, by dsimp only; omega, M.trans M4, K4, hrd4.congr fun σ => ?_⟩, by dsimp only; omega⟩
        rw [hj2', List.take_add_one, hJ]
        simp [hqs, or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : (forcedInsts R τ).length ≤ j.val := by
        have : ¬ j.val < fs.val.length := by simpa using hlt
        rw [← hfs.insts.length_eq]; omega
      rw [List.take_of_length_le hge] at hrd
      exact ⟨ps3, k, M, K, hrd, hrec⟩
  · exact ⟨ps2, _, by simp, M02, K2, hrd2.congr fun σ => by simp⟩

/-! ## The rule -/

theorem key_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧
      ((∃ u l, n = .Unique u ∧ x = .unique l ∧ ExprRep nodes u.val l) ∨
       (∃ u l, n = .Index u ∧ x = .index l ∧ ExprRep nodes u.val l) ∨
       (keyList? x = none ∧ (∀ a, n ≠ .Unique a) ∧ ∀ a, n ≠ .Index a)) := by
  cases hx with
  | unique h hx => exact ⟨_, h, Or.inl ⟨_, _, rfl, rfl, hx⟩⟩
  | index h hx => exact ⟨_, h, Or.inr (Or.inl ⟨_, _, rfl, rfl, hx⟩)⟩
  | _ =>
    refine ⟨_, by assumption, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩ <;> intro _ h <;> cases h

theorem key_rules_other {M : Type} (run : eval.query.world.RunBuffer M)
    (frames : eval.cells.FrameBuffer M) (ids : plan.typing.Slot M Usize)
    (pairs : plan.typing.Slot M (Usize × Option eval.outcome.Place)) (state : M)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    {p : eval.outcome.Place} {reads : eval.query.table.IdSet} {n : ir.program.Node}
    (hkd : ¬ W.kind = .Accepting)
    (hn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n) (hU : ∀ a, n ≠ .Unique a)
    (hI : ∀ a, n ≠ .Index a) :
    eval.query.world.World.key_rules run frames ids pairs W heap p reads state = ok (.Ok (), W, heap, reads, state) := by
  unfold eval.query.world.World.key_rules
  rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
  simp only [hkd, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index W.ctx p n hn, bind_ok]
  cases n <;> first | rfl | exact absurd rfl (hU _) | exact absurd rfl (hI _)

theorem key_rules_loop1_eq {M : Type} (run : eval.query.world.RunBuffer M)
    (frames : eval.cells.FrameBuffer M) (ids : plan.typing.Slot M Usize)
    (pairs : plan.typing.Slot M (Usize × Option eval.outcome.Place)) : eval.query.world.World.key_rules_loop1 run frames ids pairs =
    eval.query.world.World.key_rules_loop0 run frames ids pairs := by
  funext W heap reads host is k
  unfold eval.query.world.World.key_rules_loop1 eval.query.world.World.key_rules_loop0
    eval.query.world.World.key_rules_loop1.body eval.query.world.World.key_rules_loop0.body
  rfl

/-- The two keyed nodes have the same continuation after selecting their list. -/
def keyCore {M : Type} (run : eval.query.world.RunBuffer M)
    (frames : eval.cells.FrameBuffer M) (ids : plan.typing.Slot M Usize)
    (pairs : plan.typing.Slot M (Usize × Option eval.outcome.Place))
    (state : M) (W : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (reads : eval.query.table.IdSet) (u : Usize) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.query.world.World ×
      eval.heap.Heap × eval.query.table.IdSet × M) := do
  let (r, self1, h1) ← eval.query.world.World.try_top_record run.ReadBufferInst.RecordBufferInst W { pi with expr := u } state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok (), self1, heap, reads,h1)
    | some val =>
      let (r1, self2, h2) ← eval.query.world.World.elements_known
        run self1 heap val.elems h1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        eval.query.world.World.key_rules_loop0 run frames ids pairs self2 heap reads h2 val.elems 0#usize
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame eval.query.table.Halt) residual
        ok (r2, self2, heap, reads,h2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.query.table.Halt) residual
    ok (r1, self1, heap, reads,h1)

/-- The loop of `key_rules` over the elements of a list. -/
theorem key_rules_loop_spec (A : At nodes c w R E id.val π pi W heap ps)
    {s : eval.query.table.IdSet} {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes heap i t) (s.items.val.map (·.val)) ts)
    (hb : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Below w c.ann π ⟨Ψ, e⟩)
    (hk : ∀ τ ∈ ts, ∀ J, Late.ForceOut w τ (.val (.inst J)) →
      ∃ qs, keyPlaces w.ctx.prog J = some qs)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S) :
    eval.query.world.World.key_rules_loop0 Lemma_irEvalQueryWorldRunBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W heap reads () s 0#usize ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => S σ ∨ σ ∈ ts.flatMap (keyReadsOf w R)) ∧
        ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  have hlen : s.items.val.length = ts.length := by simpa using hts.length_eq
  have hmax := alloc.vec.Vec.len_ineq s.items
  unfold eval.query.world.World.key_rules_loop0
  apply loop.spec_decr_nat
    (measure := fun x => ts.length - x.2.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.2.2.2.val ≤ ts.length ∧
      Move nodes c w id.val W heap ps x.1 x.2.1 ps1 n ∧ Known nodes c w R E id.val x.1 x.2.1 ps1 ∧
      PlacesOf ps1 x.2.2.1 (fun σ => S σ ∨
        σ ∈ (ts.take x.2.2.2.2.val).flatMap (keyReadsOf w R)) ∧
      ∀ e Ψ, Thunk.pending e Ψ ∈ ts.take x.2.2.2.2.val →
        Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
  · rintro ⟨W1, heap1, reads1, ⟨⟩, k⟩ ⟨ps1, n, hki, M, K, hrd, hex⟩
    dsimp only at hki M K hrd hex ⊢
    unfold eval.query.world.World.key_rules_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len s.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < s.items.val.length := by simpa using hlt
      obtain ⟨u, hu⟩ : ∃ u, s.items.val[k.val]? = some u := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨τ, hτ, ht⟩ := Lemma.Ir.forall₂_getElem? hts
        (show (s.items.val.map (·.val))[k.val]? = some u.val by rw [List.getElem?_map, hu]; rfl)
      have hmem := List.mem_of_getElem? hτ
      rw [vec_index_ok hu, bind_ok]
      refine spec_bind (key_reads_spec (A.next M K) (heapExtends_thunk M.step.heap ht)
        (fun e Ψ h => hb e Ψ (h ▸ hmem)) (hk τ hmem) hrd) ?_
      rintro ⟨r, W2, heap2, reads2, ⟨⟩⟩ h2
      simp only [uncurry]
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact h2.err.after M
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨ps2, m, M2, K2, hrd2, hex2⟩ := h2
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        rw [hk2, bind_ok, spec_ok]
        refine ⟨⟨ps2, _, by dsimp only; omega, M.trans M2, K2, hrd2.congr fun σ => ?_, fun e Ψ he => ?_⟩, by
          dsimp only; omega⟩
        · rw [hk2', List.take_add_one, hτ]
          simp [or_assoc]
        · rw [hk2', List.take_add_one, hτ, List.mem_append] at he
          rcases he with he | he
          · exact hex e Ψ he
          · simp only [Option.toList_some, List.mem_singleton] at he
            exact hex2 e Ψ he.symm
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : ts.length ≤ k.val := by
        have : ¬ k.val < s.items.val.length := by simpa using hlt
        omega
      rw [List.take_of_length_le hge] at hrd hex
      exact ⟨ps1, n, M, K, hrd, hex⟩
  · exact ⟨ps, 0, by simp, A.refl, A.known, hr.congr fun σ => by simp, by simp⟩

/-- **`World::key_rules`**: `unique` and `index` of a list that may be present read its elements and
their key places. -/
theorem key_rules_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 16) {reads : eval.query.table.IdSet} {S : Place → Prop}
    (hr : PlacesOf ps reads S) :
    eval.query.world.World.key_rules Lemma_irEvalQueryWorldRunBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W heap pi reads () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => S σ ∨ σ ∈ keyReads w R π) ∧
        (¬ w.cut → ∀ l, keyList? π.expr = some l →
          Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)) ∧
        (¬ w.cut → ∀ l, keyList? π.expr = some l → Late.MayBePresent w ⟨π.frame, l⟩ →
          ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame, l⟩).elems →
            Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) ⦄ := by
  by_cases hc : w.cut
  · unfold eval.query.world.World.key_rules
    rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
    simp only [A.known.core.kind.mpr hc, decide_true, ↓reduceIte, spec_ok]
    refine A.ok ⟨hr.congr fun σ => ?_, fun h => absurd hc h, fun h => absurd hc h⟩
    simp only [keyReads, hc, not_true_eq_false, false_and, ↓reduceIte]
    split <;> simp
  have hkd : ¬ W.kind = .Accepting := fun h => hc (A.known.core.kind.mp h)
  have F := hS.fam
  have H := F.ranked
  have hN := A.known.core.nodesEq
  have hgood := A.good
  have hp := A.rep
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hcase⟩ := key_node hp.2
  obtain ⟨hkn, hU, hI⟩ | ⟨u, l, hnu, hx, hl⟩ : (keyList? x = none ∧ (∀ a, n ≠ .Unique a) ∧
      ∀ a, n ≠ .Index a) ∨ ∃ u l, (n = .Unique u ∨ n = .Index u) ∧
        (x = .unique l ∨ x = .index l) ∧ ExprRep nodes u.val l := by
    rcases hcase with ⟨u, l, h1, h2, h3⟩ | ⟨u, l, h1, h2, h3⟩ | h
    · exact Or.inr ⟨u, l, Or.inl h1, Or.inl h2, h3⟩
    · exact Or.inr ⟨u, l, Or.inr h1, Or.inr h2, h3⟩
    · exact Or.inl h
  · rw [key_rules_other Lemma_irEvalQueryWorldRunBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) () hkd (hN ▸ hn) hU hI, spec_ok]
    refine A.ok ⟨hr.congr fun σ => ?_, ?_, ?_⟩
    · simp [keyReads, hkn]
    · simp [hkn]
    · simp [hkn]
  have hkl : keyList? x = some l := by rcases hx with rfl | rfl <;> rfl
  have hlp : PlaceRep nodes heap { pi with expr := u } ⟨Φ, l⟩ := ⟨hp.1, hl⟩
  have hop := H.operand (l := l) hgood (by rcases hx with rfl | rfl <;> simp)
  have hnl : ¬ LeafW w ⟨Φ, x⟩ :=
    not_leaf_of (by rcases hx with rfl | rfl <;> simp) (by rcases hx with rfl | rfl <;> simp)
  have key : keyCore Lemma_irEvalQueryWorldRunBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      () W heap pi reads u  ⦃ r =>
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => S σ ∨ σ ∈ keyReads w R ⟨Φ, x⟩) ∧
        Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩) ∧
        (Late.MayBePresent w ⟨Φ, l⟩ →
          ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨Φ, l⟩).elems →
            Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) ⦄ := by
    unfold keyCore
    simp only [top_read A hlp,Std.bind_assoc,uncurry]
    refine spec_bind (recall_spec A hlp (below_of_mu hnl hop .same)) ?_
    rintro ⟨r, W1⟩ hr1
    simp only
    cases r with
    | Err h =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact hr1.err
    | Ok lr =>
    simp only [uncurry, Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, n1, M1, K1, hlr⟩ := hr1
    dsimp only at M1 K1 hlr
    have A1 := A.next M1 K1
    have hrec := hlr.2.1
    refine spec_bind (rep_is_top_spec hlr.1.1) ?_
    intro b hbt
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hnt : (R ⟨Φ, l⟩).rep.isTop = false := by
        cases e : (R ⟨Φ, l⟩).rep with
        | top P => cases hbt.mpr ⟨P, e⟩
        | _ => rfl
      refine ⟨ps1, n1, M1, K1, (hr.mono M1.step.places).congr fun σ => ?_, hrec, fun hm => ?_⟩
      · simp [keyReads, hkl, hnt]
      · rw [(Lemma.Ir.AbsStep.rep_isTop hrec).mpr hm] at hnt; cases hnt
    | true =>
    have htop : (R ⟨Φ, l⟩).rep.isTop = true := by
      obtain ⟨P, hP⟩ := hbt.mp rfl
      rw [hP]; rfl
    simp only [↓reduceIte]
    obtain ⟨ts, hts, htf⟩ := hlr.1.2.1
    have hbel : ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨Φ, l⟩).elems →
        Below w c.ann ⟨Φ, x⟩ ⟨Ψ, e⟩ := fun e Ψ h =>
      below_elem H hnl hop .same (fun h => absurd h hc) ((hrec.elems _).mpr (Or.inl h))
    have hT : ThunksOf nodes heap lr.elems (· ∈ (R ⟨Φ, l⟩).elems) := thunksOf_list hts htf
    refine spec_bind (elements_known_spec A1 (hfit.mono (by omega)) hT hbel) ?_
    rintro ⟨r, W2, ⟨⟩⟩ hr2
    simp only [uncurry]
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr2.err.after M1
    | Ok u =>
    simp only [bind_ok]
    obtain ⟨ps2, n2, M2, K2, -⟩ := hr2
    dsimp only at M2 K2
    have M02 := M1.trans M2
    refine spec_mono (key_rules_loop_spec (A.next M02 K2) (by rw [hts.1]; exact htf) hbel
      (fun τ hτ J hJ => keyPlaces_of_elem F hx hgood ((hrec.elems _).mpr (Or.inl hτ)) hJ)
      (hr.mono M02.step.places)) ?_
    intro r h
    refine (Post.after M02 h).mono ?_
    rintro _ ps3 ⟨h1, h2⟩
    refine ⟨h1.congr fun σ => ?_, hrec, fun _ => h2⟩
    simp only [keyReads, hkl, htop, hc, not_false_eq_true, and_self, ↓reduceIte]
  have hfin : ∀ r : core.result.Result Unit eval.query.table.Halt × eval.query.world.World ×
        eval.heap.Heap × eval.query.table.IdSet × Unit, Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 (fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => S σ ∨ σ ∈ keyReads w R ⟨Φ, x⟩) ∧
        Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩) ∧
        (Late.MayBePresent w ⟨Φ, l⟩ →
          ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨Φ, l⟩).elems →
            Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))) →
      Post nodes c w R E id.val ⟨Φ, x⟩ W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        PlacesOf ps' r.2.2.2.1 (fun σ => S σ ∨ σ ∈ keyReads w R ⟨Φ, x⟩) ∧
        (¬ w.cut → ∀ l, keyList? x = some l → Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) ∧
        (¬ w.cut → ∀ l, keyList? x = some l → Late.MayBePresent w ⟨Φ, l⟩ →
          ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨Φ, l⟩).elems →
            Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) := by
    intro r h
    refine h.mono ?_
    rintro _ ps' ⟨h1, h2, h3⟩
    refine ⟨h1, fun _ l' hl' => ?_, fun _ l' hl' => ?_⟩ <;> (rw [hkl] at hl'; cases hl')
    · exact h2
    · exact h3
  refine spec_mono ?_ hfin
  unfold eval.query.world.World.key_rules
  rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
  simp only [hkd, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index W.ctx pi n (hN ▸ hn), bind_ok]
  rcases hnu with rfl | rfl
  · exact key
  · rw [key_rules_loop1_eq _ _ _ _]; exact key

end Lemma.Link.WorldEnsure
