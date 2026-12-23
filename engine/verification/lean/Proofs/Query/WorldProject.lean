module
public import Proofs.Query.DirectLate
public import Proofs.Query.RustSearchMember

public import Proofs.Query.RuleLate
public import Proofs.Query.WorldAStepRun
public import Proofs.QueryRankLate

/-! **`World::step_of`** (`world.rs`): the abstract step at a place, or, for a projection of an
operand that may still change in the world of a request, `World::late_project`: every violation and
rigid value, and what the member of each instance that the operand may be is, read late when the
instance stands for the rows that a request may yet give. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-! ## One member -/

/-- What the member `l` of the instance `J` may be, read late at `rowPath`. -/
def MemberOut (w : Late.World) (l : Nat) (J : Instance) (o : Outcome) : Prop :=
  ∃ ρ, memberPlace? w l J = some ρ ∧
    ((J.path = rowPath ∧ w.out ρ o) ∨ (J.path ≠ rowPath ∧ Late.MayOut w ρ o))

/-- The place of the member `l` of the instance `J`, when it is read in the round and has an
outcome. -/
def MemberRead (w : Late.World) (l : Nat) (J : Instance) (ρ : Place) : Prop :=
  J.path ≠ rowPath ∧ memberPlace? w l J = some ρ ∧ ∃ o, Late.MayOut w ρ o

/-- The result `a` of an abstract step: its rep is exact for `T`, and its reads are the places of
which `S` holds, at most `n`. -/
def Acc (nodes : List ir.program.Node) (heap : eval.heap.Heap) (a : eval.query.astep.AResult)
    (T : Outcome → Prop) (S : Place → Prop) (n : Nat) : Prop :=
  (∃ B, RepOf nodes heap a.rep B ∧ Exact (Clo T) B) ∧
    ∃ sr, List.Forall₂ (PlaceRep nodes heap) a.reads.val sr ∧ (∀ ρ, ρ ∈ sr ↔ S ρ) ∧ sr.length ≤ n

theorem Acc.mono {a : eval.query.astep.AResult} {T : Outcome → Prop} {S : Place → Prop} {n : Nat}
    {heap' : eval.heap.Heap} (h : Acc nodes heap a T S n) (he : HeapExtends heap heap') :
    Acc nodes heap' a T S n := by
  obtain ⟨⟨B, h1, h2⟩, sr, h3, h4, h5⟩ := h
  exact ⟨⟨B, h1.mono he, h2⟩, sr, h3.imp fun _ _ h => heapExtends_place he h, h4, h5⟩

theorem Acc.congr {a : eval.query.astep.AResult} {T T' : Outcome → Prop} {S S' : Place → Prop}
    {n : Nat} (h : Acc nodes heap a T S n) (hT : ∀ o, T' o ↔ T o) (hS : ∀ ρ, S' ρ ↔ S ρ) :
    Acc nodes heap a T' S' n := by
  have e1 : T' = T := funext fun o => propext (hT o)
  have e2 : S' = S := funext fun o => propext (hS o)
  rw [e1, e2]; exact h

/-- **`World::project_member`**. -/
theorem project_member_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hcut : w.cut) {j l row : Usize} {J : Instance} {ln : Nat} (hJ : InstanceRep nodes heap j.val J)
    (hl : NatRep l ln) (hrow : PathRep heap row.val rowPath)
    (hgd : ∀ ρ, memberPlace? w ln J = some ρ → Near w c.ann π ρ)
    (hbelow : J.path ≠ rowPath → ∀ ρ, memberPlace? w ln J = some ρ → Below w c.ann π ρ)
    {a : eval.query.astep.AResult} {T : Outcome → Prop} {S : Place → Prop} {n : Nat}
    (hn : n < Usize.max) (ha : Acc nodes heap a T S n) :
    eval.query.world.World.project_member WorldStorage.projection W heap j l row a () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ _ => Fit r.2.2.1 64 ∧
        Acc nodes r.2.2.1 r.2.2.2.1 (RecordJoin.Union T (MemberOut w ln J))
          (fun ρ => S ρ ∨ MemberRead w ln J ρ) (n + 1) ⦄ := by
  have hca := (A.env hS).agree
  have hcx := hS.ctx
  subst hcx
  rw [WorldStorage.member_eq]
  refine spec_bind (table_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err h =>
    simp only [spec_ok]
    subst hr0
    rfl
  | Ok _ =>
  have hfit : Fit heap 0 := by unfold Fit; simpa using hr0
  have hnone : memberPlace? w ln J = none →
      (ok (core.result.Result.Ok (), W, heap, a, ()) : Result (core.result.Result Unit
        eval.query.table.Halt × eval.query.world.World × eval.heap.Heap ×
        eval.query.astep.AResult × Unit)) ⦃ r =>
      Post nodes w.ctx w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ _ => Fit r.2.2.1 64 ∧
        Acc nodes r.2.2.1 r.2.2.2.1 (RecordJoin.Union T (MemberOut w ln J))
          (fun ρ => S ρ ∨ MemberRead w ln J ρ) (n + 1) ⦄ := by
    intro hm
    rw [spec_ok]
    obtain ⟨⟨B, h1, h2⟩, sr, h3, h4, h5⟩ := ha
    refine A.ok ⟨hfit.mono (by omega), ⟨B, h1, union_none h2 fun o h => ?_⟩, sr, h3, fun ρ => ?_,
      by omega⟩
    · obtain ⟨ρ, h, -⟩ := h; rw [hm] at h; cases h
    · rw [h4 ρ]; simp [MemberRead, hm]
  refine spec_bind (gv_instance_definition hJ) ?_
  intro d hd
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rw [hd.1, hl.1] at ho
  cases hD : w.ctx.prog.definitions[J.definition]? with
  | none =>
    rw [hD] at ho
    dsimp only at ho
    subst ho
    exact hnone (by simp [memberPlace?, memberOf?, hD])
  | some D =>
  rw [hD] at ho
  dsimp only at ho
  cases hm : D.member ln with
  | none =>
    rw [hm] at ho
    dsimp only at ho
    subst ho
    exact hnone (by simp [memberPlace?, memberOf?, hD, hm])
  | some m =>
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  have hmp : memberPlace? w ln J = some ⟨J.frame ln, m.expr⟩ := by
    simp [memberPlace?, memberOf?, hD, hm]
  have hN := A.known.core.nodesEq
  refine spec_bind (Machine.member_place_spec (Machine.gvInternAt_of A.exprs) A.known.wf
    (hfit.room (by omega)) A.known.core.small hJ hl (by rw [← hN]; exact hmr.2.2.2.1)) ?_
  rintro ⟨q, heap1⟩ ⟨hext, hcl, hwf1, hsm1, hq⟩
  dsimp only at hext hcl hwf1 hsm1 hq
  simp only [uncurry]
  obtain ⟨M1, A1⟩ := A.grow hext hwf1 hsm1
  have hfit1 : Fit heap1 64 := by unfold Fit at hfit ⊢; omega
  refine spec_bind (gv_instance_path (heapExtends_instance hext hJ)) ?_
  intro p hp
  have hrow1 := Lemma.Link.HeapSpec.pathRep_mono hext hrow
  have hiff : p = row ↔ J.path = rowPath := by
    constructor
    · rintro rfl; exact Lists.pathFun hp _ hrow1
    · intro e; rw [e] at hp; exact UScalar.eq_of_val_eq (given_pathRep_inj hwf1 hp hrow1)
  obtain ⟨⟨B, h1, h2⟩, sr, h3, h4, h5⟩ := ha.mono hext
  by_cases hpr : p = row
  · -- at `rowPath`: the round before
    have hpath := hiff.mp hpr
    simp only [hpr, ↓reduceIte]
    refine spec_bind (late_spec A1 hcut hq (hgd _ hmp)) ?_
    rintro ⟨r1, W1⟩ hr1
    simp only [uncurry]
    cases r1 with
    | Err h =>
      simp only [spec_ok]
      exact hr1.err.after M1
    | Ok t =>
    obtain ⟨ps1, n1, M2, K2, ht, -⟩ := hr1
    dsimp only at M2 K2 ht
    refine spec_bind (RepOf.join hwf1 hfit1 h1 ht.1.1) ?_
    intro r2 hr2
    rw [spec_ok]
    refine ⟨ps1, _, M1.trans M2, K2, hfit1, ⟨_, hr2, exact_congr (clo_congr fun o => ?_)
      (join_rule h2 (exact_clo (A1.known.table.late hcut ⟨J.frame ln, m.expr⟩).1))⟩, sr, h3,
      fun ρ => ?_, by omega⟩
    · simp only [RecordJoin.Union, MemberOut, hmp, Option.some.injEq, exists_eq_left', hpath, true_and,
        ne_eq, not_true_eq_false, false_and, or_false]
    · rw [h4 ρ]; simp [MemberRead, hpath]
  · have hpath : J.path ≠ rowPath := fun h => hpr (hiff.mpr h)
    simp only [hpr, ↓reduceIte]
    refine spec_bind (rep_spec A1 hq (hbelow hpath _ hmp)) ?_
    rintro ⟨r1, W1⟩ hr1
    simp only [uncurry]
    cases r1 with
    | Err h =>
      simp only [spec_ok]
      exact hr1.err.after M1
    | Ok t =>
    obtain ⟨ps1, n1, M2, K2, ht, hrec⟩ := hr1
    dsimp only at M2 K2 ht
    refine spec_bind (Lemma.Link.QuerySearch.rep_isEmptyB_spec ht) ?_
    intro b hb
    have hcl : ∀ o, RecordJoin.Union T (Late.MayOut w ⟨J.frame ln, m.expr⟩) o ↔
        RecordJoin.Union T (MemberOut w ln J) o := fun o => by
      simp only [RecordJoin.Union, MemberOut, hmp, Option.some.injEq, exists_eq_left', hpath, false_and,
        ne_eq, not_false_eq_true, true_and, false_or]
    have hex := exact_congr (clo_congr hcl) (join_rule h2 (exact_clo (rep_exact hrec)))
    cases b with
    | true =>
      simp only [↓reduceIte]
      refine spec_bind (RepOf.join hwf1 hfit1 h1 ht) ?_
      intro r2 hr2
      rw [spec_ok]
      refine ⟨ps1, _, M1.trans M2, K2, hfit1, ⟨_, hr2, hex⟩, sr, h3, fun ρ => ?_, by omega⟩
      rw [h4 ρ]
      refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨-, h, ho⟩
      rw [hmp] at h; cases h
      have := (isEmptyB_false hrec).mpr ho
      rw [← hb] at this; cases this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v, hv, hvv⟩ := Lemma.Link.gv_push_ok a.reads q (by rw [h3.length_eq]; omega)
      simp only [hv, bind_ok]
      refine spec_bind (RepOf.join hwf1 hfit1 h1 ht) ?_
      intro r2 hr2
      rw [spec_ok]
      refine ⟨ps1, _, M1.trans M2, K2, hfit1, ⟨_, hr2, hex⟩, sr ++ [⟨J.frame ln, m.expr⟩], ?_,
        fun ρ => ?_, by simpa using h5⟩
      · show List.Forall₂ _ v.val _
        rw [hvv]; exact List.rel_append h3 (.cons hq .nil)
      · rw [List.mem_append, h4 ρ, List.mem_singleton]
        refine or_congr Iff.rfl ⟨?_, fun ⟨_, h, _⟩ => by rw [hmp] at h; cases h; rfl⟩
        rintro rfl
        exact ⟨hpath, hmp, (isEmptyB_false hrec).mp hb.symm⟩

/-! ## `late_project` -/

/-- The member `l` of an instance that the operand `⟨Φ, e⟩` may be is below the projection, when the
instance does not stand for the rows that a request may yet give. -/
theorem below_project_member (F : FamWorld w c.ann) (hcut : w.cut) {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} (hg : Late.GoodP w c.ann ⟨Φ, .project e l ds ty⟩) {J : Instance}
    (hJ : Late.MayOut w ⟨Φ, e⟩ (.val (.inst J))) (hrow : J.path ≠ rowPath) {ρ : Place}
    (hρ : memberPlace? w l J = some ρ) : Below w c.ann ⟨Φ, .project e l ds ty⟩ ρ := by
  obtain ⟨D, m, hD, hm, rfl⟩ := memberPlace?_iff.mp hρ
  have hmo := Late.fact_of F hJ
  have hpe : Late.GoodP w c.ann ⟨Φ, e⟩ := ⟨(RKR.project_operand F.hyp hg.1).1, hg.2⟩
  refine below_of_mu (not_leaf_of (by simp) (by simp)) ?_ (Late.within_member F.ranked hpe hJ)
  exact (RKR.project_lt F.hyp hg.1 hmo.out (hmo.goodI hpe) hD hm fun _ => hrow).imp_left
    fun h => ⟨h, fun _ => (hmo.clean hcut hpe _ rfl).inst.frameOf _⟩

/-- What a projection of an operand that may be `present` may be in the world of a request: every
violation and rigid value, and what the member of each instance that the operand may be is. -/
theorem stepHyp_late {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hcut : w.CutAt Φ e) (ht : Late.MayBePresent w ⟨Φ, e⟩) {C : ARep} {sr : List Place}
    (hC : Exact (Clo fun o => RV o ∨ ∃ J, Late.MayOut w ⟨Φ, e⟩ (.val (.inst J)) ∧ MemberOut w l J o) C)
    (hsr : ∀ ρ, ρ ∈ sr ↔ ρ = ⟨Φ, e⟩ ∨
      ∃ J, Late.MayOut w ⟨Φ, e⟩ (.val (.inst J)) ∧ MemberRead w l J ρ) :
    StepHyp w ⟨Φ, .project e l ds ty⟩ C sr := by
  obtain ⟨o0, h0, hp0⟩ := ht
  have hn0 : o0.NoValue := by
    rintro v rfl
    obtain ⟨s, hs, -⟩ := hp0
    simp [Outcome.sources] at hs
  have hne : ¬ (⟨Φ, .project e l ds ty⟩ : Place).IsElement := by
    rintro ⟨k, h, -⟩; cases h
  have hst0 : Late.AStep w (fun r => if r = ⟨Φ, e⟩ then some o0 else none)
      ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩] o0 := by
    refine .step (.projectNone (by simp) hn0) hne (by simp [Expr.bodyOp?]) ?_
    intro x _ _
    exact .none (Or.inl (by simp_all [Expr.through?])) hn0
  have hv0 : Valid w (fun r => if r = ⟨Φ, e⟩ then some o0 else none) [⟨Φ, e⟩] := by
    intro r hr o' ho'
    rw [List.mem_singleton.mp hr] at ho' ⊢
    simp only [↓reduceIte, Option.some.injEq] at ho'
    exact ho' ▸ h0
  have hm0 : Late.MayOut w ⟨Φ, .project e l ds ty⟩ o0 := .step hst0 hv0
  have hmem : ∀ {J : Instance} {D : Definition} {m : MemberDecl} {o : Outcome},
      Late.MayOut w ⟨Φ, e⟩ (.val (.inst J)) → w.ctx.prog.definitions[J.definition]? = some D →
      D.member l = some m → J.path ≠ rowPath → Late.MayOut w ⟨J.frame l, m.expr⟩ o →
      ∃ M, Late.AStep w M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨J.frame l, m.expr⟩] o ∧
        Valid w M [⟨Φ, e⟩, ⟨J.frame l, m.expr⟩] := by
    intro J D m o hJ hD hm hp ho
    refine ⟨fun r => if r = ⟨J.frame l, m.expr⟩ then some o else none,
      .member hJ hD hm (by simp) fun _ => hp, fun r _ o' ho' => ?_⟩
    by_cases h : r = ⟨J.frame l, m.expr⟩
    · simp only [h, ↓reduceIte, Option.some.injEq] at ho' ⊢
      exact ho' ▸ ho
    · simp [h] at ho'
  refine ⟨_, hC, ?_, ?_, ?_, ?_, ?_⟩
  · rintro o (h | ⟨J, hJ, ρ, hρ, ⟨hp, h⟩ | ⟨hp, h⟩⟩)
    · exact .free hm0 hp0 h
    · obtain ⟨D, m, hD, hm, rfl⟩ := memberPlace?_iff.mp hρ
      exact .lateMember hcut hJ hp hD hm h
    · obtain ⟨D, m, hD, hm, rfl⟩ := memberPlace?_iff.mp hρ
      obtain ⟨M, h1, h2⟩ := hmem hJ hD hm hp h
      exact .step h1 h2
  · rintro o ⟨M, rs, hA, hV⟩
    refine Or.inl ?_
    cases hA with
    | step hs _ _ hl => exact Or.inl fun v hv => ((hl e rfl hcut).2 v hv).resolve_right (by simp)
    | member hJ hD hm h hl =>
      exact Or.inr ⟨_, hJ, _, memberPlace?_iff.mpr ⟨_, _, hD, hm, rfl⟩,
        Or.inr ⟨hl hcut, hV _ (by simp) _ h⟩⟩
    | keys hx => simp at hx
  · intro M rs o ρ hA hV hρ
    refine Or.inl ((hsr ρ).mpr ?_)
    cases aStepOwn_aStep hA with
    | step hs _ _ hl =>
      rcases (hl e rfl hcut).1 with h | ⟨_, _, h⟩
      · rw [h] at hρ; exact Or.inl (List.mem_singleton.mp hρ)
      · cases h
    | member hJ hD hm h hl =>
      rcases List.mem_cons.mp hρ with h' | h'
      · exact Or.inl h'
      · rw [List.mem_singleton.mp h']
        exact Or.inr ⟨_, hJ, hl hcut, memberPlace?_iff.mpr ⟨_, _, hD, hm, rfl⟩, _,
          hV _ (by simp) _ h⟩
    | keys hx => simp at hx
  · intro ρ hρ
    rcases (hsr ρ).mp hρ with rfl | ⟨J, hJ, hp, hm', o, ho⟩
    · exact ⟨_, _, _, QueryAStep.aStepOwn_of_notGiven (by simp) hst0, hv0, List.mem_singleton_self _⟩
    · obtain ⟨D, m, hD, hm, rfl⟩ := memberPlace?_iff.mp hm'
      obtain ⟨M, h1, h2⟩ := hmem hJ hD hm hp ho
      exact ⟨M, _, o, QueryAStep.aStepOwn_of_notGiven (by simp) h1, h2, by simp⟩
  · rintro o ⟨_, _, _, _, J, D, m, he, -, hJ, hp, hD, hm, ho⟩
    cases he
    exact Or.inr ⟨J, hJ, _, memberPlace?_iff.mpr ⟨D, m, hD, hm, rfl⟩, Or.inl ⟨hp, ho⟩⟩

/-- A projection visits each borrowed instance once. The caller accounts
    for the state at the cursor and provides the checked member operation. -/
structure ProjectionAccess {M : Type} (buf : eval.query.world.ProjectionBuffer M)
    (active : eval.query.world.World → eval.heap.Heap → Nat → M → Prop)
    (paid : M → Prop) (denied : eval.storage.Stop → Prop)
    (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Usize) (π : Place) (pi : eval.outcome.Place) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Prop where
  finish : ∀ {t h k state}, active t h k state → paid state
  visit : ∀ {t h k state qs n} {j l row : Usize} {J ln a T S},
    active t h k state → k < heap.cells.val.length →
    Move nodes c w id.val W heap ps t h qs n → At nodes c w R E id.val π pi t h qs →
    w.cut → InstanceRep nodes h j.val J → NatRep l ln →
    PathRep h row.val rowPath →
    (∀ ρ, memberPlace? w ln J = some ρ → Near w c.ann π ρ) →
    (J.path ≠ rowPath → ∀ ρ, memberPlace? w ln J = some ρ → Below w c.ann π ρ) →
    Acc nodes h a T S (k + 1) →
    ∀ result out dst acc,
    eval.query.world.World.project_member WorldStorage.projection t h j l row a () =
      ok (result,out,dst,acc,()) →
    eval.query.world.World.project_member buf t h j l row a state ⦃ r =>
      (r.1 = result ∧ r.2.1 = out ∧ r.2.2.1 = dst ∧ r.2.2.2.1 = acc ∧
        active out dst (k + 1) r.2.2.2.2) ∨ ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄

theorem late_loop_using {M : Type} {buf : eval.query.world.ProjectionBuffer M}
    {active : eval.query.world.World → eval.heap.Heap → Nat → M → Prop}
    {paid : M → Prop} {denied : eval.storage.Stop → Prop}
    (access : ProjectionAccess buf active paid denied nodes c w R E id π pi W heap ps)
    (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 0) {op : eval.outcome.Place} {l : Usize} {orep : eval.query.table.Rep}
    (hop : LateOp nodes heap w R π op l orep)
    {heap1 : eval.heap.Heap} {row : Usize} {p : eval.query.table.Parts}
    {v : alloc.vec.Vec eval.outcome.Place} {js : Slice Usize} {state : M}
    (hg : Grew nodes heap heap1 1) (hrow : PathRep heap1 row.val rowPath)
    (hp : PartsRep nodes heap1 p AParts.empty) (hvv : v.val = [op])
    (hjs0 : orep.instances = ok js) (start : active W heap1 0 state) :
    W.late_project_loop buf heap1 l state row ⟨.Top p,v⟩ js 0#usize ⦃ r =>
      (paid r.2.2.2 ∧
        W.late_project_loop WorldStorage.projection heap1 l () row ⟨.Top p,v⟩ js 0#usize =
          ok (r.1,r.2.1,r.2.2.1,()) ∧
        Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t _ =>
        ∃ C sr, RepRep nodes r.2.2.1 t.rep C ∧
          List.Forall₂ (PlaceRep nodes r.2.2.1) t.reads.val sr ∧ StepHyp w π C sr) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄ := by
  obtain ⟨hcut, e, ln, ds, ty, hx, hopr, hl, hrep, htop, hrec⟩ := hop
  obtain ⟨Φ, x⟩ := π
  dsimp only at hx hopr hrep htop hrec ⊢
  subst hx
  obtain ⟨M1, A1⟩ := A.grew hg
  have hrep1 := WorldMono.repRep_mono hg.1 hrep
  obtain ⟨js',hvjs,hjs⟩ := QuerySearch.borrowed_instances hrep1
  rw [hjs0,ok.injEq] at hvjs
  subst js'
  have hjl := QuerySearch.repRep_insts_le hrep
  have hlen := hjs.length_eq
  set T : Nat → Outcome → Prop := fun k o => RV o ∨ ∃ i < k, ∃ J,
    (R ⟨Φ, e⟩).rep.parts.insts[i]? = some J ∧ MemberOut w ln J o with hT
  set Sr : Nat → Place → Prop := fun k ρ => ρ = ⟨Φ, e⟩ ∨ ∃ i < k, ∃ J,
    (R ⟨Φ, e⟩).rep.parts.insts[i]? = some J ∧ MemberRead w ln J ρ with hSr
  have hacc0 : Acc nodes heap1 { rep := .Top p, reads := v } (T 0) (Sr 0) 1 := by
    refine ⟨⟨topR, ⟨topR, top_empty_rep hp, ARep.Same.refl _⟩, ?_⟩, [⟨Φ, e⟩], ?_, by simp [hSr],
      by simp⟩
    · have : T 0 = RV := by funext o; simp [hT]
      rw [this]; exact topR_exact
    · show List.Forall₂ _ v.val _
      rw [hvv]; simpa [alloc.vec.Vec.new] using heapExtends_place hg.1 hopr
  generalize first : W.late_project_loop WorldStorage.projection heap1 l () row
    ⟨.Top p,v⟩ js 0#usize = direct
  unfold eval.query.world.World.late_project_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.heap.Heap × M × eval.query.astep.AResult ×
      Usize => js.val.length - x.2.2.2.2.val)
    (inv := fun x => x.2.2.2.2.val ≤ js.val.length ∧
      active x.1 x.2.1 x.2.2.2.2.val x.2.2.1 ∧
      x.1.late_project_loop WorldStorage.projection x.2.1 l () row x.2.2.2.1 js x.2.2.2.2 = direct ∧
      ∃ ps1 n1,
      Move nodes c w id.val W heap ps x.1 x.2.1 ps1 n1 ∧ Known nodes c w R E id.val x.1 x.2.1 ps1 ∧
      HeapExtends heap1 x.2.1 ∧
      Acc nodes x.2.1 x.2.2.2.1 (T x.2.2.2.2.val) (Sr x.2.2.2.2.val) (x.2.2.2.2.val + 1))
  swap
  · exact ⟨by simp, start, first, ps, _, M1, A1.known, heapExtends_refl _, hacc0⟩
  rintro ⟨W1, heap2, state1, a, k⟩ ⟨hk, ready, replay, ps1, n1, M, K, hext, hacc⟩
  dsimp only at hk ready M K hext hacc ⊢
  dsimp only at replay
  unfold eval.query.world.World.late_project_loop at replay
  rw [loop.eq_1] at replay
  dsimp only [uncurry,eval.query.world.World.late_project_loop.body] at replay
  unfold eval.query.world.World.late_project_loop.body
  by_cases hkl : k.val < js.val.length
  · have hlt : k < Slice.len js := by scalar_tac
    obtain ⟨j, hj⟩ : ∃ j, js.val[k.val]? = some j := ⟨_, List.getElem?_eq_getElem hkl⟩
    obtain ⟨J, hJ, hJr⟩ := Lemma.Ir.forall₂_getElem? hjs hj
    simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hj, bind_ok]
    obtain ⟨o,ho,j1,rfl,hj1⟩ := spec_imp_exists (gv_instance_of_value (gv_valueRep_ext hext hJr))
    rw [ho,bind_ok]
    have hmJ : Late.MayOut w ⟨Φ, e⟩ (.val (.inst J)) := (hrec.insts J).mpr (List.mem_of_getElem? hJ)
    have near : ∀ ρ, memberPlace? w ln J = some ρ → Near w c.ann ⟨Φ,.project e ln ds ty⟩ ρ := by
      intro ρ hρ
      obtain ⟨D,m,hD,hm,rfl⟩ := memberPlace?_iff.mp hρ
      exact member_near hS.fam A.good hmJ hD hm
    have below := fun hne ρ hρ => below_project_member hS.fam hcut A.good hmJ hne (ρ := ρ) hρ
    have path := Lemma.Link.HeapSpec.pathRep_mono hext hrow
    obtain ⟨⟨r,W2,heap3,a2,⟨⟩⟩,call,hr⟩ := spec_imp_exists
      (project_member_spec hS (A.next M K) hcut hj1 hl path near below
        (by unfold Fit at hfit; omega) hacc)
    refine spec_bind (access.visit ready (by omega) M (A.next M K) hcut hj1 hl path near below
      hacc _ _ _ _ call) ?_
    rintro ⟨rout,t,dst,acc,next⟩ outcome
    dsimp only at outcome
    simp only [uncurry]
    rcases outcome with ⟨er,et,ed,ea,ready'⟩ | ⟨reason,rfl,stop⟩
    case inr =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
      exact .inr ⟨reason,rfl,stop⟩
    subst rout t dst acc
    simp only [hlt,↓reduceIte,Lemma.Link.typ_slice_index _ _ _ hj,ho,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at replay
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      simp only [from_halt,bind_ok] at replay
      exact .inl ⟨access.finish ready',replay.symm,hr.err.after M⟩
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps2, n2, M2, K2, hf2, hacc2⟩ := hr
    dsimp only at M2 K2 hf2 hacc2
    obtain ⟨k1, hk1, hk1v⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize)
      (by scalar_tac))
    simp only [hk1, bind_ok, spec_ok]
    have hk1v : k1.val = k.val + 1 := by simpa using hk1v
    simp only [bind_ok,hk1] at replay
    refine ⟨⟨by omega, by rw [hk1v]; exact ready', replay, ps2, _, M.trans M2, K2, heapExtends_trans hext M2.step.heap, ?_⟩, by omega⟩
    rw [hk1v]
    refine hacc2.congr (fun o => ?_) fun ρ => ?_
    · simp only [hT, RecordJoin.Union, or_assoc, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
        exists_eq_left, hJ, Option.some.injEq, exists_eq_left']
    · simp only [hSr, or_assoc, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
        exists_eq_left, hJ, Option.some.injEq, exists_eq_left']
  · have hge : ¬ k < Slice.len js := by scalar_tac
    simp only [hge, ↓reduceIte, spec_ok]
    obtain ⟨⟨B, ⟨C, hC, hCB⟩, hB⟩, sr, hs1, hs2, -⟩ := hacc
    have hidx : ∀ X : Instance → Prop, (∃ i < k.val, ∃ J,
        (R ⟨Φ, e⟩).rep.parts.insts[i]? = some J ∧ X J) ↔
        ∃ J, Late.MayOut w ⟨Φ, e⟩ (.val (.inst J)) ∧ X J := fun X => by
      constructor
      · rintro ⟨i, -, J, hJ, h⟩
        exact ⟨J, (hrec.insts J).mpr (List.mem_of_getElem? hJ), h⟩
      · rintro ⟨J, hJ, h⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((hrec.insts J).mp hJ)
        exact ⟨i, by have := (List.getElem?_eq_some_iff.mp hi).1; omega, J, hi, h⟩
    have hpr := (Lemma.Ir.AbsStep.rep_isTop hrec).mp htop
    simp only [hge,↓reduceIte,bind_ok] at replay
    refine .inl ⟨access.finish ready,replay.symm,ps1, n1, M, K, C, sr, hC, hs1, stepHyp_late ⟨hcut, top_changes hS.fam
        ⟨(RKR.project_operand hS.fam.hyp A.good.1).1, A.good.2⟩ hpr⟩ hpr
      (exact_congr (clo_congr fun o => ?_) (AbsStep.exact_same (Lemma.Ir.ARep.Same.symm' hCB) hB)) fun ρ => ?_⟩
    · exact or_congr Iff.rfl (hidx fun J => MemberOut w ln J o)
    · rw [hs2 ρ]; exact or_congr Iff.rfl (hidx fun J => MemberRead w ln J ρ)

/-- **`World::late_project`**: the projection of an operand that may still change. -/
theorem late_project_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hfit : Fit heap 0) {op : eval.outcome.Place} {l : Usize} {orep : eval.query.table.Rep}
    (hop : LateOp nodes heap w R π op l orep) :
    eval.query.world.World.late_project WorldStorage.projection W heap op l orep () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t _ =>
        ∃ C sr, RepRep nodes r.2.2.1 t.rep C ∧
          List.Forall₂ (PlaceRep nodes r.2.2.1) t.reads.val sr ∧ StepHyp w π C sr ⦄ := by
  have hbig := usize_big
  rw [WorldStorage.project_eq]
  refine spec_bind (row_path_spec A (hfit.mono (by omega))) ?_
  rintro ⟨row, heap1⟩ ⟨hg, hrow⟩
  dsimp only at hg hrow
  simp only [uncurry]
  refine spec_bind (parts_empty_spec nodes heap1) ?_
  intro p hp
  obtain ⟨v, hv, hvv⟩ := Lemma.Link.gv_push_ok (alloc.vec.Vec.new eval.outcome.Place) op
    (by simp only [alloc.vec.Vec.new]; exact Nat.lt_of_lt_of_le (by norm_num) hbig)
  rw [hv, bind_ok]
  have idHop := hop
  obtain ⟨_,_,_,_,_,_,_,_,rep,_⟩ := idHop
  obtain ⟨js,hjs,-⟩ := QuerySearch.borrowed_instances rep
  rw [hjs,bind_ok]
  have access : ProjectionAccess WorldStorage.projection (fun _ _ _ _ => True) (fun _ => True)
      (fun _ => False) nodes c w R E id π pi W heap ps := by
    refine ⟨fun _ => trivial,?_⟩
    intro t h k state qs n j l row J ln a T S _ _ _ _ _ _ _ _ _ _ _ result out dst acc call
    cases state
    rw [call,spec_ok]
    exact .inl ⟨rfl,rfl,rfl,rfl,trivial⟩
  refine spec_mono (late_loop_using access hS A hfit hop hg hrow hp
    (by simpa [alloc.vec.Vec.new] using hvv) hjs trivial) ?_
  rintro r (⟨_,_,post⟩ | ⟨_,_,bad⟩)
  · exact post
  · exact bad.elim

/-- **`World::step_of`**: the rep and the reads of the abstract step (`StepHyp`). -/
theorem step_of_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 0) {known : eval.paths.Followed}
    (hk : KnownOk nodes heap w π known) :
    Lemma.Link.WorldStorage.directStep W heap id pi known ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2 fun t _ =>
        ∃ C sr, RepRep nodes r.2.2 t.rep C ∧
          List.Forall₂ (PlaceRep nodes r.2.2) t.reads.val sr ∧ StepHyp w π C sr ⦄ := by
  rw [WorldStorage.step_eq]
  refine spec_bind (late_operand_spec hS A) ?_
  rintro ⟨r, W1⟩ hr
  simp only [uncurry]
  cases r with
  | Err h =>
    rw [spec_ok]
    exact hr.err
  | Ok o =>
  obtain ⟨ps1, n, M, K, ho⟩ := hr
  dsimp only at M K ho
  have A1 := A.next M K
  cases o with
  | none =>
    refine spec_mono (world_astep_spec hS hrep hδ A1 hfit (fun e l ds ty he hc => ?_) hk)
      fun r h => h.after M
    obtain ⟨h1, h2⟩ := ho hc.1 e l ds ty he
    refine not_cutAt_of_not_top hS.fam (fun hp => ?_) hc
    rw [(Lemma.Ir.AbsStep.rep_isTop h2).mpr hp] at h1
    cases h1
  | some t =>
    obtain ⟨op, l, orep⟩ := t
    refine spec_bind (late_project_spec hS A1 hfit ho) ?_
    rintro ⟨r,t,h,⟨⟩⟩ hpost
    simp only [uncurry,spec_ok]
    exact hpost.after M

end Lemma.Link.WorldEnsure
