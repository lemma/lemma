module

public import Proofs.Query.RustWorldRulesGiven
public import Proofs.Query.OutcomeDemand
public import Proofs.Query.RustWorldElemsEnd
public import Proofs.QueryOutcomeProgressTyped
public import Proofs.QueryFamilyBase
public import Proofs.QueryWorldTSStepGiven

/-! Part C9b of goal 5, run 9: **`World::given_rules`** (`world.rs`) against the model of `compute`
(`givenRep`, `suppliedEls`, `givenRowsEls`, `fallbackSrc`, `SupRead`, `OpenGiven` of
QueryRecordJoin.lean, QueryRecord.lean), and the facts of the model it needs: the member of a
`given` at a reached place exists (from typing: a reached place is good, so well typed), and the
places it stops at are demanded. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Record Lemma.Ir.RecordJoin Lemma.Link.Lists Lemma.Link.TableSpec
open Lemma.Link.QueryTable Lemma.Ir.Demand

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-! ## The member of a `given` -/

/-- **The member of a `given` at a reached place exists**: a reached place is good
(`reached_good`), so a well-typed place of the world (`good_placeTyW`), and a well-typed `given` is
the expression of a member of the definition of its instance (`given_ctx`). -/
theorem given_member_of_reached {A : Annotations} {π : Place} (hπ : OutcomeReach.Reached w A π)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (he : π = ⟨Φ, .given l fb⟩) :
    ∃ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m := by
  obtain ⟨L, H⟩ := OutcomeReach.reached_hyp hπ
  obtain ⟨d, Γ, ns, a, hP⟩ := QueryDepthW.Family.good_placeTyW (OutcomeReach.reached_good hπ)
  subst he
  obtain ⟨-, -, -, hd, D, m, hD, hm, -⟩ := QueryDepthW.TS.GivenP.given_ctx H hP
  subst hd
  exact ⟨D, m, hD, hm⟩

/-- The costs of the values of a representable request have a bound (the request supplies finitely
many keys). -/
theorem req_cost_bound (hrep : w.ctx.Representable) :
    ∃ K, ∀ k rv, w.ctx.req k = some rv → rv.cost ≤ K := by
  obtain ⟨ks, -, hks⟩ := hrep.2.2.1
  refine ⟨(ks.map fun k => ((w.ctx.req k).map ReqVal.cost).getD 0).sum, fun k rv hk => ?_⟩
  have hmem : k ∈ ks := hks k (by simp [hk])
  have : ((w.ctx.req k).map ReqVal.cost).getD 0 ∈ ks.map fun k => ((w.ctx.req k).map
      ReqVal.cost).getD 0 := List.mem_map.mpr ⟨k, hmem, rfl⟩
  have hle := List.le_sum_of_mem this
  simpa [hk] using hle

/-! ## The model at a place that is no free `given` -/

/-- The place is no `given` that no argument binds. -/
def GivenOff (π : Place) : Prop :=
  ∀ l fb, π.expr = .given l fb → π.frame.instance.argument l ≠ none

/-- The fallback place of a `given` that no argument binds and the request does not supply: the
place `fallback_elements` recalls. -/
noncomputable def fallbackFin (w : World) (π : Place) : List Place :=
  match π.expr with
  | .given l (some e) =>
    if π.frame.instance.argument l = none ∧ w.ctx.req (π.frame.keyOf l) = none then
      [⟨π.frame, e⟩] else []
  | _ => []

theorem givenOff_model {π : Place} (h : GivenOff π) (st : ARep) (R : Place → ARec) (A : ARep) :
    suppliedEls w π = [] ∧ givenRowsEls w st π = [] ∧ fallbackSrc w R π = [] ∧
      fallbackFin w π = [] ∧ (∀ σ, ¬ SupRead w π σ) ∧ ¬ OpenGiven w π ∧
      givenRep w π A = A := by
  obtain ⟨Φ, x⟩ := π
  have hO : ¬ OpenedAt w ⟨Φ, x⟩ := by
    rintro ⟨l, fb, D, m, hx, hb, -⟩
    exact h l fb hx hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [givenRep, hO]⟩
  · unfold suppliedEls
    split
    · rename_i l fb hx
      split
      · split
        · exact absurd ‹_ ∧ _›.1 (h l fb hx)
        · rfl
      · rfl
    · rfl
  · unfold givenRowsEls
    split
    · rename_i l fb hx
      split
      · split
        · exact absurd ‹_ ∧ _›.1 (h l fb hx)
        · rfl
      · rfl
    · rfl
  · unfold fallbackSrc
    split
    · rename_i l e hx
      split
      · exact absurd ‹_ ∧ _›.1 (h l (some e) hx)
      · rfl
    · rfl
  · unfold fallbackFin
    split
    · rename_i l e hx
      split
      · exact absurd ‹_ ∧ _›.1 (h l (some e) hx)
      · rfl
    · rfl
  · rintro σ ⟨Φ', l, fb, D, m, rv, f, rs, he, hb, -⟩
    cases he
    exact h l fb rfl hb
  · rintro ⟨Φ', l, fb, D, m, he, hb, -⟩
    cases he
    exact h l fb rfl hb

/-! ## The model at a free `given` -/

section Free

variable {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
  (hb : Φ.instance.argument l = none)
  (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
include hb hD hm

omit hb in
theorem memberOf_free : memberOf? w Φ.instance l = some m := by simp [memberOf?, hD, hm]

theorem opened_free_iff : OpenedAt w ⟨Φ, .given l fb⟩ ↔ w.Unsettled Φ l m.ty := by
  constructor
  · rintro ⟨l', fb', D', m', he, -, hD', hm', hU⟩
    cases he
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact hU
  · intro hU
    exact ⟨l, fb, D, m, rfl, hb, hD, hm, hU⟩

omit hb in
theorem suppliedEls_settled (hU : ¬ w.Unsettled Φ l m.ty) :
    suppliedEls w ⟨Φ, .given l fb⟩ = [] := by
  simp only [suppliedEls, memberOf_free hD hm]
  split
  · exact absurd ‹_ ∧ _›.2 hU
  · rfl

theorem givenRep_settled (hU : ¬ w.Unsettled Φ l m.ty) (A : ARep) :
    givenRep w ⟨Φ, .given l fb⟩ A = A := by
  simp [givenRep, (opened_free_iff hb hD hm).not.mpr hU]

theorem givenRowsEls_free (st : ARep) (t : Thunk) :
    t ∈ givenRowsEls w st ⟨Φ, .given l fb⟩ ↔
      (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∧ rowDef? m.ty ≠ none ∧
        t ∈ elemsOfVals (listsOf st) := by
  simp only [givenRowsEls, memberOf_free hD hm]
  split
  · rename_i hc
    exact ⟨fun ht => ⟨hc.2.1, hc.2.2, ht⟩, fun h => h.2.2⟩
  · rename_i hc
    simp only [List.not_mem_nil, false_iff]
    exact fun h => hc ⟨hb, h.1, h.2.1⟩

theorem supRead_free (σ : Place) :
    SupRead w ⟨Φ, .given l fb⟩ σ ↔ ∃ RV, w.ctx.req (Φ.keyOf l) = some RV ∧
      ReqRead w Φ.instance.definition l m.ty RV σ := by
  constructor
  · rintro ⟨Φ', l', fb', D', m', rv, f, rs, he, -, hD', hm', hr, hsh, hf, hu, hσ⟩
    cases he
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact ⟨rv, hr, hsh, f, rs, hf, hu, hσ⟩
  · rintro ⟨RV, hr, hsh, f, rs, hf, hu, hσ⟩
    exact ⟨Φ, l, fb, D, m, RV, f, rs, rfl, hb, hD, hm, hr, hsh, hf, hu, hσ⟩

theorem openGiven_free : OpenGiven w ⟨Φ, .given l fb⟩ ↔ w.Supplies Φ l := by
  constructor
  · rintro ⟨Φ', l', fb', D', m', he, -, -, -, hs⟩
    cases he
    exact hs
  · intro hs
    exact ⟨Φ, l, fb, D, m, rfl, hb, hD, hm, hs⟩

end Free

/-- The fallback of a free `given`: the places of `fallbackFin` and `fallbackSrc` are those of
`given_reads` (`fbSrc`) when the request supplies none. -/
theorem fallback_free {Φ : Frame} {l : Nat} {fb : Option Expr} (hb : Φ.instance.argument l = none)
    (R : Place → ARec) :
    (∀ ρ, ρ ∈ fallbackFin w ⟨Φ, .given l fb⟩ ↔
      w.ctx.req (Φ.keyOf l) = none ∧ (fb.map fun e => (⟨Φ, e⟩ : Place)) = some ρ) ∧
    (∀ ρ, ρ ∈ fallbackSrc w R ⟨Φ, .given l fb⟩ ↔
      w.ctx.req (Φ.keyOf l) = none ∧ ρ ∈ fbSrc (fb.map fun e => (⟨Φ, e⟩ : Place)) R) := by
  cases fb with
  | none => simp [fallbackFin, fallbackSrc, fbSrc]
  | some e =>
    refine ⟨fun ρ => ?_, fun ρ => ?_⟩
    · simp only [fallbackFin, hb, true_and, Option.map_some, Option.some.injEq]
      split <;> simp_all [eq_comm]
    · simp only [fallbackSrc, hb, true_and, fbSrc, Option.map_some]
      by_cases hr : w.ctx.req (Φ.keyOf l) = none
      · by_cases he : (R ⟨Φ, e⟩).rep.isEmptyB = false
        · simp [hr, he, Option.filter]
        · simp [hr, he, Option.filter]
      · simp [hr]

/-! ## The places `given_rules` stops at are demanded -/

/-- The fallback place of a free `given` that the request does not supply is demanded at a reached
place (`AStep.givenFallback` reads it first). -/
theorem fallback_demands {A : Annotations} {Φ : Frame}
    {l : Nat} {e : Expr} (hπ : OutcomeReach.Reached w A ⟨Φ, .given l (some e)⟩)
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none) :
    Demands w ⟨Φ, .given l (some e)⟩ ⟨Φ, e⟩ := by
  refine OutcomeReach.readIf_demands hπ (by simp [Place.IsElement]) (fun l b hb => by
    simp [Expr.bodyOp?] at hb) (fun _ => ?_)
  refine ⟨fun _ => some (.val (.bool true)), [⟨Φ, e⟩], .val (.bool true), 0, ?_, rfl, fun j hj => by omega⟩
  exact .givenFallback hb hr rfl

/-- A place on the walk to a unit that the value the request supplies names is demanded
(`Demands.unit`). -/
theorem reqErr_demands {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
    (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    {RV : ReqVal} (hr : w.ctx.req (Φ.keyOf l) = some RV) {σ : Place}
    (h : ReqErr w Φ.instance.definition l m.ty RV σ) : Demands w ⟨Φ, .given l fb⟩ σ := by
  obtain ⟨hsh, f, hf, hwd⟩ := h
  exact .unit ⟨Φ, l, fb, D, m, RV, rfl, hb, hD, hm, hsh, hf, Or.inl hr⟩ hwd

/-! ## The bound of `given_rules` -/

/-- The load before `given_reads`: `unsettled_given` (`guF`), `supplied_rules` (`supF`), `supplies`
(the cells and `4`), `path_push` (`2`) and `given_rows` (at most `2^32` a cell: `2^30` elements a
list, a list a cell). -/
def gL (n : Nat) : Nat := (2 ^ 32 + 1) * (2 * supF (n + guF n) + 6)

/-- The load bound of `given_rules`, with request values of a cost at most `K`: `gL`, then
`given_reads` (`request_reads` runs `unit_reads_of` once per unit named, `fallback_elements` one
`recall`). -/
def givF (g : Nat → Nat) (K n : Nat) : Nat := (ureadF g)^[K] (gL n) + recF g (gL n)

theorem gL_mono : Monotone gL := by
  intro a b hab
  have h1 : a + guF a ≤ b + guF b := by unfold guF; omega
  have h2 := grows_supF.1 h1
  unfold gL
  exact Nat.mul_le_mul_left _ (by omega)

theorem le_gL (n : Nat) : n + guF n ≤ gL n := by
  have := grows_supF.2 (n + guF n)
  unfold gL
  have : 2 * supF (n + guF n) + 6 ≤ (2 ^ 32 + 1) * (2 * supF (n + guF n) + 6) :=
    Nat.le_mul_of_pos_left _ (by norm_num)
  omega

theorem grows_givF {g : Nat → Nat} (hg : Grows g) (K : Nat) : Grows (givF g K) := by
  have hU := grows_ureadF hg
  have hR := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold givF
    have h1 := gL_mono hab
    exact Nat.add_le_add (iterate_mono hU K h1) (hR.1 h1)
  · unfold givF
    have := le_gL n
    have := le_iterate hU K (gL n)
    omega

/-! ## The post -/

/-- What `given_rules` gives at `π`, from the world `W0` of the places `ps0`, the step's rep
standing for `St`, the rep for `A0`, the reads of `S0`, the elements of `E0` and the families of
`F0`: on `Ok b`, `b` is whether the place has global reads (`OpenGiven`), the rep stands for
`givenRep`, the reads `SupRead` added, the fallback place read finished, the elements
`suppliedEls`, `givenRowsEls` and those of `fallbackSrc` added and the families of `fallbackSrc`;
on `Err`, a place not finished that `π` demands. `R` is the map of the records of the world after
it. -/
def GRulesPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (B : Nat)
    (π : Place) (St A0 : ARep) (S0 : Place → Prop) (E0 : Thunk → Prop) (F0 : Place → Prop)
    (q : core.result.Result Bool eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet × eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    CellsSmall q.2.2.1 ∧
    (∀ b, q.1 = .Ok b →
      (b = true ↔ OpenGiven w π) ∧
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧ ARep.Same C (givenRep w π A0)) ∧
      PlacesOf ps' q.2.2.2.2.1 (fun σ => S0 σ ∨ SupRead w π σ) ∧
      (∀ ρ ∈ fallbackFin w π, ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ρ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.2.2.elems (fun t => E0 t ∨ t ∈ suppliedEls w π ∨
        t ∈ givenRowsEls w St π ∨ ∃ ρ ∈ fallbackSrc w (recOf nodes q.2.1 q.2.2.1 ps') π,
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.2.2.families (fun σ => F0 σ ∨
        ∃ ρ ∈ fallbackSrc w (recOf nodes q.2.1 q.2.2.1 ps') π,
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧ Demands w π σ)

/-- `given_rules` at a place that is no free `given`: everything kept. -/
theorem gRulesPost_off {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {π : Place} (hoff : GivenOff π) {St A0 : ARep}
    {rep : eval.query.table.Rep} (hA : RepRep nodes heap rep A0)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0) {B : Nat}
    (hB : load W heap ps ≤ B) :
    GRulesPost nodes w wid T W heap ps B π St A0 S0 E0 F0 (.Ok false, W, heap, rep, reads, el) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    givenOff_model (w := w) hoff St (recOf nodes W heap ps) A0
  refine ⟨ps, StpR.refl hw h, hB, hcs, fun b hb => ?_, fun e he => (nomatch he)⟩
  cases hb
  refine ⟨by simp [h6], ⟨A0, hA, by rw [h7]; exact ARep.Same.refl _⟩,
    placesOf_iff hS0 (fun σ => by simp [h5]), by simp [h4],
    thunksOf_iff hE (fun t => by simp [h1, h2, h3]), placesOf_iff hF (fun σ => by simp [h3])⟩

/-- The node of a `given`, or of anything else. -/
theorem given_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    (∃ u j l fbx, nodes[i]? = some (.Given u j) ∧ x = .given l fbx ∧ NatRep u l ∧
      (match j with
        | none => fbx = none
        | some j => ∃ e, fbx = some e ∧ ExprRep nodes j.val e)) ∨
    (∃ n, nodes[i]? = some n ∧ (∀ u j, n ≠ .Given u j) ∧ ∀ l fb, x ≠ .given l fb) := by
  cases hx with
  | givenNone h hl => exact Or.inl ⟨_, none, _, none, h, rfl, hl, rfl⟩
  | givenSome h hl he => exact Or.inl ⟨_, some _, _, _, h, rfl, hl, _, rfl, he⟩
  | _ =>
    refine Or.inr ⟨_, by assumption, ?_, ?_⟩ <;> intro _ _ h <;> cases h

theorem given_rules_other {W : eval.query.world.World} {heap : eval.heap.Heap}
    {p : eval.outcome.Place} {step rep : eval.query.table.Rep} {reads : eval.query.table.IdSet}
    {el : eval.query.world.Elems} {n : ir.program.Node}
    (hn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n) (hG : ∀ u j, n ≠ .Given u j) :
    eval.query.world.World.given_rules W heap p step rep reads el =
      ok (.Ok false, W, heap, rep, reads, el) := by
  unfold eval.query.world.World.given_rules
  rw [s1_node_index W.ctx p n hn, bind_ok]
  cases n <;> first | rfl | exact absurd rfl (hG _ _)

/-- The elements of the lists of a rep of a heap with small cells: at most `2^30` a cell. -/
theorem elemsOfVals_listsOf_cells {heap : eval.heap.Heap} (hs : CellsSmall heap)
    {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    (elemsOfVals (listsOf A)).length ≤ 2 ^ 30 * heap.cells.val.length := by
  have h1 := listsOf_length_le h
  cases A with
  | plain f q =>
    cases r with
    | Top _ => exact h.elim
    | Single _ => exact h.elim
    | Plain f' p =>
      obtain ⟨-, ⟨ls, -, hf⟩, -⟩ := h
      have := elemsOfVals_length_le hs hf
      simp only [listsOf] at h1 this ⊢
      have := Nat.mul_le_mul_left (2 ^ 30) h1
      omega
  | top _ => simp [listsOf, elemsOfVals]
  | single _ => simp [listsOf, elemsOfVals]

/-! ## `given_rules` -/

/-- **`World::given_rules`** at the place `π` of a reached place (`hπ`, so the member of a free
`given` exists and the places it stops at are demanded, `OutcomeReach.reachedThrough`), with the rep
`step` of the abstract step standing for `St`, the rep `rep` for `A0`, the reads of `S0`, the
elements of `E0` and the families of `F0`. `K` bounds the costs of the request values
(`req_cost_bound`). The room is on the load (`givF`). -/
theorem given_rules_R {A : Annotations} {L : Limits} (E : Demand.Env w A L) {Ar : Annotations}
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust)
    (hset : Setup w.ctx w.ctx.ann L) {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g)
    (hR : RecallFSpec nodes w wid g) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hc : WCtx nodes W.ctx w)
    (hH : WHeap nodes W.ctx heap w) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hkind : W.kind = .Widening ↔ wid = true) (ho : OpenOf w wid) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) (hcs : CellsSmall heap) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) (hπ : OutcomeReach.Reached w Ar π)
    {step : eval.query.table.Rep} {St : ARep} (hSt : RepRep nodes heap step St)
    {rep : eval.query.table.Rep} {A0 : ARep} (hA : RepRep nodes heap rep A0)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0) {K : Nat}
    (hKc : ∀ k rv, w.ctx.req k = some rv → rv.cost ≤ K)
    (hroom : 12 * walkG g (givF g K (load W heap ps)) + 2 ^ 34 + 8 ≤ Usize.max) :
    eval.query.world.World.given_rules W heap p step rep reads el ⦃ GRulesPost nodes w wid T W
      heap ps (givF g K (load W heap ps)) π St A0 S0 E0 F0 ⦄ := by
  obtain ⟨Φ, x⟩ := π
  have hwe := hH.wfExprs
  have hca := hc.agree
  have hU := grows_ureadF hg
  have hRf := grows_recF hg
  have hWg := grows_walkG hg
  have hGv := grows_givF hg K
  have hL0 : load W heap ps ≤ givF g K (load W heap ps) := hGv.2 _
  have hc0 : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  have hgL : gL (load W heap ps) ≤ givF g K (load W heap ps) := by
    have := le_iterate hU K (gL (load W heap ps)); unfold givF; omega
  have hwG : givF g K (load W heap ps) ≤ walkG g (givF g K (load W heap ps)) := hWg.2 _
  rcases given_node hp.2 with ⟨u, j, l, fbx, hnG, rfl, ⟨hul, hlt⟩, hj⟩ | ⟨n, hn, hG, hx⟩
  swap
  · have hNn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := hc.nodes ▸ hn
    rw [given_rules_other hNn hG, spec_ok]
    exact gRulesPost_off hw h hcs (fun l fb he => absurd he (hx l fb)) hA hS0 hE hF hL0
  subst hul
  have hNn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u j) := hc.nodes ▸ hnG
  unfold eval.query.world.World.given_rules
  rw [s1_node_index W.ctx p _ hNn, bind_ok]
  dsimp only
  step with gv_frame_instance hp.1 as ⟨i, hi⟩
  step with gv_instance_argument hi u as ⟨o, ho'⟩
  cases o with
  | some t =>
    obtain ⟨T0, hT0, -⟩ := ho'
    simp only [Option.isSome_some, ↓reduceIte, spec_ok]
    exact gRulesPost_off hw h hcs (fun l fb he => by cases he; simp [hT0]) hA hS0 hE hF hL0
  | none =>
  have hb : Φ.instance.argument u.val = none := ho'
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨D, m, hD, hm⟩ := given_member_of_reached hπ rfl
  step with gv_instance_definition hi as ⟨d, hd⟩
  set L0 := load W heap ps with hL0e
  have hG1 : L0 + guF L0 ≤ gL L0 := le_gL _
  have hguc : guF heap.cells.val.length ≤ guF L0 := by unfold guF; omega
  have hsup1 : supF (L0 + guF L0) + 2 * supF (L0 + guF L0) ≤ gL L0 := by
    unfold gL; omega
  have hsupG := grows_supF.2 (L0 + guF L0)
  step with unsettledSpec_holds hrep hδ hset W heap p.frame d u Φ D m hca hH hw hcs hreq hkind ho
    hp.1 hd.1 hD hm hlt (by omega) as ⟨b1, W1, heap1, hW1, hg1, hcs1, hb1⟩
  subst hW1
  obtain ⟨hS1, hl1⟩ := stpR_heap h hg1
  have hc1 : heap1.cells.val.length ≤ load W1 heap1 ps := by unfold load; omega
  refine spec_bind (Pₘ := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.world.Elems =>
      q.1 = W1 ∧ StpR nodes w wid T W1 heap ps W1 q.2.1 ps ∧ load W1 q.2.1 ps ≤ supF (L0 + guF L0) ∧
      CellsSmall q.2.1 ∧
      (∃ C, RepRep nodes q.2.1 q.2.2.1 C ∧ ARep.Same C (givenRep w ⟨Φ, .given u fbx⟩ A0)) ∧
      q.2.2.2.families = el.families ∧
      ThunksOf nodes q.2.1 q.2.2.2.elems (fun t => E0 t ∨ t ∈ suppliedEls w ⟨Φ, .given u fbx⟩))
    ?_ ?_
  · cases b1 with
    | true =>
      have hUn := hb1.mp rfl
      simp only [↓reduceIte]
      refine spec_mono (supplied_rules_R hca (wHeap_mono hg1.1 hH) hδ hg1.2.1 hS1.1.rep hcs1
        (heapExtends_place hg1.1 hp) hb hD hm (repRep_mono hg1.1 hA) (thunksOf_mono hg1.1 hE)
        (by omega)) ?_
      rintro ⟨W2, heap2, rep1, el1⟩ ⟨hW2, hS2, hl2, hcs2, Os, -, hOs, ⟨C, hC, hCs⟩, hfam, hel⟩
      dsimp only at hW2 hS2 hl2 hcs2 hOs hC hCs hfam hel ⊢
      subst hW2
      refine ⟨by simp, hS1.trans hS2, hl2.trans (grows_supF.1 (by omega)), hcs2,
        ⟨C, hC, ARep.Same.trans' hCs (supplied_given_same ((opened_free_iff hb hD hm).mpr hUn)
          (fun o ho => (hOs o).mp ho) A0)⟩, hfam,
        thunksOf_iff hel (fun t => or_congr Iff.rfl (supEls_iff hb hD hm hUn hOs t))⟩
    | false =>
      have hUn : ¬ w.Unsettled Φ u m.ty := fun hU => by simpa using hb1.mpr hU
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨by simp, hS1, hl1.trans (by omega), hcs1,
        ⟨A0, repRep_mono hg1.1 hA, by rw [givenRep_settled hb hD hm hUn]; exact ARep.Same.refl _⟩,
        by simp, thunksOf_iff (thunksOf_mono hg1.1 hE)
          (fun t => by simp [suppliedEls_settled hD hm hUn])⟩
  rintro ⟨W2, heap2, rep1, el1⟩ ⟨hW2, hS2, hl2, hcs2, hrep1, hfam1, hel1⟩
  dsimp only at hW2 hS2 hl2 hcs2 hrep1 hfam1 hel1 ⊢
  subst hW2
  step with given_member hca.prog hca.tables d u as ⟨o1, hom⟩
  rw [hd.1, hD] at hom
  dsimp only at hom
  rw [hm] at hom
  obtain ⟨mr, rfl, hmr⟩ := hom
  dsimp only
  have hTy : TyRep mr.ty m.ty := hmr.2.1
  have hc2 : heap2.cells.val.length ≤ load W2 heap2 ps := by unfold load; omega
  have hreq2 : RequestRep heap2 W2.ctx.request w.ctx.req :=
    Lemma.Machine.requestRep_mono hS2.1.ext hw.2.1 hreq hH.wfReq
  step with supplies_spec hwe hca hS2.1.wf hreq2 hkind ho (heapExtends_frame hS2.1.ext hp.1) hlt
    (by omega) as ⟨glob, W3, heap3, hW3, hg3, hcs3f, hglob⟩
  subst hW3
  obtain ⟨hS3, hl3⟩ := stpR_heap hS2.1.rep hg3
  have hcs3 := hcs3f hcs2
  have he3 : HeapExtends heap heap3 := heapExtends_trans hS2.1.ext hg3.1
  have hc3 : heap3.cells.val.length ≤ load W3 heap3 ps := by unfold load; omega
  step with gv_instance_path (heapExtends_instance he3 hi) as ⟨path, hpath⟩
  obtain ⟨key, heap4, hpush, hst4, hkey⟩ := path_push_step (s := .Label u) (g := .label u.val) hwe
    hg3.2.1 (by omega) hpath ⟨rfl, hlt⟩
  have hcs4 := path_push_small hg3.2.1 (by omega) hpath hpush hcs3
  rw [hpush, bind_ok]
  obtain ⟨hS4, hl4⟩ := stpR_heap hS3.1.rep hst4
  have he4 : HeapExtends heap heap4 := heapExtends_trans he3 hst4.1
  have hc4 : heap4.cells.val.length ≤ load W3 heap4 ps := by unfold load; omega
  have hreq4 : RequestRep heap4 W3.ctx.request w.ctx.req :=
    Lemma.Machine.requestRep_mono he4 hw.2.1 hreq hH.wfReq
  step with given_request_lookup hst4.2.1 hreq4 hkey as ⟨sup, hsup⟩
  have hgLe : gL L0 = (2 ^ 32 + 1) * (2 * supF (L0 + guF L0) + 6) := rfl
  have hSt4 := repRep_mono he4 hSt
  have heov := elemsOfVals_listsOf_cells hcs4 hSt4
  have hel1' := thunksOf_mono (heapExtends_trans hg3.1 hst4.1) hel1
  have hks := keyedSum_le (listsOf St)
  step with given_rows_spec (y := w.ctx.req (Φ.keyOf u.val)) hst4.2.1 hsup hTy hSt4 hel1'
    (fun _ _ => by omega) as ⟨heap5, el2, hG5, hgr5, hfam5, hel5⟩
  obtain ⟨hS5, hl5⟩ := stpR_heap hS4.1.rep hgr5
  have hcs5 : CellsSmall heap5 := hG5.2.2.2 hcs4
  have he5 : HeapExtends heap heap5 := heapExtends_trans he4 hgr5.1
  have h5le : load W3 heap5 ps ≤ gL L0 := by omega
  have hgv : givF g K L0 = (ureadF g)^[K] (gL L0) + recF g (gL L0) := rfl
  have hBF' : recF g (load W3 heap5 ps) ≤ givF g K L0 := by
    have := hRf.1 h5le; omega
  have hBR' : ∀ RV : ReqVal, w.ctx.req (Φ.keyOf u.val) = some RV →
      (ureadF g)^[RV.cost] (load W3 heap5 ps) ≤ givF g K L0 := by
    intro RV hy
    have := (iterate_mono hU RV.cost h5le).trans (iterate_le_iterate hU (hKc _ _ hy) _)
    omega
  have hfb : (match (generalizing := false) j with
      | none => fbx.map (fun e => (⟨Φ, e⟩ : Place)) = none
      | some e => ∃ ρ, fbx.map (fun e => (⟨Φ, e⟩ : Place)) = some ρ ∧
          PlaceRep nodes heap5 { frame := p.frame, expr := e } ρ) := by
    cases j with
    | none => simp [hj]
    | some j =>
      obtain ⟨e, rfl, he⟩ := hj
      exact ⟨_, rfl, heapExtends_frame he5 hp.1, he⟩
  have hsup5 : (sup = none ∧ w.ctx.req (Φ.keyOf u.val) = none) ∨ ∃ (v : Usize) (x : ReqVal),
      sup = some v ∧ ReqValRep W3.ctx.request.values.val heap5 v.val x ∧
        w.ctx.req (Φ.keyOf u.val) = some x := by
    rcases hsup with h0 | ⟨v, x, h1, h2, h3⟩
    · exact Or.inl h0
    · exact Or.inr ⟨v, x, h1, gv_reqValRep_ext hgr5.1 h2, h3⟩
  step with (given_reads_spec E hrep hδ hset hg hK hR hc (wHeap_mono he5 hH)
    (Lemma.Machine.requestRep_mono he5 hw.2.1 hreq hH.wfReq) hgr5.2.1 hS5.1.rep hcs5
    (heapExtends_frame he5 hp.1) hD hm hTy hfb hsup5
    (fun RV hy => hrep.2.2.2.2.1 _ RV hy) hS0 hel5
    (by rw [hfam5, hfam1]; exact hF) (B := givF g K L0) (fun _ => hBF') hBR'
    (fun _ => by omega)
    (fun RV hy => by have := hWg.1 (hBR' RV hy); omega)) as
    ⟨r, W6, heap6, reads1, el3, hpost⟩
  obtain ⟨ps6, hS6, hl6, hcs6, hok6, herr6⟩ := hpost
  dsimp only at hS6 hl6 hcs6 hok6 herr6
  have hSall := (((hS2.trans hS3).trans hS4).trans hS5).trans hS6
  have hπfb := fallback_free (w := w) hb (recOf nodes W6 heap6 ps6) (fb := fbx)
  cases r with
  | Ok v =>
    cases v
    rw [branch_ok', bind_ok]
    simp only [spec_ok]
    obtain ⟨hrd, hfin, hel6, hfam6⟩ := hok6 rfl
    refine ⟨ps6, hSall, hl6, hcs6, fun b hbv => ?_, fun e he => (nomatch he)⟩
    cases hbv
    obtain ⟨C, hC, hCs⟩ := hrep1
    refine ⟨hglob.trans (openGiven_free hb hD hm).symm,
      ⟨C, repRep_mono (heapExtends_trans (heapExtends_trans hg3.1 hst4.1)
        (heapExtends_trans hgr5.1 hS6.1.ext)) hC, hCs⟩,
      placesOf_iff hrd (fun σ => or_congr Iff.rfl (supRead_free hb hD hm σ).symm),
      fun ρ hρ => ?_, thunksOf_iff hel6 (fun t => ?_), placesOf_iff hfam6 (fun σ => ?_)⟩
    · obtain ⟨hy, hρ'⟩ := (hπfb.1 ρ).mp hρ
      exact hfin hy ρ hρ'
    · rw [givenRowsEls_free hb hD hm St t]
      constructor
      · rintro (((h0 | h1) | h2) | ⟨hy, ρ, hρ, ht⟩)
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr ⟨ρ, (hπfb.2 ρ).mpr ⟨hy, hρ⟩, ht⟩))
      · rintro (h0 | h1 | h2 | ⟨ρ, hρ, ht⟩)
        · exact Or.inl (Or.inl (Or.inl h0))
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h2)
        · obtain ⟨hy, hρ'⟩ := (hπfb.2 ρ).mp hρ
          exact Or.inr ⟨hy, ρ, hρ', ht⟩
    · constructor
      · rintro (h0 | ⟨hy, ρ, hρ, ht⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨ρ, (hπfb.2 ρ).mpr ⟨hy, hρ⟩, ht⟩
      · rintro (h0 | ⟨ρ, hρ, ht⟩)
        · exact Or.inl h0
        · obtain ⟨hy, hρ'⟩ := (hπfb.2 ρ).mp hρ
          exact Or.inr ⟨hy, ρ, hρ', ht⟩
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    obtain ⟨σ, hpe, hu, hσ⟩ := herr6 e rfl
    refine ⟨ps6, hSall, hl6, hcs6, fun b hbv => (nomatch hbv), fun e' he' => ?_⟩
    cases he'
    refine ⟨σ, hpe, hu, ?_⟩
    rcases hσ with ⟨hy, hfσ⟩ | ⟨RV, hy, hrq⟩
    · cases fbx with
      | none => cases hfσ
      | some e0 =>
        cases hfσ
        exact fallback_demands hπ hb hy
    · exact reqErr_demands hb hD hm hy hrq

end Lemma.Link.QueryWorld
