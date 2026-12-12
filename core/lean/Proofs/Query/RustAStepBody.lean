module

public import Proofs.Query.RustAStepSearch
public import Proofs.Query.RustLists1BodySpec
public import Proofs.Query.RustLists1ErrRead

/-! Part C7c of goal 5: **`abstract_step` at a list operator with a body** (`map`, `filter`,
`sort`, `find`, `any`, `all`, `sum`, `product`): `body_operator` (`body_operator_spec`), with the
facts of the world of a query discharged (`FamilyUnobserved`, a list that changes may have a
`present` source, `pinned_unique`, `GoodP` of the list place from the places given). Its error is
`AStepErrPost` (`bodyErr_errPost'`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

/-- The nodes of a list operator with a body, and the node of the list. -/
def bodyNode : ir.program.Node → Option Usize
  | .Map l _ | .Filter l _ | .Sort l _ _ | .Find l _ | .Any l _ | .All l _ | .Sum l _ _
  | .Product l _ => some l
  | _ => none

theorem abstract_step_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    {n : ir.program.Node} {lI : Usize}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : bodyNode n = some lI) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more =
      eval.query.astep.lists.body_operator ctx heap depths { ctx, reps, limit } place lI more := by
  unfold eval.query.astep.abstract_step
  rw [hel, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index ctx place _ hnode, bind_ok]
  cases n <;> simp only [bodyNode, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
    simp only [bind_ok]

theorem bodyNode_of_expr {nodes : List ir.program.Node} {i : Nat} {x l e : Expr}
    (hx : ExprRep nodes i x) (hb : x.bodyOp? = some (l, e)) :
    ∃ n lI, nodes[i]? = some n ∧ bodyNode n = some lI ∧ ExprRep nodes lI.val l := by
  cases hx <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> exact ⟨_, _, by assumption, rfl, by assumption⟩

/-- The place of the element `k` of the scan of a junction over element places. -/
theorem scan_place {nodes : List ir.program.Node} {heap : eval.heap.Heap} {b : Bool}
    {R : Place → ARec} {πs : List Place} {qs : List eval.outcome.Place} {k : Nat} {σ : Place}
    {q : eval.outcome.Place} (hk : (jScan b R πs)[k]? = some σ)
    (hq : List.Forall₂ (PlaceRep nodes heap) qs πs) (hqk : qs[k]? = some q) :
    PlaceRep nodes heap q σ := by
  obtain ⟨σ', hσ', hqr⟩ := Lists.forall₂_getElem?_left hq hqk
  obtain ⟨t, ht⟩ := jScan_prefix b R πs
  have : πs[k]? = some σ := by
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
    exact hk
  rw [this] at hσ'
  cases hσ'
  exact hqr

/-- The places of a body at the elements of a list: each once (each at its own position). -/
theorem elementPlaces_nodup (op : Expr) (Φ : Ir.Frame) (ts : List Thunk) (e : Expr) :
    (elementPlaces op Φ ts e).Nodup := by
  have key : ∀ (k : Nat) (ts : List Thunk),
      (ts.mapIdx fun j t => (⟨Φ.extend op t (j + k + 1), e⟩ : Place)).Nodup ∧
        ∀ ρ ∈ ts.mapIdx (fun j t => (⟨Φ.extend op t (j + k + 1), e⟩ : Place)),
          ∃ t j, k < j ∧ ρ = ⟨Φ.extend op t j, e⟩ := by
    intro k ts
    induction ts generalizing k with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨ih1, ih2⟩ := ih (k + 1)
      have hs : (ts.mapIdx fun j t => (⟨Φ.extend op t (j + 1 + k + 1), e⟩ : Place)) =
          ts.mapIdx fun j t => (⟨Φ.extend op t (j + (k + 1) + 1), e⟩ : Place) := by
        congr 1
        funext j t
        congr 3
        omega
      rw [List.mapIdx_cons, hs]
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, ih1⟩, fun ρ hρ => ?_⟩
      · obtain ⟨t', j, hj, he⟩ := ih2 _ hm
        simp only [Place.mk.injEq, Frame.extend, Ir.Frame.mk.injEq, List.cons.injEq,
          Prod.mk.injEq] at he
        omega
      · rcases List.mem_cons.mp hρ with rfl | hρ
        · exact ⟨t, 0 + k + 1, by omega, rfl⟩
        · obtain ⟨t', j, hj, he⟩ := ih2 _ hρ
          exact ⟨t', j, by omega, he⟩
  have := (key 0 ts).1
  simpa [elementPlaces] using this

/-- The error of `over_list` is an error of `abstract_step`. -/
theorem astepErr_of_over {nodes : List ir.program.Node} {heap' : eval.heap.Heap} {gv : List Place}
    {R : Place → ARec} {Φ : Ir.Frame} {x l e : Expr} {ts : List Thunk}
    {more more' : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (h : OverErr nodes heap' gv R Φ x l e ts more more' q) :
    AStepErr nodes gv heap' more more' q := by
  rcases h with ⟨-, miss, hmiss, hhd, hm⟩ | ⟨-, rfl, σ, hq, hσ, -⟩ |
    ⟨b, -, rfl, k, σ, qs, hk, hσ, -, hqs, hqk⟩
  · have hFn : ((readPrefix gv R (elementPlaces x Φ ts e)).filter fun π => π ∉ gv).Nodup :=
      List.Nodup.filter _ ((elementPlaces_nodup x Φ ts e).sublist (readPrefix_prefix _).sublist)
    generalize hF : ((readPrefix gv R (elementPlaces x Φ ts e)).filter fun π => π ∉ gv) = F
      at hmiss hFn
    have hnot : ∀ y ∈ F, y ∉ gv := fun y hy => by
      rw [← hF] at hy
      simpa using (List.mem_filter.mp hy).2
    cases hmiss with
    | nil => cases hhd
    | @cons q' σ tl σs hq1 htl =>
      cases hhd
      exact ⟨σ, tl, σs, hq1, hnot σ List.mem_cons_self, by simpa using hm, htl,
        fun σ' h' => hnot σ' (List.mem_cons_of_mem _ h'), hFn⟩
  · exact ⟨σ, [], [], hq, hσ, by simp, .nil, (fun _ h => by cases h),
        List.nodup_singleton _⟩
  · exact ⟨σ, [], [], scan_place hk hqs hqk, hσ, by simp, .nil, (fun _ h => by cases h),
        List.nodup_singleton _⟩

/-- **`abstract_step` at a list operator with a body**: `body_operator`. The premises are those of
`body_operator_spec` but `FamilyUnobserved`, `hfix`, `hgl` and the pinned premise, which the world
of a query (`QWorld`) and the places given (`GoodP`) give. -/
theorem astep_body_spec {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {place : eval.outcome.Place} {lI : Usize}
    {gv : List Place} {R : Place → ARec} {more : alloc.vec.Vec eval.outcome.Place}
    {Φ : Ir.Frame} {x l e : Expr} {Hb Sz : Nat}
    (Lm : LoopEnv) (Lim : Nat) (hW : QWorld w A) (hg : ∀ ρ ∈ gv, GoodP w A ρ)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hcs : CellsSmall heap)
    (hroom : Lists.ListRoom heap) (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (hE : RaiseEnv ctx w.ctx)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gv R)
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val x)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l) (hb : x.bodyOp? = some (l, e))
    (hnode : ∃ n, ctx.program.exprs.nodes.val[place.expr.val]? = some n ∧ bodyNode n = some lI)
    (hMap : x = .map l e → MapPrem Lm Lim { ctx, reps := rr, limit } place w A LL
      ctx.program.exprs.nodes.val heap gv R ⟨Φ, x⟩ more Hb Sz)
    (hEw : EwX x l e → ∀ (vI : Usize) v ts, ValueRep ctx.program.exprs.nodes.val heap vI.val v →
      v.asList? = some ts → (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) →
      EwPrem w A LL (atOf ctx { ctx, reps := rr, limit } place lI) ctx.program.exprs.nodes.val heap
        gv R Φ x l e vI v ts more Hb Sz)
    (hFz : x = .find l e → 6 * (heap.cells.val.length + Hb) + 2 ≤ Usize.max ∧
      3 * (heap.cells.val.length + Hb) ≤ Sz)
    (hHb : ListBody x l e → ∀ v ts, (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) → v.asList? = some ts →
      4 * ts.length + 3 ≤ Hb)
    (hSz : Sz + 2 ≤ Usize.max) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w gv ⟨Φ, x⟩ heap more r ∧ AStepGrow heap more Hb r ∧
      (∀ q, r.1 = .Err q → ¬ BodyDone w gv R Φ x l e) ∧
      (∀ res, r.1 = .Ok res → BodyDone w gv R Φ x l e) ⦄ := by
  have hng : ∀ l' fb, x ≠ .given l' fb := by
    intro l' fb h
    subst h
    simp [Expr.bodyOp?] at hb
  obtain ⟨n, hnode, hs⟩ := hnode
  rw [abstract_step_body hie hnode hs]
  refine spec_mono (body_operator_spec (look := { ctx, reps := rr, limit }) Lm Lim
    (qWorld_family hW) (fun h => hg _ h) (qWorld_fix hW) rfl hn hw hroom hD hE hrr hEx hsz hΦ hop
    hl hb (fun h hnp o o' ho ho' => qWorld_pinned hW (hg _ h) hnp ho ho') hMap hEw hFz hHb hSz) ?_
  rintro ⟨res, heap1, depths1, more1⟩ ⟨hG, hD1, herr, hok, hdet⟩
  have hmoreG : more1.val.length ≤ more.val.length + Hb := by
    cases res with
    | Ok r => have h := (hok r rfl).1; simp only at h; rw [h]; omega
    | Err q =>
      rcases herr q rfl with ⟨-, -, he⟩ | ⟨⟨b', rfl⟩, hs⟩ | ⟨⟨hBody, hρl⟩, v, ts, hv, hts, hov⟩
      · simp only [Prod.mk.injEq] at he
        rw [he.2.2]; omega
      · have hb' : b' = e := by
          simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
          exact hb.2
        subst hb'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTH, -⟩ := hMap rfl
        obtain ⟨-, -, -, -, -, -, -, tl, -, -, -, hm, -, htl⟩ := hs
        have : Lm.T ≤ Hb := hTH.1
        simp only at hm
        rw [hm, List.length_append]; omega
      · have hA := hEx _ hρl
        obtain ⟨f, p, hrep⟩ : ∃ f p, (R ⟨Φ, l⟩).rep = .plain f p := by
          cases h : (R ⟨Φ, l⟩).rep with
          | plain f p => exact ⟨f, p, rfl⟩
          | top _ => rw [h] at hv; simp [repLists] at hv
          | single _ => rw [h] at hv; simp [repLists] at hv
        have hvp : v ∈ p.lists := by rw [hrep] at hv; simp only [repLists] at hv; simp [hv]
        have hnp : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => by
          obtain ⟨q', hq'⟩ := hA.top.mpr hm
          rw [hrep] at hq'; cases hq'
        have hmv : MayOut w ⟨Φ, l⟩ (.val v) := by
          refine (hA.lists v (hA.listsLike v (by rw [hrep]; exact hvp))).mpr ?_
          rw [hrep]; exact hvp
        have hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v := fun o =>
          ⟨fun ho => qWorld_pinned hW (hg _ hρl) hnp ho hmv, fun ho => ho ▸ hmv⟩
        have h4 := hHb hBody v ts hpin hts
        rcases hov with ⟨-, miss, hmiss, -, hm⟩ | ⟨-, hm, -⟩ | ⟨-, -, hm, -⟩
        · have hl1 := hmiss.length_eq
          have hl2 := List.length_filter_le (fun π => decide (π ∉ gv))
            (readPrefix gv R (elementPlaces x Φ ts e))
          have hl3 := (readPrefix_prefix (gs := gv) (R := R) (elementPlaces x Φ ts e)).length_le
          rw [Lemma.Ir.AbsStep.elementPlaces_length] at hl3
          simp only at hm
          rw [hm, List.length_append, List.length_drop]; omega
        · simp only at hm; rw [hm]; omega
        · simp only at hm; rw [hm]; omega
  refine ⟨⟨⟨hG.1, hG.2.1, hG.2.2.2 hcs, hD1, fun q hq => ?_, fun r hr => ?_⟩, fun q hq =>
    bodyErr_errPost' (place := place) (lI := lI) (qWorld_fix hW) hEx ⟨hΦ, hl⟩ hb
      (fun h hnp o o' ho ho' => qWorld_pinned hW (hg _ h) hnp ho ho')
      hMap (herr q hq)⟩, ⟨hG.2.2.1, hmoreG⟩, hdet⟩
  · rcases herr q hq with ⟨rfl, hnin, he⟩ | ⟨⟨b', rfl⟩, hs⟩ | ⟨-, v, ts, -, -, hov⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact ⟨⟨Φ, l⟩, [], [], ⟨hΦ, hl⟩, hnin, by simp, .nil, (fun _ h => by cases h),
        List.nodup_singleton _⟩
    · have hb' : b' = e := by
        simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
        exact hb.2
      subst hb'
      obtain ⟨-, hLn, -, hLp, -⟩ := hMap rfl
      obtain ⟨-, -, -, -, -, hrest⟩ := hs
      have := astepErr_of_search (L := Lm) hrest
      rw [hLn, hLp] at this
      exact this
    · exact astepErr_of_over hov
  · obtain ⟨hm, sv, rds, hsv, hrds, hnd, -, hex, hrd⟩ := hok r hr
    exact ⟨hm, sv, rds, hsv, hrds, hnd, astepSets_stepOut hng hex hrd⟩

end Lemma.Link.QueryAStep
