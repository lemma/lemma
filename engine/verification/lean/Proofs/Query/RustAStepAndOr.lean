module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustLists1Comp
public import Proofs.Query.RustLists1BodySpec
public import Proofs.Query.RustSearchDistinct
public import Proofs.Query.RustSearchMiss
public import Proofs.Steps.StepLeaf

/-! **The rule of `and` and `or`** in `abstract_step`: the places of the operands, each once
(`distinct`), then `junction` with no list from an empty `Gathered` (`andOr_rule_spec`).

The place it reports is read by a step of `and`/`or` after places given that may not decide
(`andOr_errRead`), so it is below the place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.WorldEnsure Lemma.Ir.QueryDepthW.Rank
open Classical

theorem prefix_getElem? {l₁ l₂ : List Place} (h : l₁ <+: l₂) {k : Nat} {a : Place}
    (hk : l₁[k]? = some a) : l₂[k]? = some a := by
  obtain ⟨t, rfl⟩ := h
  have hl : k < l₁.length := (List.getElem?_eq_some_iff.mp hk).1
  rw [List.getElem?_append_left hl, hk]

theorem getElem?_ne_of_nodup {l : List Place} (hnd : l.Nodup) {i j : Nat} {a b : Place}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (hij : i ≠ j) : a ≠ b := by
  intro hab
  subst hab
  have h1 := (List.getElem?_eq_some_iff.mp hi)
  have h2 := (List.getElem?_eq_some_iff.mp hj)
  obtain ⟨hi', hia⟩ := h1
  obtain ⟨hj', hjb⟩ := h2
  exact hij ((List.Nodup.getElem_inj_iff hnd).mp (hia.trans hjb.symm))

/-- Places read in order up to `k`, each before it not deciding, `k` deciding. -/
theorem gj_prefix {M : Memo} {b : Bool} :
    ∀ (ps : List Place) (k : Nat) {π : Place},
    (∀ j < k, ∀ ρ, ps[j]? = some ρ → ∃ o, M ρ = some o ∧ o.IsBool b = false) →
    ps[k]? = some π → (∃ o, M π = some o ∧ o.IsBool b = true) →
    ∃ os, GetJunction M b ps (ps.take k ++ [π]) os
  | [], k, π, _, h, _ => by simp at h
  | ρ :: ps, 0, π, _, h, ⟨o, hM, hb⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[o], by simpa using GetJunction.hit (ps := ps) hM hb⟩
  | ρ :: ps, k + 1, π, hpre, h, hπ => by
    obtain ⟨o, hM, hb⟩ := hpre 0 (by omega) ρ rfl
    obtain ⟨os, hos⟩ := gj_prefix ps k (fun j hj ρ' h' => hpre (j + 1) (by omega) ρ' h')
      (by simpa using h) hπ
    exact ⟨o :: os, by simpa using GetJunction.next hM hb hos⟩

/-- A condition looked at by `any` or `all` comes after conditions that may not decide. -/
theorem jScan_mayNot {b : Bool} {R : Place → ARec} : ∀ {ps : List Place} {k : Nat} {π : Place},
    (jScan b R ps)[k]? = some π → ∀ j < k, ∀ ρ, ps[j]? = some ρ → (R ρ).rep.mayNot b = true
  | [], k, π, h => by simp [jScan] at h
  | ρ0 :: ps, k, π, h => by
    intro j hj ρ hρ
    simp only [jScan] at h
    by_cases hb : (R ρ0).rep.mayNot b = true
    · simp only [hb, ↓reduceIte] at h
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hρ
        subst hρ
        exact hb
      · rcases k with _ | k
        · omega
        · exact jScan_mayNot (by simpa using h) j (by omega) ρ (by simpa using hρ)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases k with _ | k
      · omega
      · simp at h

/-- The first position of a place in a list. -/
theorem exists_first_getElem? {π : Place} : ∀ {rs : List Place}, π ∈ rs →
    ∃ j : Nat, rs[j]? = some π ∧ ∀ i < j, ∀ r, rs[i]? = some r → r ≠ π
  | [], h => by simp at h
  | r0 :: rs, h => by
    by_cases he : r0 = π
    · exact ⟨0, by simp [he], fun i hi => by omega⟩
    · obtain ⟨j, hj, hpre⟩ := exists_first_getElem? ((List.mem_cons.mp h).resolve_left
        (fun e => he e.symm))
      refine ⟨j + 1, by simpa using hj, fun i hi r hr => ?_⟩
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact he
      · exact hpre i (by omega) r (by simpa using hr)

/-- The memo of a run of `and`/`or` that decides at `π`. -/
noncomputable def aoM (w : Late.World) (π : Place) (b : Bool) : Memo := fun ρ =>
  if ρ = π then some (.val (.bool b)) else
  if h : ∃ o, Late.MayOut w ρ o ∧ o.IsBool b = false then some (Classical.choose h) else
  some (finalWitness w.ctx ρ)

/-- **An operand of `and`/`or` looked at** (`jScan`) after operands given that may not decide: read
by a step of `and`/`or` after those operands. -/
theorem andOr_errRead {w : Late.World} {gv : List Place} {R : Place → ARec} {b : Bool} {Φ : Ir.Frame}
    {x : Expr} {es : List Expr} (hx : (x = .and es ∧ b = false) ∨ (x = .or es ∧ b = true))
    (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ)) {k : Nat} {π : Place}
    (hk : (jScan b R (andOrPlaces Φ es))[k]? = some π)
    (hpre : ∀ ρ ∈ (jScan b R (andOrPlaces Φ es)).take k, ρ ∈ gv) :
    AStepErrRead w gv ⟨Φ, x⟩ π := by
  set πs := andOrPlaces Φ es with hπs
  have hnd : πs.Nodup := nodup_eraseDups _
  have hkπ : πs[k]? = some π := prefix_getElem? (jScan_prefix b R πs) hk
  have hjl : ∀ j < k, j < (jScan b R πs).length := fun j hj => by
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega
  have hjF : ∀ j < k, ∀ ρ, πs[j]? = some ρ → (jScan b R πs)[j]? = some ρ := by
    intro j hj ρ hρ
    rw [prefix_getElem? (jScan_prefix b R πs) (List.getElem?_eq_getElem (hjl j hj))] at hρ
    rw [List.getElem?_eq_getElem (hjl j hj), hρ]
  have hgv : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ρ ∈ gv := fun j hj ρ hρ =>
    hpre ρ (getElem?_mem_take hj (hjF j hj ρ hρ))
  have hnot : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ∃ o, Late.MayOut w ρ o ∧ o.IsBool b = false :=
    fun j hj ρ hρ => (Decide.rep_mayNot (hEx ρ (hgv j hj ρ hρ)) b).mp (jScan_mayNot hk j hj ρ hρ)
  set M := aoM w π b with hMdef
  have hMpre : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ∃ o, M ρ = some o ∧ Late.MayOut w ρ o ∧
      o.IsBool b = false := by
    intro j hj ρ hρ
    have hρπ : ρ ≠ π := getElem?_ne_of_nodup hnd hρ hkπ (by omega)
    have hh := hnot j hj ρ hρ
    exact ⟨Classical.choose hh, by simp [M, aoM, hρπ, hh], (Classical.choose_spec hh).1,
      (Classical.choose_spec hh).2⟩
  obtain ⟨os, hos⟩ := gj_prefix (M := M) (b := b) πs k
    (fun j hj ρ hρ => by
      obtain ⟨o, hM, -, hb⟩ := hMpre j hj ρ hρ
      exact ⟨o, hM, hb⟩) hkπ
    ⟨.val (.bool b), by simp [M, aoM], by simp [Outcome.IsBool]⟩
  obtain ⟨rs, os2, hj, hm, -⟩ := getJunction_of_eraseDups (b := b) (ps := es.map fun e => ⟨Φ, e⟩)
    hos
  obtain ⟨o, ho⟩ := Lemma.Ir.QueryDepthW.QueryTwo.junction_some b os2
  have hs : Step w.ctx M ⟨Φ, x⟩ rs o := by
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Step.and hj ho
    · exact Step.or hj ho
  obtain ⟨j, hjπ, hjpre⟩ := exists_first_getElem? ((hm π).mpr (by simp))
  refine ⟨M, rs, o, j, hs, hjπ, throughOk_none (by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
    (by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl), fun i hi r hr => ?_⟩
  have hrm : r ∈ πs.take k := by
    have h1 := (hm r).mp (List.mem_of_getElem? hr)
    rcases List.mem_append.mp h1 with h1 | h1
    · exact h1
    · simp only [List.mem_singleton] at h1
      exact absurd h1 (hjpre i hi r hr)
  obtain ⟨i', hi', hri'⟩ := Lemma.Ir.RankPrefix.mem_take_index hrm
  obtain ⟨o', hM', hmo, -⟩ := hMpre i' hi' r hri'
  refine ⟨hgv i' hi' r hri', fun o'' hM'' => ?_⟩
  rw [hM', Option.some.injEq] at hM''
  exact hM'' ▸ hmo

/-- **The rule of `and` and `or`**, as extracted: the room of the operands, their places each once,
`junction` over them, then the result. -/
theorem andOr_rule_spec {w : Late.World} {A : Annotations} {ctx : eval.context.Ctx}
    {reps : eval.query.astep.ReadReps} {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {op : Expr} {es : List Expr} {esV : alloc.vec.Vec Usize} {b : Bool} (F : FamWorld w A)
    (P : RepsAt w A ⟨ctx, reps⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place ⟨Φ, op⟩)
    (hx : (op = .and es ∧ b = false) ∨ (op = .or es ∧ b = true))
    (he : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (esV.val.map (·.val)) es)
    (hcap : heap.cells.val.length ≤ heapRoom) :
    (do
      let i := alloc.vec.Vec.len esV
      let r ← eval.query.table.step_room i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref esV
        let v ← eval.reads.places_of place.frame s
        let s1 := alloc.vec.Vec.deref v
        let ps ← Lemma.Link.QueryLists.directDistinct s1
        let g ← Lemma.Link.QueryLists.directNew
        let s2 := alloc.vec.Vec.deref ps
        let (r1, heap1, g1) ←
          Lemma.Link.QueryLists.directJunction heap { ctx, reps } none s2 b g
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a ← eval.query.astep.Gathered.into_result g1
          ok (core.result.Result.Ok a, heap1, more)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              eval.query.astep.AResult (core.convert.FromSame
              eval.query.table.Halt) residual
          ok (r2, heap1, more)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        ok (r1, heap, more)) ⦃ r =>
      BodyPost ctx.program.exprs.nodes.val w A heap gv ⟨Φ, op⟩ more r ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max := fun ρ h => by
    have := given_size P.reps ρ h; omega
  dsimp only
  refine spec_bind (table_step_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err e' =>
    simp only at hr0
    subst hr0
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    exact ⟨Kept.refl hw hcs, fun e'' he => by cases he; rfl, fun res hres => by cases hres⟩
  | Ok u0 =>
  simp only [QueryWorld.branch_ok', bind_ok]
  have hesl : es.length ≤ stepRoom := by
    have h1 : (alloc.vec.Vec.len esV).val ≤ stepRoom := hr0
    rw [alloc.vec.Vec.len_val] at h1
    have h2 : esV.val.length = es.length := by simpa using he.length_eq
    exact h2 ▸ h1
  have hal : (andOrPlaces Φ es).length ≤ es.length := by
    have := ((nodup_eraseDups (es.map fun e => (⟨Φ, e⟩ : Place))).subperm fun _ hr =>
      List.mem_eraseDups.mp hr).length_le
    simpa [andOrPlaces] using this
  obtain ⟨v, hv, hvr⟩ := spec_imp_exists (Lists.places_of_rep place.frame Φ
    (alloc.vec.Vec.deref esV) es Q.rep.1 (by rw [Lemma.Proofs.deref_val]; exact he))
  rw [hv, bind_ok]
  obtain ⟨qs, hqs, hqr⟩ := spec_imp_exists (distinct_spec hn hw (ps := alloc.vec.Vec.deref v)
    (by rw [Lemma.Proofs.deref_val]; exact hvr) (by rw [List.length_map]; omega))
  rw [hqs, bind_ok]
  obtain ⟨g, hge, hg⟩ := spec_imp_exists (gathered_new_spec ctx.program.exprs.nodes.val heap)
  rw [hge, bind_ok]
  have hq : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) (alloc.vec.Vec.deref qs).val
      (andOrPlaces Φ es) := by rw [Lemma.Proofs.deref_val]; exact hqr
  refine spec_bind (andOr_junction_spec (look := { ctx, reps }) hn hw P.reps P.recs hsz hx
    hq hg (by omega) (by omega)) ?_
  rintro ⟨res, heap1, g1⟩ ⟨herr, hok⟩
  dsimp only at herr hok
  simp only [Std.uncurry_apply_pair]
  cases res with
  | Err e' =>
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    obtain ⟨rfl, -, q, k, σ, rfl, hk, hσ, hpre, hqk⟩ := herr e' rfl
    obtain ⟨σ', hσ', hqr⟩ := Lemma.Ir.forall₂_getElem? hq hqk
    have : (andOrPlaces Φ es)[k]? = some σ := prefix_getElem? (jScan_prefix b R _) hk
    rw [this] at hσ'
    cases hσ'
    refine ⟨Kept.refl hw hcs, fun e'' he => ?_, fun res hres => by cases hres⟩
    cases he
    exact askErr_one hqr ⟨hσ, wanted_of_errRead F Q.good P.goods (andOr_errRead hx P.recs hk hpre)⟩
  | Ok u =>
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨-, hG, C, rs', hgC, hC, hnd, hrd, -⟩ := hok u rfl
    refine spec_bind (gathered_into_result_spec g1) ?_
    rintro a ⟨ha1, ha2⟩
    rw [spec_ok]
    refine ⟨⟨hG.1, hG.2.1, hG.2.2.2 hcs⟩, fun q hq => (by cases hq), fun r hr => ?_⟩
    simp only [core.result.Result.Ok.injEq] at hr
    subst hr
    exact ⟨rfl, C, rs', by rw [ha1]; exact hgC.1, by rw [ha2]; exact hgC.2.1.1, hnd, hC, hrd⟩

end Lemma.Link.QueryLists
