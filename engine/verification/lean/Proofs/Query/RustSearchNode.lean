module

public import Proofs.Query.RustSearchRun
public import Proofs.Steps.ListsATop
public import Proofs.Steps.GrowChoose

/-! The rule of the place searched at a node of the tree (`NodeOk`), from the
refinement of the rule (`StepAt`).

`stepRes c π es` is what the rule of `π` gives over the memo of the entries `es`, as the Lean: some
extension of the memo has a step of the rule (`Step`); if the memo has every place it reads, the
rule is done with them and its outcome; else it needs the first place it reads that the memo has
not. `StepAt` (complete, and its need clause) says the Rust gives exactly that.

Premise `SearchTotal`: at every node of the tree, some extension of the memo has a step of the rule
of the place (with its dimensions bounded). `StepAt` states the place a `Need` gives only through
such a step (its need clause is part of completeness), so without it a `Need` says nothing of the
place needed: not that the memo has no outcome of it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir
open Classical

/-- `M'` extends the memo of the entries. -/
def ExtOf (es : List Entry) (M' : Memo) : Prop := ∀ x v, Memo.ofEntries es x = some v → M' x = some v

/-- The first place of `rs` that `M` has no outcome of. -/
def firstMissing (M : Memo) : List Place → Option Place
  | [] => none
  | r :: rs => if M r = none then some r else firstMissing M rs

theorem firstMissing_none {M : Memo} : ∀ {rs : List Place}, firstMissing M rs = none →
    ∀ r ∈ rs, M r ≠ none
  | [], _ => by simp
  | r :: rs, h => by
    simp only [firstMissing] at h
    by_cases hr : M r = none
    · simp [hr] at h
    · simp only [hr, ↓reduceIte] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact firstMissing_none h x hx

theorem firstMissing_eq {M : Memo} {q : Place} : ∀ {pre : List Place} (post : List Place),
    (∀ r ∈ pre, M r ≠ none) → M q = none → firstMissing M (pre ++ q :: post) = some q
  | [], _, _, hq => by simp [firstMissing, hq]
  | r :: pre, post, hp, hq => by
    simp only [List.cons_append, firstMissing, hp r List.mem_cons_self, ↓reduceIte]
    exact firstMissing_eq post (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hq

/-- What the rule of `π` gives over the memo of `es`, as the Lean (a step of an extension of the
memo, chosen; `need π` where there is none, which `SearchTotal` excludes at the nodes). -/
noncomputable def stepRes (c : Ctx) (π : Place) (es : List Entry) : SRes :=
  if h : ∃ x : Memo × List Place × Outcome, ExtOf es x.1 ∧ Step c x.1 π x.2.1 x.2.2 ∧
      x.2.2.DimBounded then
    match firstMissing (Memo.ofEntries es) (Classical.choose h).2.1 with
    | none => .done (Classical.choose h).2.1 (Classical.choose h).2.2
    | some q => .need q
  else .need π

/-- At every node, an extension of its memo has a step of the rule of the place. -/
def SearchTotal (c : Ctx) (π : Place) (K : List LFrame → TNode Place Outcome Lbl)
    (fixedL : List Entry) : Prop :=
  ∀ fs, Reach K fs → ∃ M' rs o, ExtOf (nodeEntries fixedL fs) M' ∧ Step c M' π rs o ∧ o.DimBounded

/-- Factor the memo extension and first missing read argument so a rule can
supply exactly the typed body it needs at each node, including fixed entries. -/
theorem nodeOkAt_of_body {L : LoopEnv} {Lim : Nat} {ctx : eval.context.Ctx}
    {place : eval.outcome.Place} {π : Place}
    (hSdef : L.S = stepRes L.c π)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    {heap : eval.heap.Heap} (hEnv : ∀ (fs : List LFrame) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      Lists.StepBody L.nodes L.c (nodeEntries L.fixedL fs) π
        (eval.steps.step ctx heap memo place 0#usize) heap)
    (hCost : ∀ fs rs o, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost L.c π + shapeCost π ≤ L.Cost)
    (hCostN : 16 + suppliedCost L.c π + shapeCost π ≤ L.Cost) :
    NodeOkAt L ctx place Lim heap := by
  intro fs memo hre hx0 hw hcs hcl hME hnd
  obtain ⟨hsound, hcomp⟩ := hEnv fs memo hre hx0 hw hcs hcl hME hnd
  set es := nodeEntries L.fixedL fs with hes
  have hex : ∃ x : Memo × List Place × Outcome, ExtOf es x.1 ∧ Step L.c x.1 π x.2.1 x.2.2 ∧
      x.2.2.DimBounded := by
    obtain ⟨M', rs, o, h1, h2, h3⟩ := hTot fs hre
    exact ⟨(M', rs, o), h1, h2, h3⟩
  obtain ⟨hx1, hx2, hx3⟩ := Classical.choose_spec hex
  set y := Classical.choose hex with hy
  have hSes : L.S es = match firstMissing (Memo.ofEntries es) y.2.1 with
      | none => .done y.2.1 y.2.2
      | some q => .need q := by
    rw [hSdef]
    simp only [stepRes, hex, ↓reduceDIte]
    rfl
  cases hfm : firstMissing (Memo.ofEntries es) y.2.1 with
  | none =>
    rw [hfm] at hSes
    obtain ⟨rs, o, heap', hst, hdr⟩ := (hcomp y.1 y.2.1 y.2.2 hx1 hx2 hx3).1 (firstMissing_none hfm)
    obtain ⟨hxt, hwf, hcs', hdone⟩ := hsound _ _ hst
    obtain ⟨-, hall⟩ := hdone
    have hc := (hall _ _ hdr).2
    refine ⟨.Done rs o, heap', hst, hxt, hwf, hcs', ?_, ⟨y.2.1, y.2.2, hdr, hSes⟩⟩
    have := hCost fs y.2.1 y.2.2 hre hSes
    exact grow_of_len hxt (by omega)
  | some q =>
    rw [hfm] at hSes
    have hnall : ¬ ∀ r ∈ y.2.1, Memo.ofEntries es r ≠ none := by
      intro h
      have : ∀ {rs : List Place}, (∀ r ∈ rs, Memo.ofEntries es r ≠ none) →
          firstMissing (Memo.ofEntries es) rs = none := by
        intro rs hrs
        induction rs with
        | nil => rfl
        | cons r rs ih =>
          simp only [firstMissing, hrs r List.mem_cons_self, ↓reduceIte]
          exact ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      rw [this h] at hfm
      cases hfm
    obtain ⟨q', k, heap', πq, hst, hq', pre, post, hrs, hnone, hpre⟩ :=
      (hcomp y.1 y.2.1 y.2.2 hx1 hx2 hx3).2 hnall
    obtain ⟨hxt, hwf, hcs', hneed⟩ := hsound _ _ hst
    have hfq : firstMissing (Memo.ofEntries es) y.2.1 = some πq := by
      rw [hrs]; exact firstMissing_eq post hpre hnone
    rw [hfm] at hfq
    cases hfq
    refine ⟨.Need q' k, heap', hst, hxt, hwf, hcs', grow_of_len hxt (by have := hneed.2; omega),
      ⟨q, hq', hSes, hnone⟩⟩

theorem nodeOk_of_body {L : LoopEnv} {Lim : Nat} {ctx : eval.context.Ctx}
    {place : eval.outcome.Place} {π : Place}
    (hSdef : L.S = stepRes L.c π)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hEnv : ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      Lists.StepBody L.nodes L.c (nodeEntries L.fixedL fs) π
        (eval.steps.step ctx heap memo place 0#usize) heap)
    (hCost : ∀ fs rs o, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost L.c π + shapeCost π ≤ L.Cost)
    (hCostN : 16 + suppliedCost L.c π + shapeCost π ≤ L.Cost) :
    NodeOk L ctx place Lim :=
  fun fs heap => nodeOkAt_of_body hSdef hTot
    (fun frames => hEnv frames heap) hCost hCostN fs

/-- **`NodeOk` from `StepAt`**: with `S = stepRes c π`, a step at every node (`SearchTotal`), the
environment and side of the rule at the nodes (`hEnv`, discharged by `witnesses_stepReady`), and a
bound `Cost` on the cells the rule adds over what `S` says. -/
theorem nodeOkAt_of_stepAt {fam : Expr → Prop} (hS : StepAt fam) {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {LL : Limits} {place : eval.outcome.Place} {π : Place}
    (hnodes : ctx.program.exprs.nodes.val = L.nodes) (hSdef : L.S = stepRes L.c π)
    (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    {heap : eval.heap.Heap} (hEnv : ∀ (fs : List LFrame) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      StepEnv ctx heap L.c LL memo (nodeEntries L.fixedL fs) ∧
        StepSide L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : ∀ fs rs o, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost L.c π + shapeCost π ≤ L.Cost)
    (hCostN : 16 + suppliedCost L.c π + shapeCost π ≤ L.Cost) :
    NodeOkAt L ctx place Lim heap := by
  refine nodeOkAt_of_body hSdef hTot ?_ hCost hCostN
  intro fs memo hre hx0 hw hcs hcl hME hnd
  obtain ⟨hE, hSide⟩ := hEnv fs memo hre hx0 hw hcs hcl hME hnd
  have hp' : PlaceRep ctx.program.exprs.nodes.val heap place π := by
    rw [hnodes]; exact Lists.placeMono hx0 hp
  obtain ⟨hsound, hcomp⟩ := hS ctx heap L.c LL memo (nodeEntries L.fixedL fs) place π hE hp' hfam
    hfits hx hSide
  rw [← hnodes]
  exact ⟨hsound, hcomp⟩

theorem nodeOk_of_stepAt {fam : Expr → Prop} (hS : StepAt fam) {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {LL : Limits} {place : eval.outcome.Place} {π : Place}
    (hnodes : ctx.program.exprs.nodes.val = L.nodes) (hSdef : L.S = stepRes L.c π)
    (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hEnv : ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      StepEnv ctx heap L.c LL memo (nodeEntries L.fixedL fs) ∧
        StepSide L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : ∀ fs rs o, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost L.c π + shapeCost π ≤ L.Cost)
    (hCostN : 16 + suppliedCost L.c π + shapeCost π ≤ L.Cost) :
    NodeOk L ctx place Lim :=
  fun fs heap => nodeOkAt_of_stepAt (LL := LL) hS hnodes hSdef hp hfam hfits hx hTot
    (fun frames => hEnv frames heap) hCost hCostN fs

/-- `suppliedCost` is `0` away from a `given`. -/
theorem suppliedCost_of_not_given {c : Ctx} {π : Place} (h : ∀ l fb, π.expr ≠ .given l fb) :
    suppliedCost c π = 0 := by
  unfold suppliedCost
  split
  · exact absurd ‹_› (h _ _)
  · rfl

/-- A name or projection materializes at most one member frame. A binder forces its thunk and choose forwards a read. A first or last step adds at most
three cells even when it forwards a list. -/
def searchStepCost (π : Place) (fallback : Nat) : Nat :=
  match π.expr with
  | .name _ | .project .. => min 1 fallback
  | .binder _ | .choose .. => 0
  | .first _ | .last _ => min 3 fallback
  | _ => fallback

theorem searchStepCost_le (π : Place) (k : Nat) : searchStepCost π k ≤ k := by
  unfold searchStepCost
  split <;> first | exact Nat.min_le_right _ _ | exact Nat.zero_le _ | exact le_rfl

theorem searchStep_cells (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder) {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    {c : Ctx} {LL : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    {place : eval.outcome.Place} {π : Place} (hE : StepEnv ctx heap c LL memo es)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π)
    (hf : ∀ q, π.expr = .number q → Fits q)
    (hx : c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hside : StepSide c (Memo.ofEntries es) π) {s : eval.outcome.Stepped}
    (hs : eval.steps.step ctx heap memo place 0#usize = .ok (s, heap'))
    {k : Nat} (hk : heap'.cells.val.length ≤ heap.cells.val.length + k) :
    heap'.cells.val.length ≤ heap.cells.val.length + searchStepCost π k := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | «name» l | binder l =>
    have hg := hNB ctx heap c LL memo es place _ hE hp trivial hf hx hside s heap' hs
      (GrowObjs.nameBinder _) (fun _ h => h)
    have hlen := grow_len_unheld hg
    generalize hS : GrowObjs.nameBinder _ = S at hlen
    have hu := unheld_le_length ctx.program.exprs.nodes.val heap S
    subst S
    simp only [GrowObjs.nameBinder,List.length_cons,List.length_nil,searchStepCost] at hu hlen ⊢
    omega
  | choose d bs ty =>
    have hg := stepGrow_choose ctx heap c LL memo es place _ hE hp trivial hf hx hside s heap' hs
      [] (fun _ h => h)
    exact grow_nil.mp hg
  | project e l ds ty =>
    let S := GrowObjs.project (Memo.ofEntries es) ⟨Φ, .project e l ds ty⟩
    have hg := hProj ctx heap c LL memo es place _ hE hp trivial hf hx hside s heap' hs
      S (fun _ h => h)
    have hlen := grow_len_unheld hg
    dsimp only at hlen
    have hu := unheld_le_length ctx.program.exprs.nodes.val heap S
    have hS : S.length ≤ 1 := by simp only [S, GrowObjs.project]; split <;> simp
    change _ ≤ _ + min 1 k
    omega
  | first e =>
    have := Lists.end_cells Helper.force_proof Lists.gvRaise_proof true hE hp hs
    change _ ≤ _ + min 3 k
    omega
  | last e =>
    have := Lists.end_cells Helper.force_proof Lists.gvRaise_proof false hE hp hs
    change _ ≤ _ + min 3 k
    omega
  | _ => exact hk

/-- **The cost of a node that needs a place**: `16 + shapeCost π` away from a
`given`; at a `given` the cells of a node are the flat `7` of `StepRefinesGrow.given` besides its
objects, so `7` is all a `given` asks. -/
def NeedCost (π : Place) (Cost : Nat) : Prop :=
  ((∀ l fb, π.expr ≠ .given l fb) → searchStepCost π (16 + shapeCost π) ≤ Cost) ∧ 7 ≤ Cost

/-- Away from a `given`, `16 + shapeCost π ≤ Cost` is `NeedCost`. -/
theorem needCost_of {π : Place} {Cost : Nat} (h : 16 + shapeCost π ≤ Cost) : NeedCost π Cost :=
  ⟨fun _ => (searchStepCost_le _ _).trans h, by omega⟩

/-- **`NodeOk` from `StepAt` and the objects of `given`** (the fold of `StepGrowAt`):
as `nodeOk_of_stepAt`, but the cost `Cost` has no `suppliedCost`. At a `given` the cells of a node
are those of `StepRefinesGrow.given` (`7` besides its objects), and the objects of the `given` at
the memo of every node are in the objects `Ob` of the loop; away from a `given` the cells are
those of `StepAt`, where `suppliedCost` is `0`. -/
theorem nodeOkAt_of_stepGrow {fam : Expr → Prop} (hS : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {LL : Limits} {place : eval.outcome.Place} {π : Place}
    (hnodes : ctx.program.exprs.nodes.val = L.nodes) (hSdef : L.S = stepRes L.c π)
    (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    {heap : eval.heap.Heap} (hEnv : ∀ (fs : List LFrame) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      StepEnv ctx heap L.c LL memo (nodeEntries L.fixedL fs) ∧
        StepSide L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : (∀ l fb, π.expr ≠ .given l fb) → ∀ fs rs o, Reach L.K fs →
      L.S (nodeEntries L.fixedL fs) = .done rs o →
      searchStepCost π (16 + 4 * max rs.dedup.length o.listLen + shapeCost π) ≤ L.Cost)
    (hCostN : NeedCost π L.Cost)
    (hOb : ∀ fs, Reach L.K fs →
      ∀ x ∈ GrowObjs.given L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π, x ∈ L.Ob) :
    NodeOkAt L ctx place Lim heap := by
  intro fs memo hre hx0 hw hcs hcl hME hnd
  obtain ⟨hE, hSide⟩ := hEnv fs memo hre hx0 hw hcs hcl hME hnd
  have hp' : PlaceRep ctx.program.exprs.nodes.val heap place π := by
    rw [hnodes]; exact Lists.placeMono hx0 hp
  obtain ⟨hsound, hcomp⟩ := hS ctx heap L.c LL memo (nodeEntries L.fixedL fs) place π hE hp' hfam
    hfits hx hSide
  set es := nodeEntries L.fixedL fs with hes
  -- the cells of the node: by `StepRefinesGrow.given` at a `given`, by `StepAt` elsewhere
  have hcell : ∀ (k : Nat) s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      HeapExtends heap heap' →
      heap'.cells.val.length ≤ heap.cells.val.length + (k + suppliedCost L.c π) →
      ((∀ l fb, π.expr ≠ .given l fb) → searchStepCost π k ≤ L.Cost) → Grow L.nodes L.Ob L.Cost heap heap' := by
    intro k s heap' hst hxt hle hk
    by_cases hgv : ∃ l fb, π.expr = .given l fb
    · obtain ⟨l, fb, hl⟩ := hgv
      have hg := hGG ctx heap L.c LL memo es place π hE hp' (by rw [hl]; trivial) hfits hx hSide
        s heap' hst L.Ob (hOb fs hre)
      rw [hnodes] at hg
      exact grow_mono_c hg hCostN.2
    · have hng : ∀ l fb, π.expr ≠ .given l fb := fun l fb h => hgv ⟨l, fb, h⟩
      have h0 : suppliedCost L.c π = 0 := suppliedCost_of_not_given hng
      have hflat := searchStep_cells hProj hNB hE hp' hfits hx hSide hst (k := k) (by omega)
      exact grow_of_len hxt (hflat.trans (Nat.add_le_add_left (hk hng) _))
  have hex : ∃ x : Memo × List Place × Outcome, ExtOf es x.1 ∧ Step L.c x.1 π x.2.1 x.2.2 ∧
      x.2.2.DimBounded := by
    obtain ⟨M', rs, o, h1, h2, h3⟩ := hTot fs hre
    exact ⟨(M', rs, o), h1, h2, h3⟩
  obtain ⟨hx1, hx2, hx3⟩ := Classical.choose_spec hex
  set y := Classical.choose hex with hy
  have hSes : L.S es = match firstMissing (Memo.ofEntries es) y.2.1 with
      | none => .done y.2.1 y.2.2
      | some q => .need q := by
    rw [hSdef]
    simp only [stepRes, hex, ↓reduceDIte]
    rfl
  cases hfm : firstMissing (Memo.ofEntries es) y.2.1 with
  | none =>
    rw [hfm] at hSes
    obtain ⟨rs, o, heap', hst, hdr⟩ := (hcomp y.1 y.2.1 y.2.2 hx1 hx2 hx3).1 (firstMissing_none hfm)
    obtain ⟨hxt, hwf, hcs', hdone⟩ := hsound _ _ hst
    obtain ⟨-, hall⟩ := hdone
    have hc := (hall _ _ hdr).2
    refine ⟨.Done rs o, heap', hst, hxt, hnodes ▸ hwf, hcs', ?_, ⟨y.2.1, y.2.2, hnodes ▸ hdr, hSes⟩⟩
    exact hcell (16 + 4 * max y.2.1.dedup.length y.2.2.listLen + shapeCost π) _ heap' hst hxt
      (by omega) fun hng => hCost hng fs y.2.1 y.2.2 hre hSes
  | some q =>
    rw [hfm] at hSes
    have hnall : ¬ ∀ r ∈ y.2.1, Memo.ofEntries es r ≠ none := by
      intro h
      have : ∀ {rs : List Place}, (∀ r ∈ rs, Memo.ofEntries es r ≠ none) →
          firstMissing (Memo.ofEntries es) rs = none := by
        intro rs hrs
        induction rs with
        | nil => rfl
        | cons r rs ih =>
          simp only [firstMissing, hrs r List.mem_cons_self, ↓reduceIte]
          exact ih fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      rw [this h] at hfm
      cases hfm
    obtain ⟨q', k, heap', πq, hst, hq', pre, post, hrs, hnone, hpre⟩ :=
      (hcomp y.1 y.2.1 y.2.2 hx1 hx2 hx3).2 hnall
    obtain ⟨hxt, hwf, hcs', hneed⟩ := hsound _ _ hst
    have hfq : firstMissing (Memo.ofEntries es) y.2.1 = some πq := by
      rw [hrs]; exact firstMissing_eq post hpre hnone
    rw [hfm] at hfq
    cases hfq
    refine ⟨.Need q' k, heap', hst, hxt, hnodes ▸ hwf, hcs',
      hcell (16 + shapeCost π) _ heap' hst hxt (by have := hneed.2; omega) hCostN.1,
      ⟨q, hnodes ▸ hq', hSes, hnone⟩⟩

theorem nodeOk_of_stepGrow {fam : Expr → Prop} (hS : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {L : LoopEnv} {Lim : Nat}
    {ctx : eval.context.Ctx} {LL : Limits} {place : eval.outcome.Place} {π : Place}
    (hnodes : ctx.program.exprs.nodes.val = L.nodes) (hSdef : L.S = stepRes L.c π)
    (hp : PlaceRep L.nodes L.heap0 place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : L.c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hTot : SearchTotal L.c π L.K L.fixedL)
    (hEnv : ∀ (fs : List LFrame) (heap : eval.heap.Heap) (memo : eval.outcome.Memo), Reach L.K fs →
      HeapExtends L.heap0 heap → WfHeap L.nodes heap → CellsSmall heap →
      heap.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      StepEnv ctx heap L.c LL memo (nodeEntries L.fixedL fs) ∧
        StepSide L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (hCost : (∀ l fb, π.expr ≠ .given l fb) → ∀ fs rs o, Reach L.K fs →
      L.S (nodeEntries L.fixedL fs) = .done rs o →
      searchStepCost π (16 + 4 * max rs.dedup.length o.listLen + shapeCost π) ≤ L.Cost)
    (hCostN : NeedCost π L.Cost)
    (hOb : ∀ fs, Reach L.K fs →
      ∀ x ∈ GrowObjs.given L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π, x ∈ L.Ob) :
    NodeOk L ctx place Lim :=
  fun fs heap => nodeOkAt_of_stepGrow (LL := LL) hS hGG hProj hNB hnodes hSdef hp hfam hfits hx hTot
    (fun frames => hEnv frames heap) hCost hCostN hOb fs

/-- **The reads of a done leaf of `stepRes` are places of the memo of its node**: `stepRes` is done
only when the memo has every place the step reads (`firstMissing`), and the memo of a node has the
fixed places and the places of its frames, which are places given (`reachFrom_frames`). -/
theorem doneDom_stepRes {L : LoopEnv} {π : Place} (hS : L.S = stepRes L.c π) : DoneDom L := by
  intro fs rs o hre hk r hr
  have hK : L.S (nodeEntries L.fixedL fs) = .done rs o := by
    unfold LoopEnv.K kindOf at hk
    split at hk
    · rename_i rs' o' h
      cases hk
      exact h
    · split at hk
      · split at hk <;> cases hk
      · cases hk
  rw [hS] at hK
  unfold stepRes at hK
  split at hK
  · rename_i hex
    split at hK
    · rename_i hfm
      cases hK
      have hne := firstMissing_none hfm r hr
      obtain ⟨e, he⟩ : ∃ e, (nodeEntries L.fixedL fs).find?
          (fun x => decide (x.place = r)) = some e := by
        unfold Memo.ofEntries at hne
        cases h : (nodeEntries L.fixedL fs).find? (fun x => decide (x.place = r)) with
        | none => rw [h] at hne; simp at hne
        | some e => exact ⟨e, rfl⟩
      have hmem := List.mem_of_find?_eq_some he
      have hpl : e.place = r := by simpa using List.find?_some he
      have hin : r ∈ (nodeEntries L.fixedL fs).map (·.place) := List.mem_map.mpr ⟨e, hmem, hpl⟩
      have hfr := reachFrom_frames hre
      simp only [nodeEntries, List.map_append,
        filterMap_chosenE fun f hf => (hfr f hf).2.2] at hin
      rcases List.mem_append.mp hin with h | h
      · exact List.mem_append_left _ h
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        exact List.mem_append_right _ (hfr f hf).1
    · cases hK
  · cases hK

end Lemma.Link.QuerySearch
