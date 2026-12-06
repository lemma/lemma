module

public import Proofs.Query.RustSearchRun

/-! Part C7a of goal 5: the rule of the place searched at a node of the tree (`NodeOk`), from the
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

/-- **`NodeOk` from `StepAt`**: with `S = stepRes c π`, a step at every node (`SearchTotal`), the
environment and side of the rule at the nodes (`hEnv`, discharged by `witnesses_stepReady`), and a
bound `Cost` on the cells the rule adds over what `S` says. -/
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
    (hCost : ∀ es rs o, L.S es = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost L.c π + shapeCost π ≤ L.Cost)
    (hCostN : 16 + suppliedCost L.c π + shapeCost π ≤ L.Cost) :
    NodeOk L ctx place Lim := by
  intro fs heap memo hre hx0 hw hcs hcl hME hnd
  obtain ⟨hE, hSide⟩ := hEnv fs heap memo hre hx0 hw hcs hcl hME hnd
  have hp' : PlaceRep ctx.program.exprs.nodes.val heap place π := by
    rw [hnodes]; exact Lists.placeMono hx0 hp
  obtain ⟨hsound, hcomp⟩ := hS ctx heap L.c LL memo (nodeEntries L.fixedL fs) place π hE hp' hfam
    hfits hx hSide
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
    refine ⟨.Done rs o, heap', hst, hxt, hnodes ▸ hwf, hcs', ?_, ⟨y.2.1, y.2.2, hnodes ▸ hdr, hSes⟩⟩
    have := hCost es y.2.1 y.2.2 hSes
    omega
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
    refine ⟨.Need q' k, heap', hst, hxt, hnodes ▸ hwf, hcs', by have := hneed.2; omega,
      ⟨q, hnodes ▸ hq', hSes, hnone⟩⟩

end Lemma.Link.QuerySearch
