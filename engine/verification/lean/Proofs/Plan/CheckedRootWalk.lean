module
public import Proofs.Plan.CheckedWalk

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open plan.occurrences HeapSpec

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {stride : Usize} {g : WalkGrowth}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}

private theorem roots_unfold (inst : RootBuffer M) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (s : M) (roots : alloc.vec.Vec plan.occurrences.Root)
    (out : alloc.vec.Vec Occurrence) (i : Usize) :
    indexed_occurrences_loop inst rp ra s roots out i = (do
      let action ← indexed_occurrences_loop.body inst rp ra s roots out i
      match action with
      | .cont q => indexed_occurrences_loop inst rp ra q.1 q.2.1 q.2.2.1 q.2.2.2
      | .done x => ok x) := by
  unfold indexed_occurrences_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

set_option maxHeartbeats 600000 in
theorem checked_roots {state : M} {prior : List Event}
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (hin : WalkInputs rp ra P A)
    (roots : alloc.vec.Vec plan.occurrences.Root) (out : alloc.vec.Vec Occurrence) (i : Usize)
    (Rs : List (Option Nat × Expr × Ann)) (O : List (Expr × Bool × Ann))
    (observed : g.observedRoots (WritesAt host m live stride rp ra) stride.val prior i.val O Rs)
    (hR : List.Forall₂ (RootEntryRep rp ra) (roots.val.drop i.val) Rs)
    (hH : ∀ x ∈ Rs, P.HasExpr x.2.1)
    (prefixRep : List.Forall₂ (OccurrenceRep rp ra) out.val O)
    (prefixHas : ∀ it ∈ O, P.HasExpr it.1)
    (small : O.length + (Rs.flatMap fun x => Expr.occ x.2.2 x.2.1).length ≤ Usize.max)
    (room : (O.length + (Rs.flatMap fun x => Expr.occ x.2.2 x.2.1).length) * stride.val <
      2 ^ (m.bits - 1))
    (v : DefinitionWalk)
    (direct : indexed_occurrences_loop directRoots rp ra () roots out i = ok (.Ok v,())) :
    let history := prior ++ g.roots stride.val i.val O.length Rs
    ∃ next, (indexed_occurrences_loop (RootBuffer.Blanket host) rp ra state roots out i =
      ok (.Ok v,next) ∧ live next history ∧ Passed m history) ∨
      ∃ bytes, indexed_occurrences_loop (RootBuffer.Blanket host) rp ra state roots out i =
        ok (.Err .Refused,next) ∧
        ∀ rest, ResourceFailureAt m (history ++ rest) (.refused bytes) := by
  rw [roots_unfold] at direct ⊢
  have length := hR.length_eq
  rw [List.length_drop] at length
  cases Rs with
  | nil =>
    have last : ¬ i < alloc.vec.Vec.len roots := by
      rw [vec_len_lt]
      simp at length
      omega
    simp only [indexed_occurrences_loop.body,last,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    refine ⟨state,.inl ⟨?_,?_,?_⟩⟩
    · simp [indexed_occurrences_loop.body,last,bind_ok,direct.1]
    · simpa [WalkGrowth.roots] using here
    · simpa [WalkGrowth.roots] using passed
  | cons item rest =>
    obtain ⟨label,e,a⟩ := item
    rw [List.length_cons] at length
    have valid : i.val < roots.val.length := by omega
    have active := (vec_len_lt roots i).mpr valid
    have get := List.getElem?_eq_getElem valid
    rw [List.drop_eq_getElem_cons valid] at hR
    obtain ⟨rep,remaining⟩ := List.forall₂_cons.mp hR
    rw [WalkGrowth.observedRoots] at observed
    have he := hH (label,e,a) (by simp)
    simp only [List.flatMap_cons,List.length_append] at small room
    have prefixSize : (O ++ Expr.occ a e).length ≤ O.length +
        ((Expr.occ a e).length + (rest.flatMap fun x => Expr.occ x.2.2 x.2.1).length) := by
      rw [List.length_append]; omega
    obtain ⟨w,wd,wrep,next,decision⟩ := checked_walk (g := g) i.val width
      here passed hin he rep.1 rep.2 out O observed.1 observed.2.1 prefixRep prefixHas (prefixSize.trans small)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ prefixSize) room)
    obtain ⟨j,inc,add⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by scalar_tac
    simp only [indexed_occurrences_loop.body,active,↓reduceIte,vec_index_ok get,wd,bind_ok,
      uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc] at direct ⊢
    rw [WalkGrowth.roots,← List.append_assoc,← List.append_assoc]
    rcases decision with ⟨call,alive,success⟩ | ⟨old,bytes,err,fail⟩
    · simp only [call,bind_ok,uncurry,vec_index_mut_ok get] at direct ⊢
      let updated := roots.set i { roots.val[i.val] with «end» := alloc.vec.Vec.len w }
      have hd : List.Forall₂ (RootEntryRep rp ra) (updated.val.drop j.val) rest := by
        unfold updated
        rwa [hj, alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega)]
      have nextHas : ∀ it ∈ O ++ Expr.occ a e, P.HasExpr it.1 := by
        intro it hit
        exact (List.mem_append.mp hit).elim (prefixHas it)
          (fun h => hasExpr_of_sub he (occ_sub a e it h))
      have result := checked_roots width alive success hin updated w j rest
        (O ++ Expr.occ a e) (by rw [hj]; exact observed.2.2) hd (fun x hx => hH x (List.mem_cons_of_mem _ hx)) wrep nextHas
        (by rwa [List.length_append,Nat.add_assoc])
        (by rwa [List.length_append,Nat.add_assoc]) v direct
      simpa only [updated,hj,List.length_append] using! result
    · refine ⟨next,.inr ⟨bytes,?_,?_⟩⟩
      · simp [err,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · intro suffix
        rw [List.append_assoc]
        exact fail _
termination_by Rs.length
decreasing_by simp_all only [List.length_cons]; omega

end Lemma.Link.PlanRoom
