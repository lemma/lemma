module
public import Proofs.Query.QueryAStepLookup
public import Proofs.Query.RoomCountCntSets
public import Proofs.Query.RoomCountCntLen

/-! A keyed scan visits positions, even when two positions force the same
thunk. Only the visible records supply instances, each once per visit. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.HeapSpec RoomCount.CntS

noncomputable def keyedBill (w : World) (ts : List Thunk) : Nat :=
  (3 + Room.κ w.ctx.prog) * ts.length + 2 +
    Room.κ w.ctx.prog * (ts.length + (ts.map (pendingVisits w)).sum)

noncomputable def pinnedBill (w : World) (q : Place) : Nat :=
  sSup {n | ∃ v ts, (∀ o, MayOut w q o ↔ o = .val v) ∧ v.asList? = some ts ∧ n = keyedBill w ts}

noncomputable def keyedCost (w : World) (p : Place) : Nat :=
  match p.expr with
  | .unique l | .index l => pinnedBill w ⟨p.frame,l⟩
  | _ => 0

def KeyRule : Expr → Prop
  | .unique _ | .index _ | .lookup .. => True
  | _ => False

theorem le_pinnedBill {w : World} {q : Place} {v : Value} {ts : List Thunk}
    (pin : ∀ o, MayOut w q o ↔ o = .val v) (hv : v.asList? = some ts) :
    keyedBill w ts ≤ pinnedBill w q := by
  refine le_csSup ⟨keyedBill w ts, ?_⟩ ⟨v, ts, pin, hv, rfl⟩
  rintro n ⟨u, us, pu, hu, rfl⟩
  cases (pin _).mp ((pu _).mpr rfl)
  rw [hv] at hu
  cases hu
  exact le_rfl

theorem keyed_local_le {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (ts : List Thunk) :
    keyedLocal w.ctx.prog (repOf (hideR gs R)) ts ≤ keyedBill w ts := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have one : (elemVals (repOf (hideR gs R)) t).length ≤ 1 + pendingVisits w t := by
      cases t with
      | ready => exact le_rfl
      | pending e Ψ =>
        simp only [elemVals,List.length_map,repOf,pendingVisits]
        by_cases given : (⟨Ψ,e⟩ : Place) ∈ gs
        · rw [hideR_of_mem given]
          obtain ⟨r,rep⟩ := repRep_of_mem E.hrr given
          have nd := (repRep_parts_nodup E.hw rep).2.1
          have eq : InstS w ⟨Ψ,e⟩ = ((R ⟨Ψ,e⟩).rep.parts.insts.toFinset : Set Instance) := by
            ext j
            simp only [InstS,Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset]
            exact (E.hA _ given).insts j
          rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
          omega
        · rw [hideR_hid given]
          exact Nat.zero_le _
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem keyed_local_rooms {P : Program} {R : Place → ARep} {ts : List Thunk} {cells : Nat}
    (hk : 1 ≤ Room.κ P) (bound : cells + keyedLocal P R ts ≤ 2 ^ 55) :
    cells + (ts.map (elemGrow P R)).sum ≤ 2 ^ 58 ∧
    (ts.map (elemReads P R)).sum ≤ 2 ^ 56 ∧
    (ts.map fun t => (elemVals R t).length).sum ≤ 2 ^ 56 := by
  have keys := keys_sum_le P R ts
  rw [elemGrow_sum,elemReads_sum]
  have pool := Nat.le_mul_of_pos_left (ts.map fun t => (elemVals R t).length).sum hk
  unfold keyedLocal at bound
  rw [Nat.add_mul] at bound
  omega

end Lemma.Link.QueryAStep
