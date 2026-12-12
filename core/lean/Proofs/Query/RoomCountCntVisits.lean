module
public import Proofs.Query.RoomCountCntElem
import Proofs.Room.Q35Small

/-! Position counts for keyed scans. Filtering and taking a prefix may
discard occurrences, and stable insertion preserves every multiplicity. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {Φ : Frame} {x : Expr} {ts : List Thunk}

theorem list_run (out : MayOut w ⟨Φ,x⟩ (.val (.list ts))) (pick : x.picksFrom? = none)
    (binder : ∀ i, x ≠ .binder i) (prod : ∀ l b, x ≠ .product l b) :
    ∃ M rs, AStep w M ⟨Φ,x⟩ rs (.val (.list ts)) ∧
      ∀ r ∈ rs, ∀ o, M r = some o → MayOut w r o := by
  rcases val_step out (TS.not_rigid_of_asList rfl) with h | ⟨_,i,_,_,_,_,eq,_⟩ |
      ⟨_,_,_,_,eq,hx,_⟩ | ⟨_,l,b,eq⟩
  · exact h
  · exact (binder i (Place.mk.inj eq).2).elim
  · cases eq; rw [pick] at hx; cases hx
  · exact (prod l b (Place.mk.inj eq).2).elim

theorem no_keyed_list {os : List Outcome} {b : Bool} {c : Ctx}
    (h : strict os (keyedOut c Φ b) = some (.val (.list ts))) : False := by
  obtain ⟨vs,-,hf⟩ := strict_val_of h
  rcases TS.keyedOut_val hf with ⟨_,_,eq⟩ | ⟨_,_,eq⟩ <;> cases eq

theorem visits_keep (w : World) (ts : List Thunk) (vs : List Value) :
    ((keep ts vs).map (pendingVisits w)).sum ≤ (ts.map (pendingVisits w)).sum := by
  induction ts generalizing vs with
  | nil => simp [keep]
  | cons t ts ih =>
    cases vs with
    | nil => simp [keep]
    | cons v vs =>
      specialize ih vs
      unfold keep at *
      cases hv : v.IsTrue <;> simp [hv] <;> omega

theorem visits_sort (w : World) (d : Bool) (ts : List Thunk) (vs : List Value) :
    ((sortThunks d ts vs).map (pendingVisits w)).sum ≤ (ts.map (pendingVisits w)).sum := by
  let f := fun p : Value × Thunk => pendingVisits w p.2
  have ins (x : Value × Thunk) (xs : List (Value × Thunk)) :
      ((insertStable d x xs).map f).sum = f x + (xs.map f).sum := by
    induction xs with
    | nil => simp [insertStable]
    | cons y ys ih => rw [insertStable]; split <;> split <;> simp only [List.map_cons,List.sum_cons,ih] <;> omega
  have fold (xs acc : List (Value × Thunk)) :
      ((xs.foldl (fun a x => insertStable d x a) acc).map f).sum = (xs.map f).sum + (acc.map f).sum := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons,ih,ins,List.map_cons,List.sum_cons]; omega
  unfold sortThunks
  rw [List.map_map]
  change (List.map f _).sum ≤ _
  rw [fold (vs.zip ts) [],List.map_nil,List.sum_nil,Nat.add_zero]
  induction ts generalizing vs with
  | nil => simp
  | cons t ts ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      rw [List.zip_cons_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add_left (ih vs) _

theorem visits_list {es : List Expr} {ty : Elem} {K : Nat → Cnt}
    (hk : ∀ i e, es[i]? = some e → CntOK w ⟨Φ,e⟩ (K i)) :
    PendingBound w ⟨Φ,.list es ty⟩ ((List.range es.length).map fun i => (K i).v).sum := by
  intro ts out
  obtain ⟨M,rs,step,valid⟩ := list_run out rfl (by simp) (by simp)
  cases step with
  | keys _ _ _ _ h => exact (no_keyed_list h).elim
  | step hs =>
    cases hs
    rw [List.map_map,RoomQ.map_sum_range]
    apply List.sum_le_sum
    intro i hi
    have lt := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem lt]
    exact (hk i _ (List.getElem?_eq_getElem lt)).v.ncard

theorem visits_append {a b : Expr} {m n : Nat} (ha : PendingBound w ⟨Φ,a⟩ m)
    (hb : PendingBound w ⟨Φ,b⟩ n) : PendingBound w ⟨Φ,.append a b⟩ (m+n) := by
  intro ts out
  obtain ⟨M,rs,step,valid⟩ := list_run out rfl (by simp) (by simp)
  cases step with
  | keys _ _ _ _ h => exact (no_keyed_list h).elim
  | step hs =>
    cases hs with
    | append get strict =>
      obtain ⟨x,y,rfl,mx,my⟩ := gets_pair get
      obtain ⟨vs,vals,hf⟩ := strict_val_of strict
      obtain ⟨v,u,rfl,rfl,rfl⟩ := mapM_pair vals
      obtain ⟨xs,hx,rest⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨ys,hy,eq⟩ := Option.map_eq_some_iff.mp rest
      cases eq
      rw [List.map_append,List.sum_append]
      exact Nat.add_le_add (ha.of_list (valid _ (by simp) _ mx) hx)
        (hb.of_list (valid _ (by simp) _ my) hy)

end Lemma.Link.RoomCount.CntS
