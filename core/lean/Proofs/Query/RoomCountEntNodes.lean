module
public import Proofs.Query.RoomCountRenRegion
public import Proofs.Query.RoomCountWithin

/-! Pairing the frames of the bound with the planner's region occurrences. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof

abbrev EntNode := Expr × Nat × Bool × Ann × Finset Frame

/-- Pair the frames of each node with the planner's occurrence at that position. -/
noncomputable def entNodes (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (k d : Nat) (W C : Room.Env) (xs : List Abs) (pr : Bool) (F : Nat)
    (S : Finset Frame) (F0 : Nat) (b : Bool) (a : Ann) (e : Expr) : List (EntNode × Room.Occ) :=
  (Expr.occS M k S F0 b a e).zip (occWF P A N true k d W C xs pr F e a)

theorem zip_flatMap_same {α β γ : Type} (ls : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ a ∈ ls, (f a).length = (g a).length) :
    (ls.flatMap f).zip (ls.flatMap g) = ls.flatMap fun a => (f a).zip (g a) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (h a List.mem_cons_self)]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

section

variable {P : Program} {A : Annotations} {N : Nat} {M : Memo} {k d : Nat} {W C : Room.Env}
  {xs : List Abs} {pr b : Bool} {F F0 : Nat} {S : Finset Frame} {a : Ann} {e : Expr}

/-- Ordinary children keep the frames and mark the elements of list literals. -/
theorem entNodes_parts (hb : e.bodyOp? = none) :
    entNodes P A N M (k + 1) d W C xs pr F S F0 b a e =
      ((e, F0, b, a, S), ⟨d, W, C, e, a, F, xs, pr⟩) ::
        ((e.parts.zip a.parts).flatMap fun p =>
          entNodes P A N M k d W C xs (e matches .list _ _) F S F0 b p.2 p.1) := by
  simp only [entNodes, Expr.occS, Expr.kids, occWF, hb, List.zip_cons_cons, List.flatMap_map]
  congr 1
  apply zip_flatMap_same
  intro p _
  exact (occS_occWFR P A N true M k S F0 F b p.2 p.1 d W C xs _).length_eq

/-- A list operator's body extends the frames and carries the producer mark for map. -/
theorem entNodes_body {l body : Expr} {al ab : Ann} (hb : e.bodyOp? = some (l, body))
    (ha : a.parts = [al, ab]) :
    entNodes P A N M (k + 1) d W C xs pr F S F0 b a e =
      ((e, F0, b, a, S), ⟨d, W, C, e, a, F, xs, pr⟩) ::
        (entNodes P A N M k d W C xs false F S F0 b al l ++
        entNodes P A N M k d (W.push (cnt P A N W l al)) (C.push (cntB P A N true C l al))
          (⟨F, F * (cnt P A N W l al).el⟩ :: xs.map (fun x => ⟨x.a * (len al + 1), x.t * (len al + 1)⟩))
          (e matches .map _ _) (F * (len al + 1)) (bodyFrames M e l S) (al.total + F0) true ab body) := by
  simp only [entNodes, Expr.occS, Expr.kids, occWF, hb, Expr.parts_of_bodyOp hb, ha,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.zip_cons_cons, ↓reduceIte]
  rw [List.zip_append (occS_occWFR P A N true M k S F0 F b al l d W C xs false).length_eq]
  cases e <;> rfl

end

variable {w : World} {A : Annotations} {L : Limits}

/-- In a region, the planner's multiplicative count bounds the frames of each paired node. -/
theorem entNodes_card (V : ChWorld w A L) :
    ∀ (k d : Nat) (W C : Room.Env) (xs : List Abs) (pr : Bool) (F : Nat)
      (S : Finset Frame) (F0 : Nat) (b : Bool) (a : Ann) (e : Expr), Ann.Fits a e →
      SizeOf.sizeOf e < k → S.card ≤ F →
      (∀ n ∈ Expr.occS (gMemo w A) k S F0 b a e, ∀ Φ ∈ n.2.2.2.2,
        lenOf (tMemo w A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) →
      ∀ p ∈ entNodes w.ctx.prog A L.rows (gMemo w A) k d W C xs pr F S F0 b a e,
        p.1.2.2.2.2.card ≤ p.2.F := by
  intro k
  induction k with
  | zero => intro d W C xs pr F S F0 b a e hfit hsize; omega
  | succ k ih =>
    intro d W C xs pr F S F0 b a e hfit hsize hSF hlen p hp
    have front : ∀ c ∈ Expr.kids (gMemo w A) S F0 b a e,
        ∀ n ∈ Expr.occS (gMemo w A) k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1,
        ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo w A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length := by
      intro c hc n hn
      apply hlen n
      rw [Expr.occS]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hn⟩)
    have fuel : ∀ c ∈ Expr.kids (gMemo w A) S F0 b a e, SizeOf.sizeOf c.1 < k := by
      intro c hc
      have := kids_size hc
      omega
    rcases hb : e.bodyOp? with _ | ⟨l, body⟩
    · rw [entNodes_parts hb] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hSF
      · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hp
        have hcx : (x.1, x.2, F0, b, S) ∈ Expr.kids (gMemo w A) S F0 b a e := by
          simp only [Expr.kids, hb]
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        exact ih _ _ _ _ _ _ _ _ _ _ _ (kids_fits hfit hcx) (fuel _ hcx) hSF (front _ hcx) p hp
    · obtain ⟨al, ab, ha, hkids⟩ := kids_body
        (M := gMemo w A) (S := S) (F := F0) (b := b) hb hfit
      rw [entNodes_body hb ha] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hSF
      rcases List.mem_append.mp hp with hp | hp
      · have hc : (l, al, F0, b, S) ∈ Expr.kids (gMemo w A) S F0 b a e := by rw [hkids]; simp
        exact ih _ _ _ _ _ _ _ _ _ _ _ (kids_fits hfit hc) (fuel _ hc) hSF (front _ hc) p hp
      · have hc : (body, ab, al.total + F0, true, bodyFrames (gMemo w A) e l S) ∈
            Expr.kids (gMemo w A) S F0 b a e := by rw [hkids]; simp
        have hcl : (l, al, F0, b, S) ∈ Expr.kids (gMemo w A) S F0 b a e := by rw [hkids]; simp
        have hcard : (bodyFrames (gMemo w A) e l S).card ≤ F * (len al + 1) := by
          refine (body_gt V e l S).trans ?_
          have hsum : vsum (tMemo w A) S l ≤ S.card * al.length := by
            unfold vsum
            calc
              _ ≤ ∑ Φ ∈ S, al.length := by
                refine Finset.sum_le_sum fun Φ hΦ => ?_
                apply front _ hcl (l, F0, b, al, S) ?_ Φ hΦ
                rw [show k = k - 1 + 1 by
                  have := fuel _ hcl
                  omega, Expr.occS]
                exact List.mem_cons_self
              _ = _ := by simp
          exact (Nat.add_le_add_right hsum _).trans (by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul hSF (by simp [len]))
        exact ih _ _ _ _ _ _ _ _ _ _ _ (kids_fits hfit hc) (fuel _ hc) hcard (front _ hc) p hp

/-- The head pair records the occurrence, its mark and its frame set. -/
theorem entNodes_head {P : Program} {A : Annotations} {N : Nat} {M : Memo} {k d : Nat}
    (hk : 0 < k) {W C : Room.Env} {xs : List Abs} {pr b : Bool} {F F0 : Nat}
    {S : Finset Frame} {a : Ann} {e : Expr} :
    ((e, F0, b, a, S), ⟨d, W, C, e, a, F, xs, pr⟩) ∈
      entNodes P A N M k d W C xs pr F S F0 b a e := by
  cases k with
  | zero => omega
  | succ k => exact List.mem_cons_self

/-- A producer's child and its frame in the bound. -/
inductive ProducedIn (M : Memo) : EntNode → Frame → Expr → Prop where
  | list {es : List Expr} {ty : Elem} {F : Nat} {b : Bool} {a : Ann} {S : Finset Frame}
      {Φ : Frame} {e : Expr} (he : e ∈ es) (hΦ : Φ ∈ S) :
      ProducedIn M (.list es ty, F, b, a, S) Φ e
  | map {l e : Expr} {F : Nat} {b : Bool} {a : Ann} {S : Finset Frame} {Φ : Frame}
      (hΦ : Φ ∈ bodyFrames M (.map l e) l S) :
      ProducedIn M (.map l e, F, b, a, S) Φ e

/-- The produced child of any paired node occurs in the same list with its producer mark set. -/
theorem entNodes_produced {P : Program} {A : Annotations} {N : Nat} {M : Memo} :
    ∀ (k d : Nat) (W C : Room.Env) (xs : List Abs) (pr : Bool) (F : Nat)
      (S : Finset Frame) (F0 : Nat) (b : Bool) (a : Ann) (e : Expr),
      Ann.Fits a e → SizeOf.sizeOf e < k →
      ∀ p ∈ entNodes P A N M k d W C xs pr F S F0 b a e,
      ∀ Φ x, ProducedIn M p.1 Φ x →
        ∃ q ∈ entNodes P A N M k d W C xs pr F S F0 b a e,
          q.2.prod = true ∧ q.1.1 = x ∧ Φ ∈ q.1.2.2.2.2 := by
  intro k
  induction k with
  | zero => intro d W C xs pr F S F0 b a e hfit hsize; omega
  | succ k ih =>
    intro d W C xs pr F S F0 b a e hfit hsize p hp Φ x hx
    have fuel : ∀ c ∈ Expr.kids M S F0 b a e, SizeOf.sizeOf c.1 < k := by
      intro c hc
      have := kids_size hc
      omega
    rcases hb : e.bodyOp? with _ | ⟨l, body⟩
    · rw [entNodes_parts hb] at hp ⊢
      rcases List.mem_cons.mp hp with rfl | hp
      · cases hx with
        | list he hΦ =>
          rename_i es ty
          have hl : a.parts.length = (Expr.list es ty).parts.length := by
            cases hfit with
            | node hl _ => exact hl
          have hmem : x ∈ ((Expr.list es ty).parts.zip a.parts).map Prod.fst := by
            rw [List.map_fst_zip hl.ge]
            simpa [Expr.parts] using he
          obtain ⟨v, hv, hve⟩ := List.mem_map.mp hmem
          have hcv : (v.1, v.2, F0, b, S) ∈ Expr.kids M S F0 b a (.list es ty) := by
            exact List.mem_map.mpr ⟨v, hv, rfl⟩
          refine ⟨((v.1, F0, b, v.2, S), ⟨d, W, C, v.1, v.2, F, xs, true⟩),
            List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, entNodes_head (by
              have := fuel _ hcv
              omega)⟩), rfl, hve, hΦ⟩
        | map => cases hb
      · obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hp
        have hcv : (v.1, v.2, F0, b, S) ∈ Expr.kids M S F0 b a e := by
          simp only [Expr.kids, hb]
          exact List.mem_map.mpr ⟨v, hv, rfl⟩
        obtain ⟨q, hq, hqp⟩ := ih _ _ _ _ _ _ _ _ _ _ _ (kids_fits hfit hcv) (fuel _ hcv) p hp Φ x hx
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, hq⟩), hqp⟩
    · obtain ⟨al, ab, ha, hkids⟩ := kids_body (M := M) (S := S) (F := F0) (b := b) hb hfit
      have hcl : (l, al, F0, b, S) ∈ Expr.kids M S F0 b a e := by rw [hkids]; simp
      have hcb : (body, ab, al.total + F0, true, bodyFrames M e l S) ∈
          Expr.kids M S F0 b a e := by rw [hkids]; simp
      rw [entNodes_body hb ha] at hp ⊢
      rcases List.mem_cons.mp hp with rfl | hp
      · cases hx with
        | list => cases hb
        | map hf =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb.symm)
          refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (entNodes_head (by
            have := fuel _ hcb
            omega))), rfl, rfl, hf⟩
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, hqp⟩ := ih _ _ _ _ _ _ _ _ _ _ _ (kids_fits hfit hcl) (fuel _ hcl) p hp Φ x hx
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ hq), hqp⟩
      · obtain ⟨q, hq, hqp⟩ := ih _ _ _ _ _ _ _ _ _ _ _ (kids_fits hfit hcb) (fuel _ hcb) p hp Φ x hx
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_right _ hq), hqp⟩

end Lemma.Link.RoomCount
