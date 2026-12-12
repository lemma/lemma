module
public import Proofs.Query.RoomCountCntMustSplitFrames
public import Proofs.Query.RoomCountCntNodes

/-! Charges for the lifted frames of a single query occurrence. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.Demand
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit

/-- At this index an original zero binder lifts to the first element. -/
def FirstSlot (j : Nat) (Φ : Frame) : Prop := ∃ v, Φ.bound[j]? = some v ∧ v.1.2 = 1

theorem firstSlot_lift {Φ : Frame} {j : Nat} {t op} (h : Φ.bound[j]? = some ((t, 0), op)) :
    FirstSlot j (liftF Φ) := by
  cases Φ with
  | mk i bs ow =>
    change bs[j]? = _ at h
    exact ⟨liftB ((t, 0), op), by simp [Frame.bound, liftF, List.getElem?_map, h], rfl⟩

theorem firstSlot_hasFirst {Φ : Frame} {j : Nat} (h : FirstSlot j Φ) : HasFirst Φ := by
  obtain ⟨v, hv, one⟩ := h
  exact ⟨v, List.mem_of_getElem? hv, one⟩

theorem hasFirst_query {Φ : Frame} (h : ¬ Concrete Φ) : HasFirst (liftF Φ) := by
  classical
  unfold Concrete at h
  push Not at h
  obtain ⟨⟨⟨t, j⟩, op⟩, mem, rfl⟩ := h
  obtain ⟨k, hk, eq⟩ := List.getElem_of_mem mem
  exact firstSlot_hasFirst (firstSlot_lift (List.getElem?_eq_some_iff.mpr ⟨hk, eq⟩))

/-- The newly bound first element contributes once per parent. At an inherited
slot every child of a marked parent is bounded by that parent's operand length. -/
theorem firstSlot_body (M : Memo) (op l : Expr) (S : Finset Frame) (m : Nat)
    (bound : ∀ Φ ∈ S, lenOf (M ⟨Φ, l⟩) ≤ m) (j : Nat) :
    ((bodyFrames M op l S).filter (FirstSlot j)).card ≤
      match j with | 0 => S.card | k + 1 => (S.filter (FirstSlot k)).card * m := by
  let charge (Φ : Frame) := match j with | 0 => 1 | k + 1 => if FirstSlot k Φ then m else 0
  have sum : (∑ Φ ∈ S, charge Φ) = (match j with | 0 => S.card | k + 1 => (S.filter (FirstSlot k)).card * m) := by
    cases j <;> simp [charge, ← Finset.sum_filter]
  apply LE.le.trans ?_ sum.le
  unfold bodyFrames
  rw [Finset.filter_biUnion]
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro Φ hm
  have maxLen := bound Φ hm
  cases ho : M ⟨Φ, l⟩ with
  | none => simp
  | some o =>
    cases o with
    | violation => simp
    | val v =>
      cases hv : v.asList? with
      | none => simp [hv]
      | some ts =>
        simp only [hv]
        have get {i : Nat} {t : Thunk} : FirstSlot 0 (Φ.extend op t (i+1)) ↔ i = 0 := by
          cases Φ
          simp [FirstSlot, Frame.extend, Frame.bound]
        cases j with
        | zero =>
          apply Finset.card_le_one.mpr
          intro x hx y hy
          have index {x} (hx : x ∈ ((ts.mapIdx fun i t => Φ.extend op t (i+1)).toFinset).filter (FirstSlot 0)) :
              ∃ h : 0 < ts.length, x = Φ.extend op ts[0] 1 := by
            obtain ⟨mem, first⟩ := Finset.mem_filter.mp hx
            obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp mem)
            obtain rfl := get.mp first
            exact ⟨hi, rfl⟩
          obtain ⟨h, rfl⟩ := index hx
          obtain ⟨_, rfl⟩ := index hy
          rfl
        | succ k =>
          by_cases h : FirstSlot k Φ
          · simp only [charge, h, ↓reduceIte]
            apply (Finset.card_filter_le ..).trans
            apply (List.toFinset_card_le _).trans
            simpa [ho, lenOf, hv] using maxLen
          · have empty : ((ts.mapIdx fun i t => Φ.extend op t (i+1)).toFinset.filter (FirstSlot (k+1))) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro x hm
              obtain ⟨mem, first⟩ := Finset.mem_filter.mp hm
              obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp mem)
              apply h
              cases Φ
              exact first
            simp [empty]

/-- The element reads paid by this occurrence for each indexed zero binder. -/
def SlotBudget (S : Finset Frame) (W : Room.Env) (xs : List Abs) : Prop :=
  ∀ j, (S.filter (FirstSlot j)).card * (W.ops.getD j Cnt.zero).el ≤
    ((xs[j]?).map (·.t)).getD 0

theorem slotBudget_body {S : Finset Frame} {W : Room.Env} {xs : List Abs} {F m : Nat}
    {M : Memo} {op l : Expr} {kid : Cnt} (parent : SlotBudget S W xs) (card : S.card ≤ F)
    (hm : ∀ Φ ∈ S, lenOf (M ⟨Φ, l⟩) ≤ m) :
    SlotBudget (bodyFrames M op l S) (W.push kid)
      (⟨F, F * kid.el⟩ :: xs.map fun x => ⟨x.a * m, x.t * m⟩) := by
  intro j
  have bound := firstSlot_body M op l S m hm j
  cases j with
  | zero => exact Nat.mul_le_mul_right _ (bound.trans card)
  | succ k =>
    have result := (Nat.mul_le_mul_right (W.ops.getD k Cnt.zero).el bound).trans
      ((Nat.mul_right_comm ..) ▸ Nat.mul_le_mul_right m (parent k))
    simp only [Room.Env.push, List.getD_cons_succ, List.getElem?_cons_succ, List.getElem?_map]
    cases hv : xs[k]? <;> simpa [hv] using result

/-- Distinct enclosing operators at a binder index. Siblings with different
selected positions share the operator and its outside frame. -/
noncomputable def slotParents (S : Finset Frame) (k : Nat) : Finset Place :=
  S.biUnion fun Φ => (Φ.bound[k]?.map fun v => (⟨outF Φ k,v.2⟩ : Place)).toFinset

theorem mem_slotParents {S : Finset Frame} {k : Nat} {π : Place} :
    π ∈ slotParents S k ↔ ∃ Φ ∈ S, ∃ v, Φ.bound[k]? = some v ∧ (⟨outF Φ k,v.2⟩ : Place) = π := by
  simp [slotParents,Option.mem_toFinset,Option.mem_def]

def ParentBudget (S : Finset Frame) (W : Room.Env) (xs : List Abs) : Prop :=
  ∀ k, (slotParents S k).card * (W.ops.getD k Cnt.zero).el ≤ ((xs[k]?).map (·.t)).getD 0

theorem parentBudget_body {S : Finset Frame} {W : Room.Env} {xs : List Abs} {F m : Nat}
    {M : Memo} {op l : Expr} {kid : Cnt} (parent : ParentBudget S W xs) (card : S.card ≤ F)
    (pos : 0 < m) :
    ParentBudget (bodyFrames M op l S) (W.push kid)
      (⟨F, F * kid.el⟩ :: xs.map fun x => ⟨x.a * m, x.t * m⟩) := by
  intro j
  cases j with
  | zero =>
    have sub : slotParents (bodyFrames M op l S) 0 ⊆ S.image (fun Φ => (⟨Φ,op⟩ : Place)) := by
      intro π h
      obtain ⟨Φ,hΦ,v,slot,rfl⟩ := mem_slotParents.mp h
      obtain ⟨Ψ,hΨ,j,t,rfl⟩ := mem_bodyFrames hΦ
      cases Ψ
      cases slot
      exact Finset.mem_image.mpr ⟨_,hΨ,rfl⟩
    exact Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans (Finset.card_image_le.trans card))
  | succ k =>
    have sub : slotParents (bodyFrames M op l S) (k+1) ⊆ slotParents S k := by
      intro π h
      obtain ⟨Φ,hΦ,v,slot,rfl⟩ := mem_slotParents.mp h
      obtain ⟨Ψ,hΨ,j,t,rfl⟩ := mem_bodyFrames hΦ
      cases Ψ
      exact mem_slotParents.mpr ⟨_,hΨ,v,slot,rfl⟩
    have le := (Nat.mul_le_mul_right (W.ops.getD k Cnt.zero).el (Finset.card_le_card sub)).trans (parent k)
    simp only [Room.Env.push, List.getD_cons_succ, List.getElem?_cons_succ, List.getElem?_map]
    cases h : xs[k]? with
    | none => simpa [h] using le
    | some a => exact (by simpa [h] using le : _ ≤ a.t).trans (Nat.le_mul_of_pos_right _ pos)

theorem slot_occ_with (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (J : Finset Frame → Room.Env → List Abs → Prop)
    (extend : ∀ {S W xs F} (op l : Expr) (kid : Cnt) (a : Ann), J S W xs → S.card ≤ F →
      (∀ Φ ∈ S, lenOf (M ⟨Φ,l⟩) ≤ len a + 1) →
      J (bodyFrames M op l S) (W.push kid)
        (⟨F,F * kid.el⟩ :: xs.map fun x => ⟨x.a * (len a + 1),x.t * (len a + 1)⟩)) :
    ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) (d : Nat)
      (W C : Env) (xs : List Abs) (pr : Bool),
      J S W xs →
      (∀ n ∈ Expr.occS M k S F b a e, NodeFits M n) →
      List.Forall₂ (fun (n : Node) (o : Occ) => J n.2.2.2.2 o.W o.abs)
        (Expr.occS M k S F b a e) (occWF P A N false k d W C xs pr F e a) := by
  intro k
  induction k with
  | zero => simp [Expr.occS, occWF]
  | succ k ih =>
    intro S F b a e d W C xs pr hfirst hfit
    have hc := (hfit _ (List.mem_cons_self (a := (e, F, b, a, S)))).1
    have sub (p : Expr × Ann × Nat × Bool × Finset Frame) (hp : p ∈ Expr.kids M S F b a e) :
        ∀ n ∈ Expr.occS M k p.2.2.2.2 p.2.2.1 p.2.2.2.1 p.2.1 p.1, NodeFits M n :=
      fun n hn => hfit n (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, hn⟩))
    let R := fun (n : Node) (o : Occ) => J n.2.2.2.2 o.W o.abs
    have parts (pr' : Bool) (ps : List Expr) (qs : List Ann)
        (h : Expr.kids M S F b a e = (ps.zip qs).map fun p => (p.1, p.2, F, b, S)) :
        List.Forall₂ R (((ps.zip qs).map fun p => (p.1, p.2, F, b, S)).flatMap fun c =>
            Expr.occS M k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1)
          ((ps.zip qs).flatMap fun p => occWF P A N false k d W C xs pr' F p.1 p.2) := by
      rw [List.flatMap_map]
      exact forall₂_flatMap_same _ _ _ fun p hp => ih S F b p.2 p.1 d W C xs pr' hfirst
        (sub (p.1,p.2,F,b,S) (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
    simp only [Expr.occS, occWF]
    refine List.Forall₂.cons hfirst ?_
    unfold Expr.kids
    cases hb : e.bodyOp? with
    | none => exact parts _ _ _ (by simp [Expr.kids, hb])
    | some q =>
      obtain ⟨l, body⟩ := q
      have hp := Expr.parts_of_bodyOp hb
      rw [hp]
      rcases ha : a.parts with _ | ⟨al, _ | ⟨ab, _ | ⟨third, rest⟩⟩⟩
      all_goals try exact parts _ [l, body] _ (by solve | simp [Expr.kids, hb, hp, ha])
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hk : Expr.kids M S F b a e =
          [(l,al,F,b,S), (body,ab,al.total + F,true,bodyFrames M e l S)] := by
        simp [Expr.kids, hb, hp, ha]
      have hl := sub (l,al,F,b,S) (hk ▸ List.mem_cons_self)
      refine List.rel_append (ih S F b al l d W C xs false hfirst hl) ?_
      cases k with
      | zero => simp [Expr.occS, occWF]
      | succ k =>
        have hm := (hl _ List.mem_cons_self).2
        apply ih
        · exact extend _ _ _ _ hfirst hc (fun Φ hΦ => (hm Φ hΦ))
        · exact sub _ (hk ▸ List.mem_cons_of_mem _ List.mem_cons_self)



theorem slot_occ (P : Program) (A : Annotations) (N : Nat) (M : Memo) :
    ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) (d : Nat)
      (W C : Env) (xs : List Abs) (pr : Bool),
      SlotBudget S W xs →
      (∀ n ∈ Expr.occS M k S F b a e, NodeFits M n) →
      List.Forall₂ (fun (n : Node) (o : Occ) => SlotBudget n.2.2.2.2 o.W o.abs)
        (Expr.occS M k S F b a e) (occWF P A N false k d W C xs pr F e a) :=
  slot_occ_with P A N M SlotBudget (fun _ _ _ _ parent card length =>
    slotBudget_body parent card length)

/-- Per-frame budgets across one root at the actual canonical places of the pass. -/
theorem close_frame_budgets_joint {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {s : Finset Place} {ch rec}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch) (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec)
    {d : Nat} {D : Definition} (hd : c.prog.definitions[d]? = some D)
    {ro} (hr : ro ∈ D.rootsOf A d)
    {x} (hx : x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A s d)
      (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro)) :
    x.1.2.2.2.2.card ≤ x.2.F ∧ (x.1.2.2.2.2.filter HasFirst).card ≤ x.2.sa ∧
      SlotBudget x.1.2.2.2.2 x.2.W x.2.abs ∧ ParentBudget x.1.2.2.2.2 x.2.W x.2.abs := by
  let w := c.widening A L
  let I := instS w A s d
  let nodes := rootNodes (gMemo w A) I (c.prog.framesOf A L.rows d) ro
  have fits (n : Node) (hn : n ∈ nodes) : NodeFits (gMemo w A) n := by
    refine ⟨(lift_widening hS hT he hch hrep s hs).2.2.1 d D hd ro hr n hn, fun Φ hm => ?_⟩
    have length := within_widening hS hT he hch hrep s hs d D hd ro hr n hn Φ hm
    by_cases src : ∃ Ψ, LiftSrc w Ψ ∧ liftF Ψ = Φ
    · obtain ⟨Ψ, good, rfl⟩ := src
      rw [tMemo_eq good] at length
      by_cases change : w.Changes ⟨Ψ, n.1⟩
      · rw [gMemo_eq good, ite_eq_left ((chWorld_widening hS).good _ change), liftMemo_changes good change]
        simp [lenOf, Value.asList?]
      · simp only [change, ↓reduceIte] at length
        exact length.trans (by unfold len; omega)
    · rw [gMemo_none src]
      simp [lenOf]
  have first : (rootFrames I ro.1).filter HasFirst = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Φ hm
    obtain ⟨mem, h⟩ := Finset.mem_filter.mp hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp mem
    simp [HasFirst, Frame.bound] at h
  have pos := forall₂_mem_zip (occS_occWF c.prog A L.rows (gMemo w A) _ (rootFrames I ro.1)
    (c.prog.framesOf A L.rows d) false ro.2.2 ro.2.1 d (rootEnv c.prog A L.rows d)
    (rootEnv c.prog A L.rows d) [] false) x hx
  refine ⟨pos.2.1 ▸ (fits _ (List.of_mem_zip hx).1).1, ?_, ?_, ?_⟩
  · apply forall₂_mem_zip (R := fun (n : Node) (o : Occ) => (n.2.2.2.2.filter HasFirst).card ≤ o.sa) _ x hx
    apply first_occ
    · change ((rootFrames I ro.1).filter HasFirst).card ≤ 0
      rw [first]; decide
    · exact fits
  · apply forall₂_mem_zip (R := fun (n : Node) (o : Occ) => SlotBudget n.2.2.2.2 o.W o.abs) _ x hx
    apply slot_occ
    · intro j
      simp [rootEnv, Cnt.zero]
    · exact fits

  · apply forall₂_mem_zip (R := fun (n : Node) (o : Occ) => ParentBudget n.2.2.2.2 o.W o.abs) _ x hx
    apply slot_occ_with _ _ _ _ ParentBudget
      (fun op l kid a parent card _ => parentBudget_body parent card (Nat.succ_pos _))
    · intro k
      simp [rootEnv,Cnt.zero]
    · exact fits

theorem close_frame_budgets {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {s : Finset Place} {ch rec}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch) (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec)
    {d : Nat} {D : Definition} (hd : c.prog.definitions[d]? = some D)
    {ro} (hr : ro ∈ D.rootsOf A d)
    {x} (hx : x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A s d)
      (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro)) :
    x.1.2.2.2.2.card ≤ x.2.F ∧ (x.1.2.2.2.2.filter HasFirst).card ≤ x.2.sa ∧
      SlotBudget x.1.2.2.2.2 x.2.W x.2.abs := by
  obtain ⟨frames,marked,slots,-⟩ := close_frame_budgets_joint hS hT he hch hrep hs hd hr hx
  exact ⟨frames,marked,slots⟩

end Lemma.Link.QueryTop
