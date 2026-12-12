module
public import Proofs.Query.RoomCountCntPos
public import Proofs.Query.RoomCountMustCount

/-! Count the frames with an original zero binder at each position of `occWF`. A zero binder
lifts to the first position. Each parent supplies at most one first position, and each parent
already counted supplies at most the length bound for its operand many children. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.OutcomeChain

/-- A lifted frame that visits the first list position in some enclosing operator. -/
def HasFirst (Φ : Frame) : Prop := ∃ b ∈ Φ.bound, b.1.2 = 1

theorem hasFirst_extend (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    HasFirst (Φ.extend op t j) ↔ j = 1 ∨ HasFirst Φ := by
  cases Φ
  simp [HasFirst, Frame.extend, Frame.bound]

theorem hasFirst_of_zero (w : World) (Φ : Frame) (hz : ¬ CntS.Concrete Φ) :
    HasFirst (liftFM w Φ) := by
  obtain ⟨i, bs, ow⟩ := Φ
  induction bs with
  | nil => exact absurd (by simp [CntS.Concrete, Frame.bound]) hz
  | cons b bs ih =>
    obtain ⟨⟨t, j⟩, op⟩ := b
    rw [liftFM_cons, hasFirst_extend]
    by_cases hj : j = 0
    · simp [hj, shiftJ_zero]
    · exact Or.inr (ih fun hc => hz (CntS.concrete_extend hc hj))

/-- For an unmarked parent only the first indexed element can introduce a mark. -/
theorem first_children (Φ : Frame) (op : Expr) (ts : List Thunk) (hf : ¬ HasFirst Φ) :
    (((ts.mapIdx fun j t => Φ.extend op t (j + 1)).toFinset).filter HasFirst).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have index {x : Frame} (hx : x ∈ ((ts.mapIdx fun j t => Φ.extend op t (j + 1)).toFinset).filter HasFirst) :
      ∃ (h : 0 < ts.length), x = Φ.extend op ts[0] 1 := by
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp ht)
    have he := ((hasFirst_extend ..).mp hx).resolve_right hf
    obtain rfl : j = 0 := by omega
    exact ⟨hj, rfl⟩
  obtain ⟨hx0, rfl⟩ := index hx
  obtain ⟨hy0, rfl⟩ := index hy
  rfl

/-- The newly introduced and inherited first positions fit the two terms of the body charge. -/
theorem first_body (M : Memo) (op l : Expr) (S : Finset Frame) (m : Nat)
    (hl : ∀ Φ ∈ S, lenOf (M ⟨Φ, l⟩) ≤ m) :
    ((bodyFrames M op l S).filter HasFirst).card ≤ S.card + (S.filter HasFirst).card * m := by
  unfold bodyFrames
  rw [Finset.filter_biUnion]
  refine Finset.card_biUnion_le.trans (le_trans (Finset.sum_le_sum (g := fun Φ =>
    1 + if HasFirst Φ then m else 0) fun Φ hΦ => ?_) ?_)
  · have hm := hl Φ hΦ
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
          by_cases hf : HasFirst Φ
          · have hc := (Finset.card_filter_le ((ts.mapIdx fun j t => Φ.extend op t (j + 1)).toFinset) HasFirst).trans (List.toFinset_card_le _)
            simp only [ho, lenOf, hv, Option.map_some, Option.getD_some] at hm
            exact (hc.trans (by simpa using hm)).trans (by simp [hf])
          · simpa [hf] using first_children Φ op ts hf
  · simp [Finset.sum_add_distrib, ← Finset.sum_filter]


abbrev Node := Expr × Nat × Bool × Ann × Finset Frame

/-- Node-local estimates supplied by the must frames and lengths memos. -/
def NodeFits (M : Memo) (n : Node) : Prop :=
  n.2.2.2.2.card ≤ n.2.1 ∧ ∀ Φ ∈ n.2.2.2.2, lenOf (M ⟨Φ, n.1⟩) ≤ len n.2.2.2.1 + 1

/-- Each position of an occurrence tree pays for every frame that visits a first position. -/
theorem first_occ (P : Program) (A : Annotations) (N : Nat) (M : Memo) :
    ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) (d : Nat)
      (W C : Env) (xs : List Abs) (pr : Bool),
      (S.filter HasFirst).card ≤ (xs.map (·.a)).sum →
      (∀ n ∈ Expr.occS M k S F b a e, NodeFits M n) →
      List.Forall₂ (fun (n : Node) (o : Occ) => (n.2.2.2.2.filter HasFirst).card ≤ o.sa)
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
    let R := fun (n : Node) (o : Occ) => (n.2.2.2.2.filter HasFirst).card ≤ o.sa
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
        · have hs := first_body M e l S (len al + 1) hm
          refine hs.trans ((Nat.add_le_add hc (Nat.mul_le_mul_right _ hfirst)).trans_eq ?_)
          simp only [List.map_cons, List.map_map, List.sum_cons]
          congr 1
          simpa [Function.comp_def] using (List.sum_map_mul_right xs Abs.a (len al + 1)).symm
        · exact sub _ (hk ▸ List.mem_cons_of_mem _ List.mem_cons_self)


variable {c : Ctx} {A : Annotations} {L : Limits} {s : Finset Place}

/-- Apply the positional estimate to a family of a must run, using its two actual memos. -/
theorem first_root (hS : Setup c A L) (b : Bool)
    (hcw : ∀ π ∈ s, GoodP (c.accepting A L) A π ∧
      HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame)
    (hrows : ∀ d, (rowsSMb (c.accepting A L) (c.widening A L) A b s d).card ≤
      if c.prog.RequestRows A d then 2 * L.rows else 0)
    {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d) :
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb (c.accepting A L) (c.widening A L) A b s d)
        (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
      (x.1.2.2.2.2.filter HasFirst).card ≤ x.2.sa := by
  let I := instSMb (c.accepting A L) (c.widening A L) A b s
  have hn := (instSMb_count hS hcw b hrows).2 d D hD ro hro
  have hw := within_must hS I (instSMb_defn b s) (fun d i hi =>
    instSM_instTyW (w' := c.widening A L) (fun π hπ => (hcw π hπ).1) d i (instSMb_sub hi))
    d D hD ro hro
  intro x hx
  refine CntS.forall₂_mem_zip (R := fun (n : Node) (o : Occ) => (n.2.2.2.2.filter HasFirst).card ≤ o.sa) ?_ x hx
  apply first_occ
  · have hnil : ((rootFrames (I d) ro.1).filter HasFirst) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Φ h
      obtain ⟨hΦ, hf⟩ := Finset.mem_filter.mp h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hΦ
      simp [HasFirst, Frame.bound] at hf
    change ((rootFrames (I d) ro.1).filter HasFirst).card ≤ 0
    rw [hnil]
    decide
  · intro n h
    refine ⟨hn n h, fun Φ hΦ => ?_⟩
    rw [← lenOf_listOfO]
    exact (mfM_len hS _).trans ((Nat.add_le_add_right (hw n h Φ hΦ) 1).trans (by simp [len]))

/-- All places in one node of one family before lifting their binder positions. -/
noncomputable def atNode (w : World) (s : Finset Place) (Fs : Finset Frame) (e : Expr) :=
  s.filter fun π => π.expr = e ∧ (liftPM w π).frame ∈ Fs

/-- Distinct original places with a zero binder inject into the lifted frames with a first
position. All the places considered here have the same expression. -/
theorem nonconcrete_atNode (w : World) (s : Finset Place) (Fs : Finset Frame) (x : Expr)
    (hz : ∀ π ∈ s, ZeroCh w π.frame) :
    ((atNode w s Fs x).filter fun π => ¬ CntS.Concrete π.frame).card ≤ (Fs.filter HasFirst).card := by
  apply Finset.card_le_card_of_injOn (fun π => liftFM w π.frame)
  · intro π hπ
    obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hπ
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2.2, hasFirst_of_zero w π.frame hc⟩
  · intro π hp τ ht h
    obtain ⟨hp', he, -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    obtain ⟨ht', he', -⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    exact Place.mk.injEq .. |>.mpr ⟨liftFM_inj (hz π hp') (hz τ ht') h, he.trans he'.symm⟩

end Lemma.Link.RoomCount.MustSplit
