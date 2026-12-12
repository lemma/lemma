module
public import Proofs.Query.RoomLedgerHelperCost
public import Proofs.Query.QueryAStepCover3

/-! Local helper accounting at the original frame and its own lifted
occurrence. Only a free given traverses its path. Only a key rule can
visit the same instance through distinct thunks. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir.Record Lemma.Ir.RecordJoin Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {o : Occ} {N : Nat}
  {Φ : Frame} {M : Memo} {c : Ctx} {es : List Entry}

/-- Diagnostic multiplicity in the raw traversal. Repeated visits
can reuse a frame, so this sum does not enter the cell ledger. -/
noncomputable def repeatKeys (w : World) (q : Place) : Nat :=
  ∑ᶠ j ∈ ElemInst w q,
    ({t | ElemFrom w q t ∧ ForceOut w t (.val (.inst j))}.ncard - 1) * kLen w j

theorem key_by_instance {q : Place} (ts : {t | ElemFrom w q t}.Finite)
    (js : (ElemInst w q).Finite) :
    (∑ᶠ t ∈ {t | ElemFrom w q t}, keyCount w t) =
      (∑ᶠ j ∈ ElemInst w q, kLen w j) + repeatKeys w q := by
  let forces := fun t j => ForceOut w t (.val (.inst j))
  have visits : ∀ t ∈ ts.toFinset, keyCount w t =
      ∑ j ∈ js.toFinset, if forces t j then kLen w j else 0 := by
    intro t ht
    have eq : {j | ForceOut w t (.val (.inst j))} =
        ↑(js.toFinset.filter (forces t)) := by
      ext j
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset]
      exact ⟨fun h => ⟨⟨t,ts.mem_toFinset.mp ht,h⟩,h⟩,And.right⟩
    rw [keyCount,eq,finsum_mem_coe_finset,Finset.sum_filter]
  unfold repeatKeys
  rw [← ts.coe_toFinset, ← js.coe_toFinset, finsum_mem_coe_finset,
    finsum_mem_coe_finset,finsum_mem_coe_finset,Finset.sum_congr rfl visits,Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  let U := ts.toFinset.filter (fun t => forces t j)
  have eq : {t | ElemFrom w q t ∧ ForceOut w t (.val (.inst j))} = ↑U := by
    ext t
    simp [U,forces]
  have pos : 0 < U.card := by
    obtain ⟨t,elem,force⟩ := js.mem_toFinset.mp hj
    exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ts.mem_toFinset.mpr elem,force⟩⟩
  rw [eq,Set.ncard_coe_finset,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  change U.card * kLen w j = _
  nth_rw 1 [show U.card = 1 + (U.card - 1) by omega]
  rw [Nat.add_mul,one_mul]

/-- The planner counts each element instance once and allows up to κ
members for its key. Multiplicity in the raw visit sum is irrelevant. -/
theorem key_once_le {K : Nat → Cnt}
    (kid : (∀ l fb, π.expr ≠ .given l fb) → ∀ i x, π.expr.parts[i]? = some x →
      (π.expr.bodyOp? = none ∨ i = 0) → CntB w ⟨π.frame,x⟩ (K i)) :
    keyCharge w π ≤ cKey w.ctx.prog K π.expr := by
  unfold keyCharge
  split
  · exact Nat.zero_le _
  rename_i l eq
  split
  · have form := keyList?_spec eq
    obtain ⟨s,sub,bound⟩ := key_atMost (kid (by rcases form with h | h <;> simp [h]))
    have count := Set.ncard_le_ncard (s := {q | KeySource w π q}) (t := (s : Set Place))
      sub s.finite_toSet
    rw [Set.ncard_coe_finset] at count
    exact count.trans bound
  · exact Nat.zero_le _

/-- Projection instances use the concrete operand count at positive
frames and the widening count at frames with a zero binder. -/
noncomputable def memberCells (P : Program) (A : Annotations) (N : Nat) (o : Occ) (Ψ : Frame) :=
  if Concrete Ψ then cMember (o.kidC P A N) o.e else cMember (o.kidW P A N) o.e

theorem member_cells_le {K : Nat → Cnt}
    (kid : (∀ l fb, π.expr ≠ .given l fb) → ∀ x, π.expr.parts[0]? = some x →
      CntB w ⟨π.frame,x⟩ (K 0)) :
    nd w π ≤ cMember K π.expr := by
  by_cases pr : ∃ x l ds ty, π.expr = .project x l ds ty
  · rw [cMember,ite_eq_left pr]
    obtain ⟨x,l,ds,ty,form⟩ := pr
    exact nd_of_operand form (kid (by simp [form]) x (by rw [form]; rfl)).v
  · unfold nd
    split
    · exact (pr ⟨_,_,_,_,by assumption⟩).elim
    · exact Nat.zero_le _

/-- The scan uses each position of the original operand. The lift only
selects the memo entry used to pay for its length. -/
def KeyVisits (w : World) (A : Annotations) (N : Nat) (π : Place) (o : Occ) : Prop :=
  ∀ l, (π.expr = .unique l ∨ π.expr = .index l) →
    PendingBound w ⟨π.frame,l⟩ (o.kidW w.ctx.prog A N 0).ei

/-- All pending places count towards the temporary read limit. Only the
instances possible at this particular frame count towards the leaf budget. -/
def EndCounts (w : World) (A : Annotations) (N : Nat) (π : Place) (o : Occ) : Prop :=
  ∀ first l, π.expr = QueryLists.endX first l →
    AtMost (ElemPl w ⟨π.frame,l⟩) (o.kidW w.ctx.prog A N 0).el ∧
    AtMost (ElemInst w ⟨π.frame,l⟩) (if Concrete π.frame then (o.kidC w.ctx.prog A N 0).ei
      else (o.kidW w.ctx.prog A N 0).ei)

theorem end_counts (form : π.expr = o.e)
    (wide : ∀ l, (∀ j fb, o.e ≠ .given j fb) → o.e.parts[0]? = some l →
      CntB w ⟨π.frame,l⟩ (o.kidW w.ctx.prog A N 0))
    (con : Concrete π.frame → ∀ l, (∀ j fb, o.e ≠ .given j fb) → o.e.parts[0]? = some l →
      CntB w ⟨π.frame,l⟩ (o.kidC w.ctx.prog A N 0)) : EndCounts w A N π o := by
  intro first l eq
  have ng : ∀ j fb, o.e ≠ .given j fb := by rw [← form,eq]; exact endX_notGiven first l
  have part : o.e.parts[0]? = some l := by rw [← form,eq]; cases first <;> rfl
  refine ⟨(wide l ng part).el,?_⟩
  split
  · rename_i hc; exact (con hc l ng part).ei
  · exact (wide l ng part).ei

theorem query_helper_counts (setup : Setup c A L) (pos : PosOK (c.widening A L) A o π.frame)
    (form : π.expr = o.e) (good : GoodP (c.widening A L) A π)
    (held : HoldF (CW (c.widening A L) A) π.frame) :
    EndCounts (c.widening A L) A L.rows π o ∧
    KeyVisits (c.widening A L) A L.rows π o ∧
    keyCharge (c.widening A L) π ≤ cKey c.prog (o.kidW c.prog A L.rows) o.e ∧
    nd (c.widening A L) π ≤ memberCells c.prog A L.rows o π.frame := by
  obtain ⟨d,Γ,ns,os,occ,ty,wide,con⟩ := pos
  have site : Site (c.widening A L) A π.frame os o.e o.a :=
    ⟨⟨Γ,ns,d ▸ occ,ty⟩,good.inv.2,legitA_of_cw held⟩
  have kids := fun ng => routeKidsOK (conc := false) (famW_widening setup) L.rows
    (hN_of_reqRowsIn setup.intake.2.2) site ng (wide o.a) (fun h => by cases h)
  have concrete := fun (hc : Concrete π.frame) ng => routeKids (conc := true)
    (famW_widening setup) L.rows (hN_of_reqRowsIn setup.intake.2.2) site ng
    (con hc o.a) (fun _ => hc)
  refine ⟨end_counts form (fun _ ng h => (kids ng 0 _ h (.inr rfl)).toCntB)
    (fun hc _ ng h => concrete hc ng 0 _ h (.inr rfl)),?_⟩
  constructor
  · intro l hx
    have part : o.e.parts[0]? = some l := by
      rw [← form]; rcases hx with h | h <;> rw [h] <;> rfl
    exact (kids (by rw [← form]; rcases hx with h | h <;> simp [h]) 0 _ part (.inr rfl)).visits
  unfold memberCells
  rw [← form]
  refine ⟨key_once_le ?_,?_⟩
  · rw [form]
    exact fun ng i x h idx => (kids ng i x h idx).toCntB
  split
  · rename_i hc
    apply member_cells_le
    rw [form]
    exact fun ng x h => concrete hc ng 0 x h (.inr rfl)
  · apply member_cells_le
    rw [form]
    exact fun ng x h => (kids ng 0 x h (.inr rfl)).toCntB

theorem must_helper_counts (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es)
    {fs : Finset Frame} (pos : ∀ mode, ReceiverSite c A L es mode fs o)
    (frame : liftFM (c.accepting A L) π.frame ∈ fs) (form : π.expr = o.e)
    (good : GoodP (c.accepting A L) A π) (held : ForceFrame c A L es π.frame) :
    EndCounts (c.accepting A L) A L.rows π o ∧
    KeyVisits (c.accepting A L) A L.rows π o ∧
    keyCharge (c.accepting A L) π ≤ cKey c.prog (o.kidW c.prog A L.rows) o.e ∧
    nd (c.accepting A L) π ≤ memberCells c.prog A L.rows o π.frame := by
  obtain ⟨_,_,_,_,_,_,_,kids⟩ := entry_mixed_kids_ok setup total (pos false) frame good.inv.2 held
    (fun h => by cases h)
  have concrete (hc : Concrete π.frame) (l : Expr) (part : o.e.parts[0]? = some l) :
      CntB (c.accepting A L) ⟨π.frame,l⟩ (o.kidC c.prog A L.rows 0) := by
    obtain ⟨_,_,_,_,_,_,_,con⟩ := entry_mixed_kids setup total (pos true) frame good.inv.2 held (fun _ => hc)
    exact con 0 _ part (.inr rfl)
  refine ⟨end_counts form (fun _ _ h => (kids 0 _ h (.inr rfl)).toCntB)
    (fun hc l _ => concrete hc l),?_⟩
  constructor
  · intro l hx
    have part : o.e.parts[0]? = some l := by
      rw [← form]; rcases hx with h | h <;> rw [h] <;> rfl
    exact (kids 0 _ part (.inr rfl)).visits
  unfold memberCells
  rw [← form]
  refine ⟨key_once_le ?_,?_⟩
  · rw [form]
    exact fun _ i x h idx => (kids i x h idx).toCntB
  split
  · rename_i hc
    apply member_cells_le
    rw [form]
    exact fun _ => concrete hc
  · apply member_cells_le
    rw [form]
    exact fun _ x h => (kids 0 x h (.inr rfl)).toCntB

end Lemma.Link.QueryTop
