module
public import Proofs.Query.RoomLedgerRetry
public import Proofs.Query.RoomLedgerCloseFrames
public import Proofs.Query.RoomCountCntWeights
public import Proofs.Query.RoomCountMustRoom
public import Proofs.Query.RoomLedgerOrdinary

/-! Distribute the ordinary occurrence budget over its lifted frames. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Link.QueryWorld Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.Demand
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit

/-- Count a site's cells as distinct pairs of the site and a cell index.
The prefix argument is the same one used for physical IDs. -/
theorem reserved_sum {kind : RunKind} {w : World} {entry : Place} {G : List Key → Prop}
    {rec : Place → ARec → Prop} (all : Finset Place) (cost : Place → Nat) {budget : Nat}
    (cap : ∀ t, G t →
      ∑ p ∈ all.filter (fun p => p ∈ KCanon kind w (firstMet w t) entry rec), cost p ≤ budget) (T : List Key) :
    ∑ p ∈ all.filter (RunReserved kind w entry G rec T), cost p ≤ budget := by
  let cells (s : Finset Place) := s.sigma fun p => Finset.range (cost p)
  have card (s : Finset Place) : (cells s).card = ∑ p ∈ s, cost p := by
    simp [cells, Finset.card_sigma]
  obtain ⟨paid,sub,bound⟩ := prefix_charge (α := Σ _ : Place, Nat) (G := G)
    (cost := fun t x => x.1 ∈ all ∧ x.1 ∈ KCanon kind w (firstMet w t) entry rec ∧
      x.2 < cost x.1) (budget := budget) (fun t run => by
        let s := all.filter fun p => p ∈ KCanon kind w (firstMet w t) entry rec
        refine ⟨cells s,fun x h => Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨h.1,h.2.1⟩,Finset.mem_range.mpr h.2.2⟩,?_⟩
        rw [card]
        exact cap t run) T
  rw [← card]
  refine (Finset.card_le_card ?_).trans bound
  intro x mem
  obtain ⟨active,i⟩ := Finset.mem_sigma.mp mem
  obtain ⟨h,t,pre,run,pay⟩ := Finset.mem_filter.mp active
  exact sub x ⟨t,pre,run,fun u ext ok => ⟨h,pay u ext ok,Finset.mem_range.mp i⟩⟩

/-- Only the first operand can contribute a length-dependent read.
Its node has precisely the parent's scope, even under a body operator. -/
noncomputable def operandLength (M : Memo) (e : Expr) (Φ : Frame) : Nat :=
  match e.parts[0]? with
  | none => 0
  | some l => lenOf (M ⟨Φ,l⟩)

theorem operand_total {c : Ctx} {A : Annotations} {L : Limits} {d : Nat} {D : Definition}
    {ro : Option Nat × Expr × Ann} (hS : Setup c A L) (hd : c.prog.definitions[d]? = some D)
    (hr : ro ∈ D.rootsOf A d) {M Mt : Memo} {I : Finset Instance}
    (tot : ∀ n ∈ rootNodes M I (c.prog.framesOf A L.rows d) ro,
      ∑ Φ ∈ n.2.2.2.2, lenOf (Mt ⟨Φ,n.1⟩) ≤ n.2.2.2.1.total)
    {n : Node} (hn : n ∈ rootNodes M I (c.prog.framesOf A L.rows d) ro) :
    ∑ Φ ∈ n.2.2.2.2, operandLength Mt n.1 Φ ≤ (n.2.2.2.1.parts.getD 0 default).total := by
  obtain ⟨bl,long⟩ := occS_long M _ _ _ _ _ _ _ _ (root_long hS hd hr) hn
  have hl : n.2.2.2.1.parts.length = n.1.parts.length := by
    cases long with | node h _ _ => exact h
  cases h : n.1.parts[0]? with
  | none => simp [operandLength,h]
  | some l =>
    have idx := (List.getElem?_eq_some_iff.mp h).1
    have ha := List.getElem?_eq_getElem (show 0 < n.2.2.2.1.parts.length by omega)
    have child := occS_part M (k := SizeOf.sizeOf ro.2.1 + 1) (by omega) hn hl h ha (.inr rfl)
    simpa [operandLength,h,List.getD,ha] using tot _ child

/-- Reserve the application name and one position per binder once per
maker frame. Other expressions retain their entire ordinary allowance. -/
def appParts (x : Expr) (depth : Nat) : Nat :=
  match x with
  | .apply .. => 1 + depth
  | _ => 0

theorem appParts_le (x : Expr) (depth : Nat) : appParts x depth ≤ 1 + depth := by
  unfold appParts
  split <;> omega

def pathShare (o : Occ) : Nat := o.F * appParts o.e o.W.ops.length

noncomputable def runShare (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  o.runs P A N * (o.cells P A N false - pathShare o)

/-- Restore the reserved cells just once, independently of retries. -/
theorem shares_le (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (os : List Occ) :
    (os.map (runShare P A N)).sum + (os.map pathShare).sum ≤
      (os.map fun o => o.runs P A N * o.cells P A N false).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    have fits : pathShare o ≤ o.cells P A N false := by
      have h := Nat.mul_le_mul_right o.F (show appParts o.e o.W.ops.length ≤
        16 + o.W.ops.length by have := appParts_le o.e o.W.ops.length; omega)
      rw [Nat.mul_comm] at h
      unfold pathShare Occ.cells
      omega
    have paid : runShare P A N o + pathShare o ≤ o.runs P A N * o.cells P A N false := by
      apply LE.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left (pathShare o)
        (show 0 < o.runs P A N by unfold Occ.runs; omega)) _)
      rw [runShare,← Nat.mul_add,Nat.sub_add_cancel fits]
    simp only [List.map_cons,List.sum_cons]
    omega

/-- At every frame, the two variable lengths use the totals memo at the
lifted frame. The extra unit in each is the planner's per-frame allowance. -/
noncomputable def frameCells (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (Mt : Memo)
    (o : Occ) (Φ : Frame) : Nat :=
  let extra := rd1 P o.e * (operandLength Mt o.e Φ + 1)
  Λ P A N true o.C o.e o.a * (s0 o.W o.e + 4 * (rc P A N true o.C o.e o.a + extra) +
    4 * (lenOf (Mt ⟨Φ,o.e⟩) + 1)) +
    3 * (5 + o.W.ops.length) * (rd0 P A N true o.C o.e o.a + extra) +
    (16 + o.W.ops.length - appParts o.e o.W.ops.length) + cKey P (o.kidW P A N) o.e

/-- A frame with a zero binder also has the abstract search and read terms. -/
noncomputable def abstractCells (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  Λ P A N false o.W o.e o.a * (s0 o.W o.e + 4 * o.rcW P A N + 4 * len o.a) +
    3 * (5 + o.W.ops.length) * o.rdW P A N

noncomputable def siteCells (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (Mt : Memo)
    (o : Occ) (original lifted : Frame) : Nat :=
  frameCells P A N Mt o lifted + if Concrete original then 0 else abstractCells P A N o

theorem frameCells_sum (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (Mt : Memo)
    (o : Occ) (S : Finset Frame) (frames : S.card ≤ o.F)
    (marked : (S.filter HasFirst).card ≤ o.sa)
    (result : ∑ Φ ∈ S, lenOf (Mt ⟨Φ,o.e⟩) ≤ o.a.total)
    (operand : ∑ Φ ∈ S, operandLength Mt o.e Φ ≤ o.al.total) :
    (S.toList.map fun Φ => frameCells P A N Mt o Φ +
      if HasFirst Φ then abstractCells P A N o else 0).sum ≤ o.cells P A N false - pathShare o := by
  apply Nat.le_sub_of_add_le
  have key : o.F * cKey P (o.kidW P A N) o.e = o.keyFrames P A N := by
    cases h : o.e <;> simp [cKey,Occ.keyFrames,h]
  have mark : (∑ Φ ∈ S, if HasFirst Φ then abstractCells P A N o else 0) =
      (S.filter HasFirst).card * abstractCells P A N o := by simp [← Finset.sum_filter]
  rw [← List.sum_toFinset _ S.nodup_toList,S.toList_toFinset,Finset.sum_add_distrib,mark]
  unfold frameCells pathShare
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Occ.cells,← key,Occ.rcC,Occ.rdC,Occ.L,Occ.R]
  simp only [Bool.false_eq_true,↓reduceIte]
  apply LE.le.trans _ (le_of_eq (show
    Λ P A N true o.C o.e o.a * (o.F * s0 o.W o.e +
      4 * (o.F * rc P A N true o.C o.e o.a + rd1 P o.e * (o.al.total + o.F)) +
      4 * (o.a.total + o.F)) +
      3 * (5 + o.W.ops.length) * (o.F * rd0 P A N true o.C o.e o.a +
        rd1 P o.e * (o.al.total + o.F)) +
      o.F * (16 + o.W.ops.length - appParts o.e o.W.ops.length) + o.F * cKey P (o.kidW P A N) o.e +
      o.sa * abstractCells P A N o + o.F * appParts o.e o.W.ops.length = _ by
      unfold abstractCells
      have add := Nat.sub_add_cancel (show appParts o.e o.W.ops.length ≤ 16 + o.W.ops.length by
        have := appParts_le o.e o.W.ops.length
        omega)
      rw [← add]
      rw [Nat.add_sub_cancel]
      ring))
  gcongr

/-- A family contributes at most one original place at each lifted frame.
Only an original zero needs the marked-frame term. Multiplying both sides
by the family count avoids rounding the per-site share of Cm. -/
theorem ordinary_family_le {c : Ctx} [ReadPolicy c.prog] {A : Annotations} {L : Limits}
    (hS : Setup c A L) (w : World) (M Mt : Memo) (I : Nat → Finset Instance)
    (lf : Place → Place) (s : Finset Place) (families : Nat) (Dr : Place → Nat)
    (inj : Set.InjOn lf (↑s : Set Place))
    (cover : ∀ p ∈ s, lf p ∈ BoundProof.rootPlaces c.prog A L.rows M I)
    (tot : ∀ d D, c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes M (I d) (c.prog.framesOf A L.rows d) ro,
        ∑ Φ ∈ n.2.2.2.2, lenOf (Mt ⟨Φ,n.1⟩) ≤ n.2.2.2.1.total)
    (sites : ∀ d D, c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (c.prog.framesOf A L.rows d) ro).zip
        (rootOccs c.prog A L.rows d ro),
        x.1.2.2.2.2.card ≤ x.2.F ∧ (x.1.2.2.2.2.filter HasFirst).card ≤ x.2.sa ∧
        ∀ Φ ∈ x.1.2.2.2.2, ∀ p ∈ s, lf p = ⟨Φ,x.1.1⟩ →
          (¬ Concrete p.frame → HasFirst Φ) ∧ retryMult w p ≤ x.2.runs c.prog A L.rows ∧
          families * Dr p ≤ Cm * siteCells c.prog A L.rows Mt x.2 p.frame Φ) :
    families * (∑ p ∈ s, retryMult w p * Dr p) ≤
      Cm * ((occs c.prog A L.rows).map (runShare c.prog A L.rows)).sum := by
  let P := c.prog
  let N := L.rows
  rw [Finset.mul_sum,← List.sum_map_mul_left]
  apply sum_le_occsF lf P A N M I
  · exact fun p h miss => (miss (cover p h)).elim
  intro d D hd ro hr x node
  obtain ⟨frames,marked,each⟩ := sites d D hd ro hr x node
  obtain ⟨form,_,ann⟩ := rootNodes_zip_nodeOcc P A N M (I d) d ro x node
  have hn := (List.of_mem_zip node).1
  have result := tot d D hd ro hr x.1 hn
  have operand := operand_total hS hd hr (tot d D hd ro hr) hn
  rw [form,ann] at operand result
  have paid := frameCells_sum P A N Mt x.2 _ frames marked result operand
  unfold runShare
  apply LE.le.trans _ (Nat.mul_le_mul_left Cm (Nat.mul_le_mul_left _ paid))
  rw [← List.sum_map_mul_left,← List.sum_map_mul_left]
  apply node_sum_le_of_frame inj
  intro Φ mem p inside lift
  obtain ⟨first,runs,charge⟩ := each Φ mem p inside lift
  have fee := (show siteCells P A N Mt x.2 p.frame Φ ≤ frameCells P A N Mt x.2 Φ +
      if HasFirst Φ then abstractCells P A N x.2 else 0 by
    unfold siteCells
    by_cases h : Concrete p.frame
    · simp [h]
    · simp [h,first h])
  apply LE.le.trans (le_of_eq (show families * (retryMult w p * Dr p) =
    retryMult w p * (families * Dr p) by ac_rfl))
  exact (Nat.mul_le_mul runs (charge.trans (Nat.mul_le_mul_left Cm fee))).trans_eq (by ac_rfl)

end Lemma.Link.QueryTop
