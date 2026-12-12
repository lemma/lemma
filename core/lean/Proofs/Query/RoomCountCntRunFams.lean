module
public import Proofs.Query.RoomCountCntFamRec
public import Proofs.Query.RoomCountCntReach
public import Proofs.Query.RoomCountCntFamRen

/-! Layer 9 of the room (route B), CNT: **the families of the run's records are reached from their
places by `FamStep`s** (`reachRec_finRec`), so a record of the run at `π` has at most `fa` families
of a count of `π` (`CntOK.fams`, `finRec_fams_le`).

The Rust sets a record at two kinds of places (RD's `FamInv`, a field of the world ledger):
- at a canonical place (`canon[i] = Some(i)`) the record `compute` built, whose families are the
  place or families of the records of finished places it reaches by one `FamStep` (`FamOk`);
- at a decided place (`canon[i] = Some(c)`, `c ≠ i`) the record of a finished place `τc`,
  `materialize`d by swaps that take the place to `τc` (`MatOf`).

The induction is on the measure `μ` of the place (a `FamStep` from a good place goes down,
`famStep_ltH`). At a canonical place the families come by one step from places of lower `μ`. At a
decided place the record copies the record of `τc`, and `τc` must be at a canonical index for that
record to have its families by `FamOk`: that is `MatCanon` (named premise, RD's `MatOf` gains it).
The swaps keep `μ` and goodness (`μ_ren`, `goodP_ren`), so `τc` has the measure of the place, and
`FamStep` survives them (`materialize_reach`). -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Classical
open Aeneas Aeneas.Std
open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
  {wid : Bool}

/-! ## `FamStep` goes down `μ` in every world of the model -/

/-- **A place whose families `compute` adds to those of a good place is good and below it**, in
every world with the hypotheses of the model (`TS.Hyp`): the widening and the accepting world. -/
theorem famStep_ltH (H : TS.Hyp w A L) {τ ρ : Place} (hg : GoodP w A τ) (h : FamStep w τ ρ) :
    GoodP w A ρ ∧ μ w A ρ < μ w A τ := by
  have hR := Rank.ranked_world H
  cases h with
  | pass h _ => exact hR.read hg (Record.mayReadOwn_mayRead h)
  | far h =>
    cases h with
    | member hj hD hm =>
      have hpe := hR.project hg
      exact RKR.project_lt H hg hj (RKR.goodI_of (hR.out hpe.1 hj _ rfl)) hD hm
    | picked hx hl =>
      have hop := hR.operand hg (Or.inr (Or.inl hx))
      have he := hR.elem hop.1 hl
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
    | head hl hv =>
      have hop := hR.operand hg (Or.inr (Or.inl rfl))
      have he := hR.elem hop.1 (ElemFrom.list hl hv List.mem_cons_self)
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
    | tail hl hv hlt =>
      have hop := hR.operand hg (Or.inr (Or.inl rfl))
      have he := hR.elem hop.1 (ElemFrom.list hl hv (List.mem_of_getLast? hlt))
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
    | found hl hv hk =>
      have hop := hR.operand hg (Or.inr (Or.inl rfl))
      have he := hR.elem hop.1 (ElemFrom.list hl hv (List.mem_of_getElem? hk))
      exact ⟨he.1, lt_of_le_of_lt he.2 hop.2⟩
  | fallback _ hr => exact RKP.fallback_lt H hg (Family.fallback_not_leaf hr)

/-! ## The swaps keep goodness and `μ` -/

/-- **The canonical place of a good place, by its swaps, is good and has its measure.** -/
theorem canonOf_good : ∀ (ss : List (Key × Key)) (π : Place), SwapsOk w ss π → GoodP w A π →
    GoodP w A (canonOf ss π) ∧ μ w A (canonOf ss π) = μ w A π
  | [], _, _, hg => ⟨hg, rfl⟩
  | s :: ss, π, ⟨_, hW, hπ, hs⟩, hg => by
    have hg' := goodP_ren hW.laws hW.rows hg hπ
    obtain ⟨h1, h2⟩ := canonOf_good ss _ hs hg'
    exact ⟨h1, h2.trans (μ_ren hW.laws hW.rows hπ)⟩

/-! ## `MatCanon` -/

/-- **`MatOf` with the record copied from a canonical index** (`MatCanon`): swaps that take `τ` to
a finished place `τc` whose id is its own canonical place, and the record of `τc` undone on them. -/
def MatOfC (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (τ : Place) (a : ARec) : Prop :=
  ∃ (ks : List (Key × Key)) (τc : Place) (a0 : ARec), SwapsOk w ks τ ∧ canonOf ks τ = τc ∧
    FinRec nodes W heap ps τc a0 ∧ a = Ren.materialize ks a0 ∧
    ∃ (j : Nat) (cj : Usize), ps[j]? = some τc ∧ W.canon.val[j]? = some (some cj) ∧ cj.val = j

/-- **Named premise for RD (`MatOf` gains it)**: the record of every finished decided place
(`canon[i] = Some(c)`, `c ≠ i`) is `materialize`d from the record of a finished place at a
canonical index (world.rs `materialize` copies the record of `canon[id]`, which `canonicalize`
decided as its own canonical place). -/
def MatCanon (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Prop :=
  ∀ (i : Nat) (τ : Place) (c : Usize), ps[i]? = some τ → W.finished.val[i]? = some true →
    W.canon.val[i]? = some (some c) → c.val ≠ i → ∀ a, FinRec nodes W heap ps τ a →
      MatOfC nodes w W heap ps τ a

/-! ## The run's records -/

/-- **The families of every record of the run at a good place are reached from the place by
`FamStep`s**: by induction on `μ`; a canonical place by `FamOk`, a decided place by `MatCanon` and
the swaps (`materialize_reach`), its canonical place having its measure (`canonOf_good`). -/
theorem reachRec_finRec (H : TS.Hyp w A L) (hW : WorldRep nodes heap W w wid ps T)
    (hfi : FamInv nodes w W heap ps) (hmc : MatCanon nodes w W heap ps) :
    ∀ τ, GoodP w A τ → ∀ a, FinRec nodes W heap ps τ a → ReachRec w τ a := by
  have hnd : ps.Nodup := hW.table.2.1
  intro τ
  induction τ using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ τ ih =>
    -- The canonical case, at every place of the measure of `τ`.
    have hcan : ∀ τ', μ w A τ' = μ w A τ → GoodP w A τ' →
        (∃ (j : Nat) (cj : Usize), ps[j]? = some τ' ∧ W.canon.val[j]? = some (some cj) ∧
          cj.val = j) → ∀ a, FinRec nodes W heap ps τ' a → ReachRec w τ' a := by
      intro τ' hμ hg' ⟨j, cj, hj, hcj, hcje⟩ a ha
      obtain ⟨j', r, hj', hfj, hrj, hra⟩ := ha
      have e : j = j' :=
        (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1 hnd).mp (hj.trans hj'.symm)
      subst e
      obtain ⟨a', ha', hcl⟩ := hfi j τ' hj hfj
      have e : a = a' := finRec_fun hnd ⟨j, r, hj, hfj, hrj, hra⟩ ha'
      subst e
      have hok := ((hcl cj hcj).1 hcje).1
      intro σ hσ
      rcases hok σ hσ with rfl | ⟨ρ, b, hst, hb, hσb⟩
      · exact .refl
      · obtain ⟨hgρ, hlt⟩ := famStep_ltH H hg' hst
        rw [hμ] at hlt
        exact Relation.ReflTransGen.head hst (ih ρ hlt hgρ b hb σ hσb)
    intro hg a ha
    obtain ⟨i, r, hi, hf, hr, hra⟩ := ha
    obtain ⟨c, hc⟩ := hW.finCanon i hf
    by_cases hci : c.val = i
    · exact hcan τ rfl hg ⟨i, c, hi, hc, hci⟩ a ⟨i, r, hi, hf, hr, hra⟩
    · obtain ⟨ks, τc, a0, hok, hco, ha0, rfl, hjc⟩ :=
        hmc i τ c hi hf hc hci a ⟨i, r, hi, hf, hr, hra⟩
      obtain ⟨hgc, hμc⟩ := canonOf_good ks τ hok hg
      rw [hco] at hgc hμc
      have h0 := hcan τc hμc hgc hjc a0 ha0
      exact materialize_reach ks τ hok (by rw [hco]; exact h0)

/-- **A record of the run at a good place has at most `fa` families** of a count of the place. -/
theorem finRec_fams_le (H : TS.Hyp w A L) (hW : WorldRep nodes heap W w wid ps T)
    (hfi : FamInv nodes w W heap ps) (hmc : MatCanon nodes w W heap ps) {τ : Place}
    (hg : GoodP w A τ) {a : ARec} (ha : FinRec nodes W heap ps τ a) {k : Room.Cnt}
    (hk : CntOK w τ k) : AtMost (FamS a) k.fa :=
  hk.fams (reachRec_finRec H hW hfi hmc τ hg a ha)

end Lemma.Link.QueryWorld
