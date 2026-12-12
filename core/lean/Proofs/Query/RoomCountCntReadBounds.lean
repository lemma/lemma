module
public import Proofs.Query.RoomCountCntReads
public import Proofs.Query.RoomLedgerMatCanon

/-! Read counts for the finished records of a query. The indices of a Rust record and the reads
of its Lean record have the same length. Materializing a record also preserves that length. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.OutcomeChain
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-- The maker of a counted instance identifies the application of each of its arguments. -/
theorem argApp_of_madeL {i : Instance} (h : MadeL w A i) : ArgApp w A i := by
  intro l x Ψ hx
  cases h with
  | root => simp [argument_nil] at hx
  | row => simp [argument_nil] at hx
  | @app Φ f n args hg _ _ =>
    obtain ⟨x', hmem, he⟩ := argument_of_map hx
    cases he
    exact ⟨n, args, hmem, hg⟩

/-- The counted query frames satisfy the site check, including the origin of arguments. -/
theorem legitA_of_cw {Φ : Frame} (h : HoldF (CW w A) Φ) : HoldF (LegitA w A) Φ :=
  ReachHold.monoF (C := CW w A) (C' := LegitA w A)
    (fun _ hi => argApp_of_madeL hi.1) (fun _ _ _ _ hb => hb.2.1) h

/-- A good place in a legit frame is a site when it is a program expression. -/
theorem site_of_good {Φ : Frame} {e : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hl : HoldF (LegitA w A) Φ) (hs : ¬ e.IsSizeOf) : ∃ os a, Site w A Φ os e a := by
  obtain ⟨⟨r, l, ht⟩, hF⟩ := hg.inv
  obtain ⟨d, Γ, ns, os, a, hd, hocc, hty, -, -⟩ :=
    tiedW_inv (fun m u h => hs (by change e = .sizeOf m u at h; rw [h]; trivial)) ht
  exact ⟨os, a, ⟨⟨Γ, ns, hd ▸ hocc, hty⟩, hF, hl⟩⟩

variable {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key}
  {rec : Place → ARec → Prop}

/-- At every table place of `query` that has a program expression, the run invariants give a site. -/
theorem query_site (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {Φ : Frame} {x : Expr}
    (hπ : Ids .query (c.widening A L) ch e.place rec ⟨Φ, x⟩) (hs : ¬ x.IsSizeOf) :
    ∃ os a, Site (c.widening A L) A Φ os x a := by
  obtain ⟨hg, hcw⟩ := ids_cw_widening hS hT he hch hrep hπ
  exact site_of_good hg (legitA_of_cw hcw) hs

end Lemma.Link.RoomCount.CntS

namespace Lemma.Link.QueryWorld
open Classical

open Aeneas Aeneas.Std
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {nodes : List ir.program.Node} {w : World} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {wid : Bool}

/-- A record's read list uses each place once, and its length is the number of Rust read indices. -/
theorem recordRep_reads_length {r : eval.query.table.Record} {a : ARec}
    (hnd : ps.Nodup) (hr : RecordRep nodes heap ps r a) :
    a.reads.Nodup ∧ r.reads.items.val.length = a.reads.length := by
  obtain ⟨rs, hids, hps⟩ := hr.2.2.2.1
  refine ⟨forall₂_places_nodup hnd hids.2.1 hps, ?_⟩
  simpa only [List.length_map] using (congrArg List.length hids.1).trans hps.length_eq

/-- A structural count of a place's reads bounds the number of entries of its finished record. -/
theorem finRec_reads_le (hW : WorldRep nodes heap W w wid ps T) {τ : Place} {a : ARec}
    (ha : FinRec nodes W heap ps τ a) {n : Nat} (hc : AtMost {ρ | MayReadOwn w τ ρ} n) :
    a.reads.length ≤ n := by
  obtain ⟨i, r, hi, hf, hr, hra⟩ := ha
  obtain ⟨a', hra', hrep⟩ := hW.finished i τ r hi hf hr
  classical
  cases recordRep_fun hra' hra
  obtain ⟨s, hs, hcard⟩ := hc
  have hnd := (recordRep_reads_length hW.table.2.1 hra).1
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card fun ρ hρ => hs ρ (hrep.readsOwn ρ (List.mem_toFinset.mp hρ))).trans hcard

/-- A decided record has the read count of its finished canonical record (`MatOf`). -/
theorem finRec_reads_of_matOf (hfi : FamInv nodes w W heap ps) (hnd : ps.Nodup)
    {i : Nat} {τ : Place} {c : Usize} (hi : ps[i]? = some τ) (hf : W.finished.val[i]? = some true)
    (hc : W.canon.val[i]? = some (some c)) (hne : c.val ≠ i) {a : ARec}
    (ha : FinRec nodes W heap ps τ a) :
    ∃ τc a0, FinRec nodes W heap ps τc a0 ∧ a.reads.length = a0.reads.length ∧
      ∃ (j : Nat) (cj : Usize), ps[j]? = some τc ∧ W.canon.val[j]? = some (some cj) ∧ cj.val = j := by
  obtain ⟨ss, τc, a0, -, -, ha0, rfl, hj⟩ := matCanon_of hfi hnd i τ c hi hf hc hne a ha
  exact ⟨τc, a0, ha0, (materialize_lengths ss a0).2, hj⟩


/-- The read count of every finished record is the count of a finished canonical record. -/
theorem finRec_canonical_read_count (hW : WorldRep nodes heap W w wid ps T)
    (hfi : FamInv nodes w W heap ps) {τ : Place} {a : ARec}
    (ha : FinRec nodes W heap ps τ a) :
    ∃ τc a0, FinRec nodes W heap ps τc a0 ∧ a.reads.length = a0.reads.length ∧
      ∃ (j : Nat) (cj : Usize), ps[j]? = some τc ∧ W.canon.val[j]? = some (some cj) ∧ cj.val = j := by
  obtain ⟨i, r, hi, hf, hr, hra⟩ := ha
  obtain ⟨c, hc⟩ := hW.finCanon i hf
  by_cases hci : c.val = i
  · exact ⟨τ, a, ⟨i, r, hi, hf, hr, hra⟩, rfl, i, c, hi, hc, hci⟩
  · exact finRec_reads_of_matOf hfi hW.table.2.1 hi hf hc hci ⟨i, r, hi, hf, hr, hra⟩

/-- A finished source, its reads and its families occupy at most one place plus the two counts. -/
theorem finRec_source_atMost (hW : WorldRep nodes heap W w wid ps T)
    {τ : Place} {m n : Nat}
    (hr : ∀ a, FinRec nodes W heap ps τ a → a.reads.length ≤ m)
    (hf : ∀ a, FinRec nodes W heap ps τ a → AtMost (FamS a) n) :
    AtMost {σ | σ = τ ∨ ∃ a, FinRec nodes W heap ps τ a ∧ σ ∈ a.reads ++ a.families}
      (1 + m + n) := by
  by_cases hex : ∃ a, FinRec nodes W heap ps τ a
  · obtain ⟨a, ha⟩ := hex
    have hc : AtMost {σ | σ ∈ a.reads} m :=
      ⟨a.reads.toFinset, fun σ hσ => List.mem_toFinset.mpr hσ,
        (List.toFinset_card_le _).trans (hr a ha)⟩
    refine (((AtMost.singleton τ).union hc).union (hf a ha)).mono (fun σ hσ => ?_) le_rfl
    rcases hσ with h | ⟨b, hb, hmem⟩
    · exact Or.inl (Or.inl h)
    · cases finRec_fun hW.table.2.1 hb ha
      rcases List.mem_append.mp hmem with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  · refine (AtMost.singleton τ).mono (fun σ hσ => ?_) (by omega)
    rcases hσ with h | ⟨a, ha, -⟩
    · exact h
    · exact (hex ⟨a, ha⟩).elim


/-- The family chain of a synthetic size has no first step. -/
theorem size_family_eq {Φ : Frame} {m u : Nat} {σ : Place}
    (hr : Relation.ReflTransGen (FamStep w) ⟨Φ, .sizeOf m u⟩ σ) : σ = ⟨Φ, .sizeOf m u⟩ := by
  rcases Relation.ReflTransGen.cases_head hr with he | ⟨ρ, hs, -⟩
  · exact he.symm
  · exact (famStep_none (Φ := Φ) (e := .sizeOf m u)
      (fun _ h => h) rfl (fun _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h) ρ hs).elim

/-- The family of a finished synthetic size can only be the size place itself. -/
theorem finRec_size_family {A : Annotations} {L : Limits}
    (H : Lemma.Ir.QueryDepthW.TS.Hyp w A L) (hW : WorldRep nodes heap W w wid ps T)
    (hfi : FamInv nodes w W heap ps) {Φ : Frame} {m u : Nat} {a : ARec}
    (hg : GoodP w A ⟨Φ, .sizeOf m u⟩) (ha : FinRec nodes W heap ps ⟨Φ, .sizeOf m u⟩ a)
    {σ : Place} (hσ : σ ∈ a.families) : σ = ⟨Φ, .sizeOf m u⟩ := by
  have hr := reachRec_finRec H hW hfi (matCanon_of hfi hW.table.2.1) _ hg a ha σ hσ
  exact size_family_eq hr

end Lemma.Link.QueryWorld
