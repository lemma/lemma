module
public import Proofs.Query.RoomLedgerEntryUniv
public import Proofs.Query.RoomCountWithin
public import Proofs.Query.RoomCountRun
public import Proofs.Query.RoomCountRenGlob

/-! The canonical results at one widening run table fit the planner's place bound. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FrameHold
  Lemma.Ir.BoundProof Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger

/-- The representatives of the current table count every visit whose origin was
preserved by the closure, including origins inherited through table extension. -/
theorem visitOrigin_card {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (run : QRun c A L e T) (s : Finset Place)
    (origins : ∀ π ∈ s, ∃ ρ, Lemma.Link.QueryClose.VisitOrigin (c.widening A L) e.place T ρ π) :
    s.card ≤ Dc c.prog A L.rows := by
  let w := c.widening A L
  have facts := run_query hS hT he run
  obtain ⟨places, contains, bound⟩ := canon_widening_exact hS hT he facts.2.1
    (rec := ARec.Rep w) (fun _ _ h => h)
  apply (Finset.card_le_card (t := places) ?_).trans bound
  intro π mem
  obtain ⟨ρ, origin⟩ := origins π mem
  obtain ⟨ens, can⟩ := visitOrigin_ens_canon (env_widening hS) facts.1
    (answer_good_widening hS _ hT e he) (entry_region_widening hS hT he) origin
  exact contains π ⟨ids_of_canon ens can,
    (facts.2.2.2.2.2.1 ρ π origin.asked_done.1 origin.asked_done.2).2⟩

/-- The counting universe supplies good frames for all stack places. The finished
renaming at the current table supplies the representative for each zero row. -/
theorem asked_done_card {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {U : Univ} (hu : EntryPlaces .query (c.widening A L) A L.rows e.place U)
    {T : List Key} (run : QRun c A L e T)
    (covered : ∀ π, OnStack (c.widening A L) (QAsk c A L e) T π → π ∈ U.places)
    (s : Finset Place) (hs : ∀ π ∈ s, ∃ ρ, QAsk c A L e T ρ ∧ Done (c.widening A L) T ρ π) :
    s.card ≤ Dc c.prog A L.rows := by
  classical
  let w := c.widening A L
  have E := env_widening hS
  have world := chWorld_widening hS
  obtain ⟨ch, rec, counts, choice, rep, places⟩ := hu
  have ids (π : Place) (mem : π ∈ s) : Ids .query w ch e.place rec π := by
    have inU := covered π (.inr (hs π mem))
    rw [places] at inU
    exact (mem_placesE _).mp inU
  have good := fun π mem => ids_cw_widening hS hT he choice rep (ids π mem)
  have frames := fun π mem => (good π mem).2
  obtain ⟨table, first, -, -, -, canon, -⟩ := run_query hS hT he run
  have rows (d : Nat) := rowsS_card (w := w) hS rfl first frames d
  have rowBound (d : Nat) : (rowsS w A s d).card ≤
      if c.prog.RequestRows A d then 2 * L.rows else 0 := by
    apply rows d
    intro j hj q l path
    obtain ⟨⟨π, mem, anc⟩, -⟩ := mem_instS.mp (Finset.mem_filter.mp hj).1
    obtain ⟨suffix, p, noLabel⟩ := ancL_prefix _ _ rfl j anc
    obtain ⟨pre, ha, hd⟩ := hs π mem
    have fixed := row0_fixed first (canon _ _ ha hd).2 (p.trans (by rw [path])) noLabel
    obtain ⟨q', l', k, eq, -, zero | ⟨n, -, pos, -⟩⟩ := rowsS_cases frames hj
    all_goals
      rw [eq] at path
      obtain ⟨-, parts⟩ := List.append_inj' path rfl
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at parts
    · obtain ⟨rfl, root, -⟩ := zero
      change q' ++ [.label l', .position 0] = q ++ [.label l, .position 0] at path
      rw [path] at root
      have prePath : (q ++ [.label l, .position 0]) <+: Place.path π := by
        change _ <+: π.frame.instance.path
        rw [p, eq]
        exact path ▸ List.prefix_append _ _
      obtain ⟨atRoot, takeEq⟩ := rootAt_of_prefix root prePath
      obtain ⟨dd, root', reached⟩ :=
        (reachF (ids_reachL hS hT he choice rep (ids π mem))).instance'.holds.2.2 _ atRoot
      rw [takeEq] at root' reached
      cases isRoot_unique E root root'
      simpa only [eq, Instance.path, path] using And.intro fixed reached
    · omega
  obtain ⟨inst, nodes⟩ := instS_count world hS frames rowBound
    (within_world world E.hyp (instS w A s) (instS_defn s)
      (instS_instTyW fun π mem => (good π mem).1))
  have inj := ids_liftP_injOn (k := .query) E choice (changes_widening hS)
    (fun σ a hg hf (ha : rec σ a) => rep_hold worldCheck_legit E.ranked hg hf (rep σ a ha))
    (answer_good_widening hS _ hT e he) (entry_legit_widening hS hT he)
  obtain ⟨cover, inCover, card⟩ := finLe_bound c.prog A L.rows (gMemo w A) (instS w A s)
    (↑s : Set Place) (inj.mono (fun π mem => ids π mem)) inst nodes (by
      intro π mem
      have legit := legit_of_lp (lp_of_cw (frames π mem))
      exact lift_cover_g hS.planned.haccepted.hshaped world L.rows _ (good π mem).1 legit
        (zeroCh_of_legit (changes_widening hS) (goodP_frame (good π mem).1) legit)
        (pin_of_lp (lp_of_cw (frames π mem))) (instS_self mem))
  have bound := (Finset.card_le_card (show s ⊆ cover from fun π mem => inCover π mem)).trans card
  unfold Dc Cm
  omega

end Lemma.Link.QueryTop
