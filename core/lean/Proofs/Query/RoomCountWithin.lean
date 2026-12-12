module
public import Proofs.Query.RoomCountRep0
public import Proofs.BoundAssemble1
public import Proofs.QueryWorldTSParts
public import Proofs.Steps.RigidStep

/-! Layer 9 of the room (route B), G14 for `query`, lc-run-12's gap 2 (`hwithin`): **type soundness at
the lifted nodes**: the value that `tMemo` holds at a place of a node of the bound over `gMemo` has
at most as many elements as the evidence of the node says.

The world analog of `BoundAssemble1` (`kids_inv`, `occS_inv`, `rootNode_inv`, `within_answer`):

- `FramesTyW`: every preimage of a frame of a node (a frame of `LiftSrc` whose lift it is, good) is
  well typed in the world (`FrameTyW`) for the scope of the occurrence of the node.
- The frames of a root: an instance of `I` with no binders, typed when the instance is
  (`InstTyW`, `frameW_of`); a preimage of a frame with no binders is that frame.
- The frames of a body over `gMemo`: a preimage of `Φ'.extend e t (j + 1)` is a preimage of `Φ'`
  (`liftF_inj`, the tails of `Legit`, `ZeroCh`, `GoodF`) extended by a legit binder: at the position
  `0` the list itself (`frameW_extend_zero`, the list typed at its occurrence), at `j' + 1` an
  element of a value of a list that does not change, good since `gMemo` holds it, so typed
  (`pinned_typed`, `valTyW_elems`, `frameW_extend_pos`).
- `within_world`: the value of `tMemo` is that of a good place with no `present` source at a
  preimage (`tMemo_cases`), typed by `pinned_typed` within the length of the node.
- The instances of `instS` are typed: the instance of a frame of a good place is (`TiedW`), so is the
  instance of the frame of a maker (`AppMadeL` has a good place), and a row has no arguments.

With `rowsS_rep0` (`RoomCountRep0`), `canon_widening` holds with only the exact records (`hrep`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Typed preimages -/

/-- **Every preimage of a frame of `S` is typed for the scope `Γ` with the lengths `ns`.** -/
def FramesTyW (w : World) (A : Annotations) (S : Finset Frame) (Γ : Scope) (ns : List Nat) : Prop :=
  ∀ Φ' ∈ S, ∀ Ψ, LiftSrc w Ψ → liftF Ψ = Φ' → GoodF w A Ψ → FrameTyW w.ctx.prog A Ψ Γ ns

/-- What a node of the bound over `gMemo` has in the world: an occurrence, typed, with evidence of
its shape, whose frames have typed preimages. -/
def NodeInvW (w : World) (A : Annotations) (d : Nat)
    (ν : Expr × Nat × Bool × Ann × Finset Frame) : Prop :=
  ∃ (Γ : Scope) (ns : List Nat), Occ w.ctx.prog A d Γ ns ν.1 ν.2.2.2.1 ∧
    (∃ T, Typed w.ctx.prog Γ ν.1 T) ∧ Ann.Fits ν.2.2.2.1 ν.1 ∧ FramesTyW w A ν.2.2.2.2 Γ ns

theorem goodF_tail {i : Instance} {ow : Option Nat} {x : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} (h : GoodF w A (.mk i (x :: bs) ow)) :
    GoodF w A (.mk i bs ow) := by
  cases h with
  | mk hi hb =>
    refine GoodF.mk hi fun k t j op hk => ?_
    have h' := hb (k + 1) t j op (by simpa using hk)
    cases h' with
    | zero hb' hg => exact GoodB.zero hb' hg
    | pos hb' hj ht => exact GoodB.pos hb' hj ht

/-- **The preimage of a frame of a body over `gMemo` is typed**: a preimage of the frame it extends,
extended by a legit binder. -/
theorem body_framesTyW (W : ChWorld w A L) (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat}
    {e l bd : Expr} {a al ab : Ann} (ho : Occ w.ctx.prog A d Γ ns e a)
    (hb : e.bodyOp? = some (l, bd)) (hap : a.parts = [al, ab]) {E0 : Elem}
    (hl : Typed w.ctx.prog Γ l (.list E0)) {S : Finset Frame} (hS' : FramesTyW w A S Γ ns) :
    FramesTyW w A (bodyFrames (gMemo w A) e l S) (Γ.push (.elem E0)) (0 :: ns) := by
  intro Φ'' hΦ'' Ψ hL hlift hg
  unfold bodyFrames at hΦ''
  obtain ⟨Φ', hΦ'S, hΦ''⟩ := Finset.mem_biUnion.mp hΦ''
  have hgm : gMemo w A ⟨Φ', l⟩ ≠ none := by
    intro h
    rw [h] at hΦ''
    simp at hΦ''
  obtain ⟨j, t, rfl⟩ : ∃ j t, Φ'' = Φ'.extend e t (j + 1) := by
    cases hM : gMemo w A ⟨Φ', l⟩ with
    | none => exact absurd hM hgm
    | some o =>
      rw [hM] at hΦ''
      cases o with
      | violation => simp at hΦ''
      | val v =>
        simp only at hΦ''
        cases hva : v.asList? with
        | none => rw [hva] at hΦ''; simp at hΦ''
        | some ts =>
          rw [hva] at hΦ''
          simp only [List.mem_toFinset] at hΦ''
          obtain ⟨i, -, rfl⟩ := List.mem_mapIdx.mp hΦ''
          exact ⟨i, _, rfl⟩
  have hpre : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = Φ' ∧ GoodP w A ⟨Φ, l⟩ := by
    by_cases hs : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = Φ'
    · obtain ⟨Φ, hΦ, rfl⟩ := hs
      refine ⟨Φ, hΦ, rfl, ?_⟩
      by_contra hng
      apply hgm
      rw [gMemo_eq hΦ, ite_eq_right_of_eq_false _ _ (eq_false hng)]
    · exact absurd (gMemo_none (π := ⟨Φ', l⟩) hs) hgm
  obtain ⟨Φ, hΦL, rfl, hgl⟩ := hpre
  obtain ⟨i, bs, ow⟩ := Ψ
  obtain ⟨i', bs', ow'⟩ := Φ
  cases bs with
  | nil => simp [liftF, Frame.extend] at hlift
  | cons b0 bs =>
    obtain ⟨⟨t0, k0⟩, op0⟩ := b0
    simp only [liftF, Frame.extend, Frame.instance, Frame.bound, Frame.owner, List.map_cons, liftB,
      Frame.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hlift
    obtain ⟨rfl, ⟨⟨⟨rfl, hk⟩, rfl⟩, hbs⟩, rfl⟩ := hlift
    have hL0 : LiftSrc w (.mk i bs ow) := ⟨holdF_tail hL.1, zeroCh_tail hL.2⟩
    have h0 : Frame.mk i bs ow = .mk i bs' ow :=
      liftF_inj hL0.1 hΦL.1 hL0.2 hΦL.2 (by simp only [liftF, hbs])
    have hbb : bs = bs' := (Frame.mk.inj h0).2.1
    subst hbb
    have hΨ0 : FrameTyW w.ctx.prog A (.mk i bs ow) Γ ns :=
      hS' _ hΦ'S _ hL0 rfl (goodF_tail hg)
    have hol : Occ w.ctx.prog A d Γ ns l al := Occ.operand ho hb hap
    have hw0 : (Ty.list E0).WF w.ctx.prog Γ.definition :=
      typed_wf H (π := ⟨Frame.mk i bs ow, l⟩) ⟨hol, hΨ0⟩ hl
    have hw : (Ty.elem E0).WF w.ctx.prog Γ.definition := hw0
    obtain ⟨l', b', hb', hcase⟩ := holdF_head hL.1
    simp only at hb'
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨j', rfl, hnc, v, ts, hmo, hv, ht⟩
    · exact frameW_extend_zero (Φ := Frame.mk i bs ow) (op := _) 0 hΨ0
        (ThunkTyW.pending hΨ0 hol hl (fun _ => occ_longest H.setup hol)
          ⟨Ty.Sub.refl _, fun _ => rfl⟩) hw
    · have hnp : ¬ MayBePresent w ⟨.mk i bs ow, l⟩ := fun hm => hnc (W.fix _ hgl hm)
      have hval := pinned_typed H _ hgl v hmo hnp d Γ ns al ⟨hol, hΨ0⟩ _ hl
      have hel := (valTyW_elems hval hv).2 _ (List.mem_of_getElem? ht)
      exact frameW_extend_pos (Φ := Frame.mk i bs ow) (op := _) hΨ0 hel hw (Nat.succ_ne_zero _)

/-- **The parts of a node over `gMemo` are nodes with typed preimages** (`kids_inv` in the world). -/
theorem kids_invW (W : ChWorld w A L) (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} {S : Finset Frame} {F : Nat} {b : Bool}
    (ho : Occ w.ctx.prog A d Γ ns e a) (hT : ∃ T, Typed w.ctx.prog Γ e T) (hF : Ann.Fits a e)
    (hS' : FramesTyW w A S Γ ns) :
    ∀ k ∈ Expr.kids (gMemo w A) S F b a e, ∃ (Γ' : Scope) (ns' : List Nat),
      Occ w.ctx.prog A d Γ' ns' k.1 k.2.1 ∧ (∃ T, Typed w.ctx.prog Γ' k.1 T) ∧
        Ann.Fits k.2.1 k.1 ∧ FramesTyW w A k.2.2.2.2 Γ' ns' := by
  obtain ⟨T, hT⟩ := hT
  intro k hk
  rcases hb : e.bodyOp? with _ | ⟨l, bd⟩
  · unfold Expr.kids at hk
    rw [hb] at hk
    simp only at hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have hpe : p.1 ∈ e.parts := (List.of_mem_zip hp).1
    have hfit : Ann.Fits p.2 p.1 := by
      cases hF with
      | node hl h =>
        have := h (p.2, p.1) (by rw [← List.zip_swap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact this
    by_cases hg : e.IsGiven
    · obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = Expr.given l fb := by
        cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hg (by simp [Expr.IsGiven])
      have hpe' : p.1 ∈ fb.toList := by simpa [Expr.parts] using hpe
      obtain ⟨T', hT'⟩ := typed_given hT hpe'
      exact ⟨Γ, ns, Occ.fallback ho (by simpa [Expr.parts] using hp), ⟨T', hT'⟩, hfit, hS'⟩
    · obtain ⟨T', hT'⟩ := typed_part hT hb hg hpe
      exact ⟨Γ, ns, Occ.part ho hp hb hg, ⟨T', hT'⟩, hfit, hS'⟩
  · obtain ⟨al, ab, hap, hkids⟩ := kids_body (M := gMemo w A) (S := S) (F := F) (b := b) hb hF
    rw [hkids] at hk
    obtain ⟨T1, -, hP⟩ := Typed.principal hT
    obtain ⟨E0, T0, hl, hbd⟩ := bodyOp_typed hP hb
    have hp := Expr.parts_of_bodyOp hb
    have hfl : Ann.Fits al l ∧ Ann.Fits ab bd := by
      cases hF with
      | node hl' h =>
        rw [hp, hap] at h
        exact ⟨h (al, l) (by simp), h (ab, bd) (by simp)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨Γ, ns, Occ.operand ho hb hap, ⟨_, hl⟩, hfl.1, hS'⟩
    · exact ⟨Γ.push (.elem E0), 0 :: ns, Occ.body ho hb hap hl hbd, ⟨_, hbd⟩, hfl.2,
        body_framesTyW W H ho hb hap hl hS'⟩

/-- **Every node of an occurrence over `gMemo` has typed preimages** (`occS_inv` in the world). -/
theorem occS_invW (W : ChWorld w A L) (H : Hyp w A L) {d : Nat} :
    ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) (Γ : Scope)
      (ns : List Nat), Occ w.ctx.prog A d Γ ns e a → (∃ T, Typed w.ctx.prog Γ e T) →
      Ann.Fits a e → FramesTyW w A S Γ ns →
      ∀ ν ∈ Expr.occS (gMemo w A) k S F b a e, NodeInvW w A d ν
  | 0, S, F, b, a, e, Γ, ns, ho, hT, hF, hS', ν, hν => by simp [Expr.occS] at hν
  | k + 1, S, F, b, a, e, Γ, ns, ho, hT, hF, hS', ν, hν => by
    rw [Expr.occS] at hν
    rcases List.mem_cons.mp hν with rfl | hν
    · exact ⟨Γ, ns, ho, hT, hF, hS'⟩
    · obtain ⟨k0, hk0, hν⟩ := List.mem_flatMap.mp hν
      obtain ⟨Γ', ns', ho', hT', hF', hS''⟩ := kids_invW W H ho hT hF hS' k0 hk0
      exact occS_invW W H k _ _ _ _ _ Γ' ns' ho' hT' hF' hS'' ν hν

/-- **The nodes of a root over `gMemo` and instances `I` that are typed have typed preimages**
(`rootNode_inv` in the world). -/
theorem rootNode_invW (W : ChWorld w A L) (H : Hyp w A L) {I : Finset Instance} {d : Nat}
    (hdefn : ∀ i ∈ I, i.definition = d) (hit : ∀ i ∈ I, InstTyW w.ctx.prog A i) {D : Definition}
    (hD : w.ctx.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d) (F0 : Nat) :
    ∀ ν ∈ rootNodes (gMemo w A) I F0 ro, NodeInvW w A d ν := by
  have hS := H.setup
  have hfit : Ann.Fits ro.2.2 ro.2.1 :=
    hS.planned.haccepted.hshaped d D hD ro.2 (List.mem_map_of_mem hro)
  have hfr : FramesTyW w A (rootFrames I ro.1) ⟨d, []⟩ [] := by
    intro Φ' hΦ' Ψ _ hlift _
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hΦ'
    obtain ⟨i0, bs, ow⟩ := Ψ
    simp only [liftF, Frame.mk.injEq, List.map_eq_nil_iff] at hlift
    obtain ⟨rfl, rfl, rfl⟩ := hlift
    have h1 := frameW_of (hit i0 hi) ro.1
    rw [hdefn i0 hi] at h1
    exact h1
  rcases mem_rootsOf.mp hro with ⟨m, hm, rfl⟩ | ⟨t, ht, r, hr, rfl⟩
  · exact occS_invW W H _ _ _ _ _ _ ⟨d, []⟩ [] (Occ.member hD hm)
      ⟨_, ((hS.planned.haccepted.htyped.2.2 _ D hD).2.1 m hm).2.2.2.1⟩ hfit hfr
  · exact occS_invW W H _ _ _ _ _ _ ⟨d, []⟩ [] (Occ.size hD ht hr)
      ⟨_, (((hS.planned.haccepted.htyped.2.2 _ D hD).2.2 t ht r hr).1)⟩ hfit hfr

theorem lenOf_valTyW {P : Program} {Φ : Frame} {v : Value} {T : Ty} {n : Nat}
    (h : ValTyW P A Φ v T n) : lenOf (some (.val v)) ≤ n := by
  cases h with
  | scalar h =>
    cases v <;> simp_all [lenOf, Value.asList?, Value.OfElem]
  | list hl _ => simpa [lenOf, Value.asList?] using hl
  | keyed hl _ _ _ _ => simpa [lenOf, Value.asList?] using hl
  | keyedList hl _ _ => simpa [lenOf, Value.asList?] using hl
  | inst _ _ => simp [lenOf, Value.asList?]
  | row _ _ _ => simp [lenOf, Value.asList?]

/-- **Type soundness at the lifted nodes** (`within` of `TotG`): for instances `I` of their
definitions that are typed, the value that `tMemo` holds at a place of a node of the bound over
`gMemo` has at most as many elements as the evidence of the node says. -/
theorem within_world (W : ChWorld w A L) (H : Hyp w A L) (I : Nat → Finset Instance)
    (hdefn : ∀ d, ∀ i ∈ I d, i.definition = d) (hit : ∀ d, ∀ i ∈ I d, InstTyW w.ctx.prog A i) :
    ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo w A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length := by
  intro d D hD ro hro n hn Φ hΦ
  obtain ⟨Γ, ns, hocc, ⟨T, hT⟩, -, hF⟩ :=
    rootNode_invW W H (hdefn d) (hit d) hD hro _ n hn
  cases hM : tMemo w A ⟨Φ, n.1⟩ with
  | none => simp [lenOf]
  | some o =>
    cases o with
    | violation S' h => simp [lenOf]
    | val v =>
      obtain ⟨Ψ, hΨ, hf, hg, hnp, ho⟩ := tMemo_cases W hM
      have hFT := hF Φ hΦ Ψ hΨ hf.symm hg.inv.2
      exact lenOf_valTyW (pinned_typed H _ hg v ho hnp d Γ ns _ ⟨hocc, hFT⟩ T hT)

/-! ## The instances of `instS` are typed -/

theorem goodP_instTyW {π : Place} (h : GoodP w A π) : InstTyW w.ctx.prog A π.frame.instance := by
  obtain ⟨⟨r, l, hT⟩, -⟩ := h.inv
  obtain ⟨d, Γ, ns, ops, a, -, -, hF, -⟩ := hT
  exact (frameW_inv hF).2.1

/-- What is on the way to a typed instance is typed. -/
theorem ancL_instTyW : ∀ (m : Nat) (i : Instance), i.path.length = m →
    InstTyW w.ctx.prog A i → ∀ x ∈ ancL w A i, InstTyW w.ctx.prog A x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm hi x hx
  rw [ancL_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hi
    · have hsp := Classical.choose_spec h
      have hlt := appMadeL_lt hsp
      obtain ⟨f, n, args, -, hg, -, -⟩ := hsp
      exact ih _ (by rw [← hm]; exact hlt) (Classical.choose h).instance rfl
        (goodP_instTyW (π := ⟨Classical.choose h, _⟩) hg) x hx
  · rw [List.mem_singleton] at hx
    subst hx
    exact hi

/-- **The instances of `instS` of good places are typed.** -/
theorem instS_instTyW {s : Finset Place} (hs : ∀ π ∈ s, GoodP w A π) :
    ∀ d, ∀ i ∈ instS w A s d, InstTyW w.ctx.prog A i := by
  intro d i hi
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instS.mp hi
  exact ancL_instTyW _ _ rfl (goodP_instTyW (hs π hπ)) i hx

/-! ## `canon` for `query` -/

variable {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}

/-- **`hwithin`**: type soundness at the nodes of the bound over the instances of a finite set of
canonical places of the table of `query`. -/
theorem within_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (s : Finset Place)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo (c.widening A L) A)
        (instS (c.widening A L) A s d) (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo (c.widening A L) A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length :=
  within_world (chWorld_widening hS) (env_widening hS).hyp (instS (c.widening A L) A s)
    (instS_defn s)
    (instS_instTyW fun π hπ => (ids_cw_widening hS hT he hch hrep (hs π hπ).1).1)

/-- **`canon` of `PlaceCounts` for `query`**: the canonical places of the table of `query` in the
widening world are held by a finset of at most `Dc` places, when the records of the run are exact. -/
theorem canon_widening_exact (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) :
    FinLe (KCanon .query (c.widening A L) ch e.place rec) (Dc c.prog A L.rows) :=
  canon_widening_within hS hT he hch hrep
    (fun s hs => within_widening hS hT he hch hrep s hs)

end Lemma.Link.RoomCount
