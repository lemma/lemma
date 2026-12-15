module
public import Proofs.Query.RoomCountMustTot

/-! Layer 9 of the room (route B), G14 for `must` (lc-run-15): **type soundness at the lifted nodes
of `must`** (`within` of `TotG` for `MfM` and `MtM`).

As `RoomCountWithin` for `query`, with the lift of `must` (`liftFM`) and its preimages (`SrcM`):

- `FramesTyWM`: every preimage of a frame of a node is typed for the scope of the occurrence.
- The frames of a body over `MfM`: a preimage of `Φ'.extend e t (j + 1)` is a preimage of `Φ'`
  extended by a binder of `LPM`. The binder is typed in the world it is legit in: a binder of the
  accepting world at `0` is the list itself, at `j' + 1` an element of the one value of `wa` at a
  list that is good there (`Pin`); a binder of the answer at `j' + 1` an element of the one value of
  `ww` at a list that is good there (`PinW`). Both by `pinned_typed`, in their worlds.
- `within_must`: a value of `MtM` is the one value of a good place with no `present` source of a
  preimage in one of the two worlds (`mtM_elim`), typed by `pinned_typed` within the length of the
  node.
- The instances of `instSM` are typed. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeChain
  Lemma.Ir.QueryDepthW.Family

variable {c : Ctx} {A : Annotations} {L : Limits}

/-- **Every preimage of a frame of `S` under the lift of `must` is typed** for the scope `Γ` with the
lengths `ns`. -/
def FramesTyWM (c : Ctx) (A : Annotations) (L : Limits) (S : Finset Frame) (Γ : Scope)
    (ns : List Nat) : Prop :=
  ∀ Φ' ∈ S, ∀ Ψ, SrcM c A L Ψ → liftFM (c.accepting A L) Ψ = Φ' → FrameTyW c.prog A Ψ Γ ns

theorem extend_inj {Φ₁ Φ₂ : Frame} {o₁ o₂ : Expr} {t₁ t₂ : Thunk} {j₁ j₂ : Nat}
    (h : Φ₁.extend o₁ t₁ j₁ = Φ₂.extend o₂ t₂ j₂) : Φ₁ = Φ₂ ∧ o₁ = o₂ ∧ t₁ = t₂ ∧ j₁ = j₂ := by
  obtain ⟨i₁, bs₁, ow₁⟩ := Φ₁
  obtain ⟨i₂, bs₂, ow₂⟩ := Φ₂
  simp only [Frame.extend, Frame.instance, Frame.bound, Frame.owner, Frame.mk.injEq,
    List.cons.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem shiftBs_nil {w : World} {i : Instance} {ow : Option Nat} {bs : List ((Thunk × Nat) × Expr)}
    (h : shiftBs w i ow bs = []) : bs = [] := by
  cases bs with
  | nil => rfl
  | cons b bs => simp [shiftBs] at h

/-- A binder of the accepting world, legit there, over a list typed at its occurrence, extends a
typed frame to a typed frame. -/
theorem legitA_ty (hS : Setup c A L) {d : Nat} {Γ : Scope} {ns : List Nat} {e l bd : Expr}
    {a al ab : Ann} {E0 : Elem} (ho : Occ c.prog A d Γ ns e a) (hb : e.bodyOp? = some (l, bd))
    (hap : a.parts = [al, ab]) (hl : Typed c.prog Γ l (.list E0)) {Φ : Frame} {t : Thunk} {j : Nat}
    (hΦ : FrameTyW c.prog A Φ Γ ns) (hLa : LegitBind (c.accepting A L) Φ e t j)
    (hP : (Pin (c.accepting A L) A).bind Φ e t j) :
    FrameTyW c.prog A (Φ.extend e t j) (Γ.push (.elem E0)) (0 :: ns) := by
  have Ha := (env_accepting hS).hyp
  have hol : Occ c.prog A d Γ ns l al := Occ.operand ho hb hap
  have hw0 : (Ty.list E0).WF c.prog Γ.definition :=
    typed_wf Ha (π := ⟨Φ, l⟩) ⟨hol, hΦ⟩ hl
  have hw : (Ty.elem E0).WF c.prog Γ.definition := hw0
  obtain ⟨l', b', hb', hcase⟩ := hLa
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rcases hcase with ⟨rfl, rfl, -⟩ | ⟨j', rfl, hnc, v, ts, hmo, hv, ht⟩
  · exact frameW_extend_zero (Φ := Φ) (op := e) 0 hΦ
      (ThunkTyW.pending hΦ hol hl (fun _ => occ_longest hS hol) ⟨Ty.Sub.refl _, fun _ => rfl⟩) hw
  · rcases hP with h0 | ⟨l2, b2, hb2, hgl⟩
    · simp at h0
    rw [hb] at hb2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
    have hnp : ¬ MayBePresent (c.accepting A L) ⟨Φ, l⟩ :=
      fun hm => hnc ((wa_changes_iff hS hgl).mpr hm)
    have hval := pinned_typed Ha _ hgl v hmo hnp d Γ ns al ⟨hol, hΦ⟩ _ hl
    have hel := (valTyW_elems hval hv).2 _ (List.mem_of_getElem? ht)
    exact frameW_extend_pos (Φ := Φ) (op := e) hΦ hel hw (Nat.succ_ne_zero _)

/-- **The preimage of a frame of a body over `MfM` is typed**: a preimage of the frame it extends,
extended by a binder of `LPM`. -/
theorem body_framesTyWM (hS : Setup c A L) {d : Nat} {Γ : Scope} {ns : List Nat}
    {e l bd : Expr} {a al ab : Ann} (ho : Occ c.prog A d Γ ns e a)
    (hb : e.bodyOp? = some (l, bd)) (hap : a.parts = [al, ab]) {E0 : Elem}
    (hl : Typed c.prog Γ l (.list E0)) {S : Finset Frame} (hS' : FramesTyWM c A L S Γ ns) :
    FramesTyWM c A L (bodyFrames (MfM c A L) e l S) (Γ.push (.elem E0)) (0 :: ns) := by
  intro Φ'' hΦ'' Ψ hΨ hlift
  unfold bodyFrames at hΦ''
  obtain ⟨Φ', hΦ'S, hΦ''⟩ := Finset.mem_biUnion.mp hΦ''
  obtain ⟨j, t, rfl⟩ : ∃ j t, Φ'' = Φ'.extend e t (j + 1) := by
    cases hM : MfM c A L ⟨Φ', l⟩ with
    | none => rw [hM] at hΦ''; simp at hΦ''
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
  obtain ⟨i, bs, ow⟩ := Ψ
  cases bs with
  | nil => simp [liftFM_mk, liftF, shiftBs, Frame.extend] at hlift
  | cons b0 bs =>
    obtain ⟨⟨t0, k0⟩, op0⟩ := b0
    rw [liftFM_cons] at hlift
    obtain ⟨htail, rfl, rfl, -⟩ := extend_inj hlift
    have hΨt := hΨ.tail
    have hΨ0 : FrameTyW c.prog A (.mk i bs ow) Γ ns := hS' _ hΦ'S _ hΨt htail
    obtain ⟨-, hL, hP, hW⟩ := holdF_headC (C := LPM (c.accepting A L) (c.widening A L) A) hΨ.1
    show FrameTyW c.prog A ((Frame.mk i bs ow).extend op0 t0 k0) _ _
    rcases hW with hLa | ⟨l', b', hb', hgw⟩
    · exact legitA_ty hS ho hb hap hl hΨ0 hLa hP
    rcases hL with hLa | ⟨hj0, -, hLw⟩
    · exact legitA_ty hS ho hb hap hl hΨ0 hLa hP
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have Hw := (env_widening hS).hyp
    have hol : Occ c.prog A d Γ ns l al := Occ.operand ho hb hap
    have hw0 : (Ty.list E0).WF c.prog Γ.definition :=
      typed_wf Hw (π := ⟨Frame.mk i bs ow, l⟩) ⟨hol, hΨ0⟩ hl
    have hw : (Ty.elem E0).WF c.prog Γ.definition := hw0
    obtain ⟨l2, b2, hb2, hcase⟩ := hLw
    rw [hb] at hb2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
    rcases hcase with ⟨h0, -⟩ | ⟨j', rfl, hncw, v, ts, hmo, hv, ht⟩
    · exact absurd h0 hj0
    have hnp : ¬ MayBePresent (c.widening A L) ⟨Frame.mk i bs ow, l⟩ :=
      fun hm => hncw ((ww_changes_iff hS hgw).mpr hm)
    have hval := pinned_typed Hw _ hgw v hmo hnp d Γ ns al ⟨hol, hΨ0⟩ _ hl
    have hel := (valTyW_elems hval hv).2 _ (List.mem_of_getElem? ht)
    exact frameW_extend_pos (Φ := Frame.mk i bs ow) (op := op0) hΨ0 hel hw (Nat.succ_ne_zero _)

/-- What a node of the bound over `MfM` has: an occurrence, typed, with evidence of its shape, whose
frames have typed preimages. -/
def NodeInvWM (c : Ctx) (A : Annotations) (L : Limits) (d : Nat)
    (ν : Expr × Nat × Bool × Ann × Finset Frame) : Prop :=
  ∃ (Γ : Scope) (ns : List Nat), Occ c.prog A d Γ ns ν.1 ν.2.2.2.1 ∧
    (∃ T, Typed c.prog Γ ν.1 T) ∧ Ann.Fits ν.2.2.2.1 ν.1 ∧ FramesTyWM c A L ν.2.2.2.2 Γ ns

/-- **The parts of a node over `MfM` are nodes with typed preimages.** -/
theorem kids_invWM (hS : Setup c A L) {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} {S : Finset Frame} {F : Nat} {b : Bool}
    (ho : Occ c.prog A d Γ ns e a) (hT : ∃ T, Typed c.prog Γ e T) (hF : Ann.Fits a e)
    (hS' : FramesTyWM c A L S Γ ns) :
    ∀ k ∈ Expr.kids (MfM c A L) S F b a e, ∃ (Γ' : Scope) (ns' : List Nat),
      Occ c.prog A d Γ' ns' k.1 k.2.1 ∧ (∃ T, Typed c.prog Γ' k.1 T) ∧
        Ann.Fits k.2.1 k.1 ∧ FramesTyWM c A L k.2.2.2.2 Γ' ns' := by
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
  · obtain ⟨al, ab, hap, hkids⟩ := kids_body (M := MfM c A L) (S := S) (F := F) (b := b) hb hF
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
        body_framesTyWM hS ho hb hap hl hS'⟩

/-- **Every node of an occurrence over `MfM` has typed preimages.** -/
theorem occS_invWM (hS : Setup c A L) {d : Nat} :
    ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) (Γ : Scope)
      (ns : List Nat), Occ c.prog A d Γ ns e a → (∃ T, Typed c.prog Γ e T) →
      Ann.Fits a e → FramesTyWM c A L S Γ ns →
      ∀ ν ∈ Expr.occS (MfM c A L) k S F b a e, NodeInvWM c A L d ν
  | 0, S, F, b, a, e, Γ, ns, ho, hT, hF, hS', ν, hν => by simp [Expr.occS] at hν
  | k + 1, S, F, b, a, e, Γ, ns, ho, hT, hF, hS', ν, hν => by
    rw [Expr.occS] at hν
    rcases List.mem_cons.mp hν with rfl | hν
    · exact ⟨Γ, ns, ho, hT, hF, hS'⟩
    · obtain ⟨k0, hk0, hν⟩ := List.mem_flatMap.mp hν
      obtain ⟨Γ', ns', ho', hT', hF', hS''⟩ := kids_invWM hS ho hT hF hS' k0 hk0
      exact occS_invWM hS k _ _ _ _ _ Γ' ns' ho' hT' hF' hS'' ν hν

/-- **The nodes of a root over `MfM` and typed instances have typed preimages.** -/
theorem rootNode_invWM (hS : Setup c A L) {I : Finset Instance} {d : Nat}
    (hdefn : ∀ i ∈ I, i.definition = d) (hit : ∀ i ∈ I, InstTyW c.prog A i) {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d) (F0 : Nat) :
    ∀ ν ∈ rootNodes (MfM c A L) I F0 ro, NodeInvWM c A L d ν := by
  have hfit : Ann.Fits ro.2.2 ro.2.1 :=
    hS.planned.haccepted.hshaped d D hD ro.2 (List.mem_map_of_mem hro)
  have hfr : FramesTyWM c A L (rootFrames I ro.1) ⟨d, []⟩ [] := by
    intro Φ' hΦ' Ψ _ hlift
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hΦ'
    obtain ⟨i0, bs, ow⟩ := Ψ
    simp only [liftFM_mk, liftF, Frame.mk.injEq, List.map_eq_nil_iff] at hlift
    obtain ⟨rfl, hbs, rfl⟩ := hlift
    rw [shiftBs_nil hbs]
    have h1 := frameW_of (hit i0 hi) ro.1
    rw [hdefn i0 hi] at h1
    exact h1
  rcases mem_rootsOf.mp hro with ⟨m, hm, rfl⟩ | ⟨t, ht, r, hr, rfl⟩
  · exact occS_invWM hS _ _ _ _ _ _ ⟨d, []⟩ [] (Occ.member hD hm)
      ⟨_, ((hS.planned.haccepted.htyped.2.2 _ D hD).2.1 m hm).2.2.2.1⟩ hfit hfr
  · exact occS_invWM hS _ _ _ _ _ _ ⟨d, []⟩ [] (Occ.size hD ht hr)
      ⟨_, (((hS.planned.haccepted.htyped.2.2 _ D hD).2.2 t ht r hr).1)⟩ hfit hfr

theorem hyp_of (hS : Setup c A L) {w : World} (hw : w = c.accepting A L ∨ w = c.widening A L) :
    Hyp w A L := by
  rcases hw with rfl | rfl
  · exact (env_accepting hS).hyp
  · exact (env_widening hS).hyp

/-- **Type soundness at the lifted nodes of `must`** (`within` of `TotG` for `MfM` and `MtM`): for
typed instances `I` of their definitions, the value that `MtM` holds at a place of a node of the
bound over `MfM` has at most as many elements as the evidence of the node says. -/
theorem within_must (hS : Setup c A L) (I : Nat → Finset Instance)
    (hdefn : ∀ d, ∀ i ∈ I d, i.definition = d) (hit : ∀ d, ∀ i ∈ I d, InstTyW c.prog A i) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (MfM c A L) (I d) (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (MtM c A L ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length := by
  intro d D hD ro hro n hn Φ hΦ
  obtain ⟨Γ, ns, hocc, ⟨T, hT⟩, -, hF⟩ := rootNode_invWM hS (hdefn d) (hit d) hD hro _ n hn
  rcases hM : MtM c A L ⟨Φ, n.1⟩ with _ | (v | ⟨S', h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hM fun w Ψ hw hΨ hf hg hnp ho => by
      have hFT := hF Φ hΦ Ψ hΨ hf.symm
      have H := hyp_of hS hw
      have hP : w.ctx.prog = c.prog := prog_of hw
      exact lenOf_valTyW (pinned_typed H _ hg v ho hnp d Γ ns _ ⟨hP ▸ hocc, hP ▸ hFT⟩ T (hP ▸ hT))
  · simp [lenOf]

end Lemma.Link.RoomCount
