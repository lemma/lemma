module
public import Proofs.RankFinal
public import Proofs.RankFields
public import Proofs.TypeSound.Main5
public import Proofs.PlacedLaw

/-! The places of the request, reached through the entries of an answer (`PlacedIn`), are framed and
ranked when the memo of the answer holds framed and ranked places with typed and ranked outcomes: the
places of `Placed` are among those that the assignment of theorem 2 gives an outcome. -/

@[expose] public section

namespace Lemma.Ir

open Classical RankA RankFamD

/-- A list operator is no place of a term. -/
theorem not_term_of_bodyOp {c : Ctx} {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) :
    ¬ (⟨Φ, e⟩ : Place).Term c := by
  cases e <;> simp_all [Expr.bodyOp?, Place.Term]

/-- A part, in its frame, of a framed and ranked place is framed and ranked, when it is framed. -/
theorem framedR_part {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {Φ : Frame}
    {e p : Expr} (hF : FramedR c A ⟨Φ, e⟩) (hp : p ∈ e.framedParts) (hG : FramedGFor .structural c A ⟨Φ, p⟩) :
    FramedR c A ⟨Φ, p⟩ := by
  unfold Expr.framedParts at hp
  rcases hb : e.bodyOp? with _ | ⟨l, bd⟩
  · rw [hb] at hp
    have hT : TiedP c A ⟨Φ, p⟩ := by
      by_cases hg : e.IsGiven
      · obtain ⟨gl, fb, rfl⟩ : ∃ gl fb, e = Expr.given gl fb := by
          cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hg (by simp [Expr.IsGiven])
        cases fb with
        | none => simp [Expr.parts] at hp
        | some f =>
          have hpf : p = f := by simpa [Expr.parts] using hp
          subst hpf
          exact Ctx.tiedP_fallback hS hF.2.1
      · exact Ctx.tiedP_part hS hp hb hg hF.2.1
    exact ⟨hG, hT, frameRk_tiedTy hF.2.2.2 p, hF.2.2.2⟩
  · rw [hb] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact operand_framedR hS hb hF hG

/-- The places of `PlacedIn`, with the values of their outcomes: framed and ranked places, and ranked
values. -/
theorem placedRank_ind {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {es : List Entry}
    (hA : IsAnswer c es) (hM : MemoR c A (Memo.ofEntries es)) :
    PlacedInd c es (fun π => PlacedIn c es π ∧ FramedR c A π)
      (fun v => PlacedInValue c es v ∧ ∃ (S : Frame → Prop) (κ : Place),
        (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ ValRk c A S κ v) := by
  have hG := PlacedFramed.of_sound (infraFor .structural) hS hA
    (OkO.sound fun π o ho => (hM π o ho).2.1)
    (fun hi _ r hr => (step_reads_framedR hM (step_full hA hi) r hr).1)
  refine
    { root := fun π hr => ⟨.root hr, hS.root_rank hr⟩
      part := ?_
      element := ?_
      read := ?_
      list := ?_
      value := ?_
      ready := ?_
      row := ?_
      inst := ?_
      size := ?_ }
  · intro Φ e p he hP hp
    have hpi : PlacedIn c es ⟨Φ, p⟩ := .read hP.1 he (.part hp)
    exact ⟨hpi, framedR_part hS hP.2 hp (hG.holds hA hpi)⟩
  · intro Φ e l b v ts t j he hP hb hl hv ht
    have hpi : PlacedIn c es ⟨Φ.extend e t (j + 1), b⟩ := .read hP.1 he (.element hb hl hv ht)
    obtain ⟨S', hcl, -, -, hbody⟩ := iter_common hS hb (not_term_of_bodyOp hb) hP.2 hM hl hv
    obtain ⟨hp, -⟩ := hbody t (List.mem_of_getElem? ht) (j + 1)
    exact ⟨hpi, hG.holds hA hpi, hp.1, hp.2.1, S', hp.2.2, hcl⟩
  · intro i e hi hP r hr
    have hs := step_full hA hi
    have hpi : PlacedIn c es r :=
      .read hP.1 ⟨e, List.mem_of_getElem? hi, rfl⟩ (.read hs hr)
    exact ⟨hpi, step_reads_framedR hM hs r hr⟩
  · intro π ts t e Φ hP hv ht he
    have hpi : PlacedIn c es ⟨Φ, e⟩ := .list hP.1 hv ht he
    obtain ⟨S, hcl, hV⟩ := (hM _ _ hv).2.2 (.list _) rfl
    cases hV with
    | list hts =>
      have := hts _ ht
      rw [he] at this
      cases this with
      | pending hp _ => exact ⟨hpi, hG.holds hA hpi, hp.1, hp.2.1, S, hp.2.2, hcl⟩
  · intro π v hP hv
    obtain ⟨S, hcl, hV⟩ := (hM π _ hv).2.2 v rfl
    exact ⟨.place hP.1 hv, S, π, hcl, hV⟩
  · intro ts t v hQ ht hr
    obtain ⟨hQ1, S, κ, hcl, hV⟩ := hQ
    refine ⟨.ready hQ1 ht hr, ?_⟩
    cases hV with
    | list hts =>
      have := hts t ht
      rw [hr] at this
      cases this with
      | ready hv => exact ⟨S, κ, hcl, hv⟩
  · intro rows j ks hQ hr
    obtain ⟨hQ1, S, κ, hcl, hV⟩ := hQ
    refine ⟨.row hQ1 hr, ?_⟩
    cases hV with
    | keyed h1 h2 h3 => exact ⟨S, κ, hcl, ValRk.inst (h1 _ hr) (h2 _ hr)⟩
  · intro j D m hQ hD hm
    obtain ⟨hQ1, S, κ, hcl, hV⟩ := hQ
    have hpi : PlacedIn c es ⟨j.frame m.label, m.expr⟩ := .inst hQ1 rfl hD hm
    have hi : InstTyFor .structural c.prog A j := by
      rcases hG.holdsV hA hQ1 with ⟨Φ, T, n, hV'⟩ | ⟨q, hq⟩
      · cases hV' with
        | scalar h' => exact absurd h' (by simp [Value.OfElem])
        | inst hi _ => exact hi
        | row hi _ _ => exact hi
      · simp [Value.magnitude, Value.countMagnitude] at hq
    obtain ⟨hs, -⟩ : S j.sizeFrame ∧ InstReq c j := by
      cases hV with
      | inst h hr => exact ⟨h, hr⟩
    obtain ⟨ht1, ht2⟩ := memberPlace_tied hi hD hm
    exact ⟨hpi, hG.holds hA hpi, ht1, ht2, frameRk_of_sizeFrame hcl hs _⟩
  · intro j D t r hQ hD ht hr
    obtain ⟨hQ1, S, κ, hcl, hV⟩ := hQ
    have hpi : PlacedIn c es ⟨j.sizeFrame, .sizeOf t.measure r.name⟩ := .size hQ1 rfl hD ht hr
    obtain ⟨hs, -⟩ : S j.sizeFrame ∧ InstReq c j := by
      cases hV with
      | inst h hr => exact ⟨h, hr⟩
    have hR : FrameRk c A j.sizeFrame := ⟨S, hs, hcl⟩
    have hocc : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
        j.sizeFrame.operators j.sizeFrame.owner (.sizeOf t.measure r.name) (.node 0 0 0 0 []) :=
      OccR.sizeOf hD ht hr
    exact ⟨hpi, hG.holds hA hpi, ⟨_, _, j.definition, _, _, _, _, rfl, hocc, ⟨rfl, rfl⟩⟩,
      frameRk_tiedTy hR _, hR⟩

/-- Every place of `PlacedIn` is framed and ranked, in an answer whose memo holds framed and ranked
places with typed and ranked outcomes. -/
theorem placedIn_framedR {c : Ctx} {A : Annotations} (hS : StructuralSetup c A)
    {es : List Entry} (hA : IsAnswer c es) (hM : MemoR c A (Memo.ofEntries es)) {π : Place}
    (h : PlacedIn c es π) : FramedR c A π :=
  ((placedRank_ind hS hA hM).holds hA h).2

end Lemma.Ir
