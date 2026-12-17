module
public import Proofs.RankFields2
public import Proofs.Progress
public import Proofs.RankReads

/-! Progress for the framed and ranked places (`Ranked`, theorem 2): the facts of
`ReadsLowerSpec` for `Ctx.Lower`, and the step of a framed and ranked place. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The facts about the order `Ctx.Lower` that progress needs. -/
theorem readsLowerSpec_rank {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    ReadsLowerSpec c A (c.Lower A) (RkP c A) (RInv c A) where
  part := fun Φ e p _ _ _ _ _ M hI _ _ hn hg hna hp => rf_part hS Φ e p M hI hn hg hna hp
  operand := fun Φ e l b _ _ _ _ _ M hI _ _ hb => rf_operand hS Φ e l b M hI hb
  fallback := fun Φ l f _ _ _ _ _ M hI _ _ _ hr => rf_fallback hS Φ l f M hI hr
  «name» := fun Φ l D m _ _ _ _ _ M hI _ _ hD hm => rf_name hS Φ l D m M hI hD hm
  project := fun Φ e l ds ty _ _ _ _ _ M hI _ j D m _ _ hm _ _ hD hmem =>
    rf_project hS Φ e l ds ty M hI j D m hm hD hmem
  binder := fun Φ k e' Φ' _ _ _ _ _ _ _ M hI _ _ hk _ _ _ => rf_binder hS Φ k e' Φ' M hI hk
  argument := fun Φ l fb e' Φ' _ _ _ _ _ _ _ M hI _ _ harg _ _ _ =>
    rf_argument hS Φ l fb e' Φ' M hI harg
  element := fun Φ e l _ _ _ _ _ M hI _ v ts e' Φ' _ he _ hm _ hva hmem =>
    rf_element hS Φ e l M hI he v ts e' Φ' hm hva hmem
  body := fun Φ e l b _ _ _ _ _ M hI _ v ts t j _ hb _ hm _ hva hj =>
    rf_body hS Φ e l b M hI hb v ts t j hm hva hj
  keyPlace := fun Φ e l _ _ _ _ _ M hI _ v ts t rt j ps p _ he _ hm _ hva hmem hF _ hps hp =>
    rf_keyPlace hS Φ e l M hI he v ts t rt j ps p hm hva hmem hF hps hp
  unitSize := fun Φ fs f _ _ _ _ _ M hI _ j _ _ hf hm _ _ hsz => rf_unitSize hS Φ fs f M hI j hf hm hsz
  sizeRow := fun j m u D e M hI _ _ hD he => rf_sizeRow hS j m u D e M hI hD he
  suppliedApp := fun Φ l fb rv _ _ _ _ _ M hI _ q p i rs n l' f args _ _ _ hr hn _ hi _ happ =>
    rf_suppliedApp hS Φ l fb rv M hI q p i rs n l' f args hr hn hi happ
  suppliedRow := fun Φ l fb rv _ _ _ _ _ M hI _ q p i rs l' _ D m _ _ _ hr hn _ hi _ hD hm hrow harg =>
    rf_suppliedRow hS Φ l fb rv M hI q p i rs l' D m hr hn hi hD hm hrow harg
  suppliedSize := fun Φ l fb rv _ _ _ _ _ M hI _ q j rs m u dd e _ _ _ hr hn hi _ _ he hlt hjd =>
    rf_suppliedSize hS Φ l fb rv M hI q j rs m u dd e hr hn hi he hlt hjd

/-- Every expression is the size of a unit or of one family of the rules. -/
theorem Fam.cover (e : Expr) :
    Fam.size e ∨ Fam.leaf e ∨ Fam.read e ∨ Fam.apply e ∨ Fam.given e ∨ Fam.unit e ∨ Fam.prim e ∨
      Fam.logic e ∨ Fam.iter e ∨ Fam.seek e ∨ Fam.fold e ∨ Fam.keyed e := by
  cases e <;> simp [Fam.size, Fam.leaf, Fam.read, Fam.apply, Fam.given, Fam.unit, Fam.prim,
    Fam.logic, Fam.iter, Fam.seek, Fam.fold, Fam.keyed]

/-- The rank invariant of the outcome of a step, from the families. -/
theorem rankV_of_step (hF : RankFamilies) {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    {Φ : Frame} {e : Expr} {rs : List Place} {o : Outcome} (hS : Setup c A L)
    (hfr : FramedR c A ⟨Φ, e⟩) (hM : MemoR c A M) (hl : ∀ r ∈ rs, c.Lower A r ⟨Φ, e⟩)
    (hs : Step c M ⟨Φ, e⟩ rs o) : RankV c A ⟨Φ, e⟩ o := by
  rcases Fam.cover e with h | h | h | h | h | h | h | h | h | h | h | h
  · exact (hF.size c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.leaf c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.read c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.apply c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.given c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.unit c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.prim c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.logic c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.iter c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.seek c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.fold c A L M Φ e rs o hS h hfr hM hl hs).2
  · exact (hF.keyed c A L M Φ e rs o hS h hfr hM hl hs).2

/-- Progress for the framed and ranked places, with typed and ranked outcomes, ordered by
`Ctx.Lower`. -/
theorem progress_rank (hF : RankFamilies) (c : Ctx) (A : Annotations) (L : Limits)
    (hS : Setup c A L) : Progress c (FramedR c A) (RankO c A) (c.Lower A) := by
  intro π hfr M h1 h3 h2 h4
  have hMR : MemoR c A M := h3
  have E : PEnv c A L (c.Lower A) (RkP c A) (RInv c A) π M :=
    { setup := hS
      spec := readsLowerSpec_rank hS
      inv := ⟨hfr, hMR⟩
      minv := fun π' o ho => ⟨(h3 π' o ho).1, hMR⟩
      memo := ⟨h1, fun π' o ho => ⟨(h3 π' o ho).1.1, (h3 π' o ho).2.1⟩⟩
      defd := fun π' hg hr hl => h2 π' ⟨hg, hr⟩ hl
      memoFr := fun π' o ho => (h3 π' o ho).1.2
      rules := h4 }
  obtain ⟨rs, o, hs, hl⟩ := step_exists E hfr.1
  have hmo : ∀ π' o', M π' = some o' → OkO c A π' o' := fun π' o' ho => (h3 π' o' ho).2.1
  rcases π with ⟨Φ, e⟩
  refine ⟨rs, o, hs, ⟨okO_of_step hS hfr.1 hmo hs,
    rankV_of_step hF hS hfr hMR (fun r hr => (hl r hr).1) hs⟩, fun r hr => ⟨(hl r hr).1, ?_⟩⟩
  exact step_reads_framedR hMR hs r hr

end Lemma.Ir
