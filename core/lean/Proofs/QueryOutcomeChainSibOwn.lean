module
public import Proofs.QueryOutcomeChainSibAt
public import Proofs.QueryOutcomeChainAbove

/-! Part OE of goal 5, run 27, step (4), first part: **a place of a member is not above that member
of a sibling** (`not_rk_own`), and the check of every good place whose frame satisfies `madeXC`
(`sib_hold`).

Every occurrence of a member `Y` (owner `some Y`) has an annotation at most that of `Y`
(`occR_le_member`: the parts, operands, bodies and fallbacks are below what holds them, `Ranked`).
So a good place `κ` in a frame with owner `Y` is at most `Y` in rank and layer, with the rows left on
the path of its instance; the rank part `Rk κ i' (some Y)` of an instance `i'` of the same definition
with as many rows on its path (a sibling: one skeleton) asks `Y` strictly below `κ`: impossible. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand

/-- `a` is at most `(r, l)` in rank and layer. -/
def LeA (a : Ann) (r l : Nat) : Prop := a.rank < r ∨ (a.rank = r ∧ a.layer ≤ l)

theorem LeA.below {a b : Ann} {r l : Nat} (hb : b.Below a) (h : LeA a r l) : LeA b r l := by
  unfold Ann.Below at hb
  unfold LeA at h ⊢
  omega

theorem zip_toList_unique {α β : Type} {o : Option α} {xs : List β} {x : α} {y y' : β}
    (h : (x, y) ∈ o.toList.zip xs) (h' : (x, y') ∈ o.toList.zip xs) : y = y' := by
  cases o <;> cases xs <;> simp_all

/-- **Every occurrence of a member is at most the member** in rank and layer. -/
theorem occR_le_member {P : Program} {A : Annotations} (hR : RankedProgram P A) {d : Nat}
    {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat}
    {e : Expr} {a : Ann} (h : OccR P A d Γ ns ops oe ow e a) :
    ∀ Y, ow = some Y → LeA a (A.member d Y).rank (A.member d Y).layer := by
  induction h with
  | member hD hm =>
    intro Y hY
    simp only [Option.some.injEq] at hY
    subst hY
    exact Or.inr ⟨rfl, le_refl _⟩
  | size => intro Y hY; cases hY
  | sizeOf => intro Y hY; cases hY
  | part ho hp hn hg ih =>
    intro Y hY
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rw [List.getElem?_zip_eq_some] at hi
    exact LeA.below ((ho.ranked hR).part hi.1 hi.2).1 (ih Y hY)
  | operand ho hb hp ih =>
    intro Y hY
    exact LeA.below ((ho.ranked hR).body_inv hb hp).1 (ih Y hY)
  | body ho hb hp _ _ _ ih =>
    intro Y hY
    exact LeA.below ((ho.ranked hR).body_inv hb hp).2.1 (ih Y hY)
  | fallback ho hp ih =>
    intro Y hY
    obtain ⟨pa', hz', hb'⟩ := OutcomeChain.Ranked.fallback_below (ho.ranked hR) (List.of_mem_zip hp).1
    have he := zip_toList_unique hp hz'
    subst he
    exact LeA.below hb' (ih Y hY)

variable {w : World} {A : Annotations} {L : Limits}

/-- **A place of a member is not above that member of a sibling**: the rank part of an instance of
the same definition with as many rows on its path fails at a good place (not a `sizeOf`) in a frame
with owner `Y`. -/
theorem not_rk_own (H : TS.Hyp w A L) {κ : Place} {Y : Nat} {i' : Instance} (hg : GoodP w A κ)
    (hse : ∀ m u, κ.expr ≠ .sizeOf m u) (hown : κ.frame.owner = some Y)
    (hd : i'.definition = κ.frame.instance.definition)
    (hrows : Key.rows i'.path = Key.rows κ.frame.instance.path) : ¬ Rk w A κ i' (some Y) := by
  have hR := H.setup.planned.haccepted.hranked
  rintro ⟨-, hT⟩
  obtain ⟨ht, -⟩ := hg.inv
  obtain ⟨d, Γ, ns, ops, a, hd', hocc, -, h1, h2⟩ := tiedW_inv hse (tiedW_least ht)
  have hle := occR_le_member hR hocc Y hown
  subst hd'
  rw [hd] at hT
  unfold LtT rowsI at hT
  unfold rowsL at hT
  rw [hrows] at hT
  unfold LeA at hle
  omega

/-! ## The check of every good place -/

variable {c : Ctx} {L' : Limits}

/-- **The outcomes and the elements of every good place whose frame satisfies `madeXC` satisfy its
check** (`below_all` with `rk_up` and `at_rel`). -/
theorem sib_hold (E : Env w A L') (hpin : PinS (SrcC w A c L')) (H : TS.Hyp w A L) (κ : Place)
    (hg : GoodP w A κ) (hB : FrameHold.HoldF (madeXC w A c L') κ.frame) :
    (∀ o, MayOut w κ o →
      FrameOwn.HoldO (relCheck w A (SrcC w A c L') w (madeXC w A c L') (Rk w A) κ) o) ∧
    (∀ t, ElemFrom w κ t →
      FrameOwn.HoldT (relCheck w A (SrcC w A c L') w (madeXC w A c L') (Rk w A) κ) t) :=
  below_all (Src := SrcC w A c L') (Rk := Rk w A) (ranked_world H) (fun _ hlt h => rk_up hlt h)
    (fun κ' hg' hB' => at_rel E hpin H κ' hg' hB') κ hg hB

end OutcomeSib

end Lemma.Ir
