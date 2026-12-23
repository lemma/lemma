module
public import Proofs.QuerySim2
public import Proofs.QueryElemReads

/-! The simulation of one world in another for the rules of `ElemFrom` that take
an element by how the rule takes it (`picked`, `head`, `tail`, `found`, `fallback`), at every place.
Each lemma takes as premises what the recursion of `sim_elemFrom` (`QuerySim.lean`) gives for the
premises of the source rule at the related target places, and builds the target rule from them. The
target element and the target rule come from one and the same witness, so the relation need not be
functional. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimElem

open QuerySimStepList

/-- The target thunk of a pending source thunk is pending at the same expression, in a related
frame. -/
theorem TRel.pending_left {w : World} {e : Expr} {Ψ : Frame} {t' : Thunk}
    (h : TRel w (.pending e Ψ) t') : ∃ Ψ', t' = .pending e Ψ' ∧ FRel w Ψ Ψ' := by
  cases h with
  | same => exact ⟨Ψ, rfl, .same⟩
  | pending h => exact ⟨_, rfl, h⟩

/-- Outside ordinary data hidden by possible rows, a pending element has a related frame. -/
theorem ElemCov.pending_inv {w : World} {π : Place} {e : Expr} {Ψ : Frame}
    (hn : w.Rows → ¬ DataRead w ⟨Ψ, e⟩) (h : ElemCov w π (.pending e Ψ)) : ∃ Ψ', ElemFrom w π (.pending e Ψ') ∧ FRel w Ψ Ψ' := by
  cases h with
  | pending ht hΦ => exact ⟨_, ht, hΦ⟩
  | ordinary hw he ht => exact absurd ⟨_, .elem _, he, ht⟩ (hn hw)

/-- The element at the index `k` of a covered list: an element at the same index of a related list
value of the target, or an element of the target's lists when it may have a `present` source; in
both cases at a frame related to the source frame. -/
theorem list_elem {w : World} {π : Place} {v : Value} {ts : List Thunk} {k : Nat} {e : Expr}
    {Ψ : Frame} (hn : w.Rows → ¬ DataRead w ⟨Ψ, e⟩) (h : Covered w π (.val v)) (hv : v.asList? = some ts)
    (hk : ts[k]? = some (.pending e Ψ)) :
    (∃ v' ts' Ψ', MayOut w π (.val v') ∧ v'.asList? = some ts' ∧ ts.length = ts'.length ∧
      (∀ (k : Nat) t t', ts[k]? = some t → ts'[k]? = some t' → TRel w t t') ∧
      ts'[k]? = some (.pending e Ψ') ∧ FRel w Ψ Ψ') ∨
    (MayBePresent w π ∧ ∃ Ψ', ElemFrom w π (.pending e Ψ') ∧ FRel w Ψ Ψ') := by
  obtain ⟨hor, hall⟩ := Covered.list h hv
  rcases hor with ⟨v', hm, hvv⟩ | hp
  · obtain ⟨ts', hts', hl, hrel⟩ := VRel.asList_some hvv hv
    have hk' : k < ts'.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hk).1
    have ht' : ts'[k]? = some ts'[k] := List.getElem?_eq_getElem hk'
    obtain ⟨Ψ', he, hΨ⟩ := TRel.pending_left (hrel k _ _ hk ht')
    exact Or.inl ⟨v', ts', Ψ', hm, hts', hl, hrel, he ▸ ht', hΨ⟩
  · exact Or.inr ⟨hp, ElemCov.pending_inv hn (hall _ (List.mem_of_getElem? hk))⟩

/-- **`picked`**, source `ElemFrom.picked hx h₁ hp hl ht` at `⟨Φ, x⟩`, target `⟨Φ₂, x⟩`: `ihO` is
the simulation of `h₁` at `⟨Φ₂, l⟩`, `ihL` that of `hl` there, `ihT` that of `ht` at every place
related to `⟨Ψ, e⟩`. The target element `⟨Ψ₂, e⟩` is the one that `ihL` gives. -/
theorem sim_picked {w₂ : World} {Φ₂ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {t : Thunk}
    (hx : x.picksFrom? = some l) (hp : o₁.HasPresent)
    (ihO : Covered w₂ ⟨Φ₂, l⟩ o₁) (ihL : ElemCov w₂ ⟨Φ₂, l⟩ (.pending e Ψ))
    (hn : w₂.Rows → ¬ DataRead w₂ ⟨Ψ, e⟩)
    (ihT : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ → ElemCov w₂ ⟨Ψ₂, e⟩ t) : ElemCov w₂ ⟨Φ₂, x⟩ t := by
  obtain ⟨o₂, h₂, hp₂⟩ := Covered.mayBePresent ihO hp
  obtain ⟨Ψ₂, hl₂, hΨ⟩ := ElemCov.pending_inv hn ihL
  exact ElemCov.lift (fun t' h' => ElemFrom.picked hx h₂ hp₂ hl₂ h') (ihT Ψ₂ hΨ)

/-- **`head`**, source `ElemFrom.head hl hv ho ht` at `⟨Φ, first l⟩`: `ihO` is the simulation of
`hl` at `⟨Φ₂, l⟩`, `ihE` that of `ho` at every place related to `⟨Ψ, e⟩`, `ihT` that of `ht` there.
A related list value gives the target's `head`; a target list that may have a `present` source gives
its `picked`. -/
theorem sim_head {w₂ : World} {Φ₂ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
    {t : Thunk} (hv : v.asList? = some (.pending e Ψ :: ts))
    (ihO : Covered w₂ ⟨Φ₂, l⟩ (.val v)) (ihE : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ → ∃ o, MayOut w₂ ⟨Ψ₂, e⟩ o)
    (hn : w₂.Rows → ¬ DataRead w₂ ⟨Ψ, e⟩)
    (ihT : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ → ElemCov w₂ ⟨Ψ₂, e⟩ t) : ElemCov w₂ ⟨Φ₂, .first l⟩ t := by
  rcases list_elem (k := 0) hn ihO hv rfl with
    ⟨v', ts', Ψ₂, hm, hv', -, -, hk', hΨ⟩ | ⟨⟨o₂, h₂, hp₂⟩, Ψ₂, hl₂, hΨ⟩
  · cases ts' with
    | nil => simp at hk'
    | cons t₀ rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk'
      subst hk'
      obtain ⟨o, ho⟩ := ihE Ψ₂ hΨ
      exact ElemCov.lift (fun t' h' => ElemFrom.head hm hv' ho h') (ihT Ψ₂ hΨ)
  · exact ElemCov.lift (fun t' h' => ElemFrom.picked rfl h₂ hp₂ hl₂ h') (ihT Ψ₂ hΨ)

/-- **`tail`**, as `head`, at the last index. -/
theorem sim_tail {w₂ : World} {Φ₂ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
    {t : Thunk} (hv : v.asList? = some ts) (hlt : ts.getLast? = some (.pending e Ψ))
    (ihO : Covered w₂ ⟨Φ₂, l⟩ (.val v)) (ihE : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ → ∃ o, MayOut w₂ ⟨Ψ₂, e⟩ o)
    (hn : w₂.Rows → ¬ DataRead w₂ ⟨Ψ, e⟩)
    (ihT : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ → ElemCov w₂ ⟨Ψ₂, e⟩ t) : ElemCov w₂ ⟨Φ₂, .last l⟩ t := by
  rw [List.getLast?_eq_getElem?] at hlt
  rcases list_elem hn ihO hv hlt with
    ⟨v', ts', Ψ₂, hm, hv', hlen, -, hk', hΨ⟩ | ⟨⟨o₂, h₂, hp₂⟩, Ψ₂, hl₂, hΨ⟩
  · rw [hlen, ← List.getLast?_eq_getElem?] at hk'
    obtain ⟨o, ho⟩ := ihE Ψ₂ hΨ
    exact ElemCov.lift (fun t' h' => ElemFrom.tail hm hv' hk' ho h') (ihT Ψ₂ hΨ)
  · exact ElemCov.lift (fun t' h' => ElemFrom.picked rfl h₂ hp₂ hl₂ h') (ihT Ψ₂ hΨ)

/-- **`found`**, source `ElemFrom.found hl hv hk hf hc hch ho ht` at `⟨Φ, find l cond⟩`: `ihO`,
`ihE`, `ihT` as for `head`; `ihF` is the simulation of `hf k' t' ..` at the frame
`Φ₂.extend _ t₂ (k' + 1)` for every thunk `t₂` that `t'` relates to (`FRel.keep`), `ihC` that of `hc`
at `Φ₂.extend _ (.pending e Ψ₂) (k + 1)`; `hfix` is `SimWorlds.fix₂`. A target list that may change,
or that may have a `present` source, gives the target's `picked`; otherwise a related list value
gives its `found`. -/
theorem sim_found {w₂ : World} {Φ₂ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value}
    {ts : List Thunk} {k : Nat} {t : Thunk} (hv : v.asList? = some ts)
    (hk : ts[k]? = some (.pending e Ψ))
    (ihO : Covered w₂ ⟨Φ₂, l⟩ (.val v))
    (ihF : ∀ k' t' t₂, k' < k → ts[k']? = some t' → TRel w₂ t' t₂ →
      Covered w₂ ⟨Φ₂.extend (.find l cond) t₂ (k' + 1), cond⟩ (.val (.bool false)))
    (ihC : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ →
      Covered w₂ ⟨Φ₂.extend (.find l cond) (.pending e Ψ₂) (k + 1), cond⟩ (.val (.bool true)))
    (hfix : w₂.Changes ⟨Φ₂, l⟩ → MayBePresent w₂ ⟨Φ₂, l⟩)
    (ihE : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ → ∃ o, MayOut w₂ ⟨Ψ₂, e⟩ o)
    (hn : w₂.Rows → ¬ DataRead w₂ ⟨Ψ, e⟩)
    (ihT : ∀ Ψ₂, FRel w₂ Ψ Ψ₂ → ElemCov w₂ ⟨Ψ₂, e⟩ t) : ElemCov w₂ ⟨Φ₂, .find l cond⟩ t := by
  rcases list_elem hn ihO hv hk with
    ⟨v', ts', Ψ₂, hm, hv', -, hrel, hk', hΨ⟩ | ⟨⟨o₂, h₂, hp₂⟩, Ψ₂, hl₂, hΨ⟩
  · by_cases hch : w₂.Changes ⟨Φ₂, l⟩
    · obtain ⟨o₂, h₂, hp₂⟩ := hfix hch
      exact ElemCov.lift (fun t' h' => ElemFrom.picked rfl h₂ hp₂
        (.list hm hv' (List.mem_of_getElem? hk')) h') (ihT Ψ₂ hΨ)
    · have hf₂ : ∀ k' t₂, k' < k → ts'[k']? = some t₂ →
          MayOut w₂ ⟨Φ₂.extend (.find l cond) t₂ (k' + 1), cond⟩ (.val (.bool false)) := by
        intro k' t₂ hk'' ht₂
        have hlt : k' < ts.length := lt_trans hk'' (List.getElem?_eq_some_iff.mp hk).1
        have ht' : ts[k']? = some ts[k'] := List.getElem?_eq_getElem hlt
        exact exact_bool (ihF k' _ t₂ hk'' ht' (hrel k' _ _ ht' ht₂))
      obtain ⟨o, ho⟩ := ihE Ψ₂ hΨ
      exact ElemCov.lift
        (fun t' h' => ElemFrom.found hm hv' hk' hf₂ (exact_bool (ihC Ψ₂ hΨ)) hch ho h')
        (ihT Ψ₂ hΨ)
  · exact ElemCov.lift (fun t' h' => ElemFrom.picked rfl h₂ hp₂ hl₂ h') (ihT Ψ₂ hΨ)

/-- **`fallback`**, source `ElemFrom.fallback hb hr ho ht` at `⟨Φ, given l (some e)⟩`, target
`⟨Φ₂, given l (some e)⟩` with `IRel` of the instances: `hr₂` is `req_target_none`, `ihE` is the
simulation of `ho` at `⟨Φ₂, e⟩`, `ihT` that of `ht` there. The fallback is in the frame of the place,
so the target place is fixed by the target `given`. -/
theorem sim_fallback {w₂ : World} {Φ Φ₂ : Frame} {l : Nat} {e : Expr} {t : Thunk}
    (hb : Φ.instance.argument l = none) (hI : IRel w₂ Φ.instance Φ₂.instance)
    (hr₂ : w₂.ctx.req (Φ₂.keyOf l) = none) (ihE : ∃ o, MayOut w₂ ⟨Φ₂, e⟩ o)
    (ihT : ElemCov w₂ ⟨Φ₂, e⟩ t) : ElemCov w₂ ⟨Φ₂, .given l (some e)⟩ t := by
  obtain ⟨o, ho⟩ := ihE
  exact ElemCov.lift (fun t' h' => ElemFrom.fallback ((IRel.argument_none hI l) hb) hr₂ ho h')
    ihT

end QuerySimElem

end Lemma.Ir
