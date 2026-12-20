module
public import Proofs.QueryRankWorldBase
public import Proofs.Common

/-! The rules of a place of the basic group:
the facts they share. A part of a good place that is no list operator, no `given`, no size and no
application is good and below it; what a strict operator gives from good values below a place is
below it; the elements of a good list are good. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## Parts -/

/-- A part of a good place, read in its frame, of an expression that is no list operator, no `given`,
no size and no application, is good and below it. -/
theorem RKB.part (H : TS.Hyp w A) {Φ : Frame} {e p : Expr} (hp : p ∈ e.parts)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hse : ∀ m u, e ≠ .sizeOf m u)
    (hap : ∀ f n args, e ≠ .apply f n args) (hG : GoodP w A ⟨Φ, e⟩) :
    GoodP w A ⟨Φ, p⟩ ∧ μ w A ⟨Φ, p⟩ < μ w A ⟨Φ, e⟩ := by
  obtain ⟨ht, hF⟩ := hG.inv
  obtain ⟨h1, h2⟩ := part_lt H hp hn hg hse ht (not_leaf (π := ⟨Φ, e⟩) hap hg)
  exact ⟨GoodP.mk (π := ⟨Φ, p⟩) h1 hF, h2⟩

/-- Places read among the parts of a good place are good and below it. -/
theorem RKB.reads_parts (H : TS.Hyp w A) {Φ : Frame} {e : Expr} {rs : List Place}
    (hG : GoodP w A ⟨Φ, e⟩) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hse : ∀ m u, e ≠ .sizeOf m u) (hap : ∀ f n args, e ≠ .apply f n args)
    (hsub : ∀ r ∈ rs, ∃ p ∈ e.parts, r = ⟨Φ, p⟩) :
    ∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A ⟨Φ, e⟩ := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := hsub r hr
  exact RKB.part H hp hn hg hse hap hG

/-! ## Outcomes read -/

/-- The outcomes of good reads below a place are below it. -/
theorem RKB.memo_out {M : Memo} {π : Place} {rs : List Place} (hm : RKMemo w A M rs)
    (hrd : ∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π) :
    ∀ r ∈ rs, ∀ o', M r = some o' → OutRk w A π o' :=
  fun r hr o' hM => ((hm r hr o' hM).2 (hrd r hr).1).mono (le_of_lt (hrd r hr).2)

theorem RKB.gets_get {M : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    ∀ (k : Nat) (o : Outcome), os[k]? = some o → ∃ p, ps[k]? = some p ∧ M p = some o
  | _, _, .nil, k, o, ho => by simp at ho
  | _, _, .cons h hr, k, o, ho => by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      exact ⟨_, rfl, h⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at ho ⊢
      exact RKB.gets_get hr k o ho

/-- A strict operator of good values below a place gives an outcome below it. -/
theorem RKB.strict_out {M : Memo} {κ : Place} {ps : List Place} {os : List Outcome}
    {f : List Value → Option Outcome} {o : Outcome} (hG : Gets M ps os)
    (hout : ∀ r ∈ ps, ∀ o', M r = some o' → OutRk w A κ o') (ho : strict os f = some o)
    (hf : ∀ vs, (∀ v ∈ vs, GoodV w A κ v) → ∀ v, f vs = some (.val v) → GoodV w A κ v) :
    OutRk w A κ o := by
  rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hfv⟩
  · intro v hv
    cases hv
  · intro v hv
    subst hv
    refine hf vs (fun x hx => ?_) v hfv
    obtain ⟨p, hp, hM⟩ := Lemma.Ir.Gets.mem_out hG _ (Lemma.Ir.BoundProof.mapM_value_mem hm x hx)
    exact hout p hp _ hM x rfl

/-! ## Good values -/

theorem RKB.range_inv {κ : Place} {a b : Value} (h : GoodV w A κ (.range a b)) :
    GoodV w A κ a ∧ GoodV w A κ b := by
  cases h with
  | range ha hb => exact ⟨ha, hb⟩

/-- A path below a path that is not at the rows that a request may yet give is not at them either,
when what follows does not start there. -/
theorem RKB.zero_append {R : Prop} {p q : Key} (hp : p.head? = some (.position 0) → R)
    (hq : q.head? ≠ some (.position 0)) : (p ++ q).head? = some (.position 0) → R := by
  cases p with
  | nil => intro h; exact absurd (by simpa using h) hq
  | cons a t => intro h; exact hp (by simpa using h)

/-! ## What the strict operators give -/

theorem RKB.rangeOut_good {κ : Place} {vs : List Value} {v : Value}
    (hvs : ∀ x ∈ vs, GoodV w A κ x) (h : rangeOut vs = some (.val v)) : GoodV w A κ v := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp [rangeOut] at h
  subst h
  have ha := hvs a (by simp)
  have hb := hvs b (by simp)
  unfold orderedRange
  split
  · exact .range hb ha
  · exact .range ha hb

theorem RKB.endOut_good {κ : Place} {b : Bool} {vs : List Value} {v : Value}
    (hvs : ∀ x ∈ vs, GoodV w A κ x) (h : endOut b vs = some (.val v)) : GoodV w A κ v := by
  unfold endOut at h
  split at h
  · rename_i lo hi
    obtain ⟨hlo, hhi⟩ := RKB.range_inv (hvs _ (List.mem_singleton_self _))
    simp only [Option.some.injEq, Outcome.val.injEq] at h
    subst h
    cases b
    · exact hlo
    · exact hhi
  · cases h

theorem RKB.memberOut_good {κ : Place} {vs : List Value} {v : Value}
    (h : memberOut vs = some (.val v)) : GoodV w A κ v := by
  unfold memberOut at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Outcome.val.injEq] at h
      subst h
      exact .bool
    · cases h
  · cases h

theorem RKB.appendOut_good {κ : Place} {vs : List Value} {v : Value}
    (hvs : ∀ x ∈ vs, GoodV w A κ x) (h : appendOut vs = some (.val v)) : GoodV w A κ v := by
  unfold appendOut at h
  split at h
  · rename_i a b
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Outcome.val.injEq] at h
    subst h
    have ha := RKB.asList_good (hvs a (by simp)) hx
    have hb := RKB.asList_good (hvs b (by simp)) hy
    refine .list fun t ht => ?_
    rcases List.mem_append.mp ht with ht | ht
    · exact ha t ht
    · exact hb t ht
  · cases h

theorem RKB.topOut_good {κ : Place} {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (hvs : ∀ x ∈ vs, GoodV w A κ x) (h : topOut c Φ vs = some (.val v)) : GoodV w A κ v := by
  unfold topOut at h
  split at h
  · rename_i l q
    obtain ⟨ts, hts, h⟩ := Option.map_eq_some_iff.mp h
    have hl := RKB.asList_good (hvs l (by simp)) hts
    split at h
    · simp only [Outcome.val.injEq] at h
      subst h
      exact .list fun t ht => hl t (List.mem_of_mem_take ht)
    · simp [Ctx.raise] at h
  · cases h

theorem RKB.lookupOut_good {κ : Place} {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (hvs : ∀ x ∈ vs, GoodV w A κ x) (h : lookupOut c Φ vs = some (.val v)) : GoodV w A κ v := by
  unfold lookupOut at h
  split at h
  · rename_i rows rest
    obtain ⟨ks, -, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · rename_i hex
      simp only [Outcome.val.injEq] at h
      subst h
      obtain ⟨key, hmem, -⟩ := hex.choose_spec
      have hk := hvs _ List.mem_cons_self
      cases hk with
      | keyed hi _ => exact .inst (hi _ hmem)
    · simp [Ctx.raise] at h
  · cases h

end Rank

end QueryDepthW

end Lemma.Ir
