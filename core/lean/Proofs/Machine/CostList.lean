module
public import Proofs.TypeSound.Main4
public import Proofs.Explains
public import Proofs.ProvenanceTheorem
public import Proofs.Determinism
public import Proofs.Bound
public import Specification.Link.Steps

/-! Package M1 (cost): the list or table that an entry of an answer holds has at most `longest`
elements. The places of an answer are places of the nodes of the roots or sizes (the cover), and a node
holds a list of at most the length that its evidence says (`within_answer`), which no program that is
not too large has above `longest`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem ofEntries_exists {es : List Entry} {x : Place} {v : Outcome}
    (h : Memo.ofEntries es x = some v) : ∃ e ∈ es, e.place = x ∧ e.outcome = v := by
  unfold Memo.ofEntries at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha, rfl⟩

/-- The rule of an entry of an answer is a rule from the memo of the whole answer. -/
theorem step_of_answer {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {i : Nat} {e : Entry}
    (hi : E[i]? = some e) : Step c (Memo.ofEntries E) e.place e.reads e.outcome := by
  refine Step.congr (hE.2 i e hi) ?_
  intro r hr
  obtain ⟨x, hx⟩ := Step.defd (hE.2 i e hi) r hr
  rw [hx, Memo.ofEntries_prefix hx]

end Lemma.Ir

namespace Lemma.Machine

open Lemma.Ir Classical Lemma.Ir.BoundProof

/-- The evidence of a part of an annotation is one of its parts. -/
theorem children_ann {F : Nat} {b : Bool} {a : Ann} {e : Expr} {x : Expr × Ann × Nat × Bool}
    (h : x ∈ Expr.children F b a e) : x.2.1 ∈ a.parts := by
  unfold Expr.children at h
  cases hb : e.bodyOp? with
  | none =>
    rw [hb] at h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact (List.of_mem_zip hp).2
  | some bo =>
    rw [hb] at h
    simp only at h
    split at h
    · rename_i al ab hps
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [hps]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (List.of_mem_zip hp).2

theorem occFuel_within {N : Nat} : ∀ (k F : Nat) (b : Bool) (a : Ann) (e : Expr), Ann.Within N a →
    ∀ x ∈ Expr.occFuel k F b a e, Ann.Within N x.2.2.2
  | 0, F, b, a, e, ha, x, hx => by simp [Expr.occFuel] at hx
  | k + 1, F, b, a, e, ha, x, hx => by
    rw [Expr.occFuel_succ] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
      cases ha with
      | node hl hp =>
        exact occFuel_within k _ _ _ _ (hp _ (children_ann hc)) x hxc

theorem listLen_sizeOut {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) : o.listLen = 0 := by
  cases oe with
  | violation S hS =>
    simp only [sizeOut, Option.some.injEq] at h
    subst h
    rfl
  | val v =>
    simp only [sizeOut] at h
    cases hn : numOf v with
    | none => simp [hn] at h
    | some q =>
      rw [hn] at h
      simp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold Ctx.raise
        rfl
      · simp only [Option.some.injEq] at h
        subst h
        cases v <;> simp_all [numOf, Outcome.listLen]

theorem listLen_sizeOf {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {e : Entry} (he : e ∈ E)
    {m u : Nat} (hu : e.place.expr = .sizeOf m u) : e.outcome.listLen = 0 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hstep := hE.2 i e hi
  generalize Memo.ofEntries (E.take i) = M at hstep
  rcases hp : e.place with ⟨Φ, ex⟩
  rw [hp] at hu hstep
  simp only at hu
  subst hu
  generalize e.reads = rs at hstep
  generalize e.outcome = o at hstep ⊢
  cases hstep with
  | sizeOf hΦ hD hsz h ho => exact listLen_sizeOut ho

theorem listLen_le_lenOf (o : Outcome) : o.listLen ≤ lenOf (some o) := by
  cases o with
  | violation S h => simp [Outcome.listLen, lenOf]
  | val v => cases v <;> simp [Outcome.listLen, lenOf, Value.asList?]

/-- A list or table that an entry of an answer holds has at most `longest` elements. -/
theorem listLen_le_longest {c : Ctx} {A : Annotations} {L : Limits} {E : List Entry}
    (hS : Setup c A L) (hA : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) :
    ∀ e ∈ E, e.outcome.listLen ≤ longest := by
  intro e he
  have hM := Memo.ofEntries_of_mem hA.1 he
  rcases answer_cover hS hA hall e he with h | h
  · obtain ⟨d, D, ro, n, hD, hro, hn, Φ, hΦ, hπ⟩ := mem_rootPlaces.mp h
    have h1 := within_answer hA hall hS d D hD ro hro n hn Φ hΦ
    rw [← hπ, hM] at h1
    have hroot : Ann.Within longest ro.2.2 := by
      by_contra hno
      apply hS.planned.hsmall
      unfold TooLarge
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, D, hD, Or.inr (Or.inr (Or.inr ⟨ro.2, ?_, hno⟩))⟩))))
      exact List.mem_map_of_mem hro
    have h2 : (n.1, n.2.1, n.2.2.1, n.2.2.2.1) ∈
        Expr.occFuel (SizeOf.sizeOf ro.2.1 + 1) (c.prog.framesOf A L.rows d) false ro.2.2 ro.2.1 := by
      rw [← occS_map]
      exact List.mem_map_of_mem (f := fun n => (n.1, n.2.1, n.2.2.1, n.2.2.2.1)) hn
    have h3 := occFuel_within _ _ _ _ _ hroot _ h2
    cases h3 with
    | node hl _ => exact (listLen_le_lenOf e.outcome).trans (h1.trans hl)
  · obtain ⟨d, D, j, t, r, -, -, -, -, hπ⟩ := mem_sizeOfPlaces.mp h
    have := listLen_sizeOf hA he (m := t.measure) (u := r.name) (by rw [hπ])
    omega

/-- A list or table that a rule from the memo of an answer gives, for a place that an answer of the
plan has an entry for, has at most `2^30` elements: the rule agrees with the entry of that answer. -/
theorem listLen_of_step {c : Ctx} {L : Limits} {es E : List Entry} (hS : Setup c c.ann L)
    (hes : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i)
    {π : Place} (hent : HasEntry E π) {rs : List Place} {o : Outcome}
    (hst : Step c (Memo.ofEntries es) π rs o) : o.listLen ≤ 2 ^ 30 := by
  obtain ⟨e, he, rfl⟩ := hent
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hagree : (Memo.ofEntries es).Agree (Memo.ofEntries E) := by
    intro x o1 o2 h1 h2
    obtain ⟨a, ha, hax, hao⟩ := ofEntries_exists h1
    obtain ⟨b, hb, hbx, hbo⟩ := ofEntries_exists h2
    rw [← hao, ← hbo]
    exact (determinism c es E hes hE a ha b hb (hax.trans hbx.symm)).1
  have := (Step.det hagree hst (step_of_answer hE hi)).2
  rw [this]
  have h2 := listLen_le_longest hS hE hall e he
  have h3 : longest ≤ 2 ^ 30 := by unfold longest; norm_num
  omega

end Lemma.Machine
