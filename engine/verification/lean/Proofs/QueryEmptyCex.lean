module
public import Proofs.QueryEmpty
public import Proofs.QueryRankWorldAnswer
public import Proofs.TotalExists

/-! The two-member counterexample in `eval/query/tests.rs`, for any plan containing
these root members. The first operand is read and the second decides the outcome. -/

@[expose] public section

namespace Lemma.Ir.EmptyQuery

open QueryDepthW.Rank QueryIrrelevance

variable {c : Ctx} {A : Annotations} {es : List Entry}
  {Φ : Frame} {l : Nat} {rs : List Place} {os : List Outcome}

/-- A conjunction ending in literal false reads its first operand and gives false. -/
theorem and_false (ha : IsAnswer c es) {x : Expr}
    (hj : GetJunction (Memo.ofEntries es) false [⟨Φ, x⟩, ⟨Φ, .boolean false⟩] rs os) :
    (⟨Φ, x⟩ : Place) ∈ rs ∧ junction false os = some (.val (.bool false)) := by
  cases hj with
  | hit h hd => simp [junction, hd]
  | next h hd hr =>
    refine ⟨by simp, ?_⟩
    cases hr with
    | hit h' hd' => simp [junction, hd']
    | next h' hd' =>
      obtain ⟨i, e, hi, hp, ho⟩ := RKA.entry_of_memo h'
      have hs := step_full ha hi
      rw [hp, ho] at hs
      generalize e.reads = reads at hs
      cases hs
      contradiction

theorem read_decided (hS : Setup c A) {D : Definition} {m : MemberDecl}
    (hd : c.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = some m) (hg : m.expr = .given l none)
    (ha : Φ.instance.argument l = none) (hz : Segment.position 0 ∉ Φ.instance.path)
    (hp : c.RootPlace ⟨Φ, .and [.name l, .boolean false]⟩) :
    Reach c A ⟨Φ, .and [.name l, .boolean false]⟩ (Φ.keyOf l) ∧
    ∀ k, ¬ SourceDemand c A ⟨Φ, .and [.name l, .boolean false]⟩ k := by
  obtain ⟨es, ht⟩ := totalExists_final _ _ hS
  obtain ⟨e, he, heq⟩ := ht.2.1 _ (.root hp)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hs := step_full ht.1 hi
  have hr := (answer_sound hS ht i e hi).2
  have hn := (sources_complete _ _ _ hS ht e he).mpr
  have hks := entry_rowsSited hS ht he l
  rw [heq] at hs hr hn hks
  generalize e.reads = reads at hs hr
  generalize e.outcome = o at hs hn
  have hstep := hs
  cases hs with
  | and hj ho =>
    obtain ⟨hx, hfalse⟩ := and_false ht.1 hj
    rw [hfalse] at ho
    cases ho
    refine ⟨?_, hn (by simp [Outcome.HasPresent, Outcome.sources])⟩
    obtain ⟨v, hv⟩ := Step.defd hstep _ hx
    obtain ⟨j, a, hj', hpa, -⟩ := RKA.entry_of_memo hv
    have hs' := step_full ht.1 hj'
    have hr' := (answer_sound hS ht j a hj').2
    rw [hpa] at hs' hr'
    generalize a.reads = ar at hs' hr'
    generalize a.outcome = ao at hs'
    cases hs' with
    | «name» hd' hm' hv' =>
      rw [hd] at hd'
      cases hd'
      rw [hm] at hm'
      cases hm'
      rw [hg] at hr'
      exact reach_key hS (Φ := Φ.instance.frame l) (l := l) (fb := none)
        (.read (.read .here (hr _ hx)) (hr' _ (by simp))) rfl ha (Frame.keyOf_no_zero hz) hks

/-- Supplying just the first operand is a widening. The same root target now
knows the key, though at empty the key was only in reach. -/
theorem newly_known (hS : Setup c A) {D : Definition} {m : MemberDecl} {out : Nat}
    (hd : c.prog.definitions[c.prog.root]? = some D)
    (hm : D.member l = some m) (hg : m.expr = .given l none)
    (hp : c.RootPlace ⟨c.rootInstance.frame out, .and [.name l, .boolean false]⟩)
    (hs : ∀ k, c.req k ≠ none ↔ k = [.label l]) :
    let π : Place := ⟨c.rootInstance.frame out, .and [.name l, .boolean false]⟩
    Widens c.empty c ∧ Known c A π [.label l] ∧ Reach c.empty A π [.label l] ∧
      ¬ (SourceDemand c.empty A π [.label l] ∨ Known c.empty A π [.label l]) := by
  have hf : ¬ c.evidence.KeyOfFallback c.prog [.label l] :=
    disjoint ⟨[], l, c.prog.root, D, m, rfl, (Ctx.sitesRight c _ _).mpr .root, hd, hm, hg⟩
  have hw : Widens c.empty c := by
    refine (widens_iff hS).mpr ?_
    intro k h
    by_contra hk
    exact hf ((hs k).mp hk ▸ h)
  have hz : Segment.position 0 ∉ (c.rootInstance.frame out).instance.path := by
    simp [Ctx.rootInstance, Instance.frame, Frame.instance, Instance.path]
  have hr := read_decided (Φ := c.rootInstance.frame out) hS hd hm hg rfl hz hp
  have h0 := read_decided (Φ := c.rootInstance.frame out) (setup hS.planned hS.ann) hd hm hg
    rfl hz hp
  exact ⟨hw, ⟨hr.1, .inl ((hs _).mpr rfl)⟩, h0.1,
    not_or.mpr ⟨h0.2 _, fun h => hf (known_iff.mp h).2⟩⟩

end Lemma.Ir.EmptyQuery
