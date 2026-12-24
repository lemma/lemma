module
public import Proofs.Query.SplitExclusion

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π g ρ : Place} {k : Key}
  {ts : List Entry} {u : Outcome} {v : Value} {rs : List Place}

private theorem prim_frame {Φ : Frame} {op : Op} {args : List Expr} {w : World}
    (read : MayRead' w ⟨Φ,.prim op args⟩ ρ) : ρ.frame = Φ := by
  cases read with
  | step step _ mem =>
    cases step with
    | step s =>
      cases s
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
    | keys eq => simp at eq
  | listOf h | body h => simp [Expr.bodyOp?] at h
  | pick h => simp [Expr.picksFrom?] at h
  | keyElem h | keyPlace h => simp at h

private theorem name_frame {Φ : Frame} {l : Nat} {w : World}
    (read : MayRead' w ⟨Φ,.name l⟩ ρ) : ρ.frame = Φ.instance.frame l := by
  cases read with
  | step step _ mem =>
    cases step with
    | step s =>
      cases s
      rw [List.mem_singleton] at mem
      subst ρ
      rfl
    | keys eq => simp at eq
  | listOf h | body h => simp [Expr.bodyOp?] at h
  | pick h => simp [Expr.picksFrom?] at h
  | keyElem h | keyPlace h => simp at h

/-- A missing dependency excluded for the result of a successful
request must be excluded at each of its actual reads. A guard itself
can only be excluded if it has no such source demand. -/
theorem SourceExclusion.read {stop : Place → Prop}
    (rejected : ∀ q, stop q → ∀ value, Memo.ofEntries ts q ≠ some (.val value))
    (setup : Setup c A)
    (total : TotalLaw t ts) (hp : t.prog = c.prog)
    (exclude : SourceExclusion c stop g (GuardResult.classify (Memo.ofEntries ts g)) (fun q => SourceDemand c A q k) π)
    (demand : SourceDemand c A π k)
    (successAt : Memo.ofEntries ts π = some (.val v))
    (step : Step t (Memo.ofEntries ts) π rs (.val v))
    (occurs : ρ ∈ rs) (lookup : Memo.ofEntries ts ρ = some u)
    (read : MayRead' c.answerWorld π ρ) :
    MayRead' (c.widening A) π ρ ∧ (∃ x, u = .val x) ∧
      SourceExclusion c stop g (GuardResult.classify (Memo.ofEntries ts g)) (fun q => SourceDemand c A q k) ρ := by
  have ext := QueryTheorems.extends_refl c
  obtain ⟨σ,rel,sim⟩ := sim_mayRead (SimWorlds.answer setup setup ext)
    (simNoFallback_widening c A) read (simAgree_answer setup ext _) (simOkS_answer _)
    (PRel.refl _ _)
  have lift : ρ.frame = σ.frame → MayRead' (c.widening A) π ρ := by
    intro frames
    have same : ρ = σ := by
      have expr := rel.1
      cases ρ
      cases σ
      congr
    exact same.symm ▸ sim
  cases exclude with
  | absent h => exact absurd demand h
  | blocked h =>
    exact (rejected _ h _ successAt).elim
  | prim all =>
    refine ⟨lift ((prim_frame read).trans (prim_frame sim).symm),?_⟩
    have success := step
    cases step with
    | prim gets applied =>
      obtain ⟨arg,part,rfl⟩ := List.mem_map.mp occurs
      refine ⟨?_,all arg part⟩
      by_contra failed
      refine success.strictPart (p := arg) part ?_ v rfl
      intro o found x eq
      exact failed ⟨x,(Option.some.inj (lookup.symm.trans found)).trans eq⟩
  | «name» definition member sub =>
    refine ⟨lift ((name_frame read).trans (name_frame sim).symm),?_⟩
    cases step with
    | «name» d m found =>
      rw [hp,definition] at d
      cases d
      rw [member] at m
      cases m
      rw [List.mem_singleton] at occurs
      subst ρ
      exact ⟨⟨v,Option.some.inj (lookup.symm.trans found)⟩,sub⟩
  | branch guard yes no =>
    refine ⟨choice_read setup read,?_⟩
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | other _ failed => exact absurd rfl (failed v)
      | isTrue cond arm =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at occurs
        rcases occurs with rfl | rfl
        · exact ⟨⟨_,Option.some.inj (lookup.symm.trans cond)⟩,.absent guard⟩
        · exact ⟨⟨_,Option.some.inj (lookup.symm.trans arm)⟩,yes (by
            intro eq; rw [← hp] at eq; rw [eq.read total.1 cond]; rfl)⟩
      | isFalse cond rest =>
        cases rest with
        | default arm =>
          simp only [List.mem_cons,List.not_mem_nil,or_false] at occurs
          rcases occurs with rfl | rfl
          · exact ⟨⟨_,Option.some.inj (lookup.symm.trans cond)⟩,.absent guard⟩
          · exact ⟨⟨_,Option.some.inj (lookup.symm.trans arm)⟩,no (by
              intro eq; rw [← hp] at eq; rw [eq.read total.1 cond]; rfl)⟩

theorem SplitExclusion.read (setup : Setup c A) (valid : Setup t A)
    (total : TotalLaw t ts) (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (exclude : SplitExclusion c A g (GuardResult.classify (Memo.ofEntries ts g)) k π)
    (demand : SourceDemand c A π k)
    (successAt : Memo.ofEntries ts π = some (.val v))
    (step : Step t (Memo.ofEntries ts) π rs (.val v))
    (occurs : ρ ∈ rs) (lookup : Memo.ofEntries ts ρ = some u)
    (read : MayRead' c.answerWorld π ρ) :
    MayRead' (c.widening A) π ρ ∧ (∃ x, u = .val x) ∧
      SplitExclusion c A g (GuardResult.classify (Memo.ofEntries ts g)) k ρ := by
  refine SourceExclusion.read ?_ setup total hp exclude demand successAt
    step occurs lookup read
  intro q h x found
  exact h.noValue valid total hp hd ha rfl valid.empty_path _ found x rfl

end Lemma.Ir
