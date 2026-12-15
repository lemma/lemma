module
public import Proofs.Query.RoomCountCntMustSplitEnv

/-! Entering member and body sites during mixed evaluation. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

theorem entry_budget_frame (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {π : Place} (he : HasEntry es π) : GoodP (c.accepting A L) A π ∧ ForceFrame c A L es π.frame := by
  obtain ⟨e, mem, rfl⟩ := he
  exact ⟨answer_good_accepting hS _ hT e mem,
    OutcomeChain.ReachHold.monoF (fun _ _ => trivial) (fun _ _ _ _ h => Or.inr h)
      (answer_selected_frame hT mem).2, entry_cwm_accepting hS hT mem⟩

theorem site_child {w A Φ os e a K i p} (F : FamWorld w A L) (site : Site w A Φ os e a K)
    (part : e.parts[i]? = some p) (ordinary : e.bodyOp? = none ∨ i = 0) :
    Site w A Φ os p (a.parts.getD i default) K := by
  have pair := part_mem F.hyp site part
  have ranked := site.ranked F.hyp
  by_cases given : e.IsGiven
  · cases e <;> simp only [Expr.IsGiven] at given
    case given l fb =>
      cases fb with
      | none => simp [Expr.parts] at part
      | some f =>
        obtain ⟨ax, eq⟩ := one_part ranked.choose_spec.length_eq
        cases i with
        | zero =>
          cases part
          simpa [eq] using site_fallback site eq
        | succ i => simp [Expr.parts] at part
  · cases body : e.bodyOp? with
    | none => exact site_part site body given pair
    | some arg =>
      obtain ⟨l,b⟩ := arg
      obtain rfl := ordinary.resolve_left (by simp [body])
      rw [Expr.parts_of_bodyOp body] at part
      cases part
      have length := ranked.choose_spec.length_eq
      rw [Expr.parts_of_bodyOp body] at length
      obtain ⟨al,ab,eq⟩ := two_parts length
      simpa [eq] using site_operand site body eq

theorem child_count {P A N mode E e a i p} (part : e.parts[i]? = some p)
    (ordinary : e.bodyOp? = none ∨ i = 0) :
    kidB P A N mode E e a i = cntB P A N mode E p (a.parts.getD i default) := by
  cases e <;> simp only [kidB] <;> try solve | simp [partB, part]
  all_goals rcases ordinary with h | rfl
  all_goals first | cases h | simp [partB, part]

theorem BudgetEnv.project {E Φ os X ga} (env : BudgetEnv c A L es E Φ os X ga)
    {j : Instance} {l : Nat} {ds : Finset Nat} {a : Ann} {D : Definition} {m : MemberDecl}
    (ceiling : NotAbove a X) (defs : j.definition ∈ ds)
    (rank : (A.member j.definition l).rank < a.rank ∨
      RowOfW c.prog Φ j ∧ (A.member j.definition l).rank ≤ a.rank)
    (gi : GoodI (c.accepting A L) A j) (ty : InstTyW c.prog A j)
    (held : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (hd : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
    ReadBudget (c.accepting A L) es ⟨j.frame l,m.expr⟩ (projCnt A E l ds a) := by
  apply ReadBudget.mono _ (le_supOver defs)
  by_cases lower : (A.member j.definition l).rank < a.rank
  · simp only [lower, ↓reduceIte]
    exact env.low j l D m gi ty held made hd hm (lt_of_lt_of_le lower ceiling.rank_le)
  · obtain ⟨row, le⟩ := rank.resolve_left lower
    simp only [lower, ↓reduceIte]
    exact env.row j l D m row gi ty held made hd hm (le_trans le ceiling.rank_le)

theorem selected_body_site (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ : Frame} {os : List (Nat × Nat)} {l b : Expr} {a al ab : Ann} {t : Thunk} {n : Nat}
    (S : Site (c.accepting A L) A Φ os (.map l b) a (SelectedBind (c.accepting A L) es))
    (pa : a.parts = [al,ab]) (sel : SelectedEntry es Φ (.map l b) t (n+1))
    (he : HasEntry es ⟨Φ.extend (.map l b) t (n+1),b⟩) :
    Site (c.accepting A L) A (Φ.extend (.map l b) t (n+1)) ((al.rank,al.layer)::os) b ab
      (SelectedBind (c.accepting A L) es) ∧
    HoldF (CWM (c.accepting A L) (c.widening A L) A) (Φ.extend (.map l b) t (n+1)) := by
  obtain ⟨src, body, hb, e, mem, loc, v, ts, k, val, ls, index, eq⟩ := sel
  change some (l,b) = some (src,body) at hb
  cases hb
  have leg := answer_legitBind_widening hS hT (op := .map l b) rfl mem loc val ls index
  obtain ⟨_, _, h, selection⟩ := leg
  cases h
  have bf : BodyFrame (c.widening A L) Φ l t (k+1) := by
    rcases selection with zero | ⟨j, pos, nc, v', ts', read, ls', it⟩
    · exact Or.inl zero
    · exact Or.inr ⟨j, v', ts', pos, nc, read, ls', it⟩
  have gf := (answer_good_widening hS (chOf c A L) hT e mem).inv.2
  have lg := legitA_of_cw (entry_cw_widening hS hT mem)
  rw [loc] at gf lg
  obtain ⟨e', mem', loc'⟩ := he
  have gb := answer_good_widening hS (chOf c A L) hT e' mem'
  rw [loc', eq] at gb
  have site := site_body (famW_widening hS) (Site.mk S.occ gf lg) (l := l) (b := b) rfl pa bf gb
  have mixed := entry_budget_frame hS hT ⟨e', mem', loc'⟩
  rw [← eq] at site
  exact ⟨⟨site.occ, mixed.1.inv.2, mixed.2.selected⟩, mixed.2.made⟩

end Lemma.Link.RoomCount.MustSplit
