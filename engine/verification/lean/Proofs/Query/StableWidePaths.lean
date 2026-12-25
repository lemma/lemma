module
public import Proofs.Query.StableWideShrink
public import Proofs.Query.DemandSited
public import Proofs.Paths.Run

/-! The widening world may generalize binder positions. Every row on
the path of a key it can request is still in the current request. -/

@[expose] public section
namespace Lemma.Ir

namespace DemandSited
open Ren FramesSitedProof QueryDepthW.Rank QueryFinitePattern

def madeCheck (c : Ctx) : Check where
  inst i := ∀ p, Key.Matches i.path p → c.PathMade p
  bind _ _ := True

theorem worldCheck_made {c : Ctx} {A : Annotations} (setup : Setup c A)
    (Ch : Place → Prop) : WorldCheck (c.wideningCh Ch) A (madeCheck c) where
  root := by
    intro p hit
    obtain rfl := matches_nil hit
    intro a l j rest eq
    have := congrArg List.length eq
    simp at this
  app _ held _ := by
    intro p hit
    obtain ⟨left,right,rfl,hl,hr⟩ := matches_append hit
    obtain ⟨q,site,rfl,hq,hs⟩ := matches_append hl
    obtain ⟨s,rfl,app⟩ := matches_one hs
    obtain rfl := seg_app app
    obtain ⟨ps,rfl,_⟩ := matches_positions hr
    intro a l j rest eq
    obtain ⟨rest',prev⟩ := row_before_app ps rest eq.symm
    exact held.instance'.holds q hq a l j rest' prev
  row {Φ l fb D m dd n} _ held _ _ _ _ req j bound := by
    change c.req (Φ.instance.path ++ [.label l]) = some (.rows n) at req
    have present : c.req (Φ.instance.path ++ [.label l]) ≠ none := by rw [req]; simp
    have nz : Segment.position 0 ∉ Φ.instance.path := by
      simpa using QuerySimGiven.no_zero_of_req setup.intake present
    intro p hit
    have eq := Key.eq_of_matches
      (show Segment.position 0 ∉ Φ.instance.path ++ [.label l,.position (j+1)] by simp [nz]) hit
    rw [eq]
    exact Ctx.pathMade_snoc_row.mpr
      ⟨held.instance'.holds _ (finP_matches_self nz),n,req,by omega,by omega⟩
  sup _ _ _ _ _ _ := by
    intro p hit
    obtain ⟨s,rfl,_⟩ := matches_one hit
    intro a l j rest eq
    have := congrArg List.length eq
    simp at this
    omega
  list _ _ _ _ _ := trivial
  pend _ := trivial

end DemandSited

open DemandSited Ren FramesSitedProof QueryDepthW.Rank

theorem SourceDemand.made {c : Ctx} {A : Annotations} {es : List Entry}
    {π : Place} {k : Key} (setup : Setup c A) (law : TotalLaw c es)
    (entry : HasEntry es π) (demand : SourceDemand c A π k) : c.PathMade k := by
  obtain ⟨e,he,rfl⟩ := entry
  obtain ⟨Φ,l,path,_,hit,_⟩ := demand
  have rank := ranked_widening setup (chOf c A)
  have check := worldCheck_made setup (chOf c A)
  have frames : ∀ ρ, Reaches (c.widening A) e.place ρ →
      GoodP (c.widening A) A ρ ∧ HoldF (madeCheck c) ρ.frame := by
    intro ρ reached
    induction reached with
    | here =>
      exact ⟨answer_good_widening setup _ law e he,
        answer_check setup law (worldCheck_made setup _) (fun _ _ => trivial) e he⟩
    | read _ read ih => exact ⟨(rank.read ih.1 read).1,hold_mayRead check rank read ih.1 ih.2⟩
  obtain ⟨p,last,rfl,hp,hl⟩ := matches_append hit
  obtain ⟨s,rfl,hs⟩ := matches_one hl
  obtain rfl := seg_label hs
  exact (Ctx.pathMade_snoc (by simp)).mpr ((frames _ path.reaches).2.instance'.holds p hp)

end Lemma.Ir
