module

public import Proofs.Query.RustAStepMet
public import Proofs.Query.WorldStep
public import Proofs.QueryCutWorld
public import Proofs.QueryRankLate

/-! **The worlds that `World::compute` runs in** (`Stage`): that of the requests that widen a
request (`stage_wide`), and one for each round of `World::ensure` over the requests that a plan may
accept, whose late reads give what the round before found. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Classical

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Ir.RecordJoin Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank
open Lemma.Link.QueryAStep (QWorld qWorld_widening)
open Lemma.Link.QuerySearch (SufficientAt)

/-- **A world that `compute` runs in**: its request is that of `c`, it is a family world in which the
rows of the request are fixed and witnesses are enough for a searched rule, a world with no late reads
is that of the requests that widen `c`, and one with late reads has what a plan may accept still to be
supplied. -/
structure Stage (c : Ctx) (w : Late.World) : Prop where
  setup : Setup c c.ann
  ctx : w.ctx = c
  fam : FamWorld w c.ann
  fixed : TS.RowsFixed w
  pinned : Record.RowsPinned w
  sufficient : ∀ (R : Place → ARec) (π : Place), Searched π.expr → SufficientAt w R π
  wide : ¬ w.cut → w = wide c
  supplies : w.cut → ∀ Φ l, w.Supplies Φ l ↔ (c.accepting c.ann).Supplies Φ l

theorem stage_wide {c : Ctx} (hS : Setup c c.ann) : Stage c (wide c) :=
  have W := qWorld_widening hS
  { setup := hS, ctx := rfl, fam := W.fam, fixed := W.fixed, pinned := W.pinned
    sufficient := W.sufficient, wide := fun _ => rfl, supplies := fun h => h.elim }

/-- **The world of a round of `World::ensure` over the requests that a plan may accept.** -/
theorem stage_round {c : Ctx} {n : Nat} (hS : Setup c c.ann)
    (hreq : c.req = fun _ => none)
    {O : Place → Outcome → Prop} {E : Place → Thunk → Prop} (T : Late.Table c n O E) :
    Stage c (Late.round c n O E) :=
  have R := T.round hS
  have hno : ∀ k, (Late.round c n O E).ctx.req k = none := R.req
  { setup := hS
    ctx := by
      show { c with req := fun _ => none } = c
      rw [← hreq]
    fam := R.fam
    fixed := by
      rintro Φ l fb o - - ⟨k, hk⟩
      rw [hno] at hk
      cases hk
    pinned := Record.rowsPinned_cut R.fam trivial
    sufficient := fun W _ hk => QuerySearch.sufficientAt_accepting hno W hk
    wide := fun h => absurd trivial h
    supplies := fun _ _ _ => Iff.rfl }

theorem Stage.qworld {c : Ctx} {w : Late.World} (hS : Stage c w) {R E : Place → ARec}
    (h : Record.LateTable w R E) : QWorld w c.ann :=
  ⟨hS.fam, hS.fixed, hS.pinned, hS.sufficient, fun hc p => ⟨_, h.late hc p⟩⟩

theorem Stage.req {c : Ctx} {w : Late.World} (hS : Stage c w) (hc : w.cut) (k : Key) :
    c.req k = none := by
  have := hS.fam.noReq hc k
  rwa [hS.ctx] at this

/-- The member of an instance that the operand of a projection may be is a good place. -/
theorem member_goodF {c : Ctx} {w : Late.World} (F : FamWorld w c.ann) {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} (hg : Late.GoodP w c.ann ⟨Φ, .project e l ds ty⟩) {J : Instance}
    (hJ : Late.MayOut w ⟨Φ, e⟩ (.val (.inst J))) {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[J.definition]? = some D) (hm : D.member l = some m) :
    Late.GoodP w c.ann ⟨J.frame l, m.expr⟩ := by
  have hge := (F.ranked.project hg).1
  have hf := Late.fact_of F hJ
  exact ⟨(member_good F.hyp (hf.goodI hge) (Late.project_inst F.hyp hg hf.out) hD hm).1, fun hc =>
    (hf.clean hc hge _ rfl).inst.frameOf _⟩

/-- The member of an instance that the operand of a projection may be is near the projection. -/
theorem member_near {c : Ctx} {w : Late.World} (F : FamWorld w c.ann) {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} (hg : Late.GoodP w c.ann ⟨Φ, .project e l ds ty⟩) {J : Instance}
    (hJ : Late.MayOut w ⟨Φ, e⟩ (.val (.inst J))) {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[J.definition]? = some D) (hm : D.member l = some m) :
    Near w c.ann ⟨Φ, .project e l ds ty⟩ ⟨J.frame l, m.expr⟩ :=
  ⟨member_goodF F hg hJ hD hm, Late.within_member F.ranked (F.ranked.project hg).1 hJ⟩

end Lemma.Link.WorldEnsure
