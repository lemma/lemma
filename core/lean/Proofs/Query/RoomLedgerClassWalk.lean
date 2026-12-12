module
public import Proofs.Query.RoomLedgerWalkGlobClass

/-! Physical application and row-list lookups made by a canonicalization walk. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Ir.Room

private theorem walkable_site {P ev k d} (site : Site P ev k d) : walkable k = true := by
  induction site with
  | root => rfl
  | app _ _ ih => rw [walkable_append _ ih]; rfl
  | row _ _ _ _ _ _ ih => rw [walkable_append _ ih]; rfl

/-- On a sited path every label reached by the walk has its position segment. -/
theorem classWalk_position_of_walkable {w R i l} (site : Sited w R)
    (prefixWalk : walkable (R.take i) = true) (label : R[i]? = some (.label l)) :
    ∃ j, R[i+1]? = some (.position j) := by
  obtain ⟨q,d,matchesPath,atSite⟩ := site
  have full := (walkable_matches _ _ matchesPath).trans
    (walkable_site ((Ctx.sitesRight w.ctx _ _).mp atSite))
  by_contra! noPos
  have bad := noStep_label label noPos (R.drop i)
    (by have := (List.getElem?_eq_some_iff.mp label).1; simp; omega) (List.prefix_refl _)
  rw [← List.take_append_drop i R, walkable_append _ prefixWalk, bad] at full
  contradiction

theorem classWalk_position {w R i l} (site : Sited w R) {I rs}
    (atI : AInstanceAt w (R.take i) I rs) (label : R[i]? = some (.label l)) :
    ∃ j, R[i+1]? = some (.position j) :=
  classWalk_position_of_walkable site (ainst_walkable atI) label

/-- The non-ID costs of a walk. Its operand slots come from the caller
at the compatible table, independently of these object allocations. -/
def WalkObjects (U : Univ) (w : World) (wild : Bool) (R : Key) : Prop :=
  (∀ T, SObj.inst (.mk w.ctx.prog.root [] []) ∈ U.obj ∨
    SObj.inst (.mk w.ctx.prog.root [] []) ∈ U.robj T) ∧
  ∀ i I, i < R.length → WAt w wild (R.take i) I →
    (∀ n, R[i]? = some (.application n) → ∀ T l e,
      w.ctx.evidence.application I.definition n = some (l,e) →
      (SObj.frame (I.frameOf l) ∈ U.obj ∨ SObj.frame (I.frameOf l) ∈ U.robj T) ∧
      (SObj.key (I.path ++ [.application n]) ∈ U.obj ∨ SObj.key (I.path ++ [.application n]) ∈ U.robj T)) ∧
    (∀ l, R[i]? = some (.label l) → ∀ T,
      (I.argument l = none → SObj.key (I.path ++ [.label l]) ∈ U.obj ∨
        SObj.key (I.path ++ [.label l]) ∈ U.robj T) ∧
      ∀ D m, w.ctx.prog.definitions[I.definition]? = some D → D.member l = some m →
        w.RowsRead I l m → SObj.frame (I.frame l) ∈ U.obj ∨ SObj.frame (I.frame l) ∈ U.robj T)

/-- Expose the origins at the actual walk lookups. A hit in recall at a fixed
operand cannot materialize the record of a distinct canonical endpoint. -/
theorem classWalkLedger_holds {nodes P A N U Dr base ctx w wid Wk} {A' L}
    (E : Demand.Env w A' L) (h64 : Usize.max = 2 ^ 64 - 1) (fits : StaticFits P A N U Dr base)
    (hn : WfExprs nodes) (hc : WCtx nodes ctx w) (room : 4 * S P A N + 2 ≤ Usize.max)
    (bound : SlotBound P A N U) (cover : ∀ t R, Wk R → R ∈ U.reached t → WalkObjects (walkUnivAt U t) w false R) :
    CurrentWalk nodes P A N U base ctx w wid Wk := by
  intro t0 W heap ps T rs ob root R hctx request hw small ledger path family fund
  subst T
  let B : WalkBudget := ⟨walkUnivAt (U.current t0) t0, none, some (fun p => Sited w R → WalkDem w (ToRoot R) p)⟩
  have cov := cover t0 R family.1 family.2.1
  have tracked : WalkCover B w false R := by
    refine ⟨cov.1,fun i I hi atI => ?_⟩
    obtain ⟨apps,rows⟩ := cov.2 i I hi atI
    obtain ⟨k,reads,eq,reached⟩ := atI
    change k = R.take i at eq
    subst k
    constructor
    · intro n next t l e found
      obtain ⟨frame,key⟩ := apps n next t l e found
      have demand := WalkDem.app (K := ToRoot R) reached
        (by simpa [ToRoot,List.take_add_one,next] using List.take_prefix (i+1) R) found
      exact ⟨frame,⟨family.2.2.2 _ demand,fun _ => demand⟩,key⟩
    · intro l next t
      obtain ⟨key,members⟩ := rows l next t
      refine ⟨key,fun D m hd hm hr => ?_⟩
      have frame := members D m hd hm hr
      obtain ⟨j,pos⟩ := classWalk_position family.2.2.1 reached next
      have demand := WalkDem.list (K := ToRoot R) (j := j) reached
        (by simpa [ToRoot,List.take_add_one,next,pos,List.append_assoc] using List.take_prefix (i+1+1) R) hd hm hr
      exact ⟨frame,family.2.2.2 _ demand,fun _ => demand⟩
  have localLedger : WorldLedger nodes P A N B.toUniv base heap W w wid ps t0 rs ob :=
    ⟨ledger.rep, {ledger.ledger with}, ledger.mat, ledger.fams⟩
  have fit : UnivFits P A N B.toUniv Dr base := { fits.current bound t0 with }
  refine spec_mono (walkLedger_transfer (B := B) (slots := classWalkSlots w) (Wk := (· = R))
    E h64 fit hn hc room (fun _ eq => eq ▸ tracked) ?_ W heap ps t0 rs ob root R hctx request
    hw small localLedger path rfl trivial) ?_
  · intro t k old out eq pre growth
    subst k
    refine ⟨pre,fun site fixed p inside => ?_⟩
    exact (growth (fun x origin => fixed x (origin site)) p inside).imp_right (· site)
  · rintro r ⟨walkRun,reads,ext,wf,small',ctx',keep,classes,cache,out,objs,growth,after,result⟩
    exact ⟨walkRun,reads,ext,wf,small',ctx',keep,classes,cache,out,objs,growth,
      ⟨after.rep,{after.ledger with},after.mat,after.fams⟩,result⟩

end Lemma.Link.QueryWorld
