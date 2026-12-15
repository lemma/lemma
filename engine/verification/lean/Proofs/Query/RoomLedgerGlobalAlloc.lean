module
public import Proofs.Query.RoomCountRenGlob
public import Proofs.Query.RoomLedgerWalkGlobRetry

/-! Counted ensure origins for the places interned during a global walk. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Ir.FramesSitedProof

variable {w : World} {entry src π : Place} {T : List Key}
  {A : Annotations} {L : Limits} {G : List Key → Prop}

/-- An ensure origin replayable at any admissible extension of this execution prefix. -/
def PrefixEns (kind : RunKind) (w : World) (entry : Place) (G : List Key → Prop)
    (T : List Key) (src : Place) : Prop :=
  ∀ Tf, T <+: Tf → G Tf → Ens kind w (firstMet w Tf) entry src

/-- A fresh lookup inside the global walk is charged to the visited given and
the physically traversed instance. Its roots are first along every extending table. -/
theorem prefixEns_walk (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {T0 : List Key}
    (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩) (grown : T0 <+: T)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩) {units : List (Usize × Usize × Usize)}
    (unitsOf : units.map RoomUnit.vals3 = if NUGate w.ctx.prog w.ctx.ann Φ.instance.definition l
      then Hnf.nameableUnits w.ctx.prog w.ctx.ann Φ.instance.definition l else [])
    {I : Instance} (instanceAt : WalkInst w I) (roots : RootsFirst w T I.path)
    (physical : GlobPlace w units I π) : PrefixEns .query w entry G T π := by
  intro Tf pre run
  obtain ⟨ens,can⟩ := visitOrigin_ens_canon E (met Tf run) good region (visit.prefix (grown.trans pre))
  exact ens_of_gwalk ens can opened (gWalk_of_globPlace unitsOf
    (walkC_of_rootsFirst (fun _ _ => rfl) instanceAt (rootsFirst_prefix pre roots)) physical)

/-- A physical walk slot remains canonical at every extension of the table
that fixed its instance path. -/
theorem walkSlot_canon (E : Env w A L) {Tf : List Key} (met : GoodMet w Tf)
    (pre : T <+: Tf) (fixed : RootsFirst w T (Place.path π)) :
    Canon w (firstMet w Tf) 0 π π := by
  apply canon_self (Place.path π).length 0 π (Nat.sub_le _ _)
  intro n root _
  have atRoot := rootsFirst_prefix pre fixed n root
  obtain ⟨d,site⟩ := (met _ (List.mem_of_find?_eq_some atRoot)).1
  exact ⟨sited_iff.mpr ⟨d,isRoot_site E site⟩,firstMet_find atRoot⟩

/-- A class walk visits the actual application or list of a sited instance.
The fixed path makes it an admissible global-walk operand in every extension. -/
theorem fixedWalk_ens_canon (E : Env w A L) {Tf : List Key} (met : GoodMet w Tf)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {T0 : List Key}
    (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩) (grown : T0 <+: Tf)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩) (origin : FixedWalkSlot w T π) (pre : T <+: Tf) :
    Ens .query w (firstMet w Tf) entry π ∧ Canon w (firstMet w Tf) 0 π π := by
  obtain ⟨root,site,demand,fixed⟩ := origin
  obtain ⟨ens,can⟩ := visitOrigin_ens_canon E met good region (visit.prefix grown)
  refine ⟨ens_of_gwalk ens can opened ?_,walkSlot_canon E met pre fixed⟩
  have instanceAt {k I rs} (reach : AInstanceAt w k I rs) (sub : k <+: root)
      (roots : RootsFirst w T I.path) : WalkC w (firstMet w Tf) I := by
    obtain ⟨suffix,eq⟩ := sub
    have hs := sited_prefix (eq ▸ site) (aInst_boundary reach)
    apply walkC_of_rootsFirst (fun _ _ => rfl) _ (rootsFirst_prefix pre roots)
    exact ⟨⟨rs,ainst_path reach ▸ reach⟩,ainst_path reach ▸ hs⟩
  cases demand with
  | app reach next found =>
    exact .app (instanceAt reach ((List.prefix_append ..).trans next) fixed) found
  | list reach next hd hm hr =>
    exact .list (instanceAt reach ((List.prefix_append ..).trans next) fixed) hd hm hr
  | elem reach _ hd hm hr pending => exact (walk_elem_ready E reach hd hm hr pending).elim

theorem memberWalk_ens_canon (E : Env w A L) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) {Φ : Frame} {l : Nat} {fb : Option Expr} {T0 : List Key}
    (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩) (grown : T0 <+: T)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    (physical : MemberWalkSlot w Φ.instance.definition l T π) {Tf} (ext : T <+: Tf) (met : GoodMet w Tf) :
    Ens .query w (firstMet w Tf) entry π ∧ Canon w (firstMet w Tf) 0 π π := by
  obtain ⟨units,hu,I,wi,roots,slot⟩ := physical
  exact ⟨prefixEns_walk E (fun _ h => h) good region visit grown opened hu wi roots slot Tf ext met,
    walkSlot_canon E met ext ((globPlace_path slot).symm ▸ roots)⟩

/-- All occupied indices at any iteration of the global tour. This includes
indices first allocated during an earlier retry or omitted from the read set. -/
theorem globalRun_physical {nodes old out} (E : Env w A L) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) {Φ : Frame} {l : Nat} {fb : Option Expr} {T0 : List Key}
    (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩) (grown : T0 <+: T)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    (history : GlobalRunSlots nodes w Φ.instance.definition l old out T) : GlobalPhysical w entry old out T := by
  intro i p atSlot
  rcases history i p atSlot with oldSlot | direct | ⟨t,after,pre,_,allocation⟩
  · exact .inl oldSlot
  · exact .inr (fun _ => memberWalk_ens_canon E good region visit grown opened direct)
  obtain ⟨dd,ll,W₀,h₀,W₁,h₁,W₂,h₂,q,id,σ,before,wid,_,_,_,_,_,_,_,_,_,_,_,turn⟩ := allocation
  exact .inr (fun _ ext met => fixedWalk_ens_canon E met good region visit (grown.trans ext)
    opened (turn.producer E) (pre.trans ext))

end Lemma.Link.QueryTop
