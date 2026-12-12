module
public import Proofs.Query.RoomLedgerCanon
public import Proofs.Query.RoomLedgerWalk
public import Proofs.Query.RoomLedgerWalkGlobCover

/-! The global walk classifies a child root using the objects charged at the table before insertion. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-- Use the object charge of the current table throughout a walk to a global child root. -/
def walkUnivAt (U : Univ) (T : List Key) : Univ :=
  { U with robj := fun _ => U.robj T, robjMono := fun _ _ _ => Finset.Subset.refl _ }

/-- The cover of an exact walk at the table before the child root is inserted. -/
def WalkCoverAt (U : Univ) (w : World) (T : List Key) (R : Key) : Prop :=
  WalkCover (walkUnivAt U T) w false R

open Lemma.Link.RoomCount

/-- A direct table allocation at a canonical instance of this global traversal. -/
def GlobalSlot (w : World) (units : List (Usize × Usize × Usize)) (T : List Key) (π : Place) : Prop :=
  ∃ I, WalkInst w I ∧ RootsFirst w T I.path ∧ GlobPlace w units I π

theorem globPlace_path {w units I π} (p : GlobPlace w units I π) : Place.path π = I.path := by
  cases p with
  | app | rows => rfl
  | size _ size => obtain ⟨_, _, _, rfl⟩ := size; rfl

theorem GlobalSlot.fixed {w units T π} (slot : GlobalSlot w units T π) : RootsFirst w T (Place.path π) := by
  obtain ⟨I, _, roots, p⟩ := slot
  rwa [globPlace_path p]

theorem GlobalSlot.extend {w units T T' π} (s : GlobalSlot w units T π) (pre : T <+: T') :
    GlobalSlot w units T' π := by
  obtain ⟨I, walk, roots, p⟩ := s
  exact ⟨I, walk, rootsFirst_prefix pre roots, p⟩

theorem GlobalSlot.ofEmpty {w units T π} (s : GlobalSlot w [] T π) : GlobalSlot w units T π := by
  obtain ⟨I, walk, roots, p⟩ := s
  refine ⟨I, walk, roots, ?_⟩
  cases p with
  | app e => exact .app e
  | rows d m read => exact .rows d m read
  | size _ sz => obtain ⟨_, h, _⟩ := sz; cases h

/-- The suffix of the physical table records every allocation, including slots absent
from the work stack or the returned set. -/
def WalkAlloc (w : World) (d l : Nat) (units : List (Usize × Usize × Usize)) (T : List Key)
    (old out : List Place) : Prop :=
  ∀ π ∈ out, π ∈ old ∨ (GlobalSlot w units T π ∧ (GlobalDem w d l π ∨ GlobalRead w d l π))

theorem WalkAlloc.trans {w d l units T T' ps mid out} (a : WalkAlloc w d l units T ps mid)
    (pre : T <+: T') (b : WalkAlloc w d l units T' mid out) : WalkAlloc w d l units T' ps out :=
  fun π mem => (b π mem).elim (fun prev => (a π prev).imp_right (fun h => ⟨h.1.extend pre,h.2⟩)) Or.inr

theorem WalkAlloc.index {w d l units T old out} (a : WalkAlloc w d l units T old out)
    (pre : old <+: out) (distinct : out.Nodup) {i : Nat} {π : Place} (slot : out[i]? = some π) :
    old[i]? = some π ∨ (old.length ≤ i ∧ GlobalSlot w units T π ∧ (GlobalDem w d l π ∨ GlobalRead w d l π)) := by
  rcases a π (List.mem_of_getElem? slot) with was | fresh
  · obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp was
    have same := (distinct.getElem?_inj (List.getElem?_eq_some_iff.mp slot).1).mp
      (slot.trans (getElem?_of_prefix pre atJ).symm)
    exact .inl (same.symm ▸ atJ)
  · by_cases hi : i < old.length
    · have atOld := List.getElem?_eq_getElem hi
      exact .inl (atOld.trans ((getElem?_of_prefix pre atOld).symm.trans slot))
    · exact .inr ⟨Nat.le_of_not_gt hi, fresh⟩

/-- A single table pays the occupied slots and every possible next lookup.
This is available before entering the children loop or a class walk. -/
def GlobalFunds (P : Program) (A : Annotations) (N : Nat) (w : World)
    (units : List (Usize × Usize × Usize)) (T : List Key) (ps : List Place) : Prop :=
  ∃ s : Finset Place, s.card ≤ Pid P A N ∧ (∀ p ∈ ps, p ∈ s) ∧ ∀ p, GlobalSlot w units T p → p ∈ s

theorem GlobalFunds.advance {P A N w d l units T old ps}
    (fund : GlobalFunds P A N w units T old) (growth : WalkAlloc w d l units T old ps) :
    GlobalFunds P A N w units T ps := by
  obtain ⟨s,cap,was,add⟩ := fund
  exact ⟨s,cap,fun p mem => (growth p mem).elim (was p) (fun h => add p h.1),add⟩

theorem GlobalFunds.child {P A N w units T ps} (fund : GlobalFunds P A N w units T ps) :
    GlobalFunds P A N w [] T ps := by
  obtain ⟨s,cap,was,add⟩ := fund
  exact ⟨s,cap,was,fun p slot => add p slot.ofEmpty⟩

theorem GlobalFunds.length {P A N w units T ps} (fund : GlobalFunds P A N w units T ps)
    (distinct : ps.Nodup) : ps.length ≤ Pid P A N := by
  obtain ⟨s,cap,old,_⟩ := fund
  exact (length_le_card distinct old).trans cap

/-- Restrict this invocation to the enclosing member's operands. The bound
was obtained before this restriction and covers all old slots, even off stack. -/
theorem GlobalFunds.operands {P A N w units T ps} (fund : GlobalFunds P A N w units T ps) (d l : Nat) :
    ∃ s : Finset Place, s.card ≤ Pid P A N ∧ (∀ p ∈ ps, p ∈ s) ∧
      (∀ p, GlobalSlot w units T p → (GlobalDem w d l p ∨ GlobalRead w d l p) → p ∈ s) ∧
      ∀ p ∈ s, p ∈ ps ∨ GlobalDem w d l p ∨ GlobalRead w d l p := by
  classical
  obtain ⟨s,cap,old,add⟩ := fund
  refine ⟨s.filter (fun p => p ∈ ps ∨ GlobalDem w d l p ∨ GlobalRead w d l p),
    (Finset.card_filter_le ..).trans cap,fun p mem => Finset.mem_filter.mpr ⟨old p mem,.inl mem⟩,
    fun p slot caller => Finset.mem_filter.mpr ⟨add p slot,.inr caller⟩,fun p mem => (Finset.mem_filter.mp mem).2⟩

/-- Changing only the physical allowance preserves the static planner charges. -/
theorem fits_slots {P A N U Dr base} (fits : UnivFits P A N U Dr base)
    {s : Finset Place} (cap : s.card ≤ Pid P A N) :
    UnivFits P A N {U with places := s} Dr base :=
  { fits with places := cap }

/-- A state before a global child root has only shorter roots, all first in the current table. -/
theorem globalPrefix_instance {w : World} {d l : Nat} {T : List Key} {R : Key}
    (h : GlobalRootAt w d l T R) {i : Nat} (hi : i < R.length) {J : Instance}
    {rs : List Place} (hj : AInstanceAt w (R.take i) J rs) : WalkInst w J ∧ RootsFirst w T J.path := by
  obtain ⟨f, κ, I, reads, n, -, reach, site, root, -, first, rfl⟩ := h
  have hn := root.le_length
  simp only [List.length_take, Nat.min_eq_left hn] at hi
  rw [List.take_take, Nat.min_eq_left hi.le] at hj
  have path := ainst_path hj
  rw [WalkInst, path]
  refine ⟨⟨⟨_, hj⟩, sited_prefix (b := κ.drop i) (by rwa [List.take_append_drop])
    (aInst_boundary hj)⟩, ?_⟩
  intro m hm
  obtain ⟨whole, hmle, ht⟩ := rootAt_take (hi.le.trans hn) hm
  rw [ht]
  exact first m whole (lt_of_le_of_lt hmle hi)

/-- A hit in the reached cache, a walk that needs a place, and a successful insertion all return
the ledger for the original universe. The walk uses the charge at T, even on insertion. -/
theorem global_class_at {nodes P A N U base Dr heap W w wid ps T rs ob} {images : Finset Place}
    {Ag : Annotations} {L : Limits} (E : Env w Ag L)
    (h64 : Usize.max = 2 ^ 64 - 1) (fits : UnivFits P A N U Dr base)
    (hn : WfExprs nodes) (ctx : WCtx nodes W.ctx w)
    (hw : WfHeap nodes heap) (small : CellsSmall heap)
    (rep : RequestRep heap W.ctx.request w.ctx.req) (site : SiteSpec nodes W.ctx w)
    (current : WorldLedger nodes P A N U base heap W w wid ps T rs ob U.places images)
    {root : Usize} {R : Key} {d l : Nat} (caller : GlobalRootAt w d l T R)
    (path : PathRep heap root.val R)
    (existsSite : ∃ dd, w.ctx.evidence.site (zeroToOne R) = some dd)
    (reached : wid = true → ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd → Ren.Reached w R dd)
    (cover : RootCover U w (WalkCoverAt U w T) T R)
    (length : (ins w T R).length ≤ Sw P A N)
    (objects : (U.robj (ins w T R)).card ≤ objectRoom P A N)
    (room : 4 * S P A N + 2 ≤ Usize.max) (allowed : ∀ p ∈ U.places, p ∈ ps ∨ GlobalDem w d l p ∨ GlobalRead w d l p) :
    eval.query.world.World.class_root W heap root ⦃ v =>
      (P.queryRoom A N ≤ roomCap → ClassTrace RootRun W heap root) ∧
      HeapExtends heap v.2.2 ∧ WfHeap nodes v.2.2 ∧ CellsSmall v.2.2 ∧
      v.2.1.ctx = W.ctx ∧ KeepsF W v.2.1 ∧ ∃ ps' ob', ps <+: ps' ∧ WalkAlloc w d l [] T ps ps' ∧
      match v.1 with
      | .Ok x => WorldLedger nodes P A N U base v.2.2 v.2.1 w wid ps' (ins w T R) rs ob' U.places images ∧
          PathRep v.2.2 x.val (firstMet w (ins w T R) R)
      | .Err q => WorldLedger nodes P A N U base v.2.2 v.2.1 w wid ps' T rs ob' U.places images ∧
          ∃ σ, PlaceRep nodes v.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin v.2.1 ps' σ ⦄ := by
  obtain ⟨walk, keys, zero, inst, mem, count⟩ := cover
  have fit : UnivFits P A N (walkUnivAt U T) Dr base := { fits with }
  have cov : RootCover (walkUnivAt U T) w (fun k => k = R) T R :=
    ⟨rfl, keys, zero, inst, mem, count⟩
  have localLedger : WorldLedger nodes P A N (walkUnivAt U T) base heap W w wid ps T rs ob U.places images :=
    ⟨current.rep, { current.ledger with }, current.mat, current.fams⟩
  have restore {heap' W' ps' T' ob'}
      (h : WorldLedger nodes P A N (walkUnivAt U T) base heap' W' w wid ps' T' rs ob' U.places images)
      (pre : T <+: T') (card : (U.robj T').card ≤ objectRoom P A N) :
      WorldLedger nodes P A N U base heap' W' w wid ps' T' rs ob' U.places images := by
    refine ⟨h.rep, { h.ledger with obj := ?_, robj := card }, h.mat, h.fams⟩
    intro o ho
    classical
    exact (h.ledger.obj o ho).imp_right (fun mem => Finset.union_subset_union (U.robjMono T T' pre) Finset.Subset.rfl mem)
  let B : WalkBudget := ⟨walkUnivAt U T, some images, some (GlobalSlot w [] T)⟩
  have tracked : WalkCover B w false R := by
    refine ⟨walk.1, fun i I hi atI => ?_⟩
    obtain ⟨k, reads, eq, reachedI⟩ := atI
    change k = R.take i at eq
    subst k
    obtain ⟨walkI, fixedI⟩ := globalPrefix_instance caller hi reachedI
    obtain ⟨apps, rows⟩ := walk.2 i I hi ⟨_, reads, rfl, reachedI⟩
    constructor
    · intro n next table label e found
      obtain ⟨frame, paid, key⟩ := apps n next table label e found
      exact ⟨frame, ⟨paid, I, walkI, fixedI, .app found⟩, key⟩
    · intro label next table
      obtain ⟨key, members⟩ := rows label next table
      refine ⟨key, fun D m hd hm hr => ?_⟩
      obtain ⟨frame, paid⟩ := members D m hd hm hr
      exact ⟨frame, paid, I, walkI, fixedI, .rows hd hm hr⟩
  let slots := fun (t : List Key) (_ : Key) (old out : List Place) =>
    old <+: out ∧ (t = T → ∀ π ∈ out, π ∈ old ∨ GlobalSlot w [] T π)
  refine spec_mono (class_root_ledger_spec hn fit hw small
    (walkLedger_transfer (B := B) (slots := slots) E h64 fit hn ctx room
      (fun k (eq : k = R) => eq ▸ tracked) (fun t _ _ _ _ pre growth =>
        ⟨pre, fun eq => eq ▸ growth (fun π s => eq.symm ▸ s.fixed)⟩))
    rep site localLedger path existsSite reached cov length current.ledger.robj room
    (fun _ _ _ => ⟨List.prefix_refl _, fun _ _ mem => .inl mem⟩)
    (fun _ slot => slot.2.fixed)) ?_
  rintro ⟨v, W', heap'⟩ ⟨trace,he, hw', hs, hc, hk, ps', ob', ⟨pre, origins⟩, result⟩
  have classify (inside : ∀ p ∈ ps', p ∈ U.places) : WalkAlloc w d l [] T ps ps' := by
    intro p mem
    by_cases was : p ∈ ps
    · exact .inl was
    · exact .inr ⟨(origins rfl p mem).resolve_left was,(allowed p (inside _ mem)).resolve_left was⟩
  refine ⟨trace,he, hw', hs, hc, hk, ps', ob', pre, ?_, ?_⟩
  · cases v <;> exact classify result.1.ledger.places
  cases v with
  | Ok x => exact ⟨restore result.1 (ins_prefix w T R) objects, result.2⟩
  | Err q => exact ⟨restore result.1 (List.prefix_refl _) current.ledger.robj, result.2⟩

end Lemma.Link.QueryWorld
