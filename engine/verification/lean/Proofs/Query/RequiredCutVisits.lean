module
public import Proofs.Query.VisitBudget
public import Proofs.Query.RequiredCutBudget
public import Proofs.Query.RequiredWork

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open RequiredLoop Lemma.Ir.AbsStep Lemma.Link.QueryContract

def AcceptingStorage (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (c : Ctx) (S : Start) (word entry place flag record slot part : Usize) (bound : Nat) :=
  let w := c.possible c.ann
  ∀ a, Stage (bare c) a → Seen a w c.ann S →
    RoundStorage host m live a (bare c) S word entry place flag record slot part
      (w.places c.ann S) (w.runs c.ann S) (w.width c.ann S) (w.listLen c.ann S) bound

theorem accepting_visits {ctx : context.Ctx} {es : List Entry} {e : Entry} {part link : Usize}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    (buffers : AcceptingStorage host m live c e.place.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1)) (G : Place → Prop) :
    CutVisits host m live bound nodes c (some c.rowDepth)
      ⟨capsOf (bare c) (c.possible c.ann) e.place.frame.start, ctx, e.place.frame.start, c.possible c.ann, G⟩
      ((c.possible c.ann).places c.ann e.place.frame.start) (requiredEnsureCost c e.place.frame.start) := by
  intro w W heap ps p π state prior stage cut calm R hp hm room active pass
  have hc : w.cut := cut.mpr rfl
  have hS' : Setup (bare c) (bare c).ann := QueryDepthW.TS.setup_none hS
  have counted := countable_possible hS (Works.entries_hold hS hT e he)
  have B : Bounds (c.possible c.ann) (bare c).ann e.place.frame.start _ _ _ _ _ _ :=
    bounds counted
  have hseen : ∀ {w : Late.World} {D : Place → Prop}, w.cut → Calm (bare c) c.rowDepth w D →
      Late.MadeTable w (bare c).ann e.place.frame.start →
      Seen w (c.possible c.ann) (bare c).ann e.place.frame.start := by
    intro w D hc hC hM
    obtain ⟨O, E, rfl, T⟩ := hC hc
    exact seen_round hS' T hM
  have seen := hseen hc calm R.table
  have buf := buffers w stage seen
  have few : ps.length < bound := by
    have length := R.rep.table.1.length_eq
    unfold owedCut held at room
    omega
  refine ensure_checked buf.buffers links buf.layout.arrays bytes stage (representable_none hrep)
    hδ R.rep calm R.wf hp hm.1 few ?_ active pass
  intro i u entered off
  have missing : ∀ j : Nat, ps[j]? = some π → W.finished.val[j]? ≠ some true := by
    intro j atJ ready
    obtain ⟨qs,inv,-,done,pos⟩ := (post_spec (world_id_rep R.rep R.wf hp)).out entered
    dsimp only at inv done pos
    have settled : WorldEnsure.Done u qs π := by rw [done]; exact ⟨j,atJ,ready⟩
    obtain ⟨r,atR,yes⟩ := settled
    have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atR).1 inv.table.2.1).mp
      (atR.trans pos.symm)
    rw [eq,off] at yes
    cases yes
  have hroom := made_room (X := Late.MadeP w c.ann e.place.frame.start)
    (fun h1 h2 => made_length (c := bare c) seen B h1 h2) R.rep R.made hm missing
  refine visit_work_of_priced (word := word) (entry := entry) (place := place) (flag := flag)
    (record := record) (slot := slot) (stride := part) (n := c.rowDepth) (t := 0)
    (c := bare c) (representable_none hrep) hδ B capsOf_caps (junctions_within _ _)
    (fun _ _ h => by cases h) (fun w' _ _ next calm' tbl => hseen (next.2.1 hc) calm' tbl)
    rfl (fun a s _ seen' => buffers a s seen') .perPlace stage R calm hp hm ?_ i u entered off
  simp only [visitChargePriced,ite_eq_left hc]
  have cost := Nat.le_mul_of_pos_left (requiredEnsureCost c e.place.frame.start)
    (show 0 < (c.possible c.ann).places c.ann e.place.frame.start - W.finished.val.count true from Nat.sub_pos_of_lt hroom)
  change 18 * (held W heap + weightedEnsureLen _ _ _ _ _ _ _ _ _ _ _) + 1 ≤ bound
  rw [← requiredEnsureCost_countable counted]
  unfold owedCut at room
  omega

end Lemma.Ir.Execution
