module
public import Proofs.Query.RoundStartChecked
public import Proofs.Query.ComputeBudgetChecked

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record
open Lemma.Ir.RecordJoin

variable {C : Caps} {ctx : eval.context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
  {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {wd : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

open Lemma.Ir.Execution (RoundPrefix)
variable {D : Place → Prop} {st : List Nat}

/-- Every intermediate top sees the unspent part of the initial round's
allowance. This includes the return to a suspended caller. -/
theorem Sized.prefix_priced (mode : RetryMode) (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps st)
    {dst : eval.query.world.World} {hp : eval.heap.Heap} (reached : RoundPrefix wd heap dst hp) :
    ∃ qs ss, Sized C ctx nodes c w w₀ S D dst hp qs ss ∧
      mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
        dst hp qs ss ≤
      mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
        wd heap ps st := by
  induction reached with
  | start => exact ⟨_,_,Z,le_rfl⟩
  | @visit W1 heap1 top W2 heap2 prior atTop step ih =>
    obtain ⟨ps1,st1,Z1,hm1⟩ := ih
    have ho := NeedStackSpec.top_spec Z1.rep.stack
    rw [atTop,spec_ok] at ho
    obtain ⟨rest, rfl⟩ : ∃ rest, st1 = top.val :: rest := by
      cases st1 with
      | nil => simp at ho
      | cons a l => simp at ho; subst ho; exact ⟨l, rfl⟩
    obtain ⟨τ, hτ, hmτ⟩ := Z1.stack _ List.mem_cons_self
    have hr := round_step_spec hS hrep hδ hag Z1.rep Z1.wf hτ Z1.asked
    rw [step,spec_ok] at hr
    obtain ⟨g,d,hg0,hd0,⟨-,f2⟩,m2,h2⟩ :=
      (round_step_size_priced hS hrep hδ hag hs B hC he ht Z1.rep Z1.wf Z1.asked hτ hmτ
        Z1.made Z1.elems Z1.held
        ⟨mode.rate w₀ c.ann S C e P N τ,mode.floor hC B e τ⟩).out step
    dsimp only at hr f2 m2 h2
    have hfree := Z1.free hs B
    obtain ⟨σ, hσ, -, hf⟩ := Z1.rep.todo _ List.mem_cons_self
    cases hσ.symm.trans hτ
    have hf' : W1.finished.val[top.val]? ≠ some true := fun h => by rw [hf] at h; cases h
    rw [← askCap_at (A := c.ann) hτ] at hd0
    have y2 := f2.size
    obtain ⟨ps2, st2, R2, hask2, H2, hfur, hbr, -⟩ := hr
    obtain ⟨hE2, hG⟩ := h2 _ rfl
    have Z2 := Z1.step hs hτ R2 hask2 H2 hbr f2.caps hE2
    have hlt := stepsLeft_lt (rest := rest) hfree (Z2.free hs B) hfur
    have hle := mode.step (C := C) (e := e) (N := N) (k := stepAdds C e c.requestPaths t P N W K)
      (M := metLen W K) hlt hg0 m2 H2.places hτ hf' hd0 hG Z2.rep.core.table.2.1 B.places.1 (Z2.paid hs)
    refine ⟨_,_,Z2,le_trans ?_ hm1⟩
    unfold RetryMode.due
    omega

theorem Sized.prefix (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps st)
    {dst : eval.query.world.World} {hp : eval.heap.Heap} (reached : RoundPrefix wd heap dst hp) :
    ∃ qs ss, Sized C ctx nodes c w w₀ S D dst hp qs ss ∧
      due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
        dst hp qs ss ≤
      due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
        wd heap ps st :=
  Sized.prefix_priced .uniform hS hrep hδ hag hs B hC he ht Z reached

open Lemma.Ir.Execution (ReadBudget LateBudget stored_record_space record_parts_space)
open Lemma.Link.WorldId

theorem known_reads (K0 : Known nodes c w R E id.val wd heap ps) {bound : Nat}
    (space : 4 * held wd heap ≤ bound) : ReadBudget wd ps R bound :=
  fun i π hi done src hs => by
    obtain ⟨full,res,atPlace⟩ := K0.recs i π src hi done hs
    simpa only [recSize,res.fields.2.1,res.fields.2.2.1] using
      (stored_record_space K0.core atPlace).trans space

theorem known_previous (K0 : Known nodes c w R E id.val wd heap ps) {bound : Nat}
    (space : 4 * held wd heap ≤ bound) (cut : w.cut) (allowed : Place → Prop) :
    LateBudget wd E allowed bound := by
  intro ρ eligible src member
  have inv := K0.core
  have values : (E ρ).size ≤ 4 * heap.cells.val.length + ps.length := by
    by_cases mem : ρ ∈ ps
    · obtain ⟨i,hi⟩ := List.getElem?_of_mem mem
      have lt : i < wd.prev.val.length := by
        rw [inv.prevLen]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨rep,ways,-⟩ := K0.prev cut i ρ _ hi (List.getElem?_eq_getElem lt)
      exact (record_parts_space rep ways).1
    · rw [K0.fresh cut ρ mem]
      exact Nat.zero_le _
  have indices : src.reads.items.val.length + src.ways.items.val.length ≤
      ps.length + wd.ways.ways.val.length := by
    rcases List.mem_cons.mp member with rfl | old
    · obtain ⟨-, -, ways, reads⟩ := Classical.choose_spec emptyRec_exists
      unfold emptyRec
      rw [ways,reads]
      exact Nat.zero_le _
    · obtain ⟨i,hi⟩ := List.getElem?_of_mem old
      have lt : i < ps.length := by rw [← inv.prevLen]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨a,rep,-,ways,-⟩ := inv.prev i _ src (List.getElem?_eq_getElem lt) hi
      exact (record_parts_space rep ways).2
  unfold held at space
  rw [inv.table.1.length_eq] at space
  unfold recSize
  omega

end Lemma.Size
