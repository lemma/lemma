module
public import Proofs.Query.LaterChecked
public import Proofs.Query.RecordSpace
public import Proofs.Query.OpenChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open WorldStorage WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride rep : Usize} {bound n : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}
    {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
    {state : M} {prior : List Event}

/-- Only a changed round copies records to the previous table. -/
def PassWork (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (W : eval.query.world.World) (h : heap.Heap) : Prop :=
  let u := { W with changed := false, made := alloc.vec.Vec.new Usize }
  LaterWork host m live bound u h ∧
  ∀ t g, u.round_places Lemma_irEvalQueryWorldRoundBuffer h () = ok (.Ok (),t,g,()) →
    t.changed = true → 4 * Lemma.Size.held t g + 1 ≤ bound

theorem ensure_round_checked (b : Lemma.Size.RetryHost host m live word entry place flag record row rep)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust)
    (inv : WorldRep nodes c w W h ps) (calm : Calm c n w C)
    (flags : ∀ (i : Nat) π, ps[i]? = some π → (W.finished.val[i]? = some true ↔ C π))
    (kept : ∀ π, C π → π ∈ ps) (wf : WfHeap nodes h)
    (work : PassWork host m live bound W h)
    (here : live state prior) (paid : Passed m prior) :
    W.ensure_round (RoundBuffer.Blanket host) h state ⦃ r =>
      RoundEnded m live prior (W.ensure_round Lemma_irEvalQueryWorldRoundBuffer h ()) r ⦄ := by
  let u := { W with changed := false, made := alloc.vec.Vec.new Usize }
  obtain ⟨R,ask⟩ := round_start inv flags kept
  unfold RoundEnded eval.query.world.World.ensure_round
  have visit : u.round_places (RoundBuffer.Blanket host) h state ⦃ r =>
      RoundEnded m live prior (u.round_places Lemma_irEvalQueryWorldRoundBuffer h ()) r ⦄ :=
    later_checked b links layout bytes stage fits precision calm.again work.1
      (k := 0#usize) .start R ask wf here paid
  refine spec_bind visit ?_
  rintro ⟨r,t,g,s⟩ ⟨xs,ax,ans⟩
  dsimp only [uncurry] at ans ⊢
  rcases ans with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,spec_ok,id]
    exact .stopped paid ax stop rfl
  have run := restore_three (u.round_places Lemma_irEvalQueryWorldRoundBuffer h ())
  rw [same,bind_ok] at run
  change u.round_places Lemma_irEvalQueryWorldRoundBuffer h () = ok (r,t,g,()) at run
  have spec := round_places_spec stage fits precision calm.again R ask wf
  unfold u at run
  rw [run,spec_ok] at spec
  simp only [run,uncurry,bind_ok]
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok val =>
    obtain ⟨qs,R1,-⟩ := spec
    dsimp only at R1
    cases changed : t.changed with
    | false =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,Bool.false_eq_true,↓reduceIte,spec_ok]
      exact .granted ax active pass rfl
    | true =>
      have cap := work.2 t g run changed
      have few : qs.length < bound := by
        unfold Lemma.Size.held at cap
        rw [R1.core.table.1.length_eq] at cap
        omega
      have copies : MadeCopies nodes g qs w t bound := fun _ _ _ _ _ _ _ recordAt =>
        (stored_record_space R1.core recordAt).trans (by omega)
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,↓reduceIte]
      refine WorldEnded.after_writes ax paid ?_
      refine spec_bind (b.records.open_round layout R1.core R1.making (R1.making.grew changed).1 copies few active pass) ?_
      rintro ⟨res,y,z⟩ ⟨ys,bill,out⟩
      dsimp only [uncurry] at out ⊢
      rcases out with ⟨alive,through,eq⟩ | ⟨reason,rfl,stop,-⟩
      · have openCall := restore_pair (t.open_round Lemma_irEvalQueryWorldRoundBuffer ())
        rw [eq,bind_ok] at openCall
        cases res <;> simp only [openCall,from_err,bind_ok,uncurry,spec_ok]
        all_goals exact .granted bill alive through rfl
      · simp only [id,from_err,bind_ok,spec_ok]
        exact .stopped pass bill stop rfl

end Lemma.Ir.Execution
