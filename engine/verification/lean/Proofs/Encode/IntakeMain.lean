module
public import Proofs.Encode.IntakeLoop
public import Proofs.Paths.Accept

/-! The loop of `intake` over the entries of the request. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir Lemma.Link.PathsSpec

/-- The entry `t` is of a member that a request can supply, and the request makes every row on its
key. -/
def GoodEntry (c : Ctx) (heap : eval.heap.Heap) (rq : eval.request.Request) (t : Nat) : Prop :=
  ∀ e, rq.entries.val[t]? = some e → ∀ k, PathRep heap e.1.val k →
    c.evidence.KeyOf c.prog k ∧ c.PathMade k

/-- Every entry that counts is good. -/
def AllGood (c : Ctx) (heap : eval.heap.Heap) (rq : eval.request.Request) : Prop :=
  ∀ t < rq.entries.val.length, FirstEntry rq.entries.val t → GoodEntry c heap rq t

theorem intake_loop_spec_bounded {M : Type} {ops : eval.paths.PathBuffer M}
    {limit : Nat} (model : PathModel ops limit) {state : M} (active : model.live state)
    {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) {c : Ctx} (E : PEnv nodes ctx heap c) (paths : eval.paths.Paths)
    (ps : List Usize) (I : PathsInv ctx heap c paths ps) (bound : heap.cells.val.length ≤ limit) :
    eval.intake.check_loop ops (.Ok true) ctx.program.exprs ctx.program.definitions ctx.program.measures
      ctx.program.root ctx.annotations ctx.tables ctx.request.values ctx.request.entries
      ctx.request.first heap state ctx.request.entries paths 0#usize ⦃ r =>
        match r.1 with
        | .Err reason => model.stopped r.2 reason
        | .Ok b => model.live r.2 ∧ (b = true → AllGood c heap ctx.request) ∧
          (b = false → ¬ AllGood c heap ctx.request) ⦄ := by
  unfold eval.intake.check_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.result.Result Bool eval.storage.Stop × M × eval.paths.Paths × Usize) =>
      ctx.request.entries.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ ctx.request.entries.val.length ∧
      match q.1 with
      | .Err reason => model.stopped q.2.1 reason
      | .Ok ok => model.live q.2.1 ∧ (∃ ps', PathsInv ctx heap c q.2.2.1 ps') ∧
        (ok = true → ∀ t < q.2.2.2.val, FirstEntry ctx.request.entries.val t →
          GoodEntry c heap ctx.request t) ∧
        (ok = false → ¬ AllGood c heap ctx.request))
  · rintro ⟨outcome, host, paths1, i⟩ ⟨hi,inv⟩
    simp only at hi inv ⊢
    unfold eval.intake.check_loop.body
    cases outcome with
    | Err reason => exact (spec_ok _).mpr inv
    | Ok ok1 =>
      obtain ⟨alive,⟨ps',I'⟩,hT,hF⟩ := inv
      cases ok1 with
      | false =>
        exact (spec_ok _).mpr ⟨alive,fun h => by simp at h,fun _ => hF rfl⟩
      | true =>
        simp only
        have hTall := hT rfl
        by_cases hc : i < alloc.vec.Vec.len ctx.request.entries
        · have hc' : i.val < ctx.request.entries.val.length := by
            simpa [alloc.vec.Vec.len] using hc
          simp only [hc, ↓reduceIte]
          step as ⟨key, i2e, hent⟩
          have hei : ctx.request.entries.val[i.val]? = some (key, i2e) := by
            rw [List.getElem?_eq_getElem hc', ← hent]
          obtain ⟨j, hj, hjF⟩ := firstEntry_of_entry (rq := ctx.request) E.req.2.2 hei
          refine spec_bind (given_first_entry ctx.request key) ?_
          intro o ho
          obtain ⟨j', rfl⟩ : ∃ j', o = some j' := by
            cases o with
            | none => rw [hj] at ho; simp at ho
            | some j' => exact ⟨j', rfl⟩
          simp only []
          have hjj : j'.val = j := by rw [hj] at ho; simpa using ho
          have hFirst : FirstEntry ctx.request.entries.val i.val ↔ ¬ (j' != i) = true := by
            rw [← hjF, ← hjj]
            simp only [bne_iff_ne, ne_eq, Decidable.not_not]
            exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]⟩
          obtain ⟨k, x, hk, hx⟩ := E.req.1 (key, i2e) (List.mem_of_getElem? hei)
          refine spec_bind (Pₘ := fun r => match r.2.2 with
            | .Err reason => model.stopped r.1 reason
            | .Ok b => model.live r.1 ∧ (∃ ps2, PathsInv ctx heap c r.2.1 ps2) ∧
              (FirstEntry ctx.request.entries.val i.val →
                (b = true ↔ c.evidence.KeyOf c.prog k ∧ c.PathMade k)) ∧
              (¬ FirstEntry ctx.request.entries.val i.val → b = true)) ?_ ?_
          · by_cases hsh' : (j' != i) = true
            · simp only [hsh', ↓reduceIte, spec_ok]
              have hnf : ¬ FirstEntry ctx.request.entries.val i.val := fun h => (hFirst.mp h) hsh'
              exact ⟨alive,⟨ps', I'⟩, fun h => absurd h hnf, by simp⟩
            · have hsf : (j' != i) = false := Bool.eq_false_iff.mpr hsh'
              simp only [hsf, Bool.false_eq_true, ↓reduceIte]
              have hfi : FirstEntry ctx.request.entries.val i.val :=
                hFirst.mpr (by rw [hsf]; simp)
              refine spec_bind (key_accepted_spec_bounded model alive E I' key k hk bound) ?_
              rintro ⟨decision, paths2, next⟩ checked
              cases decision with
              | Err => exact (spec_ok _).mpr checked
              | Ok ok3 =>
                obtain ⟨valid,hok3,ps2,I2⟩ := checked
                exact (spec_ok _).mpr ⟨valid,⟨ps2,I2⟩,fun _ => hok3,fun h => absurd hfi h⟩
          · rintro ⟨next,paths3,decision⟩ checked
            show (Aeneas.Std.bind _ _) ⦃ _ ⦄
            step as ⟨i3, hi3⟩
            refine ⟨by omega,?_,by omega⟩
            cases decision with
            | Err => exact checked
            | Ok ok2 =>
              obtain ⟨valid,held,hfirst,hnotfirst⟩ := checked
              refine ⟨valid,held,fun h2 => ?_,fun h2 => ?_⟩
              · intro t ht hf
                by_cases hti : t < i.val
                · exact hTall t hti hf
                · have : t = i.val := by omega
                  subst this
                  intro e he k' hk'
                  rw [hei] at he
                  obtain rfl := Option.some.inj he
                  obtain rfl := given_pathRep_functional hk hk'
                  exact (hfirst hf).mp h2
              · intro hall
                by_cases hfi : FirstEntry ctx.request.entries.val i.val
                · have := (hfirst hfi).mpr (hall i.val hc' hfi (key, i2e) hei k hk)
                  simp [h2] at this
                · have := hnotfirst hfi
                  simp [h2] at this
        · simp only [hc, ↓reduceIte, spec_ok]
          have hc' : ctx.request.entries.val.length ≤ i.val := by
            simpa [alloc.vec.Vec.len] using hc
          exact ⟨alive,fun _ t ht hf => hTall t (by omega) hf, fun h => by simp at h⟩
  · exact ⟨by simp,active,⟨ps,I⟩, fun _ t ht => by simp at ht, fun h => by simp at h⟩

theorem intake_loop_spec {M : Type} {ops : eval.paths.PathBuffer M}
    (model : PathModel ops) {state : M} (active : model.live state)
    {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) {c : Ctx} (E : PEnv nodes ctx heap c) (paths : eval.paths.Paths)
    (ps : List Usize) (I : PathsInv ctx heap c paths ps) :
    eval.intake.check_loop ops (.Ok true) ctx.program.exprs ctx.program.definitions ctx.program.measures
      ctx.program.root ctx.annotations ctx.tables ctx.request.values ctx.request.entries
      ctx.request.first heap state ctx.request.entries paths 0#usize ⦃ r =>
        match r.1 with
        | .Err reason => model.stopped r.2 reason
        | .Ok b => model.live r.2 ∧ (b = true → AllGood c heap ctx.request) ∧
          (b = false → ¬ AllGood c heap ctx.request) ⦄ :=
  intake_loop_spec_bounded model active ctx heap E paths ps I heap.cells.property

end Lemma.Link.Encode
