module
public import Proofs.Paths.At
public import Proofs.Encode.IntakeKey

/-! `key_accepted` (`engine/src/core/eval/intake.rs`): a key of a request is accepted when it is the
key of a member that a request can supply and the request makes every row on it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.PathsSpec

open Lemma.Ir Lemma.Link Lemma.Link.Encode Lemma.Link.HeapSpec

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {c : Ctx} {paths : eval.paths.Paths} {ps : List Usize}

theorem key_accepted_spec_bounded {M : Type} {ops : eval.paths.PathBuffer M}
    {limit : Nat} (model : PathModel ops limit) {state : M} (active : model.live state)
    (E : PEnv nodes ctx heap c) (I : PathsInv ctx heap c paths ps)
    (key : Usize) (k : Key) (hk : PathRep heap key.val k) (bound : heap.cells.val.length ≤ limit) :
    eval.intake.key_accepted ops ctx heap paths key state ⦃ r => match r.1 with
      | .Err reason => model.stopped r.2.2 reason
      | .Ok b => model.live r.2.2 ∧ (b = true ↔ c.evidence.KeyOf c.prog k ∧ c.PathMade k) ∧
        ∃ ps', PathsInv ctx heap c r.2.1 ps' ⦄ := by
  unfold eval.intake.key_accepted
  cases hk with
  | nil hn =>
    rw [given_index_cell heap key _ hn, bind_ok]
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    refine ⟨active, ?_, ps, I⟩
    rintro ⟨hko, -⟩
    obtain ⟨p, l, h⟩ := keyOf_last hko
    simp at h
  | @push _ before s kp g hn hpp hs =>
    rw [given_index_cell heap key _ hn, bind_ok]
    have hnolabel : (∀ l, g ≠ Segment.label l) →
        ¬ (c.evidence.KeyOf c.prog (kp ++ [g]) ∧ c.PathMade (kp ++ [g])) := by
      rintro hg ⟨hko, -⟩
      obtain ⟨p, l, h⟩ := keyOf_last hko
      exact hg l (by simpa using (List.append_inj' h rfl).2)
    cases s with
    | Application n =>
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact ⟨active, hnolabel (by rintro l rfl; simp [SegRep] at hs), ps, I⟩
    | Position n =>
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact ⟨active, hnolabel (by rintro l rfl; simp [SegRep] at hs), ps, I⟩
    | Label l =>
      cases g <;> simp only [SegRep] at hs
      rename_i l'
      obtain rfl : l.val = l' := hs.1
      simp only
      refine spec_bind (read_path_spec model bound active E I before kp hpp) ?_
      rintro ⟨result, paths1, next⟩ checked
      cases result with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using checked
      | Ok fa =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok]
        obtain ⟨alive,_,hfa, ps', I', hsub, hin⟩ := checked
        obtain ⟨fz, fp, fsite, fcls⟩ := fa
        have hfa : FactsRep c heap ⟨fz, fp, fsite, fcls⟩ kp := hfa
        have I' : PathsInv ctx heap c paths1 ps' := I'
        have hko : c.evidence.KeyOf c.prog (kp ++ [.label l.val]) ↔ ∃ d D m,
            Run c.prog c.evidence c.prog.root kp d ∧ c.prog.definitions[d]? = some D ∧
            D.member l.val = some m ∧ m.expr.IsGiven ∧ m.ty.Suppliable ∧
            ¬ c.evidence.Sealed kp l.val := by
          rw [keyOf_snoc]
          simp only [site_eq_run]
        have hsite := hfa.site
        have hcl : ClassRep c heap fcls kp := hfa.cls
        rcases fsite with _ | d
        · simp only at hsite
          show (ok _ : Result _) ⦃ _ ⦄
          simp only [spec_ok, Bool.false_eq_true, false_iff]
          refine ⟨alive, ?_, ps', I'⟩
          rintro ⟨hk1, -⟩
          obtain ⟨d, D, m, hrun, -⟩ := hko.mp hk1
          have := Key.one_of_not_mem hrun.not_zero
          exact hsite d (by rw [this]; exact hrun)
        · simp only at hsite
          have hnotmade : ¬ c.PathMade kp → ¬ (c.evidence.KeyOf c.prog (kp ++ [.label l.val]) ∧
              c.PathMade (kp ++ [.label l.val])) := fun h hh => h hh.2.prefix
          cases fcls with
          | Pending pb pl =>
            show (Aeneas.Std.bind (ok false) _) ⦃ _ ⦄
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
            refine ⟨alive, hnotmade ?_, ps', I'⟩
            intro hm
            obtain ⟨q', l1, j, rest, -, -, hk', -, hreq, -⟩ := hcl
            obtain ⟨n, hn', -⟩ := hm q' l1 j rest hk'
            rw [hreq] at hn'
            cases hn'
          | Wrong =>
            show (Aeneas.Std.bind (ok false) _) ⦃ _ ⦄
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
            exact ⟨alive, hnotmade (fun hm => hcl (.inl hm)), ps', I'⟩
          | Made =>
            show (Aeneas.Std.bind (ok true) _) ⦃ _ ⦄
            simp only [bind_ok, ↓reduceIte]
            have hmade : c.PathMade kp := hcl
            have hone : kp = Key.one kp := hsite.of_one kp rfl hmade.rowsPositive
            rw [← hone] at hsite
            have hz : Segment.position 0 ∉ kp := hsite.not_zero
            have hpm : c.PathMade (kp ++ [.label l.val]) :=
              (Ctx.pathMade_snoc (by simp)).mpr hmade
            refine spec_bind (may_supply_agree E.agree d l) ?_
            intro b1 hb1
            by_cases hb1t : b1 = true
            · simp only [hb1t, ↓reduceIte]
              obtain ⟨D, m, hD, hm, hg, hsu⟩ := hb1.mp hb1t
              refine spec_bind (sealed_spec E I' before l kp hpp (parent_held E I' hin)) ?_
              intro b2 hb2
              rw [sealedOne_iff hz] at hb2
              simp only [spec_ok]
              refine ⟨alive, ?_, ps', I'⟩
              constructor
              · intro h
                have hb2f : ¬ b2 = true := by simpa using h
                exact ⟨hko.mpr ⟨d.val, D, m, hsite, hD, hm, hg, hsu,
                  fun hs => hb2f (hb2.mpr hs)⟩, hpm⟩
              · rintro ⟨hk1, -⟩
                obtain ⟨d', D', m', hrun, -, -, -, -, hns⟩ := hko.mp hk1
                have : ¬ b2 = true := fun h => hns (hb2.mp h)
                simpa using this
            · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
              refine ⟨alive, ?_, ps', I'⟩
              rintro ⟨hk1, -⟩
              obtain ⟨d', D', m', hrun, hD', hm', hg', hsu', -⟩ := hko.mp hk1
              obtain rfl := hrun.det hsite
              exact hb1t (hb1.mpr ⟨D', m', hD', hm', hg', hsu'⟩)

theorem key_accepted_spec {M : Type} {ops : eval.paths.PathBuffer M}
    (model : PathModel ops) {state : M} (active : model.live state)
    (E : PEnv nodes ctx heap c) (I : PathsInv ctx heap c paths ps)
    (key : Usize) (k : Key) (hk : PathRep heap key.val k) :
    eval.intake.key_accepted ops ctx heap paths key state ⦃ r => match r.1 with
      | .Err reason => model.stopped r.2.2 reason
      | .Ok b => model.live r.2.2 ∧ (b = true ↔ c.evidence.KeyOf c.prog k ∧ c.PathMade k) ∧
        ∃ ps', PathsInv ctx heap c r.2.1 ps' ⦄ :=
  key_accepted_spec_bounded model active E I key k hk heap.cells.property

end Lemma.Link.PathsSpec
