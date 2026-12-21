module
public import Proofs.Plan.TypesOp4

/-! `add_type` of `op_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

def Tt_isRatio : ir.syntax.Elem → Bool
  | .Measure .Ratio => true
  | _ => false

/-- What `add_type` does when it is not the sum of two ratios. -/
def Tt_addTail (a b : ir.syntax.Elem) : CopyTrace.Call (Option ir.syntax.Elem) Unit := do
  let o ← plan.types.kind_of a
  let o1 ← plan.types.kind_of b
  match o with
  | none => ok (.Ok none,())
  | some k =>
    match o1 with
    | none => ok (.Ok none,())
    | some k1 =>
      match k with
      | plan.types.Kind.Ratio => ok (.Ok none,())
      | plan.types.Kind.Dim d =>
        match k1 with
        | plan.types.Kind.Ratio => ok (.Ok none,())
        | plan.types.Kind.Dim e =>
          let s := d
          let s1 := e
          let b4 ← ir.syntax.same_dimension s s1
          if b4 then do
            let (r,next) ← plan.types.copy_slice (BuiltinCopy (Usize × I64)) dimBuffer d ()
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | .Continue val =>
              let e1 ← plan.types.of_dim val
              ok (.Ok (some e1),next)
            | .Break residual =>
              let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option ir.syntax.Elem) (core.convert.FromSame eval.storage.Stop) residual
              ok (stop,next)
          else ok (.Ok none,())

theorem Tt_add_type_eq (a b : ir.syntax.Elem) :
    plan.types.add_type dimBuffer a b () =
      (if Tt_isRatio a && Tt_isRatio b then ok (.Ok (some (.Measure .Ratio)),()) else Tt_addTail a b) := by
  rcases a with _ | _ | _ | m | _ | _ | _ | _ <;> rcases b with _ | _ | _ | n | _ | _ | _ | _ <;>
    first
    | (simp [plan.types.add_type, Tt_addTail, Tt_isRatio]; rfl)
    | (cases m <;> (simp [plan.types.add_type, Tt_addTail, Tt_isRatio]; rfl))
    | (cases m <;> cases n <;> simp [plan.types.add_type, Tt_addTail, Tt_isRatio] <;> rfl)

/-- `addType` of the kinds. -/
noncomputable def Tt_addK (A B : Elem) : Option Elem :=
  match A.kind?, B.kind? with
  | some (.dim d), some (.dim e) => if d = e then some (Elem.ofDim d) else none
  | _, _ => none

theorem Tt_addType_eq (A B : Elem) :
    addType A B = if A = .measure .ratio ∧ B = .measure .ratio then some (.measure .ratio)
      else Tt_addK A B := by
  rcases A with _ | _ | _ | _ | _ | _ | _ <;> rcases B with _ | _ | _ | _ | _ | _ | _ <;>
    first
    | (simp [addType, Tt_addK]; rfl)
    | (rename_i m; cases m <;> simp [addType, Tt_addK]; done)
    | (rename_i m n; cases m <;> cases n <;> simp [addType, Tt_addK] <;> rfl)

theorem Tt_addTail_spec {a b : ir.syntax.Elem} {A B : Elem} (ha : ElemRep a A)
    (hb : ElemRep b B) : Tt_addTail a b ⦃ r => checkedType (Tt_addK A B) r ⦄ := by
  unfold Tt_addTail
  step with Tt_kind_of a A ha as ⟨o, ho⟩
  step with Tt_kind_of b B hb as ⟨o1, ho1⟩
  rcases o with _ | k <;> rcases o1 with _ | k1
  · simp [checkedType, Tt_OpRes, Tt_addK, ho, ho1]
  · simp [checkedType, Tt_OpRes, Tt_addK, ho]
  · simp [checkedType, Tt_OpRes, Tt_addK, ho1]
  · obtain ⟨K, hK, hrep⟩ := ho
    obtain ⟨K1, hK1, hrep1⟩ := ho1
    cases k with
    | Ratio =>
      have e1 := Tt_kindRep_ratio hrep rfl
      subst e1
      simp [checkedType, Tt_OpRes, Tt_addK, hK]
    | Dim left =>
      obtain ⟨d, e1, v, rfl, hd⟩ := Tt_kindRep_dim hrep rfl
      subst e1
      cases k1 with
      | Ratio =>
        have e2 := Tt_kindRep_ratio hrep1 rfl
        subst e2
        simp [checkedType, Tt_OpRes, Tt_addK, hK, hK1]
      | Dim right =>
        obtain ⟨d', e2, w, rfl, hd'⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        obtain ⟨bb, hbb, hbb'⟩ := TypesSameDimension_proof (alloc.vec.Vec.deref v)
          (alloc.vec.Vec.deref w) d d' (by simpa [alloc.vec.Vec.deref] using hd)
          (by simpa [alloc.vec.Vec.deref] using hd')
        dsimp only
        rw [hbb]
        by_cases hbe : bb = true
        · simp only [hbe, ↓reduceIte, Std.bind_ok]
          have hdd := hbb'.mp hbe
          subst hdd
          simp only [direct_dimension,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          step with Tt_of_dim v d hd as ⟨e, he⟩
          simp only [checkedType, Tt_OpRes, Tt_addK, hK, hK1, ↓reduceIte]
          exact ⟨_, he, rfl⟩
        · simp only [hbe]
          have : d ≠ d' := fun h => hbe (hbb'.mpr h)
          simp [checkedType, Tt_OpRes, Tt_addK, hK, hK1, this]

theorem Tt_isRatio_iff {a : ir.syntax.Elem} {A : Elem} (ha : ElemRep a A) :
    Tt_isRatio a = true ↔ A = .measure .ratio := by
  rcases a with _ | _ | _ | m | _ | _ | _ | _ <;> cases A <;> simp only [ElemRep] at ha <;>
    simp [Tt_isRatio]
  rename_i M
  cases m <;> cases M <;> simp only [MeasRep] at ha <;> simp

theorem Tt_add_type {a b : ir.syntax.Elem} {A B : Elem} (ha : ElemRep a A)
    (hb : ElemRep b B) : plan.types.add_type dimBuffer a b () ⦃ r => checkedType (addType A B) r ⦄ := by
  rw [Tt_add_type_eq a b, Tt_addType_eq A B]
  by_cases hr : Tt_isRatio a && Tt_isRatio b
  · have hr' : Tt_isRatio a = true ∧ Tt_isRatio b = true := by simpa using hr
    have h1 := (Tt_isRatio_iff ha).mp hr'.1
    have h2 := (Tt_isRatio_iff hb).mp hr'.2
    simp only [hr, ↓reduceIte, spec_ok, h1, h2, and_self]
    exact ⟨.measure .ratio, by simp [ElemRep, MeasRep], rfl⟩
  · have : ¬ (A = .measure .ratio ∧ B = .measure .ratio) := by
      rintro ⟨h1, h2⟩
      apply hr
      simp [(Tt_isRatio_iff ha).mpr h1, (Tt_isRatio_iff hb).mpr h2]
    simp only [hr, this, ↓reduceIte]
    exact Tt_addTail_spec ha hb

end Lemma.Link
