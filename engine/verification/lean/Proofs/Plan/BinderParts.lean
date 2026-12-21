module
public import Proofs.Plan.BinderSlice

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.CopyTrace

open plan.premises plan.types ir.syntax

variable {M : Type} {c : CopyTrace M} {prior : List Event} {state : M}
    {s : BinderStorage} {ds : TableBuffer M (Usize × I64)} {ids : TableBuffer M Usize}

theorem measure (dim : c.Fresh ds s.dimension) (here : c.live state prior) (m : Meas) :
    c.Returns (prior ++ s.measure m) (try_meas ds m state) m := by
  cases m with
  | Ratio => simpa [BinderStorage.measure,try_meas] using done Meas.Ratio here
  | Dimension d =>
    apply (slice (BuiltinCopy (Usize × I64)) dim here d).map
    · intro next call
      simp [try_meas,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [try_meas,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem part (dim : c.Fresh ds s.dimension) (here : c.live state prior) (p : Part) :
    c.Returns (prior ++ s.part p) (try_part ds p state) p := by
  cases p with
  | Measure m =>
    apply (measure dim here m).map
    · intro next call
      simp [try_part,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [try_part,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | _ => simp only [BinderStorage.part,try_part,List.append_nil]; exact done _ here

theorem keyPart (dim : c.Fresh ds s.dimension) (here : c.live state prior) (p : KeyPart) :
    c.Returns (prior ++ s.keyPart p) (try_key_part ds p state) p := by
  cases p with
  | Plain h | Range h =>
    apply (part dim here h).map
    · intro next call
      simp [try_key_part,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [try_key_part,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem element (dim : c.Fresh ds s.dimension) (words : c.Fresh ids s.word)
    (here : c.live state prior) (e : Elem) :
    c.Returns (prior ++ s.element e) (try_elem ids ds e state) e := by
  cases e with
  | Inst v =>
    apply (slice core.marker.CopyUsize words here v).map
    · intro next call
      simp [try_elem,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [try_elem,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | Measure m =>
    apply (measure dim here m).map
    · intro next call
      simp [try_elem,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [try_elem,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | Range r =>
    cases r with
    | Number => simp only [BinderStorage.element,try_elem,List.append_nil]; exact done _ here
    | Measure m =>
      apply (measure dim here m).map
      · intro next call
        simp [try_elem,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro next reason call
        simp [try_elem,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  | _ => simp only [BinderStorage.element,try_elem,List.append_nil]; exact done _ here

end Lemma.Link.CopyTrace
