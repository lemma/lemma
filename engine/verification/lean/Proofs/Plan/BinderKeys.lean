module
public import Proofs.Plan.BinderParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.CopyTrace

open plan.premises plan.types ir.syntax

variable {M : Type} {c : CopyTrace M} {prior : List Event} {state : M}
    {s : BinderStorage} {ds : TableBuffer M (Usize × I64)} {ids : TableBuffer M Usize}
    {ks : TableBuffer M KeyPart}

theorem keys_loop {prior : List Event} {state : M} (dim : c.Fresh ds s.dimension) (here : c.live state prior)
    (v out : alloc.vec.Vec KeyPart) (i : Usize) (le : i.val ≤ v.val.length)
    (taken : out.val = v.val.take i.val) :
    c.Returns (prior ++ (v.val.drop i.val).flatMap s.keyPart)
      (try_key_parts_loop ds v.deref state out i) v := by
  by_cases lt : i.val < v.val.length
  · have within := (slice_len_lt v.deref i).mpr (by simpa using lt)
    have read : v.deref.val[i.val]? = some v.val[i.val] := by simp [lt]
    have size : out.val.length < Usize.max := by
      rw [taken,List.length_take]
      have := v.property
      omega
    obtain ⟨mid,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out v.val[i.val] size)
    obtain ⟨j,inc,jval⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jval : j.val = i.val + 1 := by rw [jval]; rfl
    rw [List.drop_eq_getElem_cons lt,List.flatMap_cons,← List.append_assoc]
    apply (keyPart dim here v.val[i.val]).thenCall
    · intro next call alive
      have recCall := keys_loop dim alive v mid j (by omega)
        (by rw [contents,taken,jval,List.take_succ_eq_append_getElem lt])
      unfold try_key_parts_loop
      rw [loop.eq_def]
      simp only [try_key_parts_loop.body,within,ite_true,slice_at i (s := v.deref) read,bind_ok,
        call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
      unfold try_key_parts_loop at recCall
      rwa [jval] at recCall
    · intro next reason denied
      unfold try_key_parts_loop
      rw [loop.eq_def]
      simp [try_key_parts_loop.body,within,slice_at i (s := v.deref) read,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · have eq : i.val = v.val.length := by omega
    have same : out = v := alloc.vec.Vec.ext _ _ (by rw [taken,eq,List.take_length])
    have last := mt (slice_len_lt v.deref i).mp (by simpa using lt)
    subst out
    unfold try_key_parts_loop
    rw [loop.eq_def]
    simp only [try_key_parts_loop.body,last,ite_false,List.drop_eq_nil_of_le (by omega : v.val.length ≤ i.val),
      List.flatMap_nil,List.append_nil,bind_ok]
    exact done _ here
termination_by v.val.length - i.val
decreasing_by omega

theorem keys (dim : c.Fresh ds s.dimension) (parts : c.Fresh ks s.key)
    (here : c.live state prior) (v : alloc.vec.Vec KeyPart) :
    c.Returns (prior ++ freshEvents v.val.length s.key ++ v.val.flatMap s.keyPart)
      (try_key_parts ks ds v.deref state) v := by
  have slotCall := parts here v.deref.len
  rw [show v.deref.len.val = v.val.length by simp] at slotCall
  apply slotCall.thenCall
  · intro next call alive
    simpa [try_key_parts,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch] using
      keys_loop dim alive v (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
  · intro next reason denied
    simp [try_key_parts,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem typeCopy (dim : c.Fresh ds s.dimension) (words : c.Fresh ids s.word)
    (parts : c.Fresh ks s.key) (here : c.live state prior) (t : Ty) :
    c.Returns (prior ++ s.typeCopy t) (try_ty ids ds ks t state) t := by
  cases t with
  | Elem e | List e =>
    apply (element dim words here e).map
    · intro next call
      simp [try_ty,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [try_ty,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | Keyed v ps =>
    simp only [BinderStorage.typeCopy,List.append_assoc]
    rw [← List.append_assoc]
    apply (slice core.marker.CopyUsize words here v).thenCall
    · intro next call alive
      rw [← List.append_assoc]
      apply (keys dim parts alive ps).map
      · intro final finish
        simp [try_ty,call,finish,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro final reason denied
        simp [try_ty,call,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro next reason denied
      simp [try_ty,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Link.CopyTrace
