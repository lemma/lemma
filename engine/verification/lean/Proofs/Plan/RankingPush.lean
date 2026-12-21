module
public import Proofs.Plan.OccParts
public import Proofs.Plan.RankingBase
public import Proofs.Plan.RankingWrites
public import Proofs.Plan.Pl2Base

/-! `ranked` of `engine/src/core/plan/ranking.rs`: the copies of an item, and `push_parts_below`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- An item with the scope and the operand ranks of `item`, for a part. -/
def rkMk (item : plan.ranking.Item) (q : Usize × plan.AnnRef) : plan.ranking.Item :=
  { expr := q.1, ann := q.2, scope := item.scope, ops := item.ops }

theorem rk_copy_ops_loop (s : Slice (Usize × Usize)) (out : alloc.vec.Vec (Usize × Usize))
    (initial : List (Usize × Usize)) (room : initial.length + s.val.length ≤ Usize.max)
    (i : Usize) (hi : i.val ≤ s.val.length) (ho : out.val = initial ++ s.val.take i.val) :
    plan.ranking.copy_ops_loop out s i ⦃ r => r.val = initial ++ s.val ⦄ := by
  unfold plan.ranking.copy_ops_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧ q.1.val = initial ++ s.val.take q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, he⟩
    simp only at hj he ⊢
    unfold plan.ranking.copy_ops_loop.body
    by_cases hlt : j.val < s.val.length
    · have hlt' : j < Slice.len s := (slice_len_lt s j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, s.val[j.val]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at j hp]
      simp only [bind_ok]
      have hcap : o.val.length < Usize.max := by
        have := s.property
        have : o.val.length = initial.length + j.val := by rw [he]; simp; omega
        omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, he, hj1, List.take_add_one, hp]
      simp
    · have hlt' : ¬ j < Slice.len s := fun h => hlt ((slice_len_lt s j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      rw [he, List.take_of_length_le (by omega)]
  · exact ⟨hi, ho⟩

theorem rk_copy_ops (s : Slice (Usize × Usize)) :
    plan.ranking.copy_ops (alloc.vec.Vec.new _) s none ⦃ r => r.val = s.val ⦄ := by
  unfold plan.ranking.copy_ops
  simpa using rk_copy_ops_loop s (alloc.vec.Vec.new _) [] (by simp)
    0#usize (by simp) (by simp [alloc.vec.Vec.new])

open SC.DiscoveryWriter

/-- Each child inherits the scope and the operand ranks. The same
evidence applies to every sibling of this parent. -/
structure RankCopies (item : plan.ranking.Item) : Prop where
  scope : Checks (fun inst state => inst.child_scope state item.scope none) item.scope
  operands : Checks (fun inst state => inst.rank_ops state item.ops.deref none) item.ops

theorem RankCopies.of_rep {P : Program} {Γ : Scope} {item : plan.ranking.Item}
    (small : P.Counted) (wf : Γ.WF P) (rep : ScopeRep item.scope Γ)
    (bl : Γ.binders.length < nodeLimit) (pairs : item.ops.val.length ≤ nodeLimit) :
    RankCopies item := by
  refine ⟨Checks.childScope small wf rep bl none item.scope.binders rfl,?_⟩
  obtain ⟨v,read,eq⟩ := spec_imp_exists (rk_copy_ops item.ops.deref)
  have he : v = item.ops := alloc.vec.Vec.ext _ _ (by simpa [deref_val] using eq)
  subst v
  exact Checks.rankOps item.ops item.ops none read rfl pairs

theorem rk_push_part (stack : RankItems)
    (item : plan.ranking.Item) (expr : Usize) (ann : plan.AnnRef)
    (copies : RankCopies item) (room : stack.val.length < nodeLimit) :
    ∃ out, Checks (fun inst state => plan.ranking.push_part inst state stack item expr ann) out ∧
      out.val = stack.val ++ [rkMk item (expr, ann)] := by
  obtain ⟨out,slot,contents⟩ := Checks.rankItem stack (rkMk item (expr,ann))
    (by have := nodeLimit_room.1; omega) room
  refine ⟨out,?_,contents⟩
  apply copies.scope.thenCall
  case success =>
    intro M inst state mid h
    unfold plan.ranking.push_part
    simp only [h,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  case failure =>
    intro M inst state reason mid h
    simp [plan.ranking.push_part,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  apply copies.operands.thenCall slot
  · intro M inst state mid h
    simp [h,uncurry,rkMk]
  · intro M inst state reason mid h
    simp [h,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem rk_push_parts_loop {ra : ir.annotations.Annotations}
    (hw : WfAnnotations ra) (item : plan.ranking.Item) (x : Ann)
    (hx : AnnRefRep ra item.ann x) (node : ir.program.Node) (parts : Slice Usize)
    (view : parts.val.map (·.val) = nodeParts node) (hlen : x.parts.length = parts.val.length)
    (stack0 : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack0.val.length + parts.val.length ≤ nodeLimit) (copies : RankCopies item)
    (st : RankItems) (j : Usize) (hj : j.val ≤ parts.val.length)
    (refs : List plan.AnnRef) (hrefs : List.Forall₂ (AnnRefRep ra) refs (x.parts.take j.val))
    (hbelow : ∀ q ∈ x.parts.take j.val, Ann.Below q x)
    (hst : st.val = stack0.val ++ ((parts.val.take j.val).zip refs).map (rkMk item)) :
    ∃ r, Checks (fun inst state =>
      plan.ranking.push_parts_below_loop inst state ra item.expr item.ann item.scope item.ops node st
        (Slice.len parts) j true) r ∧
      (r.1 = true ↔ ∀ q ∈ x.parts, Ann.Below q x) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack0.val ++ (parts.val.zip refs).map (rkMk item)) := by
  by_cases hlt : j.val < parts.val.length
  · have active := (slice_len_lt parts j).mpr hlt
    have hjx : j.val < x.parts.length := by omega
    obtain ⟨part,hpart,hprep⟩ := AnnRefRep.part hw hx j hjx
    obtain ⟨b,read,below⟩ := spec_imp_exists (rk_below hprep hx)
    obtain ⟨j1,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
      (by have := parts.property; scalar_tac))
    have hj1 : j1.val = j.val + 1 := by rw [eq]; simp
    cases b with
    | false =>
      refine ⟨(false,st),Checks.constant _ ?_,⟨by simp,fun h => below.mpr (h _ (List.getElem_mem hjx))⟩,by simp⟩
      intro M inst state
      unfold plan.ranking.push_parts_below_loop
      rw [loop.eq_def]
      simp only [plan.ranking.push_parts_below_loop.body,ite_true,active,hpart,bind_ok,read,
        Bool.false_eq_true,ite_false,inc]
      rw [loop.eq_def]
      simp
    | true =>
      obtain ⟨pj,hpj⟩ : ∃ pj, parts.val[j.val]? = some pj := ⟨_,List.getElem?_eq_getElem hlt⟩
      have atPart := operand_at (xs := parts.val) view j hpj
      have hrl : refs.length = j.val := by
        have := hrefs.length_eq
        simp at this
        omega
      have hlen1 : st.val.length = stack0.val.length + j.val := by
        rw [hst]; simp [List.length_zip,hrl]; omega
      obtain ⟨st1,push,hst1⟩ := rk_push_part st item pj part copies (by omega)
      have htake : x.parts.take (j.val + 1) = x.parts.take j.val ++ [x.parts[j.val]] := by
        rw [List.take_add_one,List.getElem?_eq_getElem hjx]; rfl
      have htakep : parts.val.take (j.val + 1) = parts.val.take j.val ++ [pj] := by
        rw [List.take_add_one,hpj]; rfl
      have more := rk_push_parts_loop hw item x hx node parts view hlen stack0 hcap copies st1 j1
        (by omega) (refs ++ [part]) (by rw [hj1,htake]; exact List.rel_append hrefs (.cons hprep .nil))
        (by rw [hj1,htake,List.forall_mem_append]; exact ⟨hbelow,by simpa using below.mp rfl⟩)
        (by rw [hj1,hst1,hst,htakep,List.zip_append (by simp [hrl]; omega)]; simp)
      obtain ⟨out,tail,post⟩ := more
      refine ⟨out,push.thenCall tail ?_ ?_,post⟩
      · intro M inst state mid h
        unfold plan.ranking.push_parts_below_loop
        rw [loop.eq_def]
        simp only [plan.ranking.push_parts_below_loop.body,ite_true,active,hpart,bind_ok,read,atPart]
        erw [h]
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
      · intro M inst state reason mid h
        unfold plan.ranking.push_parts_below_loop
        rw [loop.eq_def]
        simp only [plan.ranking.push_parts_below_loop.body,ite_true,active,hpart,bind_ok,read,atPart]
        erw [h]
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · have stop := mt (slice_len_lt parts j).mp hlt
    have hjl : j.val = parts.val.length := by omega
    rw [hjl,List.take_of_length_le (by omega)] at hrefs hbelow hst
    refine ⟨(true,st),Checks.constant _ ?_,⟨fun _ => hbelow,fun _ => rfl⟩,fun _ => ⟨refs,hrefs,by simpa using hst⟩⟩
    intro M inst state
    unfold plan.ranking.push_parts_below_loop
    rw [loop.eq_def]
    simp only [plan.ranking.push_parts_below_loop.body,ite_true,stop,ite_false,bind_ok]
termination_by parts.val.length - j.val

theorem rk_push_parts_below {ra : ir.annotations.Annotations}
    (hw : WfAnnotations ra) (item : plan.ranking.Item) (x : Ann)
    (hx : AnnRefRep ra item.ann x) (node : ir.program.Node) (parts : Slice Usize)
    (view : parts.val.map (·.val) = nodeParts node) (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + parts.val.length ≤ nodeLimit) (copies : RankCopies item) :
    ∃ r, Checks (fun inst state => plan.ranking.push_parts_below inst state ra item node stack) r ∧
      (r.1 = true ↔ x.parts.length = parts.val.length ∧ ∀ q ∈ x.parts, Ann.Below q x) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack.val ++ (parts.val.zip refs).map (rkMk item)) := by
  have := nodeLimit_room.1
  unfold plan.ranking.push_parts_below
  have length : (nodeParts node).length = parts.val.length := by rw [← view,List.length_map]
  obtain ⟨v,call,eq⟩ := operand_view node (by rw [length]; exact parts.property)
  have size : v.len = Slice.len parts := by
    apply UScalar.eq_of_val_eq
    rw [alloc.vec.Vec.len_val]
    have same := congrArg List.length eq
    simpa [ids,length] using same
  rw [call,size]
  simp only [bind_ok]
  obtain ⟨n1, hn1, hn1v⟩ := hx.parts_len
  rw [hn1]
  simp only [bind_ok]
  by_cases hne : Slice.len parts = n1
  · have hlen : x.parts.length = parts.val.length := by
      have : (Slice.len parts).val = parts.val.length := rfl
      rw [← hn1v, ← hne, this]
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hloop := rk_push_parts_loop hw item x hx node parts view hlen stack hcap copies stack 0#usize
      (by simp) [] (by simp) (by simp) (by simp)
    rw [hne] at hloop
    obtain ⟨r,checks,hr⟩ := hloop
    exact ⟨r,checks,⟨fun h => ⟨hlen, hr.1.mp h⟩, fun h => hr.1.mpr h.2⟩, hr.2⟩
  · have hne' : (Slice.len parts != n1) = true := by simpa using hne
    simp only [hne', ↓reduceIte]
    have hlen : ¬ x.parts.length = parts.val.length := by
      intro h
      apply hne
      apply UScalar.eq_of_val_eq
      have : (Slice.len parts).val = parts.val.length := rfl
      rw [this, hn1v, h]
    exact ⟨(false,stack),Checks.pure _,by simp [hlen]⟩

end Lemma.Link
