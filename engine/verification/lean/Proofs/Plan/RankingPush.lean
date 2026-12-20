module
public import Proofs.Plan.OccParts
public import Proofs.Plan.RankingBase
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
    (i : Usize) (hi : i.val ≤ s.val.length) (ho : out.val = s.val.take i.val) :
    plan.ranking.copy_ops_loop s out i ⦃ r => r.val = s.val ⦄ := by
  unfold plan.ranking.copy_ops_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧ q.1.val = s.val.take q.2.val)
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
        have : o.val.length = j.val := by rw [he]; simp; omega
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
    plan.ranking.copy_ops s ⦃ r => r.val = s.val ⦄ := by
  unfold plan.ranking.copy_ops
  exact rk_copy_ops_loop s _ 0#usize (by simp) (by simp [alloc.vec.Vec.new])

theorem rk_push_part (hCT : TypesCloneTy) (stack : alloc.vec.Vec plan.ranking.Item)
    (item : plan.ranking.Item) (expr : Usize) (ann : plan.AnnRef)
    (hcap : stack.val.length < Usize.max) :
    plan.ranking.push_part stack item expr ann ⦃ r =>
      r.val = stack.val ++ [rkMk item (expr, ann)] ⦄ := by
  unfold plan.ranking.push_part
  rw [rkB_copy_scope hCT item.scope]
  simp only [bind_ok]
  have hc := rk_copy_ops (alloc.vec.Vec.deref item.ops)
  step with hc as ⟨v, hv⟩
  have hv' : v = item.ops := alloc.vec.Vec.ext _ _ (by simpa [Lemma.Proofs.deref_val] using hv)
  subst hv'
  step as ⟨r, hr⟩
  simp [hr, rkMk]

theorem rk_push_parts_loop (hCT : TypesCloneTy) {ra : ir.annotations.Annotations}
    (hw : WfAnnotations ra) (item : plan.ranking.Item) (x : Ann)
    (hx : AnnRefRep ra item.ann x) (node : ir.program.Node) (parts : Slice Usize)
    (view : parts.val.map (·.val) = nodeParts node) (hlen : x.parts.length = parts.val.length)
    (stack0 : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack0.val.length + parts.val.length ≤ Usize.max) :
    ∀ (stack1 : alloc.vec.Vec plan.ranking.Item) (i1 : Usize), i1.val ≤ parts.val.length →
    ∀ (refs0 : List plan.AnnRef), List.Forall₂ (AnnRefRep ra) refs0 (x.parts.take i1.val) →
    (∀ q ∈ x.parts.take i1.val, Ann.Below q x) →
    stack1.val = stack0.val ++ ((parts.val.take i1.val).zip refs0).map (rkMk item) →
    plan.ranking.push_parts_below_loop ra item.expr item.ann item.scope item.ops node stack1 (Slice.len parts) i1 ⦃ r =>
      (r.1 = true ↔ ∀ q ∈ x.parts, Ann.Below q x) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack0.val ++ (parts.val.zip refs).map (rkMk item)) ⦄ := by
  intro stack1 i1 hi refs0 hrefs hbelow hstack
  unfold plan.ranking.push_parts_below_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking.Item × Usize) => parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧
      ∃ refs, List.Forall₂ (AnnRefRep ra) refs (x.parts.take q.2.val) ∧
        (∀ y ∈ x.parts.take q.2.val, Ann.Below y x) ∧
        q.1.val = stack0.val ++ ((parts.val.take q.2.val).zip refs).map (rkMk item))
  · rintro ⟨st, j⟩ ⟨hj, refs, hrefs', hbelow', hst⟩
    simp only at hj hrefs' hbelow' hst ⊢
    unfold plan.ranking.push_parts_below_loop.body
    by_cases hlt : j.val < parts.val.length
    · have hlt' : j < Slice.len parts := (slice_len_lt parts j).mpr hlt
      simp only [hlt', ↓reduceIte]
      have hjx : j.val < x.parts.length := by omega
      obtain ⟨part, hpart, hprep⟩ := AnnRefRep.part hw hx j hjx
      rw [hpart]
      simp only [bind_ok]
      have hb := rk_below hprep hx
      step with hb as ⟨b, hbb⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨⟨fun h => absurd h (by simp), fun h => ?_⟩, fun h => absurd h (by simp)⟩
        exact (hbb.not.mp (by simp)) (h _ (List.getElem_mem hjx))
      | true =>
        simp only [↓reduceIte]
        obtain ⟨pj, hpj⟩ : ∃ pj, parts.val[j.val]? = some pj :=
          ⟨_, List.getElem?_eq_getElem hlt⟩
        rw [operand_at (xs := parts.val) view j hpj]
        simp only [bind_ok]
        have hbelowj : Ann.Below x.parts[j.val] x := hbb.mp rfl
        have hrl : refs.length = j.val := by
          have := hrefs'.length_eq
          simp at this; omega
        have hlen1 : st.val.length = stack0.val.length + j.val := by
          rw [hst]; simp [List.length_zip, hrl]; omega
        have hcap' : st.val.length < Usize.max := by omega
        step with rk_push_part hCT st { expr := item.expr, ann := item.ann, scope := item.scope, ops := item.ops } pj part hcap' as ⟨st1, hst1⟩
        step as ⟨j1, hj1⟩
        have htake : x.parts.take (j.val + 1) = x.parts.take j.val ++ [x.parts[j.val]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjx]; rfl
        have htakep : parts.val.take (j.val + 1) = parts.val.take j.val ++ [pj] := by
          rw [List.take_add_one, hpj]; rfl
        refine ⟨by omega, ⟨refs ++ [part], ?_, ?_, ?_⟩, by omega⟩
        · rw [hj1, htake]
          exact List.rel_append hrefs' (.cons hprep .nil)
        · rw [hj1, htake]
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hbelow' y hy
          · simp at hy; subst hy; exact hbelowj
        · rw [hj1, hst1, hst, htakep, List.zip_append (by simp [hrl]; omega)]
          simp [rkMk]
    · have hlt' : ¬ j < Slice.len parts := fun h => hlt ((slice_len_lt parts j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hjl : j.val = parts.val.length := by omega
      rw [hjl, List.take_of_length_le (by omega)] at hrefs' hbelow' hst
      refine ⟨⟨fun _ => hbelow', fun _ => trivial⟩, fun _ => ⟨refs, hrefs', ?_⟩⟩
      simpa using hst
  · exact ⟨hi, refs0, hrefs, hbelow, hstack⟩

theorem rk_push_parts_below (hCT : TypesCloneTy) {ra : ir.annotations.Annotations}
    (hw : WfAnnotations ra) (item : plan.ranking.Item) (x : Ann)
    (hx : AnnRefRep ra item.ann x) (node : ir.program.Node) (parts : Slice Usize)
    (view : parts.val.map (·.val) = nodeParts node) (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + parts.val.length ≤ Usize.max) :
    plan.ranking.push_parts_below ra item node stack ⦃ r =>
      (r.1 = true ↔ x.parts.length = parts.val.length ∧ ∀ q ∈ x.parts, Ann.Below q x) ∧
      (r.1 = true → ∃ refs, List.Forall₂ (AnnRefRep ra) refs x.parts ∧
        r.2.val = stack.val ++ (parts.val.zip refs).map (rkMk item)) ⦄ := by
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
    have hloop := rk_push_parts_loop hCT hw item x hx node parts view hlen stack hcap stack 0#usize
      (by simp) [] (by simp) (by simp) (by simp)
    rw [hne] at hloop
    refine spec_mono hloop ?_
    intro r hr
    exact ⟨⟨fun h => ⟨hlen, hr.1.mp h⟩, fun h => hr.1.mpr h.2⟩, hr.2⟩
  · have hne' : (Slice.len parts != n1) = true := by simpa using hne
    simp only [hne', ↓reduceIte, spec_ok]
    have hlen : ¬ x.parts.length = parts.val.length := by
      intro h
      apply hne
      apply UScalar.eq_of_val_eq
      have : (Slice.len parts).val = parts.val.length := rfl
      rw [this, hn1v, h]
    refine ⟨⟨fun h => absurd h (by simp), fun h => absurd h.1 hlen⟩, fun h => absurd h (by simp)⟩

end Lemma.Link
