module
public import Proofs.Query.GraphRowIndex

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir QueryTable HeapSpec eval.query.graph
open plan.occurrences.Direct.Insts

variable {g : eval.query.graph.KeyGraph} {row : Slice Usize}

def SortedRow (g : eval.query.graph.KeyGraph) (row dst : List Usize) : Prop :=
  dst = [] ∨ dst.Perm row ∧ PositionRow g dst

theorem position_scan (valid : ∀ e ∈ row.val, e.val < g.edges.val.length)
    (slots : alloc.vec.Vec Usize) (start : PositionPrefix g row.val slots.val 0) :
    eval.query.graph.KeyGraph.position_row_loop0_loop0 g row slots true 0#usize ⦃ r =>
      r.2 = true → r.1.val.Perm row.val ∧ PositionRow g r.1.val ⦄ := by
  unfold eval.query.graph.KeyGraph.position_row_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Usize × Bool × Usize) => row.val.length - s.2.2.val)
    (inv := fun s => s.2.1 = true → PositionPrefix g row.val s.1.val s.2.2.val)
  · rintro ⟨v,flag,i⟩ inv
    dsimp only at inv
    unfold eval.query.graph.KeyGraph.position_row_loop0_loop0.body
    cases flag
    case false => simp
    have h := inv rfl
    by_cases more : i < Slice.len row
    case neg =>
      simp only [more,↓reduceIte,spec_ok]
      intro _
      have eq : i.val = row.val.length := by have := h.progress; scalar_tac
      rw [eq] at h
      exact h.finish valid
    have hi : i.val < row.val.length := by simpa using more
    obtain ⟨e,get⟩ : ∃ e, row.val[i.val]? = some e := ⟨_,List.getElem?_eq_getElem hi⟩
    obtain ⟨⟨a,p,b⟩,atEdge⟩ : ∃ ed, g.edges.val[e.val]? = some ed :=
      ⟨_,List.getElem?_eq_getElem (valid e (List.mem_of_getElem? get))⟩
    obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using step
    have decreases : row.val.length - j.val < row.val.length - i.val := by omega
    simp only [more,↓reduceIte,slice_index_ok get,bind_ok,vec_index_ok atEdge,uncurry]
    cases p
    case Label | Application | AnyPosition => simp [inc,decreases]
    rename_i p q
    by_cases same : p = q
    case neg => simp [same,inc,decreases]
    subst q
    by_cases lo : p > 0#usize
    case neg => simp only [lo,↓reduceIte,inc,bind_ok,uncurry,spec_ok]; exact ⟨by simp,decreases⟩
    by_cases upper : p ≤ Slice.len row
    case neg => simp only [lo,upper,↓reduceIte,inc,bind_ok,uncurry,spec_ok]; exact ⟨by simp,decreases⟩
    obtain ⟨k,sub,kv⟩ := usize_sub_ok (x := p) (y := 1#usize) (by scalar_tac)
    have index : k.val < v.val.length := by rw [h.length]; scalar_tac
    obtain ⟨old,atSlot⟩ : ∃ z, v.val[k.val]? = some z := ⟨_,List.getElem?_eq_getElem index⟩
    simp only [lo,upper,↓reduceIte,sub,bind_ok,vec_index_ok atSlot]
    by_cases free : old = alloc.vec.Vec.len g.edges
    case neg => simp [free,inc,decreases]
    subst old
    simp only [↓reduceIte,vec_index_mut_ok atSlot,bind_ok,uncurry,inc,spec_ok]
    refine ⟨fun _ => ?_,decreases⟩
    rw [jv,alloc.vec.Vec.set_val_eq]
    exact h.write get atSlot ⟨a,b,p,atEdge,by scalar_tac⟩
  · exact fun _ => start

theorem position_row_spec (valid : ∀ e ∈ row.val, e.val < g.edges.val.length) :
    eval.query.graph.KeyGraph.position_row (Lemma_irPlanTypingSlot _) g row ()
      ⦃ r => ∃ dst, r = (.Ok dst,()) ∧ SortedRow g row.val dst.val ⦄ := by
  unfold eval.query.graph.KeyGraph.position_row eval.query.graph.KeyGraph.position_row_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : Unit × alloc.vec.Vec Usize) => row.val.length - s.2.val.length)
    (inv := fun s => s.2.val.length ≤ row.val.length ∧
        s.2.val = List.replicate s.2.val.length (alloc.vec.Vec.len g.edges))
  · rintro ⟨⟨⟩,v⟩ ⟨le,rep⟩
    dsimp only at le rep
    unfold eval.query.graph.KeyGraph.position_row_loop0.body
    by_cases more : alloc.vec.Vec.len v < Slice.len row
    · have lt : v.val.length < row.val.length := by simpa using more
      have max := row.property
      obtain ⟨t,push,len⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
        (alloc.vec.Vec.len g.edges) (by omega))
      simp only [more,↓reduceIte,Lemma_irPlanTypingSlot.store,push,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      rw [len,List.length_append,List.length_singleton]
      exact ⟨⟨lt,by conv => lhs; rw [rep]
                    rw [List.replicate_succ']⟩,by omega⟩
    · have eq : v.val.length = row.val.length := by clear rep; scalar_tac
      rw [eq] at rep
      have start : PositionPrefix g row.val v.val 0 := by rw [rep]; exact .start ..
      obtain ⟨⟨dst,okFlag⟩,call,sorted⟩ := spec_imp_exists (position_scan valid v start)
      simp only [more,↓reduceIte,call,bind_ok,uncurry]
      cases okFlag
      · simp only [Bool.false_eq_true,↓reduceIte,spec_ok]; exact ⟨_,rfl,.inl rfl⟩
      · simp only [↓reduceIte,spec_ok]; exact ⟨_,rfl,.inr (sorted rfl)⟩
  · simp

end Lemma.Link.QueryGraph
