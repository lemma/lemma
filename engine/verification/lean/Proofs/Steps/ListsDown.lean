module
public import Proofs.Steps.ListsMono
public import Proofs.Heap.Same

/-! a representation of an old id in an extension of a heap is a representation in the
old heap, when the parts of every old cell are earlier cells and its ranges lie in chunks of the
old heap (`CellSpans`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Link.HeapSpec

/-- The parts of every cell are earlier cells. -/
def PartsBelow (h : eval.heap.Heap) : Prop :=
  ∀ (i : Nat) (c : eval.heap.Cell), h.cells.val[i]? = some c → ∀ j ∈ cellParts h c, j < i

/-- The ranges of every cell lie in chunks of their arrays. -/
def SpansIn (h : eval.heap.Heap) : Prop :=
  ∀ (i : Nat) (c : eval.heap.Cell), h.cells.val[i]? = some c → CellSpans h c

/-- The ranges of the cells of a well formed heap lie in chunks: the index has the hash of every
cell, and a cell has a hash exactly when `view` reads it. -/
theorem spansIn_of_wf {nodes : List ir.program.Node} {h : eval.heap.Heap} (hw : WfHeap nodes h) :
    SpansIn h := by
  intro i c hc
  obtain ⟨x, hx, -⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 i c hc
  exact (cellSpans_iff h c).mpr (hash_cell_ok_iff.mp ⟨x, hx⟩)

theorem getElem?_old {α : Type} {l l' : List α} (hp : l <+: l') {i : Nat} {x : α}
    (hi : i < l.length) (h : l'[i]? = some x) : l[i]? = some x := by
  obtain ⟨t, rfl⟩ := hp
  rwa [List.getElem?_append_left hi] at h

section Down

variable {h h' : eval.heap.Heap} (he : HeapExtends h h')

include he

variable (hb : PartsBelow h)

include hb

theorem pathDown {i : Nat} {k : Key} (hk : PathRep h' i k) : i < h.cells.val.length →
    PathRep h i k := by
  induction hk with
  | nil h0 => intro hi; exact .nil (getElem?_old he.cells hi h0)
  | @push i p s k g h0 hp hs ih =>
    intro hi
    have c0 := getElem?_old he.cells hi h0
    have hlt := hb _ _ c0 p.val (by simp [cellParts])
    exact .push c0 (ih (by omega)) hs

end Down

/-- The cases of the recursors of the values, thunks, instances and frames, for
the heap `h`, `he : HeapExtends h h'`, `hb : PartsBelow h` and `hs : SpansIn h`. -/
macro "down_cases" h:ident he:ident hb:ident hs:ident : tactic => `(tactic| (
  case k_bool => intro i b h0 hi; exact .bool (getElem?_old ($he).cells hi h0)
  case k_num =>
    intro i x r q h0 hr hv hq hi
    have c0 := getElem?_old ($he).cells hi h0
    exact .num c0 (numberRep_down $he ($hs _ _ c0) hr) hv hq
  case k_amt =>
    intro i x r m q n h0 hr hv hq hm hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc := $hs _ _ c0
    exact .amt c0 (numberRep_down $he hc.1 hr) hv hq (cellMeasRep_down $he hc.2 hm)
  case k_text =>
    intro i s ps h0 _ hp hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).words.val s := $hs _ _ c0
    exact .text c0 hc (by rw [← spanOf_extend ($he).words hc]; exact hp)
  case k_range =>
    intro i a b x y h0 _ _ ihx ihy hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .range c0 (ihx (by have := hp a.val (by simp [cellParts]); omega))
      (ihy (by have := hp b.val (by simp [cellParts]); omega))
  case k_list =>
    intro i s ts h0 _ _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).ids.val s := $hs _ _ c0
    have hp := $hb _ _ c0
    have e := ($he).spanIds hc
    refine .list c0 hc ?_
    rw [← e]
    exact ih fun x hx => by
      rw [e] at hx
      have := hp x (by simpa [cellParts] using hx)
      omega
  case k_inst =>
    intro i j I h0 _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .inst c0 (ih (by have := hp j.val (by simp [cellParts]); omega))
  case k_keyed =>
    intro i s v rl h0 _ _ _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).rows.val s ∧ SpanIn ($h).ids.val v := $hs _ _ c0
    have hp := $hb _ _ c0
    have e1 := spanOf_extend ($he).rows hc.1
    have e2 := ($he).spanIds hc.2
    refine .keyed c0 hc.1 hc.2 ?_
    rw [← e1, ← e2]
    refine ih (fun x hx => ?_) (fun r hr => ?_)
    · rw [e2] at hx
      have := hp x (by simp only [cellParts]; exact List.mem_append_right _ hx)
      omega
    · rw [e1] at hr
      have := hp r.instance.val (by
        simp only [cellParts]
        exact List.mem_append_left _ (List.mem_map_of_mem hr))
      omega
  case k_ready =>
    intro i v x h0 _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .ready c0 (ih (by have := hp v.val (by simp [cellParts]); omega))
  case k_pending =>
    intro i e f x Φ h0 hx _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .pending c0 hx (ih (by have := hp f.val (by simp [cellParts]); omega))
  case k_mk =>
    intro i d p s dl k al h0 hd hp' _ _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).args.val s := $hs _ _ c0
    have hp := $hb _ _ c0
    have e := spanOf_extend ($he).args hc
    refine .mk c0 hd (pathDown $he $hb hp' (by have := hp p.val (by simp [cellParts]); omega)) hc ?_
    rw [← e]
    exact ih fun x hx => by
      rw [e] at hx
      have := hp x.thunk.val (by
        simp only [cellParts]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
      omega
  case k_root =>
    intro i j o I ol h0 _ ho ihj hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .root c0 (ihj (by have := hp j.val (by simp [cellParts]); omega)) ho
  case k_cons =>
    intro i j p o b I bl ol t n e h0 _ ho _ hk hx _ ihj iht ihp hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .cons c0 (ihj (by have := hp j.val (by simp [cellParts]); omega)) ho
      (iht (by have := hp b.thunk.val (by simp [cellParts]); omega)) hk hx
      (ihp (by have := hp p.val (by simp [cellParts]); omega))
  case k_argsNil => intro _; exact .nil
  case k_argsCons =>
    intro a xs l t rest hl _ _ iht ihr hall
    exact .cons hl (iht (hall a (by simp))) (ihr fun x hx => hall x (by simp [hx]))
  case k_rowsNil => intro vs _ _; exact .nil
  case k_rowsCons =>
    intro vs r xs I ks rest _ hs1 _ _ ihi ihk ihr hv hrs
    exact .cons (ihi (hrs r (by simp))) hs1
      (ihk fun x hx => hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      (ihr hv fun r' hr' => hrs r' (by simp [hr']))
  case k_thNil => intro _; exact .nil
  case k_thCons =>
    intro a b l1 l2 _ _ ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp [hx]))
  case k_vNil => intro _; exact .nil
  case k_vCons =>
    intro a b l1 l2 _ _ ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp [hx]))))

section Down

variable {nodes : List ir.program.Node} {h h' : eval.heap.Heap} (he : HeapExtends h h')
  (hb : PartsBelow h) (hs : SpansIn h)

include he hb hs

end Down

end Lemma.Link.Lists
