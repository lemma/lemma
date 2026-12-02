module
public import Proofs.Steps.ListsMono

/-! Package S3: a representation of an old id in a heap with a cell added is a representation in
the old heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- The parts of every cell are earlier cells. -/
def PartsBelow (cs : List eval.heap.Cell) : Prop :=
  ∀ i c, cs[i]? = some c → ∀ j ∈ cellParts c, j < i

theorem getElem?_old {cs : List eval.heap.Cell} {cell c : eval.heap.Cell} {i : Nat}
    (hi : i < cs.length) (h : (cs ++ [cell])[i]? = some c) : cs[i]? = some c := by
  rwa [List.getElem?_append_left hi] at h

theorem pathDown {cs : List eval.heap.Cell} {cell : eval.heap.Cell} (hb : PartsBelow cs) {i : Nat}
    {k : Key} (h : PathRep (cs ++ [cell]) i k) : i < cs.length → PathRep cs i k := by
  induction h with
  | nil h => intro hi; exact .nil (getElem?_old hi h)
  | @push i p s k g h hp hs ih =>
    intro hi
    have h0 := getElem?_old hi h
    have hlt := hb _ _ h0 p.val (by simp [cellParts])
    exact .push h0 (ih (by omega)) hs

theorem repDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hb : PartsBelow cs) {i : Nat} {v : Value} (h : ValueRep nodes (cs ++ [cell]) i v) :
    i < cs.length → ValueRep nodes cs i v := by
  refine ValueRep.rec
    (motive_1 := fun i v _ => i < cs.length → ValueRep nodes cs i v)
    (motive_2 := fun i t _ => i < cs.length → ThunkRep nodes cs i t)
    (motive_3 := fun i I _ => i < cs.length → InstanceRep nodes cs i I)
    (motive_4 := fun i Φ _ => i < cs.length → FrameRep nodes cs i Φ)
    (motive_5 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → InstArgsRep nodes cs a b)
    (motive_6 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → BindsRep nodes cs a b)
    (motive_7 := fun a b _ => (∀ x ∈ a.flatMap (fun r => r.instance.val :: ids r.key),
      x < cs.length) → RowsRep nodes cs a b)
    (motive_8 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ThunkRep nodes cs) a b)
    (motive_9 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ValueRep nodes cs) a b)
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool => intro i b h hi; exact .bool (getElem?_old hi h)
  case k_num => intro i r q h hv hq hi; exact .num (getElem?_old hi h) hv hq
  case k_amt => intro i r m q n h hv hq hm hi; exact .amt (getElem?_old hi h) hv hq hm
  case k_text => intro i v ps h hp hi; exact .text (getElem?_old hi h) hp
  case k_range =>
    intro i a b x y h hx hy ihx ihy hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .range h0 (ihx (by have := hp a.val (by simp [cellParts]); omega))
      (ihy (by have := hp b.val (by simp [cellParts]); omega))
  case k_list =>
    intro i v ts h ht ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .list h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_inst =>
    intro i j I h hj ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .inst h0 (ih (by have := hp j.val (by simp [cellParts]); omega))
  case k_keyed =>
    intro i rows rl h hr ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .keyed h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_ready =>
    intro i v x h hv ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .ready h0 (ih (by have := hp v.val (by simp [cellParts]); omega))
  case k_pending =>
    intro i e f x Φ h he hf ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .pending h0 he (ih (by have := hp f.val (by simp [cellParts]); omega))
  case k_mk =>
    intro i d p args dl k al h hd hp' ha ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 hd (pathDown hb hp' (by have := hp p.val (by simp [cellParts]); omega))
      (ih fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega)
  case k_frame =>
    intro i j bs o I bl ol h hj hb' ho ihj ihb hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 (ihj (by have := hp j.val (by simp [cellParts]); omega))
      (ihb fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega) ho
  case k_argsNil => intro _; exact .nil
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr hall
    exact .cons hl (iht (hall _ (by simp))) (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_bindsNil => intro _; exact .nil
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr hall
    exact .cons (iht (hall _ (by simp))) hj he (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_rowsNil => intro _; exact .nil
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr hall
    refine .cons (ihi (hall _ (by simp))) (ihk fun x hx => hall x ?_) (ihr fun x hx => hall x ?_)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inl (List.mem_cons_of_mem _ hx)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inr hx
  case k_thNil => intro _; exact .nil
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))
  case k_vNil => intro _; exact .nil
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))

theorem thunkDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hb : PartsBelow cs) {i : Nat} {v : Ir.Thunk} (h : ThunkRep nodes (cs ++ [cell]) i v) :
    i < cs.length → ThunkRep nodes cs i v := by
  refine ThunkRep.rec
    (motive_1 := fun i v _ => i < cs.length → ValueRep nodes cs i v)
    (motive_2 := fun i t _ => i < cs.length → ThunkRep nodes cs i t)
    (motive_3 := fun i I _ => i < cs.length → InstanceRep nodes cs i I)
    (motive_4 := fun i Φ _ => i < cs.length → FrameRep nodes cs i Φ)
    (motive_5 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → InstArgsRep nodes cs a b)
    (motive_6 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → BindsRep nodes cs a b)
    (motive_7 := fun a b _ => (∀ x ∈ a.flatMap (fun r => r.instance.val :: ids r.key),
      x < cs.length) → RowsRep nodes cs a b)
    (motive_8 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ThunkRep nodes cs) a b)
    (motive_9 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ValueRep nodes cs) a b)
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool => intro i b h hi; exact .bool (getElem?_old hi h)
  case k_num => intro i r q h hv hq hi; exact .num (getElem?_old hi h) hv hq
  case k_amt => intro i r m q n h hv hq hm hi; exact .amt (getElem?_old hi h) hv hq hm
  case k_text => intro i v ps h hp hi; exact .text (getElem?_old hi h) hp
  case k_range =>
    intro i a b x y h hx hy ihx ihy hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .range h0 (ihx (by have := hp a.val (by simp [cellParts]); omega))
      (ihy (by have := hp b.val (by simp [cellParts]); omega))
  case k_list =>
    intro i v ts h ht ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .list h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_inst =>
    intro i j I h hj ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .inst h0 (ih (by have := hp j.val (by simp [cellParts]); omega))
  case k_keyed =>
    intro i rows rl h hr ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .keyed h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_ready =>
    intro i v x h hv ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .ready h0 (ih (by have := hp v.val (by simp [cellParts]); omega))
  case k_pending =>
    intro i e f x Φ h he hf ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .pending h0 he (ih (by have := hp f.val (by simp [cellParts]); omega))
  case k_mk =>
    intro i d p args dl k al h hd hp' ha ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 hd (pathDown hb hp' (by have := hp p.val (by simp [cellParts]); omega))
      (ih fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega)
  case k_frame =>
    intro i j bs o I bl ol h hj hb' ho ihj ihb hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 (ihj (by have := hp j.val (by simp [cellParts]); omega))
      (ihb fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega) ho
  case k_argsNil => intro _; exact .nil
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr hall
    exact .cons hl (iht (hall _ (by simp))) (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_bindsNil => intro _; exact .nil
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr hall
    exact .cons (iht (hall _ (by simp))) hj he (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_rowsNil => intro _; exact .nil
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr hall
    refine .cons (ihi (hall _ (by simp))) (ihk fun x hx => hall x ?_) (ihr fun x hx => hall x ?_)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inl (List.mem_cons_of_mem _ hx)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inr hx
  case k_thNil => intro _; exact .nil
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))
  case k_vNil => intro _; exact .nil
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))

theorem instanceDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hb : PartsBelow cs) {i : Nat} {v : Instance} (h : InstanceRep nodes (cs ++ [cell]) i v) :
    i < cs.length → InstanceRep nodes cs i v := by
  refine InstanceRep.rec
    (motive_1 := fun i v _ => i < cs.length → ValueRep nodes cs i v)
    (motive_2 := fun i t _ => i < cs.length → ThunkRep nodes cs i t)
    (motive_3 := fun i I _ => i < cs.length → InstanceRep nodes cs i I)
    (motive_4 := fun i Φ _ => i < cs.length → FrameRep nodes cs i Φ)
    (motive_5 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → InstArgsRep nodes cs a b)
    (motive_6 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → BindsRep nodes cs a b)
    (motive_7 := fun a b _ => (∀ x ∈ a.flatMap (fun r => r.instance.val :: ids r.key),
      x < cs.length) → RowsRep nodes cs a b)
    (motive_8 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ThunkRep nodes cs) a b)
    (motive_9 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ValueRep nodes cs) a b)
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool => intro i b h hi; exact .bool (getElem?_old hi h)
  case k_num => intro i r q h hv hq hi; exact .num (getElem?_old hi h) hv hq
  case k_amt => intro i r m q n h hv hq hm hi; exact .amt (getElem?_old hi h) hv hq hm
  case k_text => intro i v ps h hp hi; exact .text (getElem?_old hi h) hp
  case k_range =>
    intro i a b x y h hx hy ihx ihy hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .range h0 (ihx (by have := hp a.val (by simp [cellParts]); omega))
      (ihy (by have := hp b.val (by simp [cellParts]); omega))
  case k_list =>
    intro i v ts h ht ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .list h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_inst =>
    intro i j I h hj ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .inst h0 (ih (by have := hp j.val (by simp [cellParts]); omega))
  case k_keyed =>
    intro i rows rl h hr ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .keyed h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_ready =>
    intro i v x h hv ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .ready h0 (ih (by have := hp v.val (by simp [cellParts]); omega))
  case k_pending =>
    intro i e f x Φ h he hf ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .pending h0 he (ih (by have := hp f.val (by simp [cellParts]); omega))
  case k_mk =>
    intro i d p args dl k al h hd hp' ha ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 hd (pathDown hb hp' (by have := hp p.val (by simp [cellParts]); omega))
      (ih fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega)
  case k_frame =>
    intro i j bs o I bl ol h hj hb' ho ihj ihb hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 (ihj (by have := hp j.val (by simp [cellParts]); omega))
      (ihb fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega) ho
  case k_argsNil => intro _; exact .nil
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr hall
    exact .cons hl (iht (hall _ (by simp))) (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_bindsNil => intro _; exact .nil
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr hall
    exact .cons (iht (hall _ (by simp))) hj he (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_rowsNil => intro _; exact .nil
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr hall
    refine .cons (ihi (hall _ (by simp))) (ihk fun x hx => hall x ?_) (ihr fun x hx => hall x ?_)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inl (List.mem_cons_of_mem _ hx)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inr hx
  case k_thNil => intro _; exact .nil
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))
  case k_vNil => intro _; exact .nil
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))

theorem frameDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hb : PartsBelow cs) {i : Nat} {v : Frame} (h : FrameRep nodes (cs ++ [cell]) i v) :
    i < cs.length → FrameRep nodes cs i v := by
  refine FrameRep.rec
    (motive_1 := fun i v _ => i < cs.length → ValueRep nodes cs i v)
    (motive_2 := fun i t _ => i < cs.length → ThunkRep nodes cs i t)
    (motive_3 := fun i I _ => i < cs.length → InstanceRep nodes cs i I)
    (motive_4 := fun i Φ _ => i < cs.length → FrameRep nodes cs i Φ)
    (motive_5 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → InstArgsRep nodes cs a b)
    (motive_6 := fun a b _ => (∀ x ∈ a.map (·.thunk.val), x < cs.length) → BindsRep nodes cs a b)
    (motive_7 := fun a b _ => (∀ x ∈ a.flatMap (fun r => r.instance.val :: ids r.key),
      x < cs.length) → RowsRep nodes cs a b)
    (motive_8 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ThunkRep nodes cs) a b)
    (motive_9 := fun a b _ => (∀ x ∈ a, x < cs.length) → List.Forall₂ (ValueRep nodes cs) a b)
    ?k_bool ?k_num ?k_amt ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_frame ?k_argsNil ?k_argsCons ?k_bindsNil ?k_bindsCons ?k_rowsNil ?k_rowsCons ?k_thNil
    ?k_thCons ?k_vNil ?k_vCons h
  case k_bool => intro i b h hi; exact .bool (getElem?_old hi h)
  case k_num => intro i r q h hv hq hi; exact .num (getElem?_old hi h) hv hq
  case k_amt => intro i r m q n h hv hq hm hi; exact .amt (getElem?_old hi h) hv hq hm
  case k_text => intro i v ps h hp hi; exact .text (getElem?_old hi h) hp
  case k_range =>
    intro i a b x y h hx hy ihx ihy hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .range h0 (ihx (by have := hp a.val (by simp [cellParts]); omega))
      (ihy (by have := hp b.val (by simp [cellParts]); omega))
  case k_list =>
    intro i v ts h ht ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .list h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_inst =>
    intro i j I h hj ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .inst h0 (ih (by have := hp j.val (by simp [cellParts]); omega))
  case k_keyed =>
    intro i rows rl h hr ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .keyed h0 (ih fun x hx => by have := hp x (by simpa [cellParts] using hx); omega)
  case k_ready =>
    intro i v x h hv ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .ready h0 (ih (by have := hp v.val (by simp [cellParts]); omega))
  case k_pending =>
    intro i e f x Φ h he hf ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .pending h0 he (ih (by have := hp f.val (by simp [cellParts]); omega))
  case k_mk =>
    intro i d p args dl k al h hd hp' ha ih hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 hd (pathDown hb hp' (by have := hp p.val (by simp [cellParts]); omega))
      (ih fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega)
  case k_frame =>
    intro i j bs o I bl ol h hj hb' ho ihj ihb hi
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 (ihj (by have := hp j.val (by simp [cellParts]); omega))
      (ihb fun x hx => by have := hp x (by simp [cellParts]; right; simpa using hx); omega) ho
  case k_argsNil => intro _; exact .nil
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr hall
    exact .cons hl (iht (hall _ (by simp))) (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_bindsNil => intro _; exact .nil
  case k_bindsCons =>
    intro b xs t j e rest ht hj he hr iht ihr hall
    exact .cons (iht (hall _ (by simp))) hj he (ihr fun x hx => hall x (by simp; right; simpa using hx))
  case k_rowsNil => intro _; exact .nil
  case k_rowsCons =>
    intro r xs I ks rest hi hk hr ihi ihk ihr hall
    refine .cons (ihi (hall _ (by simp))) (ihk fun x hx => hall x ?_) (ihr fun x hx => hall x ?_)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inl (List.mem_cons_of_mem _ hx)
    · rw [List.flatMap_cons, List.mem_append]; exact Or.inr hx
  case k_thNil => intro _; exact .nil
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))
  case k_vNil => intro _; exact .nil
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp; right; exact hx))


theorem valuesDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hb : PartsBelow cs) {l : List Nat} {a : List Value}
    (h : List.Forall₂ (ValueRep nodes (cs ++ [cell])) l a) :
    (∀ x ∈ l, x < cs.length) → List.Forall₂ (ValueRep nodes cs) l a := by
  induction h with
  | nil => intro _; exact .nil
  | cons h1 h2 ih =>
    intro hall
    exact .cons (repDown hb h1 (hall _ (by simp))) (ih fun x hx => hall x (by simp; right; exact hx))

theorem subjectDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hb : PartsBelow cs) {i : Nat} {s : Subject}
    (h : SubjectRep nodes (cs ++ [cell]) i s) : i < cs.length → SubjectRep nodes cs i s := by
  intro hi
  cases h with
  | @mk p m en k ml bl h hp hm hbn =>
    have h0 := getElem?_old hi h
    have := hb _ _ h0 p.val (by simp [cellParts])
    exact .mk h0 (pathDown hb hp (by omega)) hm hbn

theorem reqDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hb : PartsBelow cs) {r : eval.heap.Req} {q : Requirement}
    (h : ReqRep nodes (cs ++ [cell]) r q) : (∀ x ∈ reqParts r, x < cs.length) →
    ReqRep nodes cs r q := by
  intro hall
  cases r <;> cases q <;> simp only [ReqRep, reqParts] at h hall ⊢ <;>
    first
    | exact h
    | exact repDown hb h (hall _ (by simp))
    | exact ⟨h.1, valuesDown hb h.2 hall⟩
    | exact valuesDown hb h hall
    | exact ⟨valuesDown hb h.1 (fun x hx => hall x (by simp [hx])),
        valuesDown hb h.2 (fun x hx => hall x (by simp [hx]))⟩

theorem sourceDown {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {cell : eval.heap.Cell} (hb : PartsBelow cs) {i : Nat} {s : Source}
    (h : SourceRep nodes (cs ++ [cell]) i s) : i < cs.length → SourceRep nodes cs i s := by
  intro hi
  cases h with
  | @mk j r s q h hs hr =>
    have h0 := getElem?_old hi h
    have hp := hb _ _ h0
    exact .mk h0 (subjectDown hb hs (by have := hp j.val (by simp [cellParts]); omega))
      (reqDown hb hr fun x hx => by have := hp x (by simp [cellParts, hx]); omega)

end Lemma.Link.Lists
