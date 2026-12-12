module
public import Proofs.Query.RoomCountCntMustSplitRun

/-! Selection in the widening list, followed by forces of its actual thunks in accepting. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.BoundProof
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.QueryWorld CntS RoomQ

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry} {Tf : List Key}

/-- The answer entry that supplied this positive binding, including the actual
list, its index, and the frame of the receiving operator. -/
def SelectedEntry (entries : List Entry) (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Prop :=
  ∃ l b, op.bodyOp? = some (l, b) ∧ ∃ a ∈ entries, a.place = ⟨Φ, l⟩ ∧
    ∃ (v : Value) (ts : List Thunk) (k : Nat), a.outcome = .val v ∧ v.asList? = some ts ∧ ts[k]? = some t ∧ j = k + 1

/-- Binders newly introduced by accepting have its ordinary provenance. Every
other binder keeps its selection from the original answer. -/
def SelectedBind (w : World) (entries : List Entry) : Check where
  inst _ := True
  bind Φ op t j := LegitBind w Φ op t j ∨ SelectedEntry entries Φ op t j

/-- Accepting evaluation introduces ordinary bindings and keeps the selected
entries in frames it reads. -/
theorem worldCheck_selected {w : World} : WorldCheck w A (SelectedBind w es) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := fun {π _ _ j _} _ _ hp hv hl ht op b hb =>
    Or.inl (show LegitBind w π.frame op _ _ from ⟨π.expr, b, hb, Or.inr ⟨j, rfl, hp, _, _, hv, hl, ht⟩⟩)
  pend := fun {_ _ l b} hb hm _ => Or.inl ⟨l, b, hb, Or.inl ⟨rfl, rfl, hm⟩⟩

/-- Canonicalization keeps the answer witness. A swap only touches bindings under a
zero row, whereas every answer entry supplying a binding is outside all zero rows. -/
theorem mdc_selected_binds (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hR : MRun c A L e Tf) {π : Place} (hπ : π ∈ MDcT hS hT he Tf) :
    HoldF (SelectedBind (c.accepting A L) es) π.frame := by
  let w := c.accepting A L
  let E := env_accepting hS
  have H := worldCheck_selected (A := A) (w := w) (es := es)
  have keeps : Keeps w A (SelectedBind w es) := by
    apply keeps_of E H
    intro R R' dd hO Φ hF ho
    refine Lemma.Ir.FrameHold.hold_rF (K := Ren.Below R R') (fun _ _ _ => trivial)
      (fun Ψ op t j hsel hΨ _ => ?_) hF
      (Ren.oF_mono (fun _ h => h.elim Or.inl Or.inl) ho)
    rcases hsel with hb | ⟨l, b, hb, a, hm, ha, -⟩
    · exact Or.inl (legitBind_swap E hO hb hΨ)
    · have hnot := entry_path hS hT.1 hT.placedIn hm
      rw [ha] at hnot
      exact (hnot (below_zero hO (Ren.oI_path _ (Ren.oF_instance _ hΨ)))).elim
  have entry : HoldF (SelectedBind w es) e.place.frame :=
    entry_hold_answer hT he (fun _ => trivial)
      (fun Φ op l b v ts t j a hb hm ha ho hl ht =>
        Or.inr ⟨l, b, hb, a, hm, ha, v, ts, j, ho, hl, ht, rfl⟩)
  exact (ids_hold E keeps (run_must hS hT he hR).2.1 (fun _ _ _ _ h => False.elim h)
    (answer_good_accepting hS _ hT e he) entry
    (mdc_canon_run hS hT he hR (fun _ _ => False) π hπ).1).2

/-- Recover the entry even when the foreign binder occurs outside several
newer binders of the must frame. -/
theorem mdc_foreign_entry (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hR : MRun c A L e Tf) {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {pr op : Expr} {t : Thunk} {k j : Nat}
    (hπ : (⟨.mk i bs ow, pr⟩ : Place) ∈ MDcT hS hT he Tf)
    (hk : bs[k]? = some ((t, j), op))
    (hf : ¬ LegitBind (c.accepting A L) (outside i bs ow k) op t j) :
    SelectedEntry es (outside i bs ow k) op t j := by
  cases mdc_selected_binds hS hT he hR hπ with
  | mk _ _ hb => exact (hb k _ hk).resolve_left hf

/-- The selected expression itself has an entry of total, including when its
accepting result differs from the outcome stored there. A keyed row is ready. -/
theorem SelectedEntry.pending_entry {Φ Ψ : Frame} {op x : Expr} {j : Nat} {bound : Nat}
    (hT : TotalLaw c bound es) (h : SelectedEntry es Φ op (.pending x Ψ) j) :
    HasEntry es ⟨Ψ, x⟩ := by
  obtain ⟨l, b, _, a, hm, _, v, ts, k, ho, hl, ht, _⟩ := h
  have hp := List.mem_of_getElem? ht
  have hv : v = .list ts := by
    cases v <;> simp only [Value.asList?, reduceCtorEq, Option.some.injEq] at hl
    case list => rw [hl]
    case keyed =>
      subst ts
      obtain ⟨_, _, he⟩ := List.mem_map.mp hp
      cases he
  rw [hv] at ho
  exact hT.2.1 _ (.list (hT.2.2.2 a hm) ((Memo.ofEntries_of_mem hT.1.1 hm).trans
    (congrArg some ho)) hp rfl)

/-- Each answer frame has positive slots, with their selecting entries. -/
theorem answer_selected_frame (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {e : Entry} (hm : e ∈ es) :
    Concrete e.place.frame ∧ HoldF ⟨fun _ => True, SelectedEntry es⟩ e.place.frame := by
  have hall := entry_hold_answer (C := ⟨fun _ => True, SelectedEntry es⟩) hT hm
    (fun _ => trivial) (fun Φ op l b v ts t j a hb hm ha ho hl ht =>
      ⟨l, b, hb, a, hm, ha, v, ts, j, ho, hl, ht, rfl⟩)
  refine ⟨?_, hall⟩
  generalize he : e.place.frame = Ψ at hall ⊢
  obtain ⟨i, bs, ow⟩ := Ψ
  cases hall with
  | mk _ _ hb =>
    intro b hmem
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨_, _, _, _, _, _, _, _, n, _, _, _, hn⟩ := hb k b hk
    exact hn ▸ Nat.succ_ne_zero n

/-- The selected source is concrete even if a newer binder at the receiving
projection is at position zero. Every binding inside its captured frame is
itself a selection from the same answer. -/
theorem SelectedEntry.pending_frame (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ Ψ : Frame} {op x : Expr} {j : Nat} (h : SelectedEntry es Φ op (.pending x Ψ) j) :
    Concrete Ψ ∧ HoldF ⟨fun _ => True, SelectedEntry es⟩ Ψ := by
  obtain ⟨a, hm, ha⟩ := h.pending_entry hT
  have frame := answer_selected_frame hT hm
  rw [ha] at frame
  exact frame

/-- At the original projection in the run, the unresolved positive operand
is exactly a pending entry of this answer. Its captured frame is concrete,
and its source operator and every enclosing selection can be read from total. -/
theorem mdc_foreign_projection_entry (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (hR : MRun c A L e Tf)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j l : Nat} {t : Thunk} {op : Expr} {ds : Finset Nat} {ty : Ty} {o : Occ}
    (ho : o.e = .project (.binder k) l ds ty)
    (hπ : (⟨.mk i bs ow, o.e⟩ : Place) ∈ MDcT hS hT he Tf)
    (hk : bs[k]? = some ((t, j), op))
    (hf : ¬ LegitBind (c.accepting A L) (outside i bs ow k) op t j) :
    let w := c.accepting A L
    let π : Place := ⟨.mk i bs ow, o.e⟩
    (QueryMust.nd w π ≤ (o.kidC c.prog A L.rows 0).v ∧
      QueryMust.nd w π ≤ (o.kidW c.prog A L.rows 0).v) ∨
    ∃ x Ψ, t = .pending x Ψ ∧ w.Changes ⟨Ψ, x⟩ ∧ HasEntry es ⟨Ψ, x⟩ ∧ Concrete Ψ ∧
      HoldF ⟨fun _ => True, SelectedEntry es⟩ Ψ ∧
      ThunkProv.ElemSite (c.widening A L) A x Ψ ∧ ThunkProv.ElemSite w A x Ψ := by
  obtain ⟨hg, hb⟩ := mdc_frames hS hT he hR _ hπ
  cases hb with
  | mk _ _ hbind =>
    rcases foreign_projection_cases hS hk hg.inv.2 (hbind k _ hk) hf l ds ty ho with h | h
    · exact Or.inl h
    · obtain ⟨x, Ψ, rfl, hc, hs⟩ := h
      have sel := mdc_foreign_entry hS hT he hR hπ hk hf
      obtain ⟨hcon, hframe⟩ := sel.pending_frame hT
      exact Or.inr ⟨x, Ψ, rfl, hc, sel.pending_entry hT, hcon, hframe, hs⟩

/-- A pending item selected from an actual map list was made at a positive input
position. Its input is the particular thunk found at that position. -/
theorem selected_map_input {w : World} (F : FamWorld w A L) {Φ Ψ : Frame}
    {l b x : Expr} {v : Value} {ts : List Thunk}
    (hg : GoodP w A ⟨Φ, .map l b⟩) (hv : MayOut w ⟨Φ, .map l b⟩ (.val v))
    (hl : v.asList? = some ts) (ht : Thunk.pending x Ψ ∈ ts) :
    ∃ t j, x = b ∧ Ψ = Φ.extend (.map l b) t (j + 1) ∧ ElemFrom w ⟨Φ, l⟩ t := by
  rcases elem_list_cases F hg hv rfl hl ht with h | h | ⟨_, _, _, _, h, -⟩ | ⟨_, h, -⟩ | h
  · cases h with | pass _ hf _ => simp [Place.Flows] at hf
  · cases h
  · cases h
  · cases h
  · cases h with
    | mapV ho hlist hi => exact ⟨_, _, rfl, rfl, .list ho hlist (List.mem_of_getElem? hi)⟩

/-- Once a map input changes, the map's positive pending bodies are absent
from its elements. Pointwise count transfer cannot use membership of this
same thunk in the accepting map. -/
theorem positive_map_not_elem {w : World} (F : FamWorld w A L) {Φ : Frame}
    {l b : Expr} {t : Thunk} {n : Nat} (hg : GoodP w A ⟨Φ, .map l b⟩)
    (hc : w.Changes ⟨Φ, l⟩) :
    ¬ ElemFrom w ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) t (n + 1))) := by
  intro ht
  rcases map_elem F hg ht with ⟨u, j, hb, h⟩ | ⟨_, h, -⟩
  · rcases hb with ⟨rfl, -, -⟩ | ⟨_, _, _, -, hn, -⟩
    · cases Φ
      simp [Frame.extend, Frame.bound, Frame.instance, Frame.owner] at h
    · exact hn hc
  · cases h

/-- The selected map body's input is itself an indexed selection from total,
in the exact frame that was used to produce the outer list. -/
theorem SelectedEntry.map_input (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ Ψ : Frame} {op l b x body : Expr} {j : Nat}
    (sel : SelectedEntry es Φ op (.pending x Ψ) j) (hop : op.bodyOp? = some (.map l b, body)) :
    j ≠ 0 ∧ GoodP (c.widening A L) A ⟨Φ, .map l b⟩ ∧
      ∃ t n, x = b ∧ Ψ = Φ.extend (.map l b) t (n + 1) ∧
        SelectedEntry es Φ (.map l b) t (n + 1) ∧
        ElemFrom (c.widening A L) ⟨Φ, l⟩ t := by
  have captured := (sel.pending_frame hT).2
  obtain ⟨src, bd, hsrc, a, hm, ha, v, ts, k, ho, hl, ht, hj⟩ := sel
  rw [hop] at hsrc
  cases hsrc
  obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
  have hv := OutcomeChain.ReachHold.entries_mayOut_widening hS hT idx a hi
  have hg : GoodP (c.widening A L) A a.place := answer_good_widening hS _ hT a hm
  rw [ha, ho] at hv
  rw [ha] at hg
  obtain ⟨t, n, rfl, rfl, input⟩ :=
    selected_map_input (famW_widening hS) hg hv hl (List.mem_of_getElem? ht)
  cases Φ
  exact ⟨by omega, hg, t, n, rfl, rfl, holdF_headC captured, input⟩

/-- For an identity map the accepting force of its positive body reads exactly
the selected input thunk for the purpose of an instance upper bound. -/
theorem identity_input_cover {w : World} {Φ : Frame} {l : Expr} {t : Thunk} {n m : Nat}
    (ht : AtMost (TInst w t) m) :
    AtMost (TInst w (.pending (.binder 0) (Φ.extend (.map l (.binder 0)) t (n + 1)))) m := by
  rw [tInst_pending]
  cases Φ
  exact ht.mono (fun _ h => positive_binder (k := 0) rfl (Nat.succ_ne_zero n) h) le_rfl

/-- A pending element of a filtered literal in the selecting world still points
to an actual literal item in its original frame. -/
theorem selected_filter_item {w : World} (F : FamWorld w A L) {Φ Ψ : Frame}
    {xs : List Expr} {ty : Elem} {cond x : Expr}
    (hg : GoodP w A ⟨Φ, .filter (.list xs ty) cond⟩)
    (ht : ElemFrom w ⟨Φ, .filter (.list xs ty) cond⟩ (.pending x Ψ)) :
    Ψ = Φ ∧ ∃ k : Nat, xs[k]? = some x := by
  rcases sub_elems F (x := .filter (.list xs ty) cond) rfl hg ht with h | ⟨_, h, -⟩ | ⟨_, _, h, -⟩
  · have hgl := (F.ranked.operand hg (Or.inl rfl)).1
    rcases list_elems F hgl h with ⟨p, hp, hpeq⟩ | ⟨_, hpeq, -⟩
    · cases hpeq
      exact ⟨rfl, List.mem_iff_getElem?.mp hp⟩
    · cases hpeq
  · cases h
  · cases h

/-- The selected item of a filtered literal, forced in another world, fits the
binder count there. The site and environment concern only the literal's parent. -/
theorem selected_filter_bound {w w' : World} (F : FamWorld w A L) (F' : FamWorld w' A L)
    {Φ : Frame} {xs : List Expr} {ty : Elem} {cond : Expr} {t : Thunk}
    {os : List (Nat × Nat)} {a : Ann} {E : Room.Env} {N : Nat} {mode : Bool}
    (hN : ∀ k n, w.ctx.req k = some (.rows n) → n ≤ N)
    (S : Site w A Φ os (.filter (.list xs ty) cond) a)
    (hE : ∀ X, EnvOK w A E Φ os X True) (hc : mode = true → Concrete Φ)
    (hg : GoodP w' A ⟨Φ, .filter (.list xs ty) cond⟩)
    (ht : ElemFrom w' ⟨Φ, .filter (.list xs ty) cond⟩ t) :
    let op := cntB w.ctx.prog A N mode E (.filter (.list xs ty) cond) a
    AtMost (TInst w t) (1 + if mode then op.ee else op.ei) := by
  dsimp only
  cases t with
  | ready v => exact tInst_ready_le.mono (fun _ h => h) (Nat.le_add_right _ _)
  | pending x Ψ =>
    obtain ⟨rfl, k, hk⟩ := selected_filter_item F' hg ht
    obtain ⟨Γ, hr⟩ := S.ranked F.hyp
    obtain ⟨al, ab, ha⟩ := two_parts hr.length_eq
    have Sl := site_operand S (l := .list xs ty) (b := cond) rfl ha
    have Si := site_part Sl rfl id (part_mem F.hyp Sl (i := k) hk)
    let pa := al.parts.getD k default
    have hi := (cnt_structC F N hN _ mode x pa E _ os pa True (Nat.lt_succ_self _)
      Si (notAbove_refl _) (hE pa) (Or.inl trivial) hc).v
    rw [tInst_pending]
    have hle := literal_item_le w.ctx.prog A N mode E xs ty al hk
    rw [cntB_unfold w.ctx.prog A N mode E (.filter (.list xs ty) cond)]
    cases mode <;> simp only [cntNode, kidB, partB, Expr.parts, List.getElem?_cons_zero,
      ha, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte] <;>
      exact hi.mono (fun _ h => h) (by first | exact hle.1.trans (Nat.le_add_left _ _)
                                             | exact hle.2.trans (Nat.le_add_left _ _))

/-- The map's real positive input can differ from every accepting body frame.
Its accepting instances still fit the element counts of the mapped list. -/
theorem selected_identity_bound {w w' : World} (F : FamWorld w A L) (F' : FamWorld w' A L)
    {Φ : Frame} {xs : List Expr} {ty : Elem} {cond : Expr} {t : Thunk} {n N : Nat}
    {os : List (Nat × Nat)} {a : Ann} {E : Room.Env} {mode : Bool}
    (hN : ∀ k m, w.ctx.req k = some (.rows m) → m ≤ N)
    (S : Site w A Φ os (.map (.filter (.list xs ty) cond) (.binder 0)) a)
    (hE : ∀ X, EnvOK w A E Φ os X True) (hc : mode = true → Concrete Φ)
    (hg : GoodP w' A ⟨Φ, .map (.filter (.list xs ty) cond) (.binder 0)⟩)
    (ht : ElemFrom w' ⟨Φ, .filter (.list xs ty) cond⟩ t) :
    let expr := Expr.map (.filter (.list xs ty) cond) (.binder 0)
    let src := cntB w.ctx.prog A N mode E expr a
    let forced := TInst w (.pending (.binder 0) (Φ.extend expr t (n + 1)))
    AtMost forced src.ee ∧ AtMost forced src.ei := by
  dsimp only
  obtain ⟨Γ, hr⟩ := S.ranked F.hyp
  obtain ⟨al, ab, ha⟩ := two_parts hr.length_eq
  have Sf := site_operand S (l := .filter (.list xs ty) cond) (b := .binder 0) rfl ha
  have bound := identity_input_cover (Φ := Φ) (n := n) (l := .filter (.list xs ty) cond)
    (selected_filter_bound F F' hN Sf hE hc (F'.ranked.operand hg (Or.inl rfl)).1 ht)
  let op := cntB w.ctx.prog A N mode E (.filter (.list xs ty) cond) al
  have hv : AtMost (TInst w (.pending (.binder 0)
      (Φ.extend (.map (.filter (.list xs ty) cond) (.binder 0)) t (n + 1))))
      (cntB w.ctx.prog A N mode (E.push op) (.binder 0) ab).v := by
    simpa [cntB, cntF, Room.Env.push, op] using bound
  have hb := map_body_le w.ctx.prog A N mode E (.filter (.list xs ty) cond) (.binder 0) a false
  simp only [Bool.false_eq_true, ↓reduceIte, ha, List.getD_cons_zero, List.getD_cons_succ] at hb
  exact ⟨hv.mono (fun _ h => h) hb.1, hv.mono (fun _ h => h) hb.2⟩

end Lemma.Link.RoomCount.MustSplit
