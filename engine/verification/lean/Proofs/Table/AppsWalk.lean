module
public import Proofs.Table.AppsTail

/-! A walk of the search for the applications (`ApplicationSearch::walk`) from a root of a
definition: its loop keeps `WInv` until the stack is empty (`walk_loop_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Encode

theorem walk_loop_spec (rp : ir.program.Program) {d k : Nat} {R : List (Option Usize × Usize)}
    {owner : Option Usize} {ρ : Usize} (s : Slice ir.program.Node)
    (hs : s.val = rp.exprs.nodes.val) (du stamp : Usize) (hdu : du.val = d)
    (hst : stamp.val = d + 1) (hR : R[k]? = some (owner, ρ)) (base : Nat)
    (stackRoom : stackCap ≤ Usize.max ∨ 1 + partsTotal rp.exprs.nodes.val ≤ Usize.max)
    (tableRoom : base + reachedCount rp.exprs.nodes.val R + 2 ≤ Usize.max)
    (hcap : reachedCount rp.exprs.nodes.val R ≤ 2 ^ 32 - 1)
    (hnodes : ∀ (e : Nat) (n : ir.program.Node), Reached rp.exprs.nodes.val R e →
      rp.exprs.nodes.val[e]? = some n →
      (partsOutside n).length ≤ 2 ^ 32 - 1 ∧ ∀ j ∈ partsOutside n, j < rp.exprs.nodes.val.length)
    (kt : eval.table.KeyTable) (v : alloc.vec.Vec eval.context.Application)
    (seen : alloc.vec.Vec Usize) (st : eval.stacks.IdStack)
    (hI : WInv rp d R k ρ.val base kt v.val seen.val st) :
    eval.context.ApplicationSearch.walk_loop0 kt v seen st s du owner stamp ⦃ q =>
      WInv rp d R k ρ.val base q.1 q.2.1.val q.2.2.1.val q.2.2.2 ∧ q.2.2.2.top.val = 0 ⦄ := by
  unfold eval.context.ApplicationSearch.walk_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × alloc.vec.Vec eval.context.Application ×
      alloc.vec.Vec Usize × eval.stacks.IdStack => wMeasure rp d q.2.2.1.val q.2.2.2.top.val)
    (inv := fun q => WInv rp d R k ρ.val base q.1 q.2.1.val q.2.2.1.val q.2.2.2)
  · rintro ⟨kt, v, seen, st⟩ hI
    dsimp only at hI ⊢
    unfold eval.context.ApplicationSearch.walk_loop0.body
    simp only [eval.stacks.IdStack.is_empty, bind_ok]
    by_cases h0 : st.top.val = 0
    · have : st.top = 0#usize := usize_ext (by simpa using h0)
      simp only [this, decide_true, ↓reduceIte, spec_ok]
      exact ⟨hI, by simp⟩
    · have : (st.top = 0#usize) = False := by
        apply eq_false; intro h; apply h0; rw [h]; rfl
      simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with stack_pop_spec st hI.2.2.2.1 (by omega) as ⟨id, st1, hok1, hitems, hit, htop⟩
      obtain ⟨hT, hcnt, hW, hok, htopW, hits, hO⟩ := hI
      have hidN : id.val < rp.exprs.nodes.val.length :=
        (hW.2.2.2.2.2.2 id.val (by rw [hit]; simp)).1
      have hidl : id.val < seen.val.length := by rw [hW.1]; exact hidN
      obtain ⟨x, hx⟩ : ∃ x, seen.val[id.val]? = some x := ⟨_, List.getElem?_eq_getElem hidl⟩
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx, bind_ok]
      by_cases hxs : x = stamp
      · subst hxs
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hsx : Stamped seen.val (d + 1) id.val := by simp [Stamped, hx, hst]
        rw [hit, List.map_append] at hW
        obtain ⟨V0, V, hVs, hV0, hrun⟩ := hO
        rw [hit, List.map_append, List.reverse_append] at hrun
        have hO' : WOrd rp.exprs.nodes.val d ρ.val seen.val ((stackItems st1).map (·.val)) :=
          ⟨V0, V, hVs, hV0, run_seen_inv (by simpa using hrun) ((hVs id.val).mp hsx)⟩
        refine ⟨⟨hT, hcnt, wseen_skip hW hsx, hok1, by omega, by rw [hitems]; exact hits, hO'⟩, ?_⟩
        unfold wMeasure
        omega
      · have hb : (x != stamp) = true := by simpa using hxs
        simp only [hb, ↓reduceIte]
        obtain ⟨node, hnode⟩ : ∃ nd, rp.exprs.nodes.val[id.val]? = some nd :=
          ⟨_, List.getElem?_eq_getElem hidN⟩
        step as ⟨y, imb, hy, himb⟩
        subst himb
        rw [slice_index_ok (v := s) (by rw [hs]; exact hnode), bind_ok]
        have hun : ¬ Stamped seen.val (d + 1) id.val := by
          simp only [Stamped, hx, Option.map_some, Option.some.injEq]
          intro h; apply hxs; exact usize_ext (by omega)
        have ht := tail_spec rp du stamp hdu hst hR base stackRoom tableRoom hcap hnodes kt v seen st st1 id
          node ⟨hT, hcnt, hW, hok, htopW, hits, hO⟩ hok1 hitems hit htop hnode hun
        cases node
        all_goals
          refine spec_mono ht ?_
          rintro (q | q) h
          · exact h
          · exact h.elim
  · exact hI

/-- The search after the walks from the roots of `R` before the position `k`, of the definition
`d`: the marks of the definition are the nodes those roots reach, and the stack is empty, its
buffer within `stackCap`. -/
def BInv (rp : ir.program.Program) (d : Nat) (R : List (Option Usize × Usize)) (k base : Nat)
    (S : eval.context.ApplicationSearch) : Prop :=
  TabInv rp d R k S.table S.applications.val S.seen.val ∧
  S.table.entries.val.length ≤ base + stampW S.seen.val (d + 1) (fun _ => 1) ∧
  S.seen.val.length = rp.exprs.nodes.val.length ∧
  (∀ (e : Nat) (x : Usize), S.seen.val[e]? = some x → x.val ≤ d + 1) ∧
  (∀ e, Stamped S.seen.val (d + 1) e ↔ Reached rp.exprs.nodes.val (R.take k) e) ∧
  S.stack.top.val = 0 ∧ StackOk S.stack ∧ S.stack.items.val.length ≤ stackCap

/-- `TabInv` holds after more walks when no mark changed. -/
theorem tabInv_succ {rp : ir.program.Program} {d : Nat} {R : List (Option Usize × Usize)}
    {k : Nat} {kt : eval.table.KeyTable} {apps : List eval.context.Application}
    {seen : List Usize} (h : TabInv rp d R k kt apps seen) : TabInv rp d R (k + 1) kt apps seen := by
  obtain ⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩ := h
  refine ⟨hw, hl, hsl, hfin, hgt, hc, fun n => ?_⟩
  have := hpart n
  unfold KeyPartial at this ⊢
  split
  · next k' hk =>
    rw [hk] at this
    obtain ⟨ap, i, r, ha, hi, hr, ho, hf, hne⟩ := this
    exact ⟨ap, i, r, ha, by omega, hr, ho, hf, hne⟩
  · next hk => rw [hk] at this; exact this

theorem stackItems_zero {st : eval.stacks.IdStack} (h : st.top.val = 0) : stackItems st = [] := by
  simp [stackItems, h]

/-- A walk from the root `k` of `R` marks the nodes it reaches and keeps the table of applications
as `TabInv` says. -/
theorem walk_spec (rp : ir.program.Program) {d k : Nat} {R : List (Option Usize × Usize)}
    {owner : Option Usize} {ρ : Usize} (S : eval.context.ApplicationSearch)
    (s : Slice ir.program.Node) (hs : s.val = rp.exprs.nodes.val) (du : Usize) (hdu : du.val = d)
    (hR : R[k]? = some (owner, ρ)) (hρ : ρ.val < rp.exprs.nodes.val.length)
    (hb : PartsBelow rp.exprs.nodes.val) (base : Nat)
    (hd : d < Usize.max)
    (stackRoom : stackCap ≤ Usize.max ∨ 1 + partsTotal rp.exprs.nodes.val ≤ Usize.max)
    (tableRoom : base + reachedCount rp.exprs.nodes.val R + 2 ≤ Usize.max)
    (hcap : reachedCount rp.exprs.nodes.val R ≤ 2 ^ 32 - 1)
    (hnodes : ∀ (e : Nat) (n : ir.program.Node), Reached rp.exprs.nodes.val R e →
      rp.exprs.nodes.val[e]? = some n →
      (partsOutside n).length ≤ 2 ^ 32 - 1 ∧ ∀ j ∈ partsOutside n, j < rp.exprs.nodes.val.length)
    (hB : BInv rp d R k base S) :
    eval.context.ApplicationSearch.walk S s du owner ρ ⦃ S' => BInv rp d R (k + 1) base S' ⦄ := by
  obtain ⟨hT, hcnt, hl, hle, hiff, htop, hok, hits⟩ := hB
  unfold eval.context.ApplicationSearch.walk
  obtain ⟨stamp, hst, hstv⟩ := usize_add_ok (x := du) (y := 1#usize) (by simp; omega)
  have hstv' : stamp.val = d + 1 := by simp at hstv; omega
  rw [hst, bind_ok]
  step with stack_push_items S.stack ρ hok (by omega) as ⟨st, hok1, hit1, htop1, hits1⟩
  have hit : stackItems st = [ρ] := by rw [hit1, stackItems_zero htop]; rfl
  have hW : WSeen rp.exprs.nodes.val d R k ρ.val S.seen.val ((stackItems st).map (·.val)) := by
    rw [hit]
    refine ⟨hl, hle, fun e he => (hiff e).mpr he, fun e he => Or.inl ((hiff e).mp he),
      fun x nd hx hnd p hp => Or.inl ?_, Or.inr (by simp), fun s' hs' => ?_⟩
    · obtain ⟨r, hr, hre⟩ := (hiff x).mp hx
      exact (hiff p).mpr ⟨r, hr, ReachesOutside.tail hre hnd hp⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs'
      subst hs'
      exact ⟨hρ, .refl _⟩
  have hO : WOrd rp.exprs.nodes.val d ρ.val S.seen.val ((stackItems st).map (·.val)) := by
    classical
    refine ⟨(List.range S.seen.val.length).filter (fun e => decide (Stamped S.seen.val (d + 1) e)),
      (List.range S.seen.val.length).filter (fun e => decide (Stamped S.seen.val (d + 1) e)),
      fun e => ?_, List.prefix_refl _, ?_⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · intro he
        refine ⟨?_, he⟩
        unfold Stamped at he
        cases hx : S.seen.val[e]? with
        | none => rw [hx] at he; simp at he
        | some x => exact (List.getElem?_eq_some_iff.mp hx).1
      · exact fun h => h.2
    · rw [hit]
      refine run_root hb _ ρ.val fun y hy z hz => ?_
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hy ⊢
      obtain ⟨r, hr, hre⟩ := (hiff y).mp hy.2
      have hzs : Stamped S.seen.val (d + 1) z := (hiff z).mpr ⟨r, hr, reach_trans hre hz⟩
      refine ⟨?_, hzs⟩
      unfold Stamped at hzs
      cases hx : S.seen.val[z]? with
      | none => rw [hx] at hzs; simp at hzs
      | some x => exact (List.getElem?_eq_some_iff.mp hx).1
  have hI : WInv rp d R k ρ.val base S.table S.applications.val S.seen.val st :=
    ⟨tabInv_succ hT, hcnt, hW, hok1, by omega, by unfold stackCap at hits ⊢; omega, hO⟩
  step with walk_loop_spec rp s hs du stamp hdu hstv' hR base stackRoom tableRoom hcap hnodes S.table
    S.applications S.seen st hI as ⟨kt, v, seen, st2, hI2, htop2⟩
  obtain ⟨hT2, hcnt2, hW2, hok2, -, hits2, -⟩ := hI2
  rw [stackItems_zero htop2] at hW2
  exact ⟨hT2, hcnt2, hW2.1, hW2.2.1, wseen_end (r := (owner, ρ)) hR hW2, htop2, hok2, hits2⟩

end Lemma.Link.TableSpec
