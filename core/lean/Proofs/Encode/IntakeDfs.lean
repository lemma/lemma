module
public import Proofs.Encode.IntakeStack

/-! `application_in` (`core/src/eval/context.rs`): the depth-first search of the nodes reachable
from a root outside the bodies of list operators, for the application with a name. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The node is an application with the name. -/
def NamedNode (nm : Nat) : ir.program.Node → Prop
  | .Apply _ n _ => n.val = nm
  | _ => False

/-- The nodes reachable from a node through the parts outside bodies. -/
inductive NodeReach (nodes : List ir.program.Node) : Nat → Nat → Prop where
  | refl (i : Nat) : NodeReach nodes i i
  | step {i j k : Nat} {n : ir.program.Node} (h : nodes[i]? = some n) (hj : j ∈ partsOut n)
      (hr : NodeReach nodes j k) : NodeReach nodes i k

theorem is_application_named_spec (node : ir.program.Node) (nm : Usize) :
    eval.context.is_application_named node nm ⦃ r => r = true ↔ NamedNode nm.val node ⦄ := by
  cases node <;> simp [eval.context.is_application_named, NamedNode]
  rename_i d n a
  constructor
  · intro h; exact congrArg UScalar.val h
  · intro h; exact UScalar.eq_of_val_eq h

theorem application_in_loop0_spec (self : eval.context.Ctx) (seen : alloc.vec.Vec Bool)
    (k : Usize) (hk : k.val ≤ self.program.exprs.nodes.val.length) 
    (hl : seen.val.length = k.val) :
    eval.context.Ctx.application_in_loop0 self seen k ⦃ r =>
      r.1 = self.program.exprs.nodes ∧
        r.2.val = seen.val ++ List.replicate (self.program.exprs.nodes.val.length - k.val) false ⦄ := by
  unfold eval.context.Ctx.application_in_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Usize) =>
      self.program.exprs.nodes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ self.program.exprs.nodes.val.length ∧ q.1.val.length = q.2.val ∧
      seen.val ++ List.replicate (self.program.exprs.nodes.val.length - k.val) false =
        q.1.val ++ List.replicate (self.program.exprs.nodes.val.length - q.2.val) false)
  · rintro ⟨sn, j⟩ ⟨hj, hjl, he⟩
    simp only at hj hjl he ⊢
    unfold eval.context.Ctx.application_in_loop0.body
    by_cases hc : j < alloc.vec.Vec.len self.program.exprs.nodes
    · have hc' : j.val < self.program.exprs.nodes.val.length := by simpa [alloc.vec.Vec.len] using hc
      simp only [hc, ↓reduceIte]
      have hb : sn.val.length < Usize.max := by
        have := self.program.exprs.nodes.property
        omega
      step as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by rw [hs1]; simp; omega, ?_, by omega⟩
      rw [he, hs1, hj1]
      have : self.program.exprs.nodes.val.length - j.val =
          (self.program.exprs.nodes.val.length - (j.val + 1)) + 1 := by omega
      rw [this, List.replicate_succ]
      simp
    · simp only [hc, ↓reduceIte, spec_ok]
      have : j.val = self.program.exprs.nodes.val.length := by
        simp [alloc.vec.Vec.len] at hc; omega
      refine ⟨trivial, ?_⟩
      rw [he, this]; simp
  · exact ⟨hk, hl, rfl⟩

/-- The weight of a node in the measure of the search: itself and its parts. -/
def nodeWeight (nodes : List ir.program.Node) (k : Nat) : Nat :=
  match nodes[k]? with
  | some n => 1 + (partsOut n).length
  | none => 1

open Classical in
/-- The nodes below `len` that are reachable from the root. -/
noncomputable def reachSet (nodes : List ir.program.Node) (root : Nat) : Finset Nat :=
  (Finset.range nodes.length).filter fun k => NodeReach nodes root k

open Classical in
/-- The measure of the search: the weight of the reachable nodes not yet seen, and the stack. -/
noncomputable def dfsMeasure (nodes : List ir.program.Node) (root : Nat) (seen : List Bool)
    (top : Nat) : Nat :=
  (∑ k ∈ reachSet nodes root, if seen[k]? = some true then 0 else nodeWeight nodes k) + top

/-- The invariant of the search. -/
structure DfsInv (nodes : List ir.program.Node) (nm root : Nat) (seen : List Bool)
    (st : eval.stacks.IdStack) (found : Option Usize) : Prop where
  len : seen.length = nodes.length
  ok : StackOk st
  stk : ∀ x ∈ stackItems st, NodeReach nodes root x.val ∧ x.val < nodes.length
  nofound : found = none → ∀ (k : Nat) (n : ir.program.Node), seen[k]? = some true → nodes[k]? = some n → ¬ NamedNode nm n
  found_ok : ∀ f, found = some f →
    NodeReach nodes root f.val ∧ ∃ n, nodes[f.val]? = some n ∧ NamedNode nm n
  cov : ∀ k, NodeReach nodes root k →
    seen[k]? = some true ∨ ∃ s ∈ stackItems st, NodeReach nodes s.val k
  clos : ∀ (k : Nat) (n : ir.program.Node), seen[k]? = some true → nodes[k]? = some n → ∀ j ∈ partsOut n,
    seen[j]? = some true ∨ ∃ s ∈ stackItems st, s.val = j

theorem NodeReach.trans {nodes : List ir.program.Node} {a b c : Nat}
    (h1 : NodeReach nodes a b) (h2 : NodeReach nodes b c) : NodeReach nodes a c := by
  induction h1 with
  | refl => exact h2
  | step h hj _ ih => exact .step h hj (ih h2)

/-- Popping a node that is seen. -/
theorem DfsInv.pop_seen {nodes : List ir.program.Node} {nm root : Nat} {seen : List Bool}
    {st st1 : eval.stacks.IdStack} {found : Option Usize} {x : Usize}
    (h : DfsInv nodes nm root seen st found) (hok : StackOk st1)
    (hit : stackItems st = stackItems st1 ++ [x]) (hx : seen[x.val]? = some true) :
    DfsInv nodes nm root seen st1 found := by
  have hsub : ∀ s ∈ stackItems st1, s ∈ stackItems st := by
    intro s hs; rw [hit]; exact List.mem_append_left _ hs
  have key : ∀ s k, seen[s]? = some true → NodeReach nodes s k →
      seen[k]? = some true ∨ ∃ s' ∈ stackItems st1, NodeReach nodes s'.val k := by
    intro s k hs hr
    induction hr with
    | refl => exact Or.inl hs
    | @step i j k n hn hj hr ih =>
      rcases h.clos i n hs hn j hj with hj' | ⟨s', hs', hjs⟩
      · exact ih hj'
      · rw [hit] at hs'
        rcases List.mem_append.mp hs' with hs'' | hs''
        · exact Or.inr ⟨s', hs'', hjs ▸ hr⟩
        · have : s' = x := by simpa using hs''
          subst this
          exact ih (hjs ▸ hx)
  exact
    { len := h.len, ok := hok
      stk := fun s hs => h.stk s (hsub s hs)
      nofound := h.nofound, found_ok := h.found_ok
      cov := fun k hk => by
        rcases h.cov k hk with h1 | ⟨s, hs, hr⟩
        · exact Or.inl h1
        · rw [hit] at hs
          rcases List.mem_append.mp hs with hs' | hs'
          · exact Or.inr ⟨s, hs', hr⟩
          · have : s = x := by simpa using hs'
            subst this
            exact key _ k hx hr
      clos := fun k n hk hn j hj => by
        rcases h.clos k n hk hn j hj with h1 | ⟨s, hs, hjs⟩
        · exact Or.inl h1
        · rw [hit] at hs
          rcases List.mem_append.mp hs with hs' | hs'
          · exact Or.inr ⟨s, hs', hjs⟩
          · have : s = x := by simpa using hs'
            subst this
            exact Or.inl (hjs ▸ hx) }

/-- Processing a node that is not seen: it is marked, and its parts are pushed. -/
theorem DfsInv.process {nodes : List ir.program.Node} {nm root : Nat} {seen seen' : List Bool}
    {st st1 st2 : eval.stacks.IdStack} {found found' : Option Usize} {x : Usize}
    {node : ir.program.Node} {pl : List Usize}
    (h : DfsInv nodes nm root seen st found) (hok : StackOk st2)
    (hit : stackItems st = stackItems st1 ++ [x]) (hx : seen[x.val]? ≠ some true)
    (hn : nodes[x.val]? = some node)
    (hpar : ∀ (i : Nat) (n : ir.program.Node), nodes[i]? = some n → ∀ j ∈ partsOut n, j < i)
    (hit2 : stackItems st2 = stackItems st1 ++ pl.reverse) (hpl : pl.map (·.val) = partsOut node)
    (hlen : seen'.length = nodes.length)
    (hseen' : ∀ k : Nat, seen'[k]? = if k = x.val then some true else seen[k]?)
    (hnamed : NamedNode nm node → found' = some x)
    (hnn : ¬ NamedNode nm node → found' = found) :
    DfsInv nodes nm root seen' st2 found' := by
  have hxr : NodeReach nodes root x.val := (h.stk x (by rw [hit]; simp)).1
  have hxl : x.val < nodes.length := (h.stk x (by rw [hit]; simp)).2
  have hmem_pl : ∀ j ∈ partsOut node, ∃ s ∈ stackItems st2, s.val = j := by
    intro j hj
    rw [← hpl] at hj
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
    exact ⟨s, by rw [hit2]; exact List.mem_append_right _ (List.mem_reverse.mpr hs), rfl⟩
  have hsub : ∀ s ∈ stackItems st1, s ∈ stackItems st2 := by
    intro s hs; rw [hit2]; exact List.mem_append_left _ hs
  have hold : ∀ k : Nat, seen[k]? = some true → seen'[k]? = some true := by
    intro k hk
    rw [hseen']
    split_ifs
    · rfl
    · exact hk
  exact
    { len := hlen, ok := hok
      stk := fun s hs => by
        rw [hit2] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact h.stk s (by rw [hit]; exact List.mem_append_left _ hs)
        · have hj' : s.val ∈ partsOut node := hpl ▸ List.mem_map.mpr ⟨s, List.mem_reverse.mp hs, rfl⟩
          exact ⟨hxr.trans (.step hn hj' (.refl _)), by have := hpar _ _ hn _ hj'; omega⟩
      nofound := fun hf k n hk hkn => by
        rw [hseen'] at hk
        by_cases hkx : k = x.val
        · subst hkx
          rw [hn] at hkn
          obtain rfl := Option.some.inj hkn
          intro hnamedn
          have := hnamed hnamedn
          rw [this] at hf
          simp at hf
        · simp only [hkx, ↓reduceIte] at hk
          have hnn' : ¬ NamedNode nm node := by
            intro hnd; have := hnamed hnd; rw [this] at hf; simp at hf
          exact h.nofound (by rw [← hnn hnn']; exact hf) k n hk hkn
      found_ok := fun f hf => by
        by_cases hnd : NamedNode nm node
        · have := hnamed hnd
          rw [this] at hf
          obtain rfl := Option.some.inj hf
          exact ⟨hxr, node, hn, hnd⟩
        · rw [hnn hnd] at hf
          exact h.found_ok f hf
      cov := fun k hk => by
        rcases h.cov k hk with h1 | ⟨s, hs, hr⟩
        · exact Or.inl (hold k h1)
        · rw [hit] at hs
          rcases List.mem_append.mp hs with hs' | hs'
          · exact Or.inr ⟨s, hsub s hs', hr⟩
          · have : s = x := by simpa using hs'
            subst this
            cases hr with
            | refl => exact Or.inl (by rw [hseen']; simp)
            | @step i j k' n' hn' hj hr' =>
              rw [hn] at hn'
              obtain rfl := Option.some.inj hn'
              obtain ⟨s2, hs2, hjs⟩ := hmem_pl j hj
              exact Or.inr ⟨s2, hs2, hjs ▸ hr'⟩
      clos := fun k n hk hkn j hj => by
        rw [hseen'] at hk
        by_cases hkx : k = x.val
        · subst hkx
          rw [hn] at hkn
          obtain rfl := Option.some.inj hkn
          exact Or.inr (hmem_pl j hj)
        · simp only [hkx, ↓reduceIte] at hk
          rcases h.clos k n hk hkn j hj with h1 | ⟨s, hs, hjs⟩
          · exact Or.inl (hold j h1)
          · rw [hit] at hs
            rcases List.mem_append.mp hs with hs' | hs'
            · exact Or.inr ⟨s, hsub s hs', hjs⟩
            · have : s = x := by simpa using hs'
              subst this
              exact Or.inl (by rw [hseen']; simp [hjs]) }

open Classical in
theorem dfsMeasure_process {nodes : List ir.program.Node} {root : Nat} {seen seen' : List Bool}
    {x : Nat} {node : ir.program.Node} {top top1 : Nat}
    (hx : x ∈ reachSet nodes root) (hxs : seen[x]? ≠ some true)
    (hn : nodes[x]? = some node)
    (hseen' : ∀ k : Nat, seen'[k]? = if k = x then some true else seen[k]?)
    (htop : top1 + 1 = top) :
    dfsMeasure nodes root seen' (top1 + (partsOut node).length) < dfsMeasure nodes root seen top := by
  unfold dfsMeasure
  rw [← Finset.add_sum_erase _ (fun k => if seen[k]? = some true then 0 else nodeWeight nodes k) hx,
    ← Finset.add_sum_erase _ (fun k => if seen'[k]? = some true then 0 else nodeWeight nodes k) hx]
  have hrest : ∑ k ∈ (reachSet nodes root).erase x,
      (if seen'[k]? = some true then 0 else nodeWeight nodes k) =
      ∑ k ∈ (reachSet nodes root).erase x,
      (if seen[k]? = some true then 0 else nodeWeight nodes k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have : k ≠ x := (Finset.mem_erase.mp hk).1
    rw [hseen']
    simp [this]
  rw [hrest]
  have h1 : seen'[x]? = some true := by rw [hseen']; simp
  have h2 : nodeWeight nodes x = 1 + (partsOut node).length := by simp [nodeWeight, hn]
  simp only [h1, hxs, ↓reduceIte, h2]
  omega

theorem idx_mut_pair {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  simp only [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize]
  simp [h]

theorem idx_mut_usize_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i = ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

theorem application_in_loop1_spec (v : alloc.vec.Vec ir.program.Node) (nm : Usize) (root M0 : Nat)
    (hM0 : M0 ≤ Usize.max)
    (hpar : ∀ (i : Nat) (n : ir.program.Node), v.val[i]? = some n → ∀ j ∈ partsOut n, j < i)
    (hplen : ∀ (k : Nat) (n : ir.program.Node), NodeReach v.val root k → v.val[k]? = some n →
      (partsOut n).length < Usize.max)
    (seen : alloc.vec.Vec Bool) (stack : eval.stacks.IdStack) (found : Option Usize)
    (hinv : DfsInv v.val nm.val root seen.val stack found)
    (hmeas : dfsMeasure v.val root seen.val stack.top.val ≤ M0) :
    eval.context.Ctx.application_in_loop1 v nm seen stack found ⦃ r =>
      (r = none → ∀ (k : Nat) (n : ir.program.Node), NodeReach v.val root k →
        v.val[k]? = some n → ¬ NamedNode nm.val n) ∧
      (∀ f, r = some f → NodeReach v.val root f.val ∧
        ∃ n, v.val[f.val]? = some n ∧ NamedNode nm.val n) ⦄ := by
  unfold eval.context.Ctx.application_in_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × eval.stacks.IdStack × Option Usize) =>
      dfsMeasure v.val root q.1.val q.2.1.top.val)
    (inv := fun q => DfsInv v.val nm.val root q.1.val q.2.1 q.2.2 ∧
      dfsMeasure v.val root q.1.val q.2.1.top.val ≤ M0)
  · rintro ⟨sn, st, fd⟩ ⟨hI, hM⟩
    simp only at hI hM ⊢
    unfold eval.context.Ctx.application_in_loop1.body
    cases hfd : fd with
    | some f =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨fun h => by simp at h, fun f' hf' => ?_⟩
      exact hI.found_ok f' (by rw [hfd]; exact hf')
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      unfold eval.stacks.IdStack.is_empty
      by_cases he : st.top = 0#usize
      · have h0 : stackItems st = [] := by simp [stackItems, he]
        simp [he, spec_ok]
        refine fun k n hk hn => ?_
        rcases hI.cov k hk with h1 | ⟨s, hs, _⟩
        · exact hI.nofound hfd k n h1 hn
        · rw [h0] at hs; simp at hs
      · simp [he]
        have hpos : 0 < st.top.val := by
          have : st.top.val ≠ 0 := fun h0 => he (UScalar.eq_of_val_eq (by simpa using h0))
          omega
        refine spec_bind (stack_pop_spec st hI.ok hpos) ?_
        rintro ⟨id, st1⟩ ⟨hok1, hitems1, hit, htop⟩
        simp only at hok1 hitems1 hit htop ⊢
        have hidmem : id ∈ stackItems st := by rw [hit]; simp
        obtain ⟨hidr, hidl⟩ := hI.stk id hidmem
        have hidl' : id.val < sn.val.length := by rw [hI.len]; exact hidl
        have hidv : id.val < v.val.length := hidl
        step as ⟨b2, hb2⟩
        by_cases hbb : b2 = true
        · simp only [hbb, ↓reduceIte, spec_ok]
          have hs : sn.val[id.val]? = some true := by
            rw [List.getElem?_eq_getElem hidl']; simp [← hb2, hbb]
          refine ⟨by have := hI.pop_seen hok1 hit hs; rwa [hfd] at this, ?_, ?_⟩
          · unfold dfsMeasure at hM ⊢; omega
          · unfold dfsMeasure; omega
        · simp only [hbb, Bool.false_eq_true, ↓reduceIte]
          rw [idx_mut_usize_eq _ _ hidl']
          step as ⟨node, hnode⟩
          have hnodeS : v.val[id.val]? = some node := by
            rw [List.getElem?_eq_getElem hidv]; simp [hnode]
          refine spec_bind (is_application_named_spec node nm) ?_
          intro named hnm
          have hplen' := hplen id.val node hidr hnodeS
          refine spec_bind (parts_outside_bodies_spec node hplen') ?_
          intro parts hparts
          have hsf : ∃ found1 : Option Usize,
              (if named = true then ok (alloc.vec.Vec.set sn id true, some id)
                else ok (alloc.vec.Vec.set sn id true, (none : Option Usize))) =
                ok (alloc.vec.Vec.set sn id true, found1) ∧
              (NamedNode nm.val node → found1 = some id) ∧
              (¬ NamedNode nm.val node → found1 = none) := by
            by_cases hn : named = true
            · exact ⟨some id, by simp [hn], fun _ => rfl, fun h => absurd (hnm.mp hn) h⟩
            · exact ⟨none, by simp [hn], fun h => absurd (hnm.mpr h) hn, fun _ => rfl⟩
          obtain ⟨found1, hfe, hf1, hf2⟩ := hsf
          rw [hfe]
          have hpl : parts.val.length = (partsOut node).length := by
            have := congrArg List.length hparts
            simpa [ids] using this
          have hlenU : (Usize.ofNatCore parts.val.length (by have := parts.property; scalar_tac)).val
              = parts.val.length := by simp
          have hxreach := (hI.stk id hidmem).1
          have hxS : sn.val[id.val]? ≠ some true := by
            rw [List.getElem?_eq_getElem hidl']; simp [← hb2, hbb]
          have hxRS : id.val ∈ reachSet v.val root := by
            simp only [reachSet, Finset.mem_filter, Finset.mem_range]; exact ⟨hidv, hidr⟩
          have hseen' : ∀ k : Nat, (alloc.vec.Vec.set sn id true).val[k]? =
              if k = id.val then some true else sn.val[k]? := by
            intro k
            simp only [alloc.vec.Vec.set, alloc.vec.Vec.from_val, List.getElem?_set]
            by_cases hk : k = id.val
            · subst hk; simp [hidl']
            · simp [hk, Ne.symm hk]
          have hmeas' := dfsMeasure_process (nodes := v.val) (root := root) (seen := sn.val)
            (seen' := (alloc.vec.Vec.set sn id true).val) hxRS hxS hnodeS hseen' htop
          simp only [Std.bind_ok]
          have hb1 : st1.top.val + parts.val.length ≤ Usize.max := by
            have h1 := hmeas'
            have h2 : st1.top.val + (partsOut node).length ≤
                dfsMeasure v.val root (alloc.vec.Vec.set sn id true).val
                  (st1.top.val + (partsOut node).length) := by
              unfold dfsMeasure; omega
            omega
          refine spec_bind (push_parts_spec st1 parts
            (Usize.ofNatCore parts.val.length (by have := parts.property; scalar_tac)) hok1
            (by rw [hlenU]) (by rw [hlenU]; exact hb1)) ?_
          intro st2 ⟨hok2, hit2, htop2⟩
          rw [hlenU, List.take_length] at hit2
          rw [hlenU] at htop2
          simp only [spec_ok]
          have hlenS : (alloc.vec.Vec.set sn id true).val.length = v.val.length := by
            simp [alloc.vec.Vec.set, hI.len]
          have hI2 := DfsInv.process (seen' := (alloc.vec.Vec.set sn id true).val) (st2 := st2)
            (found' := found1) (pl := parts.val) (node := node) (x := id) hI hok2 hit
            (by intro h; exact hxS h) hnodeS hpar hit2
            (by simpa [ids] using hparts) hlenS hseen' hf1
            (by intro h; rw [hf2 h, hfd])
          have hmm : dfsMeasure v.val root (alloc.vec.Vec.set sn id true).val st2.top.val <
              dfsMeasure v.val root sn.val st.top.val := by
            rw [htop2, hpl]; exact hmeas'
          exact ⟨hI2, by omega, hmm⟩
  · exact ⟨hinv, hmeas⟩

open Classical in
theorem application_in_spec (self : eval.context.Ctx) (root nm : Usize)
    (hroot : root.val < self.program.exprs.nodes.val.length)
    (hpar : ∀ (i : Nat) (n : ir.program.Node), self.program.exprs.nodes.val[i]? = some n →
      ∀ j ∈ partsOut n, j < i)
    (hplen : ∀ (k : Nat) (n : ir.program.Node),
      NodeReach self.program.exprs.nodes.val root.val k →
      self.program.exprs.nodes.val[k]? = some n → (partsOut n).length < Usize.max)
    (hroom : (∑ k ∈ reachSet self.program.exprs.nodes.val root.val,
      nodeWeight self.program.exprs.nodes.val k) + 1 ≤ Usize.max) :
    eval.context.Ctx.application_in self root nm ⦃ r =>
      (r = none → ∀ (k : Nat) (n : ir.program.Node),
        NodeReach self.program.exprs.nodes.val root.val k →
        self.program.exprs.nodes.val[k]? = some n → ¬ NamedNode nm.val n) ∧
      (∀ f, r = some f → NodeReach self.program.exprs.nodes.val root.val f.val ∧
        ∃ n, self.program.exprs.nodes.val[f.val]? = some n ∧ NamedNode nm.val n) ⦄ := by
  unfold eval.context.Ctx.application_in
  have h0 := application_in_loop0_spec self (alloc.vec.Vec.new Bool) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
  refine spec_bind h0 ?_
  rintro ⟨v, seen⟩ ⟨hv, hseen⟩
  simp only at hv hseen ⊢
  have hst0 : eval.stacks.IdStack.new = ok ⟨alloc.vec.Vec.new Usize, 0#usize⟩ := rfl
  rw [hst0]
  simp only [Std.bind_ok]
  have hok0 : StackOk ⟨alloc.vec.Vec.new Usize, 0#usize⟩ := by simp [StackOk]
  have hpush := stack_push_spec ⟨alloc.vec.Vec.new Usize, 0#usize⟩ root hok0
    (by simp; scalar_tac)
  refine spec_bind hpush ?_
  intro st1 ⟨hok1, hit1, htop1⟩
  subst hv
  have hit0 : stackItems ⟨alloc.vec.Vec.new Usize, 0#usize⟩ = [] := by simp [stackItems]
  rw [hit0] at hit1
  have hseenL : seen.val = List.replicate self.program.exprs.nodes.val.length false := by
    rw [hseen]; simp
  have hnone : ∀ k : Nat, seen.val[k]? ≠ some true := by
    intro k; rw [hseenL]; simp [List.getElem?_replicate]
  have hrootr : NodeReach self.program.exprs.nodes.val root.val root.val := .refl _
  refine application_in_loop1_spec self.program.exprs.nodes nm root.val _ hroom hpar hplen seen st1 none
    ⟨?_, hok1, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · rw [hseenL]; simp
  · intro x hx; rw [hit1] at hx; simp at hx; subst hx; exact ⟨hrootr, hroot⟩
  · intro _ k n hk; exact absurd hk (hnone k)
  · intro f hf; simp at hf
  · intro k hk; exact Or.inr ⟨root, by rw [hit1]; simp, hk⟩
  · intro k n hk; exact absurd hk (hnone k)
  · unfold dfsMeasure
    have : ∀ k ∈ reachSet self.program.exprs.nodes.val root.val,
        (if seen.val[k]? = some true then 0 else nodeWeight self.program.exprs.nodes.val k) =
          nodeWeight self.program.exprs.nodes.val k := by
      intro k _; simp [hnone k]
    rw [Finset.sum_congr rfl this]
    have h0t : ({ items := alloc.vec.Vec.new Usize, top := 0#usize } : eval.stacks.IdStack).top.val
        = 0 := by simp
    have : st1.top.val = 1 := by omega
    have key : (reachSet self.program.exprs.nodes.val root.val).sum
        (nodeWeight self.program.exprs.nodes.val) = ∑ k ∈ reachSet self.program.exprs.nodes.val root.val,
          nodeWeight self.program.exprs.nodes.val k := rfl
    rw [key]
    omega

end Lemma.Link.Encode
