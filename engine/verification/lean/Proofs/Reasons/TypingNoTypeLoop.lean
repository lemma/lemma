module
public import Proofs.Reasons.TypingNoTypeName
public import Proofs.Reasons.TypingWalk
public import Proofs.Reasons.TypingSizeBools

/-! `no_type_paths` of `engine/src/core/plan/typing_reasons.rs` against the walk of `Typed.NoTypeAt`
(`NoTypeSpec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The leaves of the first `next` items of the queue, with the flag of each. -/
noncomputable def leafPaths (P : Program) (L : List (TItem × List Nat)) (next : Nat) :
    List (List Nat × Bool) :=
  ((L.take next).filter (fun x => decide (x.1.kids P = []))).map fun x => (x.2, x.1.flag P)

theorem kidItems_eq_nil_iff (P : Program) (x : TItem × List Nat) :
    TItem.kidItems P x = [] ↔ x.1.kids P = [] := by
  unfold TItem.kidItems
  simp

theorem leafPaths_succ_nonleaf (P : Program) (L : List (TItem × List Nat)) (next : Nat)
    (x : TItem × List Nat) (hx : L[next]? = some x) (hk : x.1.kids P ≠ []) :
    leafPaths P L (next + 1) = leafPaths P L next := by
  unfold leafPaths
  rw [List.take_add_one, hx]
  simp [List.filter_append, hk]

theorem leafPaths_succ_leaf (P : Program) (L : List (TItem × List Nat)) (next : Nat)
    (x : TItem × List Nat) (hx : L[next]? = some x) (hk : x.1.kids P = []) :
    leafPaths P L (next + 1) = leafPaths P L next ++ [(x.2, x.1.flag P)] := by
  unfold leafPaths
  rw [List.take_add_one, hx]
  simp [List.filter_append, hk]

theorem leafPaths_take_append (P : Program) (L K : List (TItem × List Nat)) (next : Nat)
    (h : next ≤ L.length) : leafPaths P (L ++ K) next = leafPaths P L next := by
  unfold leafPaths
  rw [List.take_append_of_le_length h]

/-- What `no_type_paths` returns, as `NoTypeSpec` says. -/
def NTPost (P : Program) (dl : Nat) (e : Expr) (a : Ann)
    (found : alloc.vec.Vec (alloc.vec.Vec Usize × Bool)) : Prop :=
  ∃ Ls : List (List Nat × Bool),
    List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
      IndexPathRep p.1 q.1 ∧ p.2 = q.2) found.val Ls ∧
    (∀ q ∈ Ls, Typed.NoTypeAt P ⟨dl, []⟩ e q.1 ∧
      (q.2 = true ↔ Typed.SecondaryAt P ⟨dl, []⟩ e q.1)) ∧
    (∀ ns, Typed.NoTypeAt P ⟨dl, []⟩ e ns → ∃ q ∈ Ls, q.1 = ns) ∧
    (Ls.map Prod.fst).Nodup ∧ Ls.length ≤ a.size ∧
    (∀ q ∈ Ls, (SC.follow SC.annKids q.1 a).isSome)

theorem noTypeSpec_proof : NoTypeSpec := by
  intro rp ra P A d root dl e a hI hd hdl hE hfit hsz hnot
  suffices h : Spec' (plan.typing_reasons.no_type_paths rp d root) (NTPost P dl e a) from h
  have hp64 : Platform64 := hI.2.2.2.2.1.1
  have hmax := Lemma.Link.Meas.dim_usize_max hp64
  have hW := walkTheory P
  have hcl := (tyDec_tmNeeds hp64).types.cloneTy
  let rootI : TItem := ⟨e, a, ⟨dl, []⟩, true⟩
  have hroot : TRootOk P rootI :=
    ⟨(fun T hT => nomatch hT), rfl, hfit, hnot⟩
  obtain ⟨typer, hnew, hdef, -, -, -⟩ := tm_new rp d
  have htyp : NatRep typer.definition dl := by rw [hdef]; exact hd
  unfold plan.typing_reasons.no_type_paths
  rw [hnew]
  simp only [bind_ok]
  refine Spec'.bind (Spec'.push (alloc.vec.Vec.new plan.typing_reasons.Pending)
    ({ expr := root, binders := alloc.vec.Vec.new ir.syntax.Ty,
       path := alloc.vec.Vec.new Usize, alive := true } : plan.typing_reasons.Pending)
    (by simp [alloc.vec.Vec.new, hmax])) ?_
  intro stack0 hstack0
  unfold plan.typing_reasons.no_type_paths_loop
  have hstk : List.Forall₂ (PendRep rp dl) stack0.val [(rootI, [])] := by
    rw [hstack0]
    exact List.Forall₂.cons ⟨hE, List.Forall₂.nil, rfl, List.Forall₂.nil, rfl⟩ List.Forall₂.nil
  apply loop_spec' (measure := fun (q : ir.program.Program ×
      alloc.vec.Vec (alloc.vec.Vec Usize × Bool) × alloc.vec.Vec plan.typing_reasons.Pending × Usize) =>
        a.size - q.2.2.2.val)
    (inv := fun q => q.1 = rp ∧ ∃ L, TBInv P rootI L q.2.2.2.val ∧
      List.Forall₂ (PendRep rp dl) q.2.2.1.val L ∧
      List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
        IndexPathRep p.1 q.1 ∧ p.2 = q.2) q.2.1.val (leafPaths P L q.2.2.2.val))
    (post := NTPost P dl e a)
  · rintro ⟨prog, found, stack, next⟩ ⟨hprog, L, hinv, hst, hfound⟩
    simp only at hprog hinv hst hfound ⊢
    subst prog
    unfold plan.typing_reasons.no_type_paths_loop.body
    have hlenst : stack.val.length = L.length := hst.length_eq
    have hle : next.val ≤ L.length := hinv.le
    by_cases hc : next < alloc.vec.Vec.len stack
    · simp only [hc, ↓reduceIte]
      have hc' : next.val < stack.val.length := (vec_len_lt stack next).mp hc
      obtain ⟨it0, hit0⟩ : ∃ x, L[next.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨it, ns⟩ := it0
      have hpdx : stack.val[next.val]? = some stack.val[next.val] := List.getElem?_eq_getElem hc'
      obtain ⟨x', hx', hrep⟩ := Lemma.Ir.forall₂_getElem? hst hpdx
      rw [hit0] at hx'
      cases hx'
      have hmem : (it, ns) ∈ L := List.mem_of_getElem? hit0
      have hok := hW.ok rootI L next.val hroot hinv (it, ns) hmem
      have hF := itF_of_ok hok hsz (rfl : rootI.Γ.definition = dl)
      have hroomL := hW.room rootI L next.val (it, ns) hinv hit0
      have hnl : a.size < Usize.max := by unfold nameLimit at hsz; omega
      have hroom : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max := by
        have : rootI.a.size = a.size := rfl
        omega
      have hlt : next.val < L.length := (List.getElem?_eq_some_iff.mp hit0).1
      refine Spec'.bind (expand_spec hI d hd typer htyp it ns hF stack next _ hpdx hrep hroom) ?_
      rintro ⟨b, stack1⟩ ⟨news, hs1, hnews, hb⟩
      simp only at hs1 hnews hb
      have hinv' := hW.step rootI L next.val (it, ns) hinv hit0
      have hst1 : List.Forall₂ (PendRep rp dl) stack1.val (L ++ TItem.kidItems P (it, ns)) := by
        rw [hs1]; exact List.rel_append hst hnews
      have hpdx1 : stack1.val[next.val]? = some stack.val[next.val] := by
        rw [hs1, List.getElem?_append_left hc']
        exact hpdx
      have hlenL : L.length + (TItem.kidItems P (it, ns)).length ≤ a.size := hroomL
      refine Spec'.bind (Q := fun r : ir.program.Program × alloc.vec.Vec (alloc.vec.Vec Usize × Bool) =>
          r.1 = rp ∧ List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
            IndexPathRep p.1 q.1 ∧ p.2 = q.2) r.2.val
            (leafPaths P (L ++ TItem.kidItems P (it, ns)) (next.val + 1))) ?_ ?_
      · by_cases hb' : b = true
        · have hne : TItem.kidItems P (it, ns) ≠ [] := hb.mp hb'
          have hk : it.kids P ≠ [] := fun h => hne ((kidItems_eq_nil_iff P (it, ns)).mpr h)
          simp only [hb', ↓reduceIte]
          refine Spec'.of_ok ⟨rfl, ?_⟩
          rw [leafPaths_take_append P L _ (next.val + 1) (by omega),
            leafPaths_succ_nonleaf P L next.val (it, ns) hit0 hk]
          exact hfound
        · have hne : TItem.kidItems P (it, ns) = [] := by
            by_contra h; exact hb' (hb.mpr h)
          have hk : it.kids P = [] := (kidItems_eq_nil_iff P (it, ns)).mp hne
          simp only [hb', Bool.false_eq_true, ↓reduceIte]
          have hlt1 : next.val < stack1.val.length := (List.getElem?_eq_some_iff.mp hpdx1).1
          rw [Lemma.Link.Meas.vindex_eq stack1 next hlt1]
          simp only [bind_ok]
          have hp1 : stack1.val[next.val] = stack.val[next.val] :=
            (List.getElem?_eq_some_iff.mp hpdx1).2
          rw [hp1]
          obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hrep.1
          have hexl : stack.val[next.val].expr.val < rp.exprs.nodes.val.length :=
            (List.getElem?_eq_some_iff.mp hn).1
          have hn' : rp.exprs.nodes.val[stack.val[next.val].expr.val] = n :=
            (List.getElem?_eq_some_iff.mp hn).2
          rw [Lemma.Link.Meas.vindex_eq rp.exprs.nodes _ hexl, hn']
          simp only [bind_ok]
          have hbl : it.Γ.binders.length < nameLimit := by have := hF.bl; omega
          have hsec : Spec' (if stack.val[next.val].alive = true then (do
                let b1 ← plan.typing_reasons.name_used rp d
                  (alloc.vec.Vec.deref stack.val[next.val].binders) n
                ok (decide ¬b1 = true) : Result Bool) else ok false)
              (fun r => r = true ↔ it.alive = true ∧ ¬ P.NameUsed it.Γ it.e) := by
            have hal : stack.val[next.val].alive = it.alive := hrep.2.2.2.2
            by_cases hA : stack.val[next.val].alive = true
            · simp only [hA, ↓reduceIte]
              refine Spec'.bind (name_used_spec hI hd hF.wf hF.def_ (by
                  rw [Lemma.Proofs.deref_val]; exact hrep.2.1) hbl hrep.1 hn.symm.symm
                  (parts_fit hF.fit hF.sz)) ?_
              intro b1 hb1
              refine Spec'.of_ok ?_
              rw [← hal]
              simp [hA, hb1]
            · simp only [hA, Bool.false_eq_true, ↓reduceIte]
              refine Spec'.of_ok ?_
              rw [← hal]
              simp [hA]
          refine Spec'.bind hsec ?_
          intro sec hsec'
          obtain ⟨v, hv, hvv⟩ := Lemma.Proofs.spec_imp_exists (to_vec_usize_spec (alloc.vec.Vec.deref
            stack.val[next.val].path))
          rw [hv]
          simp only [bind_ok]
          have hfl : found.val.length < Usize.max := by
            have h1 := hfound.length_eq
            have h2 : (leafPaths P L next.val).length ≤ L.length := by
              unfold leafPaths
              simp only [List.length_map]
              calc _ ≤ (L.take next.val).length := List.length_filter_le _ _
                _ ≤ L.length := by simp
            omega
          refine Spec'.bind (Spec'.push found (v, sec) hfl) ?_
          intro found2 hfound2
          refine Spec'.of_ok ⟨rfl, ?_⟩
          rw [leafPaths_take_append P L _ (next.val + 1) (by omega),
            leafPaths_succ_leaf P L next.val (it, ns) hit0 hk, hfound2]
          refine List.rel_append hfound (List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil)
          · show IndexPathRep v ns
            unfold IndexPathRep
            rw [hvv, Lemma.Proofs.deref_val]
            exact hrep.2.2.2.1
          · show sec = TItem.flag P it
            rw [Bool.eq_iff_iff, hsec']
            simp [TItem.flag]
      · rintro ⟨prog1, found1⟩ ⟨hp1, hf1⟩
        simp only at hp1 hf1
        subst prog1
        obtain ⟨n1, hn1, hn1v⟩ := usize_succ next L.length hlt (by omega)
        rw [hn1]
        simp only [bind_ok]
        refine Spec'.of_ok ⟨⟨rfl, L ++ TItem.kidItems P (it, ns), ?_, hst1, ?_⟩, ?_⟩
        · rw [hn1v]; exact hinv'
        · rw [hn1v]; exact hf1
        · show a.size - n1.val < a.size - next.val
          omega
    · simp only [hc, ↓reduceIte]
      have hc' : ¬ next.val < stack.val.length := fun h => hc ((vec_len_lt stack next).mpr h)
      have hnext : next.val = L.length := by omega
      rw [hnext] at hinv hfound
      have hLmax : L.length ≤ a.size := hW.length rootI L hinv
      refine Spec'.of_ok ?_
      obtain ⟨hf1, hf2⟩ := walk_final (root := rootI) hroot rfl hinv
      have hok := fun x hx => hW.ok rootI L L.length hroot hinv x hx
      have hmem : ∀ q ∈ leafPaths P L L.length, ∃ x ∈ L, x.1.kids P = [] ∧ q = (x.2, x.1.flag P) := by
        intro q hq
        unfold leafPaths at hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        rw [List.take_length] at hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        exact ⟨x, hx1, by simpa using hx2, rfl⟩
      refine ⟨leafPaths P L L.length, hfound, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨x, hx, hk, rfl⟩ := hmem q hq
        exact ⟨(hf1 x hx hk).1, (hf1 x hx hk).2⟩
      · intro ns hns
        obtain ⟨x, hx, hxs, hk⟩ := hf2 ns hns
        refine ⟨(x.2, x.1.flag P), ?_, hxs⟩
        unfold leafPaths
        rw [List.take_length]
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simpa using hk⟩, rfl⟩
      · unfold leafPaths
        rw [List.take_length, List.map_map]
        have := hinv.paths
        have h2 : ((L.filter fun x => decide (x.1.kids P = [])).map
            (Prod.fst ∘ fun x => (x.2, x.1.flag P))).Nodup := by
          have h3 : (L.filter fun x => decide (x.1.kids P = [])).Pairwise
              (fun a b => a.2 ≠ b.2) := this.sublist (List.filter_sublist)
          exact List.Pairwise.map _ (fun a b h => h) h3
        exact h2
      · unfold leafPaths
        simp only [List.length_map]
        calc _ ≤ (L.take L.length).length := List.length_filter_le _ _
          _ ≤ a.size := by simpa using hLmax
      · intro q hq
        obtain ⟨x, hx, -, rfl⟩ := hmem q hq
        have h' : SC.follow SC.annKids x.2 a = some x.1.a := (hok x hx).2.2.2.2.2.2
        simp [h']
  · refine ⟨rfl, [(rootI, [])], ?_, hstk, ?_⟩
    · exact hW.init rootI
    · simp [leafPaths, alloc.vec.Vec.new]

end Lemma.Link
