module
public import Proofs.Reasons.TypingNoTypeName
public import Proofs.Reasons.TypingProgress
public import Proofs.Reasons.TypingSizeBools

/-! `no_type_paths` of `engine/src/core/plan/typing_reasons.rs` against the walk of `Typed.NoTypeAt`
(`NoTypeSpec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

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
    (Ls.map Prod.fst).Pairwise PathBefore ∧ Ls.length ≤ a.size ∧
    (∀ q ∈ Ls, (SC.follow SC.annKids q.1 a).isSome)

open SC.DiscoveryWriter Lemma.Ir.Execution

theorem noTypeDelivery :
  ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (d root : Usize) (dl : Nat) (e : Expr) (a : Ann),
    PlanInputs rp ra P A → ∀ members, KeyTableRep members (onTwo (memberAt rp)) →
    NatRep d dl → dl < P.definitions.length →
    ExprRep rp.exprs.nodes.val root.val e → Ann.Fits a e → a.size < nodeLimit →
    ¬ Typed.Has P ⟨dl, []⟩ e →
    ∃ found, plan.typing_reasons.no_type_paths SC.directReports () members rp d root = .ok (.Ok found,()) ∧
      NTPost P dl e a found ∧ Delivered members rp d root found := by
  intro rp ra P A d root dl e a hI members hidx hd hdl hE hfit hsz hnot
  suffices h : Spec' (plan.typing_reasons.no_type_paths SC.directReports () members rp d root)
      (fun r => ∃ found, r = (.Ok found, ()) ∧ NTPost P dl e a found ∧ Delivered members rp d root found) by
    obtain ⟨_, call, found, rfl, post⟩ := h
    exact ⟨found, call, post⟩
  have hmax := nodeLimit_room.1
  have large := nodeLimit_large
  have hW := walkTheory P
  have hcl := tyDec_tmNeeds.types.cloneTy
  let rootI : TItem := ⟨e, a, ⟨dl, []⟩, true⟩
  have hroot : TRootOk P rootI :=
    ⟨(fun T hT => nomatch hT), rfl, hfit, hnot⟩
  let progress := fun (L : List (TItem × List Nat)) (found : SC.FailedPaths)
      (stack : SC.PendingQueue) (next : Usize) =>
    ∀ {M : Type} (w : SC.DiscoveryWriter M), FreshHost Usize w.host w.machine w.live w.word →
      w.machine.bits = Usize.numBits →
      ∃ xs, Interleaves xs (.enqueue 0 :: typingWrites P (L.take next.val)) ∧
        w.Reached xs (w.beginWalk members rp d root)
        (w.resumeWalk members rp found stack next)
  unfold plan.typing_reasons.no_type_paths
  simp only [bind_ok,SC.directReports,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.pending,Std.bind_assoc]
  refine Spec'.bind (Spec'.push (alloc.vec.Vec.new plan.typing_reasons.Pending)
    ({ expr := root, scope := ⟨d,alloc.vec.Vec.new ir.syntax.Ty⟩,
       path := alloc.vec.Vec.new Usize, alive := true } : plan.typing_reasons.Pending)
    (by simp [alloc.vec.Vec.new]; omega)) ?_
  intro stack0 hstack0
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  unfold plan.typing_reasons.no_type_paths_loop
  have hstk : List.Forall₂ (PendRep rp dl) stack0.val [(rootI, [])] := by
    rw [hstack0]
    exact List.Forall₂.cons ⟨hE, ⟨hd,List.Forall₂.nil⟩, rfl, List.Forall₂.nil, rfl⟩ List.Forall₂.nil
  apply loop_spec' (measure := fun (q : plan.occurrences.Direct ×
      alloc.vec.Vec (alloc.vec.Vec Usize × Bool) × alloc.vec.Vec plan.typing_reasons.Pending × Usize) =>
        a.size - q.2.2.2.val)
    (inv := fun q => ∃ L, TBInv P rootI L q.2.2.2.val ∧
      q.2.2.1.val.length = L.length ∧
      List.Forall₂ (PendRep rp dl) (q.2.2.1.val.drop q.2.2.2.val) (L.drop q.2.2.2.val) ∧
      List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
        IndexPathRep p.1 q.1 ∧ p.2 = q.2) q.2.1.val (leafPaths P L q.2.2.2.val) ∧
      progress L q.2.1 q.2.2.1 q.2.2.2)
    (post := fun r : core.result.Result (alloc.vec.Vec (alloc.vec.Vec Usize × Bool)) eval.storage.Stop ×
      plan.occurrences.Direct => ∃ found, r = (.Ok found, ()) ∧ NTPost P dl e a found ∧ Delivered members rp d root found)
  · rintro ⟨⟨⟩, found, stack, next⟩ ⟨ L, hinv, hlenst, hst, hfound, reached⟩
    simp only at hinv hlenst hst hfound reached ⊢
    unfold plan.typing_reasons.no_type_paths_loop.body
    have hle : next.val ≤ L.length := hinv.le
    by_cases hc : next < alloc.vec.Vec.len stack
    · simp only [hc, ↓reduceIte]
      have hc' : next.val < stack.val.length := (vec_len_lt stack next).mp hc
      obtain ⟨it0, hit0⟩ : ∃ x, L[next.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨it, ns⟩ := it0
      have hpdx : stack.val[next.val]? = some stack.val[next.val] := List.getElem?_eq_getElem hc'
      obtain ⟨hlt, atItem⟩ := List.getElem?_eq_some_iff.mp hit0
      rw [List.drop_eq_getElem_cons hc', List.drop_eq_getElem_cons hlt, atItem] at hst
      obtain _ | ⟨hrep, rest⟩ := hst
      have hmem : (it, ns) ∈ L := List.mem_of_getElem? hit0
      have hok := hW.ok rootI L next.val hroot hinv (it, ns) hmem
      have hF := itF_of_ok hok hsz (rfl : rootI.Γ.definition = dl)
      have hroomL := hW.room rootI L next.val (it, ns) hinv hit0
      have hnl : a.size < Usize.max := by have hnr := nodeLimit_room; have hnl := nodeLimit_large; omega
      have hroom : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max := by
        have : rootI.a.size = a.size := rfl
        omega
      obtain ⟨ready,⟨result,⟨⟩,stack1⟩, call, b, news, heq, hs1, hnews, hb⟩ :=
        expand_spec hI hidx it ns hF stack next _ hpdx hrep hroom
      simp only at heq hs1 hnews hb
      subst result
      have hinv' := hW.step rootI L next.val (it, ns) hinv hit0
      have hst1 : List.Forall₂ (PendRep rp dl) (stack1.val.drop (next.val + 1))
          ((L ++ TItem.kidItems P (it, ns)).drop (next.val + 1)) := by
        rw [hs1, List.drop_append_of_le_length (by omega), List.drop_append_of_le_length hlt]
        exact List.rel_append rest hnews
      have hlen1 : stack1.val.length = (L ++ TItem.kidItems P (it, ns)).length := by
        rw [hs1, List.length_append, List.length_append, hlenst, hnews.length_eq]
      have hpdx1 : stack1.val[next.val]? = some stack.val[next.val] := by
        rw [hs1, List.getElem?_append_left hc']
        exact hpdx
      have hlenL : L.length + (TItem.kidItems P (it, ns)).length ≤ a.size := hroomL
      obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hrep.1
      have hbl : it.Γ.binders.length < nodeLimit := by have := hF.bl; omega
      obtain ⟨used,checked,okName⟩ :=
        name_used_spec hI hidx hF.wf hrep.2.1 hbl hrep.1 hn (parts_fit hF.fit hF.sz)
      have visiting : Spec' (plan.typing_reasons.visit_pending SC.directReports members rp
          stack next ((),found)) (fun r : core.result.Result Unit eval.storage.Stop ×
          alloc.vec.Vec plan.typing_reasons.Pending × plan.occurrences.Direct ×
          alloc.vec.Vec (alloc.vec.Vec Usize × Bool) =>
          r.1 = .Ok () ∧ r.2.1.val.length = stack1.val.length ∧
          r.2.1.val.drop (next.val + 1) = stack1.val.drop (next.val + 1) ∧
          List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
            IndexPathRep p.1 q.1 ∧ p.2 = q.2) r.2.2.2.val
            (leafPaths P (L ++ TItem.kidItems P (it, ns)) (next.val + 1))) := by
        rw [pending_visit_eq _ _ _ call hpdx1 hn]
        simp only [(pendingName_checked checked b).1,uncurry,bind_ok]
        by_cases hb' : b = true
        · have hne : TItem.kidItems P (it, ns) ≠ [] := hb.mp hb'
          have hk : it.kids P ≠ [] := fun h => hne ((kidItems_eq_nil_iff P (it, ns)).mpr h)
          simp only [hb', ↓reduceIte]
          refine Spec'.of_ok ⟨rfl, rfl, rfl, ?_⟩
          rw [leafPaths_take_append P L _ (next.val + 1) (by omega),
            leafPaths_succ_nonleaf P L next.val (it, ns) hit0 hk]
          exact hfound
        · have hne : TItem.kidItems P (it, ns) = [] := by
            by_contra h; exact hb' (hb.mpr h)
          have hk : it.kids P = [] := (kidItems_eq_nil_iff P (it, ns)).mp hne
          simp only [hb', Bool.false_eq_true, ↓reduceIte]
          let sec := !(if stack.val[next.val].alive then used else true)
          have hsec' : sec = true ↔ it.alive = true ∧ ¬ P.NameUsed it.Γ it.e := by
            rw [← hrep.2.2.2.2]
            cases h : stack.val[next.val].alive <;> simp [sec,h,← okName]
          simp only [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut next hpdx1,
            bind_ok, uncurry,
            plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.failure, Std.bind_assoc]
          have hfl : found.val.length < Usize.max := by
            have h1 := hfound.length_eq
            have h2 : (leafPaths P L next.val).length ≤ L.length := by
              unfold leafPaths
              simp only [List.length_map]
              calc _ ≤ (L.take next.val).length := List.length_filter_le _ _
                _ ≤ L.length := by simp
            omega
          refine Spec'.bind (Spec'.push found (stack.val[next.val].path, sec) hfl) ?_
          intro found2 hfound2
          refine Spec'.of_ok ⟨rfl, ?_, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, List.length_set]
          · rw [alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (by omega)]
          rw [leafPaths_take_append P L _ (next.val + 1) (by omega),
            leafPaths_succ_leaf P L next.val (it, ns) hit0 hk, hfound2]
          refine List.rel_append hfound (List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil)
          · exact hrep.2.2.2.1
          · show sec = TItem.flag P it
            rw [Bool.eq_iff_iff, hsec']
            simp [TItem.flag]
      · obtain ⟨⟨res, stack2, ⟨⟩, found1⟩,visitCall,hp1,lengthEq,suffixEq,hf1⟩ := visiting
        rw [visitCall,bind_ok]
        simp only at hp1 lengthEq suffixEq hf1
        subst res
        simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok]
        obtain ⟨n1, hn1, hn1v⟩ := usize_succ next L.length hlt (by omega)
        rw [hn1]
        simp only [bind_ok]
        apply Spec'.of_ok
        refine ⟨⟨L ++ TItem.kidItems P (it, ns), ?_, lengthEq.trans hlen1, ?_, ?_, ?_⟩, ?_⟩
        · rw [hn1v]; exact hinv'
        · rw [hn1v, suffixEq]; exact hst1
        · rw [hn1v]; exact hf1
        · intro M w physical width
          obtain ⟨count,leaves⟩ := typing_prefix_counts hinv
          rw [hn1v,writes_step hit0 hnews hb]
          obtain ⟨trace,related,previous⟩ := reached w physical width
          obtain ⟨steps,inserted,advance⟩ :=
            previous.advance physical width hc hn1 ready hn checked hpdx hrep.2.1.2 (by
              rw [hrep.2.1.2.length_eq]; have hbl := hok.2.2.1; have hsize := hok.2.2.2.1; change rootI.a.size < Usize.max at hnl; omega) call hs1 visitCall
              (hlenst.trans (count.symm.trans related.pending.symm))
              (hfound.length_eq.trans (leaves.symm.trans related.failed.symm))
          exact ⟨_,related.append inserted,advance⟩
        · show a.size - n1.val < a.size - next.val
          omega
    · simp only [hc, ↓reduceIte]
      have hc' : ¬ next.val < stack.val.length := fun h => hc ((vec_len_lt stack next).mpr h)
      have hnext : next.val = L.length := by omega
      rw [hnext] at hinv hfound
      have hLmax : L.length ≤ a.size := hW.length rootI L hinv
      refine Spec'.of_ok ⟨found, rfl, ?_, ?_⟩
      case refine_2 =>
        intro M w physical width
        obtain ⟨trace,related,previous⟩ := reached w physical width
        refine ⟨trace,?_,previous.finish hc⟩
        intro s word entry failure
        apply related.layout
        rw [hnext]
        exact typing_layout64 hI.2.2.2.2.1.2.2.1 hroot hinv hsz s word entry failure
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
            (Prod.fst ∘ fun x => (x.2, x.1.flag P))).Pairwise PathBefore := by
          have h3 : (L.filter fun x => decide (x.1.kids P = [])).Pairwise
              (fun a b => PathBefore a.2 b.2) := this.sublist (List.filter_sublist)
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
  · refine ⟨[(rootI, [])], ?_, hstk.length_eq, hstk, ?_, ?_⟩
    · exact hW.init rootI
    · simp [leafPaths, alloc.vec.Vec.new]

    · intro M w physical width
      exact ⟨_,Interleaves.queued,start width hstack0⟩

theorem noTypeSpec_proof : NoTypeSpec := by
  intro rp ra P A d root dl e a hI members hidx hd hdl hE hfit hsz hnot
  obtain ⟨found,call,post,_⟩ := noTypeDelivery rp ra P A d root dl e a hI members hidx hd hdl
    hE hfit hsz hnot
  exact ⟨found,call,post⟩

end Lemma.Link
