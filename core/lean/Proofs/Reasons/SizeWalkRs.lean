module
public import Proofs.Reasons.SizeLeaf
public import Proofs.Reasons.SizeQueue
public import Proofs.Plan.OccParts

/-! The walk of `size_reasons`: the queue of the nodes of the roots, each with its path. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

/-- A node of the walk in the queue of the Rust stands for a node with its path. -/
def VisitRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (v : plan.size_reasons.Visit) (it : Item) : Prop :=
  ExprRep rp.exprs.nodes.val v.expr.val it.1 ∧ AnnRefRep ra v.ann it.2.1 ∧
    IndexPathRep v.path it.2.2

theorem walk_inner_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (L : List Item) (it : Item) (next : Usize)
    (hnext : L[next.val]? = some it) (hc : it.1.parts.length < nameLimit)
    (hpl : it.2.2.length + 1 ≤ Usize.max) (n : Usize)
    (hn : n.val = (sizeKidsOf ao (it.1, it.2.1)).length)
    (hroom : L.length + n.val ≤ 4294967295) (expr : Usize) (ann : plan.AnnRef)
    (hE : ExprRep rp.exprs.nodes.val expr.val it.1) (hA : AnnRefRep ra ann it.2.1)
    (queue : alloc.vec.Vec plan.size_reasons.Visit)
    (hq : List.Forall₂ (VisitRep rp ra) queue.val L) :
    plan.size_reasons.walk_loop0_loop0 rp ra ao queue next expr ann n 0#usize ⦃ q =>
      List.Forall₂ (VisitRep rp ra) q.val (L ++ kidItems ao it) ⦄ := by
  unfold plan.size_reasons.walk_loop0_loop0 plan.size_reasons.walk_loop0_loop0.body
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hnext' : next.val < L.length := (List.getElem?_eq_some_iff.mp hnext).1
  have hlen : (kidItems ao it).length = n.val := by rw [kidItems_length, hn]
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.size_reasons.Visit × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧
      List.Forall₂ (VisitRep rp ra) q.1.val (L ++ (kidItems ao it).take q.2.val))
  · rintro ⟨q, i⟩ ⟨hi, hqi⟩
    simp only at hi hqi ⊢
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < (sizeKidsOf ao (it.1, it.2.1)).length := by
        have : i.val < n.val := hlt
        omega
      step with kid_spec rp ra hw ao expr ann it.1 it.2.1 hE hA hc i hi' as ⟨e, a, k, hk, hkE, hkA⟩
      have hql : q.val.length = L.length + i.val := by
        rw [hqi.length_eq]; simp [List.length_take]; omega
      have hnl : (L ++ (kidItems ao it).take i.val)[next.val]? = some it := by
        rw [List.getElem?_append_left hnext']; exact hnext
      obtain ⟨v, hv, hvrep⟩ := forall₂_getElem?' hqi hnl
      rw [vec_idx next hv]
      simp only [bind_ok]
      have hpath := hvrep.2.2
      have hpv : v.path.val.length = it.2.2.length := hpath.length_eq
      step with extend_usize_spec (alloc.vec.Vec.new Usize) (alloc.vec.Vec.deref v.path) (by
        simp [alloc.vec.Vec.deref, hpv]; omega) as ⟨path, hpathv⟩
      have hpl2 : path.val.length < Usize.max := by
        rw [hpathv]; simp [alloc.vec.Vec.deref, hpv]; omega
      step with alloc.vec.Vec.push_spec path i hpl2 as ⟨path1, hpath1⟩
      have hql2 : q.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec q ({ expr := e, ann := a, path := path1 } :
        plan.size_reasons.Visit) hql2 as ⟨queue1, hqueue1⟩
      step as ⟨i1, hi1⟩
      have hin : i.val < nameLimit := by
        have := hlt; have : i.val < n.val := hlt; unfold nameLimit; omega
      have hitem := kidItems_getElem? ao it i.val k hk
      have htake : (kidItems ao it).take (i.val + 1) = (kidItems ao it).take i.val ++
          [(k.1, k.2, it.2.2 ++ [i.val])] := by
        rw [List.take_add_one, hitem]; rfl
      refine ⟨by omega, ?_, by omega⟩
      rw [hqueue1, hi1, htake, ← List.append_assoc]
      refine List.rel_append hqi (List.Forall₂.cons ?_ List.Forall₂.nil)
      refine ⟨hkE, hkA, ?_⟩
      show List.Forall₂ NatRep path1.val (it.2.2 ++ [i.val])
      rw [hpath1, hpathv]
      have h := List.rel_append hpath (List.Forall₂.cons (⟨rfl, hin⟩ : NatRep i i.val)
        List.Forall₂.nil)
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.new] using h
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = n.val := by
        have : ¬ i.val < n.val := fun h => hlt h
        omega
      rw [this, ← hlen, List.take_length] at hqi
      exact hqi
  · exact ⟨by simp, by simpa using hq⟩

/-- The loop over the nodes of the queue. -/
theorem walk_outer_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (root : Expr × Ann)
    (hcnt : ∀ u : Expr, u.Sub root.1 → u.parts.length < nameLimit)
    (hbig : annSize root.2 ≤ 4294967295) (queue : alloc.vec.Vec plan.size_reasons.Visit)
    (next : Usize) (L : List Item) (hq : List.Forall₂ (VisitRep rp ra) queue.val L)
    (hinv : WalkInv ao root L next.val) :
    plan.size_reasons.walk_loop0 rp ra ao queue next ⦃ r =>
      ∃ L', List.Forall₂ (VisitRep rp ra) r.val L' ∧ WalkInv ao root L' L'.length ⦄ := by
  unfold plan.size_reasons.walk_loop0 plan.size_reasons.walk_loop0.body
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.size_reasons.Visit × Usize) => annSize root.2 - q.2.val)
    (inv := fun q => ∃ L, List.Forall₂ (VisitRep rp ra) q.1.val L ∧ WalkInv ao root L q.2.val)
  · rintro ⟨q, nx⟩ ⟨L, hqL, hI⟩
    simp only at hqL hI ⊢
    have hlen : q.val.length = L.length := hqL.length_eq
    by_cases hlt : nx < alloc.vec.Vec.len q
    · simp only [hlt, ↓reduceIte]
      have hnx : nx.val < L.length := by
        have : nx.val < (alloc.vec.Vec.len q).val := hlt
        rw [alloc.vec.Vec.len_val] at this
        simpa [alloc.vec.Vec.length, hlen] using this
      obtain ⟨it, hit⟩ : ∃ it, L[nx.val]? = some it := ⟨L[nx.val], by simp [hnx]⟩
      obtain ⟨v, hv, hvrep⟩ := forall₂_getElem?' hqL hit
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx nx hv]
      simp only [bind_ok]
      have hsound := hI.sound it (List.mem_of_getElem? hit)
      have hsub : it.1.Sub root.1 := followKids_sub ao _ root (it.1, it.2.1) hsound
      have hc : it.1.parts.length < nameLimit := hcnt _ hsub
      step with kid_count_spec rp ra ao v.expr v.ann it.1 it.2.1 hvrep.1 hvrep.2.1 hc as ⟨n, hn⟩
      have hroom := hI.room hit
      have hpath := followKids_size ao _ root (it.1, it.2.1) hsound
      have hpl : it.2.2.length + 1 ≤ Usize.max := by
        have := annSize_pos it.2.1
        simp only at hpath
        omega
      have hn' : n.val = (sizeKidsOf ao (it.1, it.2.1)).length := hn
      step with walk_inner_spec rp ra hw ao L it nx hit hc hpl n hn'
        (by rw [← kidItems_length] at hn'; omega) v.expr v.ann hvrep.1 hvrep.2.1 q hqL as ⟨queue1, hq1⟩
      step as ⟨nx1, hnx1⟩
      have hstep := hI.step hit
      refine ⟨⟨L ++ kidItems ao it, hq1, by rw [hnx1]; exact hstep⟩, ?_⟩
      have hsz := hI.size
      have hdrop : L.drop nx.val = it :: L.drop (nx.val + 1) := by
        rw [List.drop_eq_getElem_cons hnx]
        have : L[nx.val] = it := (List.getElem?_eq_some_iff.mp hit).2
        rw [this]
      rw [hdrop] at hsz
      simp only [List.map_cons, annSizes] at hsz
      have := annSize_pos it.2.1
      rw [hnx1]
      omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hnx : nx.val = L.length := by
        have h1 : ¬ nx.val < (alloc.vec.Vec.len q).val := fun h => hlt h
        rw [alloc.vec.Vec.len_val] at h1
        have := hI.le
        simp only [alloc.vec.Vec.length, hlen] at h1
        omega
      exact ⟨L, hqL, by rw [← hnx]; exact hI⟩
  · exact ⟨L, hq, hinv⟩

/-- `walk`: the queue holds the nodes that the paths of the root lead to, each with its path. -/
theorem walk_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (expr : Usize) (ann : plan.AnnRef) (root : Expr × Ann)
    (hcnt : ∀ u : Expr, u.Sub root.1 → u.parts.length < nameLimit)
    (hE : ExprRep rp.exprs.nodes.val expr.val root.1) (hA : AnnRefRep ra ann root.2) :
    plan.size_reasons.walk rp ra ao (expr, ann) ⦃ r =>
      ∃ L, List.Forall₂ (VisitRep rp ra) r.val L ∧
        (∀ (x : Expr × Ann) (ns : List Nat), followKids ao ns root = some x ↔
          (x.1, x.2, ns) ∈ L) ∧ L.Pairwise (fun a b => a.2.2 ≠ b.2.2) ⦄ := by
  unfold plan.size_reasons.walk
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new plan.size_reasons.Visit)
    ({ expr := expr, ann := ann, path := (alloc.vec.Vec.new Usize) } : plan.size_reasons.Visit)
    (by simp; scalar_tac) as ⟨queue, hqueue⟩
  have hbig : annSize root.2 ≤ 4294967295 := annSize_ref_le hw hA
  step with walk_outer_spec rp ra hw ao root hcnt hbig queue 0#usize
    [(root.1, root.2, [])] (by
      rw [hqueue]
      refine List.Forall₂.cons ⟨hE, hA, ?_⟩ List.Forall₂.nil
      simp [IndexPathRep, alloc.vec.Vec.new]) (by simpa using WalkInv.init ao root) as ⟨r, L, hr, hI⟩
  exact ⟨L, hr, hI.final⟩

end Lemma.Link.RS
