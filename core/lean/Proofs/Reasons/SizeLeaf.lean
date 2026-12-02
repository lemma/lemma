module
public import Specification.Link.Plan
public import Proofs.Reasons.SizeWalk
public import Proofs.Reasons.SizeBound
public import Proofs.Plan.BoundWithin
public import Proofs.Plan.OccAnn
public import Proofs.Plan.OccRep
public import Proofs.Plan.PremisesBasic

/-! The leaves of `size_reasons`: the keys of the roots, the parts of a node of the walk, whether a
node is a reason, and whether a path leads to one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

theorem natRep_eq_iff {u v : Usize} {a b : Nat} (hu : NatRep u a) (hv : NatRep v b) :
    u = v ↔ a = b := by
  obtain ⟨h1, -⟩ := hu
  obtain ⟨h2, -⟩ := hv
  constructor
  · rintro rfl; omega
  · intro h; apply UScalar.eq_of_val_eq; omega

theorem same_root_spec (a b : plan.reports.Root) (x y : Root) (ha : RootRep a x)
    (hb : RootRep b y) :
    plan.size_reasons.same_root a b ⦃ r => r = true ↔ x = y ⦄ := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp only [RootRep] at ha hb <;>
    simp [plan.size_reasons.same_root]
  · rename_i a b l1 l2
    rw [natRep_eq_iff ha hb]
  · rename_i a b c d m1 u1 m2 u2
    by_cases h : a = c
    · simp only [h, ↓reduceIte, spec_ok]
      have := (natRep_eq_iff ha.1 hb.1).mp h
      simp [this, natRep_eq_iff ha.2 hb.2]
    · simp only [h, ↓reduceIte, spec_ok]
      have := mt (natRep_eq_iff ha.1 hb.1).mpr h
      simp [this]

theorem sizeKidsOf_length (ao : Bool) (n : Expr × Ann) :
    (sizeKidsOf ao n).length = if ao then n.2.parts.length else min n.1.parts.length n.2.parts.length := by
  cases ao <;> simp [sizeKidsOf]

theorem kid_count_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (ao : Bool)
    (expr : Usize) (ann : plan.AnnRef) (e : Expr) (a : Ann)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hA : AnnRefRep ra ann a)
    (hc : e.parts.length < nameLimit) :
    plan.size_reasons.kid_count rp ra ao expr ann ⦃ n => n.val = (sizeKidsOf ao (e, a)).length ⦄ := by
  unfold plan.size_reasons.kid_count
  obtain ⟨count, hcount, hcv⟩ := hA.parts_len
  rw [hcount]
  simp only [bind_ok]
  cases ao
  · simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.index_slice_index]
    obtain ⟨n, hn⟩ := PremNode_of_rep hE
    have hfit := nodeParts_fit_of_counted hE hn hc
    obtain ⟨v, hv, hids⟩ := node_parts_ids n hfit
    rw [vec_idx expr hn]
    simp only [bind_ok]
    rw [hv]
    simp only [bind_ok]
    have hparts := ExprRep.parts_rep hE hn
    have hlen : v.val.length = e.parts.length := by
      have := hparts.length_eq
      rw [← hids] at this
      simpa [ids] using this
    have hl : (alloc.vec.Vec.len v).val = e.parts.length := by
      rw [alloc.vec.Vec.len_val]
      simpa [alloc.vec.Vec.length] using hlen
    by_cases hlt : alloc.vec.Vec.len v < count
    · simp only [hlt, ↓reduceIte, spec_ok]
      rw [sizeKidsOf_length]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : (alloc.vec.Vec.len v).val < count.val := hlt
      omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      rw [sizeKidsOf_length]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : ¬ (alloc.vec.Vec.len v).val < count.val := fun h => hlt h
      omega
  · simp only [↓reduceIte, spec_ok]
    rw [sizeKidsOf_length]
    simp only [↓reduceIte]
    exact hcv

theorem kid_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool)
    (expr : Usize) (ann : plan.AnnRef) (e : Expr) (a : Ann)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hA : AnnRefRep ra ann a)
    (hc : e.parts.length < nameLimit) (i : Usize) (hi : i.val < (sizeKidsOf ao (e, a)).length) :
    plan.size_reasons.kid rp ra ao expr ann i ⦃ r => ∃ k, (sizeKidsOf ao (e, a))[i.val]? = some k ∧
      ExprRep rp.exprs.nodes.val r.1.val k.1 ∧ AnnRefRep ra r.2 k.2 ⦄ := by
  unfold plan.size_reasons.kid
  have hia : i.val < a.parts.length := by
    rw [sizeKidsOf_length] at hi
    cases ao <;> simp at hi <;> omega
  obtain ⟨p, hp, hprep⟩ := AnnRefRep.part hw hA i hia
  rw [hp]
  simp only [bind_ok]
  cases ao
  · simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.index_slice_index]
    obtain ⟨n, hn⟩ := PremNode_of_rep hE
    have hfit := nodeParts_fit_of_counted hE hn hc
    obtain ⟨v, hv, hids⟩ := node_parts_ids n hfit
    rw [vec_idx expr hn]
    simp only [bind_ok]
    rw [hv]
    simp only [bind_ok]
    have hparts := ExprRep.parts_rep hE hn
    have hlen : v.val.length = e.parts.length := by
      have := hparts.length_eq
      rw [← hids] at this
      simpa [ids] using this
    have hie : i.val < e.parts.length := by
      rw [sizeKidsOf_length] at hi
      simp at hi
      omega
    have hiv : i.val < v.val.length := by omega
    have hget : v.val[i.val]? = some v.val[i.val] := List.getElem?_eq_getElem hiv
    rw [vec_idx i hget]
    simp only [bind_ok, spec_ok]
    refine ⟨(e.parts[i.val], a.parts[i.val]), ?_, ?_, ?_⟩
    · simp only [sizeKidsOf, Bool.false_eq_true, ↓reduceIte]
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hie, List.getElem?_eq_getElem hia⟩
    · have h2 := forall₂_getElem hparts (i := i.val) (by rw [← hids]; simpa [ids] using hiv) hie
      have h3 : (nodeParts n)[i.val]'(by rw [← hids]; simpa [ids] using hiv) = v.val[i.val].val := by
        simp [← hids, ids]
      rw [h3] at h2
      exact h2
    · exact hprep
  · simp only [↓reduceIte, spec_ok]
    refine ⟨(e, a.parts[i.val]), ?_, hE, hprep⟩
    simp only [sizeKidsOf, ↓reduceIte, List.getElem?_map]
    rw [List.getElem?_eq_getElem hia]
    rfl

theorem parts_within_spec (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (ann : plan.AnnRef) (a : Ann) (hA : AnnRefRep ra ann a) :
    plan.size_reasons.parts_within ra ann ⦃ r => r = true ↔ ∀ p ∈ a.parts, Ann.Within longest p ⦄ := by
  unfold plan.size_reasons.parts_within plan.size_reasons.parts_within_loop
    plan.size_reasons.parts_within_loop.body
  obtain ⟨count, hcount, hcv⟩ := hA.parts_len
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.parts.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.parts.length ∧
      (q.1 = true ↔ ∀ p ∈ a.parts.take q.2.val, Ann.Within longest p))
  · rintro ⟨ok1, i⟩ ⟨hi, hok⟩
    simp only at hi hok ⊢
    rw [hcount]
    simp only [bind_ok]
    by_cases hlt : i < count
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < a.parts.length := by
        have : i.val < count.val := hlt
        omega
      obtain ⟨ar, har, harep⟩ := AnnRefRep.part hw hA i hi'
      rw [har]
      simp only [bind_ok]
      have hwi := within_spec ra hw plan.bound.LONGEST ar a.parts[i.val] harep
      step with hwi as ⟨b, hb⟩
      have hbw : b = true ↔ Ann.Within longest a.parts[i.val] := by
        rw [← LONGEST_val]; exact hb
      have htake : a.parts.take (i.val + 1) = a.parts.take i.val ++ [a.parts[i.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi']
        rfl
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte, bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, htake]
        constructor
        · intro h p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hok.mp h p hp
          · rw [List.mem_singleton.mp hp]; exact hbw.mp hbt
        · intro h
          exact hok.mpr (fun p hp => h p (List.mem_append.mpr (Or.inl hp)))
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, htake]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          exact absurd (hbw.mpr (h _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))) hbt
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = a.parts.length := by
        have : ¬ i.val < count.val := fun h => hlt h
        omega
      rw [this, List.take_length] at hok
      exact hok
  · refine ⟨by simp, by simp⟩

theorem node_hit_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (expr : Usize) (ann : plan.AnnRef) (e : Expr) (a : Ann)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hA : AnnRefRep ra ann a)
    (hc : e.parts.length < nameLimit) :
    plan.size_reasons.node_hit rp ra ao expr ann ⦃ r => r = true ↔ NodeHit ao (e, a) ⦄ := by
  unfold plan.size_reasons.node_hit
  cases ao
  · simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.index_slice_index]
    obtain ⟨n, hn⟩ := PremNode_of_rep hE
    rw [vec_idx expr hn]
    simp only [bind_ok]
    have hfit := nodeParts_fit_of_counted hE hn hc
    step with operand_count_spec hE hn (fun _ => hfit) as ⟨c, hcv⟩
    simp only [NodeHit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have := LARGEST_val
    scalar_tac
  · simp only [↓reduceIte]
    obtain ⟨l, hl, hlv⟩ := hA.length
    rw [hl]
    simp only [bind_ok]
    have hL := LONGEST_val
    by_cases hgt : l > plan.bound.LONGEST
    · simp only [hgt, ↓reduceIte]
      have h1 : longest < a.length := by scalar_tac
      step with parts_within_spec ra hw ann a hA as ⟨r, hr⟩
      simp only [NodeHit, ↓reduceIte]
      constructor
      · intro h; exact ⟨h1, hr.mp h⟩
      · intro h; exact hr.mpr h.2
    · simp only [hgt, ↓reduceIte, spec_ok]
      have h1 : ¬ longest < a.length := by scalar_tac
      simp only [NodeHit, ↓reduceIte]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd h.1 h1

theorem followKids_sub (ao : Bool) :
    ∀ (ns : List Nat) (n x : Expr × Ann), followKids ao ns n = some x → x.1.Sub n.1
  | [], n, x, h => by cases h; exact Relation.ReflTransGen.refl
  | i :: ns, n, x, h => by
    simp only [followKids] at h
    cases hk : (sizeKidsOf ao n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      have h1 := followKids_sub ao ns k x h
      refine Relation.ReflTransGen.trans h1 ?_
      cases ao
      · obtain ⟨hk1, -⟩ := (sizeKidsOf_false_getElem? n i k).mp hk
        exact Relation.ReflTransGen.single (List.mem_of_getElem? hk1)
      · obtain ⟨hk1, -⟩ := (sizeKidsOf_true_getElem? n i k).mp hk
        rw [hk1]

theorem followKids_none_take (ao : Bool) (root : Expr × Ann) :
    ∀ (ns : List Nat) (j : Nat), followKids ao (ns.take j) root = none → followKids ao ns root = none
  | ns, j, h => by
    have := List.take_append_drop j ns
    rw [← this, followKids_append, h]
    rfl

/-- The loop of `path_hit`. -/
theorem path_hit_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (path : Slice Usize) (ns : List Nat)
    (hp : List.Forall₂ NatRep path.val ns) (root : Expr × Ann)
    (hcnt : ∀ u : Expr, u.Sub root.1 → u.parts.length < nameLimit)
    (expr : Usize) (ann : plan.AnnRef)
    (hE : ExprRep rp.exprs.nodes.val expr.val root.1) (hA : AnnRefRep ra ann root.2) :
    plan.size_reasons.path_hit_loop rp ra ao path expr ann true 0#usize ⦃ r =>
      (r.2.2 = true → ∃ cur, followKids ao ns root = some cur ∧
        ExprRep rp.exprs.nodes.val r.1.val cur.1 ∧ AnnRefRep ra r.2.1 cur.2) ∧
      (r.2.2 = false → followKids ao ns root = none) ⦄ := by
  unfold plan.size_reasons.path_hit_loop plan.size_reasons.path_hit_loop.body
  have hlen : path.val.length = ns.length := hp.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × plan.AnnRef × Bool × Usize) => ns.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ ns.length ∧
      (q.2.2.1 = true → ∃ cur, followKids ao (ns.take q.2.2.2.val) root = some cur ∧
        ExprRep rp.exprs.nodes.val q.1.val cur.1 ∧ AnnRefRep ra q.2.1 cur.2) ∧
      (q.2.2.1 = false → followKids ao (ns.take q.2.2.2.val) root = none))
  · rintro ⟨ex, an, ok1, j⟩ ⟨hj, hok1, hok2⟩
    simp only at hj hok1 hok2 ⊢
    by_cases hlt : j < Slice.len path
    · have hjl : j.val < ns.length := by
        have : j.val < path.val.length := hlt
        omega
      simp only [hlt, ↓reduceIte]
      by_cases hok : ok1 = true
      · simp only [hok, ↓reduceIte]
        obtain ⟨⟨c1, c2⟩, hcur, hEc, hAc⟩ := hok1 hok
        simp only at hEc hAc
        obtain ⟨k, hk⟩ : ∃ k, ns[j.val]? = some k := ⟨ns[j.val], by simp [hjl]⟩
        obtain ⟨i1, hi1, hi1rep⟩ := forall₂_getElem?' hp hk
        rw [slice_at j hi1]
        simp only [bind_ok]
        have hsub : c1.Sub root.1 := followKids_sub ao _ root (c1, c2) hcur
        have hccur : c1.parts.length < nameLimit := hcnt _ hsub
        step with kid_count_spec rp ra ao ex an c1 c2 hEc hAc hccur as ⟨i2, hi2⟩
        have htake : ns.take (j.val + 1) = ns.take j.val ++ [k] := by
          rw [List.take_add_one, hk]; rfl
        by_cases hlt2 : i1 < i2
        · simp only [hlt2, ↓reduceIte]
          have hi1' : i1.val < (sizeKidsOf ao (c1, c2)).length := by
            have := hi1rep.1; have : i1.val < i2.val := hlt2
            omega
          step with kid_spec rp ra hw ao ex an c1 c2 hEc hAc hccur i1 hi1' as ⟨r, kk, hkk, hkE, hkA⟩
          obtain ⟨e', a'⟩ := r
          step as ⟨j1, hj1⟩
          refine ⟨by omega, fun _ => ⟨kk, ?_, hkE, hkA⟩, fun h => absurd h (by simp), by omega⟩
          · rw [hj1, htake, followKids_append, hcur]
            simp only [Option.bind_some, followKids]
            have : (sizeKidsOf ao (c1, c2))[k]? = some kk := by rw [← hi1rep.1]; exact hkk
            rw [this]; rfl
        · simp only [hlt2, ↓reduceIte]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, fun h => absurd h (by simp), fun _ => ?_, by omega⟩
          rw [hj1, htake, followKids_append, hcur]
          simp only [Option.bind_some, followKids]
          have : (sizeKidsOf ao (c1, c2))[k]? = none := by
            rw [List.getElem?_eq_none_iff]
            have := hi1rep.1
            have h2 : ¬ i1.val < i2.val := fun h => hlt2 h
            have h3 := hi2
            omega
          rw [this]; rfl
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hok' : ok1 = false := by simpa using hok
        refine ⟨fun h => h.elim, fun _ => ?_⟩
        exact followKids_none_take ao root ns _ (hok2 hok')
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hjn : j.val = ns.length := by
        have : ¬ j.val < path.val.length := fun h => hlt h
        omega
      rw [hjn, List.take_length] at hok1 hok2
      exact ⟨hok1, hok2⟩
  · exact ⟨by simp, fun _ => ⟨root, by simp [followKids], hE, hA⟩, fun h => absurd h (by simp)⟩

theorem path_hit_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (path : Slice Usize) (ns : List Nat)
    (hp : List.Forall₂ NatRep path.val ns) (root : Expr × Ann)
    (hcnt : ∀ u : Expr, u.Sub root.1 → u.parts.length < nameLimit)
    (expr : Usize) (ann : plan.AnnRef)
    (hE : ExprRep rp.exprs.nodes.val expr.val root.1) (hA : AnnRefRep ra ann root.2) :
    plan.size_reasons.path_hit rp ra ao (expr, ann) path ⦃ r => r = true ↔ PathHit ao root ns ⦄ := by
  unfold plan.size_reasons.path_hit
  step with path_hit_loop_spec rp ra hw ao path ns hp root hcnt expr ann hE hA as ⟨ex, an, ok, h1, h2⟩
  by_cases hok : ok = true
  · simp only [hok, ↓reduceIte]
    obtain ⟨⟨c1, c2⟩, hcur, hEc, hAc⟩ := h1 hok
    simp only at hEc hAc
    have hsub : c1.Sub root.1 := followKids_sub ao _ root (c1, c2) hcur
    step with node_hit_spec rp ra hw ao ex an c1 c2 hEc hAc (hcnt _ hsub) as ⟨b, hb⟩
    rw [hb]
    constructor
    · intro h; exact ⟨(c1, c2), hcur, h⟩
    · rintro ⟨x, hx, hh⟩
      rw [hcur] at hx
      cases hx
      exact hh
  · have hok' : ok = false := by simpa using hok
    simp only [hok, Bool.false_eq_true, ↓reduceIte, spec_ok]
    have := h2 hok'
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨x, hx, -⟩
      rw [this] at hx; cases hx

end Lemma.Link.RS
