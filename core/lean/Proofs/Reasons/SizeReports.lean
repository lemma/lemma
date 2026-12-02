module
public import Proofs.Reasons.SizeWalkRs
public import Proofs.Reasons.SizeSpec
public import Proofs.Reasons.SizeCap
public import Proofs.Reasons.SizeFinal

/-! The reports of `size_reasons`: one report, the paths of a root that an earlier root of its key has,
and the reports of the paths of a root. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

theorem size_report_spec (out : alloc.vec.Vec plan.reports.Report)
    (reason : plan.reports.Reason) (hroom : out.val.length < Usize.max) :
    plan.size_reasons.size_report out reason ⦃ out' => out'.val = out.val ++
      [({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Size,
          reason := reason, secondary := false } : plan.reports.Report)] ⦄ := by
  unfold plan.size_reasons.size_report
  step with alloc.vec.Vec.push_spec out _ hroom as ⟨out', h⟩
  exact h

theorem path_report_spec (d : Usize) (key : plan.reports.Root) (ao : Bool) (path : Slice Usize)
    (out : alloc.vec.Vec plan.reports.Report) (hroom : out.val.length < Usize.max) :
    plan.size_reasons.path_report d key ao path out ⦃ out' => ∃ copy : alloc.vec.Vec Usize,
      copy.val = path.val ∧ out'.val = out.val ++
        [({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Size,
            reason := if ao then plan.reports.Reason.LengthTooLong d key copy
              else plan.reports.Reason.TooManyOperands d key copy,
            secondary := false } : plan.reports.Report)] ⦄ := by
  unfold plan.size_reasons.path_report
  step with extend_usize_spec (alloc.vec.Vec.new Usize) path (by simp) as ⟨copy, hcopy⟩
  have hc : copy.val = path.val := by simpa using hcopy
  cases ao
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with size_report_spec out _ hroom as ⟨out', h⟩
    exact ⟨copy, hc, h⟩
  · simp only [↓reduceIte]
    step with size_report_spec out _ hroom as ⟨out', h⟩
    exact ⟨copy, hc, h⟩


/-- A candidate root of the Rust stands for a root with its key. -/
def CandRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (c : plan.size_reasons.Candidate) (x : Root × Expr × Ann) : Prop :=
  RootRep c.key x.1 ∧ ExprRep rp.exprs.nodes.val c.expr.val x.2.1 ∧ AnnRefRep ra c.ann x.2.2

/-- Some candidate before the candidate `j` is of its root and has the path as a reason. -/
def EarlierHit (ao : Bool) (cands : List (Root × Expr × Ann)) (j : Nat) (ns : List Nat) : Prop :=
  ∃ (cj : Root × Expr × Ann), cands[j]? = some cj ∧ ∃ (k : Nat) (ck : Root × Expr × Ann), k < j ∧
    cands[k]? = some ck ∧ ck.1 = cj.1 ∧ PathHit ao (ck.2.1, ck.2.2) ns

theorem earlier_hit_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (cands : List (Root × Expr × Ann))
    (candsR : Slice plan.size_reasons.Candidate)
    (hc : List.Forall₂ (CandRep rp ra) candsR.val cands)
    (hcnt : ∀ x ∈ cands, ∀ u : Expr, u.Sub x.2.1 → u.parts.length < nameLimit)
    (j : Usize) (hj : j.val < cands.length) (path : Slice Usize) (ns : List Nat)
    (hp : List.Forall₂ NatRep path.val ns) :
    plan.size_reasons.earlier_hit rp ra ao candsR j path ⦃ r =>
      r = true ↔ EarlierHit ao cands j.val ns ⦄ := by
  unfold plan.size_reasons.earlier_hit plan.size_reasons.earlier_hit_loop
    plan.size_reasons.earlier_hit_loop.body
  obtain ⟨cj, hcj⟩ : ∃ cj, cands[j.val]? = some cj := ⟨cands[j.val], by simp [hj]⟩
  obtain ⟨cjR, hcjR, hcjrep⟩ := forall₂_getElem?' hc hcj
  have hlen : candsR.val.length = cands.length := hc.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => j.val - q.2.val)
    (inv := fun q => q.2.val ≤ j.val ∧ (q.1 = true ↔ ∃ (k : Nat) (ck : Root × Expr × Ann),
      k < q.2.val ∧ cands[k]? = some ck ∧ ck.1 = cj.1 ∧ PathHit ao (ck.2.1, ck.2.2) ns))
  · rintro ⟨found, k⟩ ⟨hk, hfound⟩
    simp only at hk hfound ⊢
    by_cases hlt : k < j
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < j.val := hlt
      have hkc : k.val < cands.length := by omega
      obtain ⟨ck, hck⟩ : ∃ ck, cands[k.val]? = some ck := ⟨cands[k.val], by simp [hkc]⟩
      obtain ⟨ckR, hckR, hckrep⟩ := forall₂_getElem?' hc hck
      rw [slice_at k hckR, slice_at j hcjR]
      simp only [bind_ok]
      step with same_root_spec ckR.key cjR.key ck.1 cj.1 hckrep.1 hcjrep.1 as ⟨b, hb⟩
      have hsplit : ∀ P : Nat → Prop, (∃ k', k' < k.val + 1 ∧ P k') ↔
          ((∃ k', k' < k.val ∧ P k') ∨ P k.val) := by
        intro P
        constructor
        · rintro ⟨k', hk', hP⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
          · exact Or.inl ⟨k', h, hP⟩
          · subst h; exact Or.inr hP
        · rintro (⟨k', hk', hP⟩ | hP)
          · exact ⟨k', by omega, hP⟩
          · exact ⟨k.val, by omega, hP⟩
      have hk1 : ∀ (r : Bool), (r = true ↔ (found = true ∨ (ck.1 = cj.1 ∧ PathHit ao (ck.2.1, ck.2.2) ns))) →
          (r = true ↔ ∃ (k' : Nat) (ck' : Root × Expr × Ann), k' < k.val + 1 ∧ cands[k']? = some ck' ∧
            ck'.1 = cj.1 ∧ PathHit ao (ck'.2.1, ck'.2.2) ns) := by
        intro r hr
        rw [hr, hfound]
        constructor
        · rintro (⟨k', ck', hk', h1, h2, h3⟩ | ⟨h1, h2⟩)
          · exact ⟨k', ck', by omega, h1, h2, h3⟩
          · exact ⟨k.val, ck, by omega, hck, h1, h2⟩
        · rintro ⟨k', ck', hk', h1, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
          · exact Or.inl ⟨k', ck', h, h1, h2, h3⟩
          · subst h
            rw [hck] at h1
            cases h1
            exact Or.inr ⟨h2, h3⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have hroot : ck.1 = cj.1 := (hb.mp hbt)
        step with path_hit_spec rp ra hw ao path ns hp (ck.2.1, ck.2.2)
          (hcnt ck (List.mem_of_getElem? hck)) ckR.expr ckR.ann hckrep.2.1 hckrep.2.2 as ⟨b1, hb1⟩
        by_cases hb1t : b1 = true
        · simp only [hb1t, ↓reduceIte]
          step as ⟨k1, hk1v⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hk1v]
          simpa using hk1 true (by simp [hroot, hb1.mp hb1t])
        · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
          step as ⟨k1, hk1v⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hk1v]
          refine hk1 found ?_
          constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨-, h⟩)
            · exact h
            · exact absurd (hb1.mpr h) hb1t
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        step as ⟨k1, hk1v⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hk1v]
        refine hk1 found ?_
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact absurd (hb.mpr h) hbt
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = j.val := by
        have : ¬ k.val < j.val := fun h => hlt h
        omega
      rw [this] at hfound
      rw [hfound]
      constructor
      · rintro ⟨k', ck', hk', h1, h2, h3⟩
        exact ⟨cj, hcj, k', ck', hk', h1, h2, h3⟩
      · rintro ⟨cj', hcj', k', ck', hk', h1, h2, h3⟩
        rw [hcj] at hcj'
        cases hcj'
        exact ⟨k', ck', hk', h1, h2, h3⟩
  · exact ⟨by simp, by simp⟩


theorem PathReason_inj (ao : Bool) (d : Nat) (key : Root) (ns ns' : List Nat)
    (h : PathReason ao d key ns = PathReason ao d key ns') : ns = ns' := by
  cases ao <;> simpa [PathReason] using h

/-- The reasons of the paths of the nodes of a walk of the candidate `j` that are reasons and are not
those of an earlier candidate of the root. -/
def QVisits (ao : Bool) (dl : Nat) (cands : List (Root × Expr × Ann)) (j : Nat) (key : Root)
    (L : List Item) : Reason → Prop :=
  fun c => ∃ it ∈ L, NodeHit ao (it.1, it.2.1) ∧ ¬ EarlierHit ao cands j it.2.2 ∧
    c = PathReason ao dl key it.2.2

theorem ReasonRep_pathReason (ao : Bool) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (key : plan.reports.Root) (k : Root) (hk : RootRep key k) (copy : alloc.vec.Vec Usize)
    (ns : List Nat) (hc : IndexPathRep copy ns) :
    ReasonRep (if ao then plan.reports.Reason.LengthTooLong d key copy
      else plan.reports.Reason.TooManyOperands d key copy) (PathReason ao dl k ns) := by
  cases ao
  · exact ⟨hd, hk, hc⟩
  · exact ⟨hd, hk, hc⟩


theorem candidate_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (cands : List (Root × Expr × Ann)) (candsR : Slice plan.size_reasons.Candidate)
    (hc : List.Forall₂ (CandRep rp ra) candsR.val cands)
    (hcnt : ∀ x ∈ cands, ∀ u : Expr, u.Sub x.2.1 → u.parts.length < nameLimit)
    (j : Usize) (cj : Root × Expr × Ann) (hcj : cands[j.val]? = some cj)
    (visits : alloc.vec.Vec plan.size_reasons.Visit) (L : List Item)
    (hv : List.Forall₂ (VisitRep rp ra) visits.val L)
    (hpaths : L.Pairwise (fun a b => a.2.2 ≠ b.2.2))
    (hLc : ∀ it ∈ L, it.1.parts.length < nameLimit)
    (Qt : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report)
    (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QVisits ao dl cands j.val cj.1 L c → Qt c) :
    plan.size_reasons.candidate_reports_loop rp ra d candsR j ao out visits 0#usize ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Size new (QVisits ao dl cands j.val cj.1 L) ⦄ := by
  unfold plan.size_reasons.candidate_reports_loop plan.size_reasons.candidate_reports_loop.body
  have hjc : j.val < cands.length := (List.getElem?_eq_some_iff.mp hcj).1
  obtain ⟨cjR, hcjR, hcjrep⟩ := forall₂_getElem?' hc hcj
  have hvlen : visits.val.length = L.length := hv.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) => L.length - q.2.val)
    (inv := fun q => q.2.val ≤ L.length ∧ ∃ new, q.1.val = out.val ++ new ∧
      ReasonsAre plan.reports.Rejection.Size new (QVisits ao dl cands j.val cj.1 (L.take q.2.val)))
  · rintro ⟨q, v⟩ ⟨hvle, new, hq, hnew⟩
    simp only at hvle hq hnew ⊢
    by_cases hlt : v < alloc.vec.Vec.len visits
    · simp only [hlt, ↓reduceIte]
      have hv' : v.val < L.length := by
        have : v.val < (alloc.vec.Vec.len visits).val := hlt
        rw [alloc.vec.Vec.len_val] at this
        simpa [alloc.vec.Vec.length, hvlen] using this
      obtain ⟨it, hit⟩ : ∃ it, L[v.val]? = some it := ⟨L[v.val], by simp [hv']⟩
      obtain ⟨v1, hv1, hv1rep⟩ := forall₂_getElem?' hv hit
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx v hv1]
      simp only [bind_ok]
      have hitmem : it ∈ L := List.mem_of_getElem? hit
      step with node_hit_spec rp ra hw ao v1.expr v1.ann it.1 it.2.1 hv1rep.1 hv1rep.2.1
        (hLc it hitmem) as ⟨b, hb⟩
      have htake : L.take (v.val + 1) = L.take v.val ++ [it] := by
        rw [List.take_add_one, hit]; rfl
      -- the nodes before and the node: distinct paths
      have hdistinct : ∀ it' ∈ L.take v.val, it'.2.2 ≠ it.2.2 := by
        intro it' hit'
        have hP : (L.take v.val ++ it :: L.drop (v.val + 1)).Pairwise (fun a b => a.2.2 ≠ b.2.2) := by
          have hdrop : L.drop v.val = it :: L.drop (v.val + 1) := by
            rw [List.drop_eq_getElem_cons hv']
            have : L[v.val] = it := (List.getElem?_eq_some_iff.mp hit).2
            rw [this]
          rw [← hdrop, List.take_append_drop]; exact hpaths
        exact (List.pairwise_append.mp hP).2.2 it' hit' it List.mem_cons_self
      have hQ1 : ∀ c, QVisits ao dl cands j.val cj.1 (L.take (v.val + 1)) c ↔
          (QVisits ao dl cands j.val cj.1 (L.take v.val) c ∨
            (NodeHit ao (it.1, it.2.1) ∧ ¬ EarlierHit ao cands j.val it.2.2 ∧
              c = PathReason ao dl cj.1 it.2.2)) := by
        intro c
        rw [htake]
        unfold QVisits
        constructor
        · rintro ⟨x, hx, h1, h2, h3⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact Or.inl ⟨x, hx, h1, h2, h3⟩
          · rw [List.mem_singleton.mp hx] at h1 h2 h3
            exact Or.inr ⟨h1, h2, h3⟩
        · rintro (⟨x, hx, h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨x, List.mem_append.mpr (Or.inl hx), h1, h2, h3⟩
          · exact ⟨it, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), h1, h2, h3⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have hnh : NodeHit ao (it.1, it.2.1) := hb.mp hbt
        have hpr : List.Forall₂ NatRep (alloc.vec.Vec.deref v1.path).val it.2.2 := by
          simpa [alloc.vec.Vec.deref, IndexPathRep] using hv1rep.2.2
        step with earlier_hit_spec rp ra hw ao cands candsR hc hcnt j hjc
          (alloc.vec.Vec.deref v1.path) it.2.2 hpr as ⟨b1, hb1⟩
        by_cases hb1t : b1 = true
        · simp only [hb1t, ↓reduceIte]
          step as ⟨v2, hv2⟩
          have hearl : EarlierHit ao cands j.val it.2.2 := hb1.mp hb1t
          refine ⟨by omega, ⟨new, hq, ?_⟩, by omega⟩
          rw [hv2]
          refine hnew.congr (fun c => ?_)
          rw [hQ1]
          constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨-, h, -⟩)
            · exact h
            · exact absurd hearl h
        · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
          have hnotearl : ¬ EarlierHit ao cands j.val it.2.2 := fun h => hb1t (hb1.mpr h)
          rw [slice_at j hcjR]
          simp only [bind_ok]
          -- room
          have hnot : ¬ QVisits ao dl cands j.val cj.1 (L.take v.val) (PathReason ao dl cj.1 it.2.2) := by
            rintro ⟨x, hx, -, -, hxc⟩
            exact hdistinct x hx (PathReason_inj ao dl cj.1 _ _ hxc).symm
          have hQin : QVisits ao dl cands j.val cj.1 L (PathReason ao dl cj.1 it.2.2) :=
            ⟨it, hitmem, hnh, hnotearl, rfl⟩
          have hsub : ∀ c, QVisits ao dl cands j.val cj.1 (L.take v.val) c → Qt c := by
            intro c ⟨x, hx, h1, h2, h3⟩
            exact hQt c ⟨x, List.mem_of_mem_take hx, h1, h2, h3⟩
          have hroom := Cap.push_lt hcap hnew hsub (hQt _ hQin) hnot
          have hql : q.val.length = out.val.length + new.length := by rw [hq]; simp
          step with path_report_spec d cjR.key ao (alloc.vec.Vec.deref v1.path) q (by omega)
            as ⟨out1, copy, hcopy, hout1⟩
          step as ⟨v2, hv2⟩
          refine ⟨by omega, ⟨new ++ [_], by rw [hout1, hq, List.append_assoc], ?_⟩, by omega⟩
          rw [hv2]
          have hsingle := ReasonsAre.single plan.reports.Rejection.Size
            ({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Size,
               reason := if ao then plan.reports.Reason.LengthTooLong d cjR.key copy
                 else plan.reports.Reason.TooManyOperands d cjR.key copy,
               secondary := false } : plan.reports.Report)
            (PathReason ao dl cj.1 it.2.2) rfl rfl rfl
            (ReasonRep_pathReason ao d dl hd cjR.key cj.1 hcjrep.1 copy it.2.2 (by
              unfold IndexPathRep; rw [hcopy]; exact hpr))
          have happ := hnew.append hsingle (fun c ⟨x, hx, h1, h2, h3⟩ h4 => by
            rw [h4] at h3
            exact hdistinct x hx (PathReason_inj ao dl cj.1 _ _ h3).symm)
          refine happ.congr (fun c => ?_)
          rw [hQ1]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨hnh, hnotearl, h⟩
          · rintro (h | ⟨-, -, h⟩)
            · exact Or.inl h
            · exact Or.inr h
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        step as ⟨v2, hv2⟩
        refine ⟨by omega, ⟨new, hq, ?_⟩, by omega⟩
        rw [hv2]
        refine hnew.congr (fun c => ?_)
        rw [hQ1]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h, -, -⟩)
          · exact h
          · exact absurd (hb.mpr h) hbt
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hvl : v.val = L.length := by
        have : ¬ v.val < (alloc.vec.Vec.len visits).val := fun h => hlt h
        rw [alloc.vec.Vec.len_val] at this
        simp only [alloc.vec.Vec.length, hvlen] at this
        omega
      rw [hvl, List.take_length] at hnew
      exact ⟨new, hq, hnew⟩
  · exact ⟨by simp, [], by simp, ReasonsAre.nil _ |>.congr (fun c => ⟨False.elim, fun ⟨x, hx, _⟩ => by simp at hx⟩)⟩



/-- The reasons of the nodes of the walk are those of the paths of the candidate. -/
theorem qVisits_iff (ao : Bool) (dl : Nat) (cands : List (Root × Expr × Ann)) (j : Nat)
    (cj : Root × Expr × Ann) (hcj : cands[j]? = some cj) (L : List Item)
    (hL : ∀ (x : Expr × Ann) (ns : List Nat), followKids ao ns (cj.2.1, cj.2.2) = some x ↔
      (x.1, x.2, ns) ∈ L) (c : Reason) :
    QVisits ao dl cands j cj.1 L c ↔ QCand ao dl cands j c := by
  constructor
  · rintro ⟨it, hit, hnh, hne, rfl⟩
    refine ⟨cj, it.2.2, hcj, rfl, cj, hcj, ?_, ?_⟩
    · exact ⟨(it.1, it.2.1), (hL (it.1, it.2.1) it.2.2).mpr hit, hnh⟩
    · intro k ck hk hck hkey hph
      exact hne ⟨cj, hcj, k, ck, hk, hck, hkey, hph⟩
  · rintro ⟨cj', ns, hcj', rfl, cj'', hcj'', hph, hfirst⟩
    rw [hcj] at hcj'
    cases hcj'
    rw [hcj] at hcj''
    cases hcj''
    obtain ⟨x, hx, hnh⟩ := hph
    refine ⟨(x.1, x.2, ns), (hL x ns).mp hx, hnh, ?_, rfl⟩
    rintro ⟨cj3, hcj3, k, ck, hk, hck, hkey, hph3⟩
    rw [hcj] at hcj3
    cases hcj3
    exact hfirst k ck hk hck hkey hph3


theorem candidate_reports_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ao : Bool) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (cands : List (Root × Expr × Ann)) (candsR : Slice plan.size_reasons.Candidate)
    (hc : List.Forall₂ (CandRep rp ra) candsR.val cands)
    (hcnt : ∀ x ∈ cands, ∀ u : Expr, u.Sub x.2.1 → u.parts.length < nameLimit)
    (j : Usize) (cj : Root × Expr × Ann) (hcj : cands[j.val]? = some cj)
    (Qt : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report)
    (hcap : Cap out.val.length Qt) (hQt : ∀ c, QCand ao dl cands j.val c → Qt c) :
    plan.size_reasons.candidate_reports rp ra d candsR j ao out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Size new (QCand ao dl cands j.val) ⦄ := by
  unfold plan.size_reasons.candidate_reports
  obtain ⟨cjR, hcjR, hcjrep⟩ := forall₂_getElem?' hc hcj
  rw [slice_at j hcjR]
  simp only [bind_ok]
  have hcjmem : cj ∈ cands := List.mem_of_getElem? hcj
  step with walk_spec rp ra hw ao cjR.expr cjR.ann (cj.2.1, cj.2.2) (hcnt cj hcjmem)
    hcjrep.2.1 hcjrep.2.2 as ⟨visits, L, hv, hL, hpaths⟩
  have hLc : ∀ it ∈ L, it.1.parts.length < nameLimit := by
    intro it hit
    have := (hL (it.1, it.2.1) it.2.2).mpr hit
    exact hcnt cj hcjmem _ (followKids_sub ao _ _ _ this)
  have hloop := candidate_loop_spec rp ra hw ao d dl hd cands candsR hc hcnt j cj hcj visits L hv
    hpaths hLc Qt out hcap (fun c h => hQt c ((qVisits_iff ao dl cands j.val cj hcj L hL c).mp h))
  refine spec_mono hloop (fun out' ⟨new, h1, h2⟩ => ⟨new, h1, h2.congr (fun c => ?_)⟩)
  exact qVisits_iff ao dl cands j.val cj hcj L hL c


end Lemma.Link.RS
