module
public import Proofs.Plan.RankingBody

/-! `check` of `engine/src/core/plan/ranking.rs`: the rule that applies to the form of the expression. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

/-- `plain` is `Expr.Plain`. -/
theorem rk_plain_spec {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    ∃ b, plan.ranking.plain n = ok b ∧ (b = true ↔ e.Plain) := by
  cases h <;> (simp only [*, Option.some.injEq] at hn; subst hn; simp [plan.ranking.plain, Expr.Plain])

theorem rk_check_other (hTy : Decide.typedAs) {P : Program} {A : Annotations}
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L)
    (node : ir.program.Node) (hn : rp.exprs.nodes.val[item.expr.val]? = some node)
    (parts : Slice Usize)
    (hparts : List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val w.val e)
      parts.val L.e.parts)
    (hpids : parts.val.map (·.val) = nodeParts node)
    (hplain : ¬ L.e.Plain) (hbody : L.e.bodyOp? = none)
    (stack : alloc.vec.Vec plan.ranking.Item)
    (hS : stack.val.length + L.t.size ≤ nodeLimit) (hbn : L.Γ.binders.length < nodeLimit) (copies : RankCopies item) :
    ∃ r, Checks (fun inst state => plan.ranking.check_other inst state (members,roots) rp ra item node stack) r ∧
      RkStep P A rp ra item L stack r := by
  have hwfn := hin.2.1.1.1
  have hlt : ∀ y ∈ parts.val, y.val < item.expr.val := by
    intro y hy
    exact hwfn item.expr.val node hn y.val (by rw [← hpids]; exact List.mem_map_of_mem hy)
  have hplen : parts.val.length ≤ L.t.size := by
    have h1 := hparts.length_eq
    obtain ⟨hf, -⟩ := hit.2.2.2.2.2
    obtain ⟨htl, -⟩ := Lemma.Ir.fits_parts hf
    have h2 := rk_parts_size_le L.t
    have h3 := rk_length_le_sum L.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    omega
  have hcap : stack.val.length + parts.val.length ≤ nodeLimit := by omega
  have hE := hit.1
  generalize hLe : L.e = e0 at hE hplain hbody
  have hE0 := hE
  cases hE with
  | boolean h' => exact absurd (by simp [Expr.Plain]) hplain
  | number h' hv hq => exact absurd (by simp [Expr.Plain]) hplain
  | text h' hp => exact absurd (by simp [Expr.Plain]) hplain
  | givenNone h' hl =>
    rw [h'] at hn; cases hn
    simp only [plan.ranking.check_other,uncurry]
    obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
    rw [hi]
    simp only [bind_ok]
    exact rk_check_given_none hin hMembers hit _ _ hl hLe stack
  | givenSome h' hl he =>
    rw [h'] at hn; cases hn
    simp only [plan.ranking.check_other,uncurry]
    obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
    rw [hi]
    simp only [bind_ok]
    exact rk_check_given_some hin hMembers hit _ _ _ hl _ he
      (hwfn item.expr.val _ h' _ (by simp [nodeParts])) hLe stack hS copies
  | self h' => exact absurd (by simp [Expr.Plain]) hplain
  | «name» h' hl =>
    rw [h'] at hn; cases hn
    exact rk_check_name members hAll hRoots hit _ _ hl hLe stack
  | binder h' hk =>
    rw [h'] at hn; cases hn
    exact rk_check_binder members roots hit _ _ hk hLe stack
  | project h' he hl hs ht =>
    rw [h'] at hn; cases hn
    exact rk_check_project hTy hMembers hin hAll hRoots hit _ _ _ _ _ _ _ _ hLe he hl hs parts hpids hparts hlt stack hcap copies hbn
  | @apply _ d n args dl nl ars h' hd hn' ha =>
    rw [h'] at hn; cases hn
    have hlt' : ∀ y ∈ args.val.map (·.expr), y.val < item.expr.val := by
      intro y hy
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hy
      exact hwfn item.expr.val _ h' a.expr.val (by simp [nodeParts]; exact ⟨a, ha', rfl⟩)
    have hlen : stack.val.length + args.val.length ≤ nodeLimit := by
      have := congrArg List.length hpids
      simp [nodeParts] at this
      omega
    exact rk_check_apply members hin hAll hRoots hit d n args dl nl ars hLe hd ha hlt' stack hlen copies
  | unit h' hf =>
    rw [h'] at hn; cases hn
    exact rk_check_unit hMembers hin hAll roots hit _ _ hLe hf parts hpids hparts hlt stack hcap copies hbn
  | prim h' he => exact absurd (by simp [Expr.Plain]) hplain
  | range h' hx hy => exact absurd (by simp [Expr.Plain]) hplain
  | lower h' hx => exact absurd (by simp [Expr.Plain]) hplain
  | isVeto h' hx => exact absurd (by simp [Expr.Plain]) hplain
  | upper h' hx => exact absurd (by simp [Expr.Plain]) hplain
  | member h' hx hy => exact absurd (by simp [Expr.Plain]) hplain
  | and h' he => exact absurd (by simp [Expr.Plain]) hplain
  | or h' he => exact absurd (by simp [Expr.Plain]) hplain
  | choose h' hd hb ht => exact absurd (by simp [Expr.Plain]) hplain
  | violate h' hg he ht => exact absurd (by simp [Expr.Plain]) hplain
  | list h' he ht => exact absurd (by simp [Expr.Plain]) hplain
  | append h' hx hy => exact absurd (by simp [Expr.Plain]) hplain
  | map h' hx hy => simp [Expr.bodyOp?] at hbody
  | filter h' hx hy => simp [Expr.bodyOp?] at hbody
  | sort h' hx hy => simp [Expr.bodyOp?] at hbody
  | find h' hx hy => simp [Expr.bodyOp?] at hbody
  | any h' hx hy => simp [Expr.bodyOp?] at hbody
  | all h' hx hy => simp [Expr.bodyOp?] at hbody
  | sum h' hx hy ht => simp [Expr.bodyOp?] at hbody
  | product h' hx hy => simp [Expr.bodyOp?] at hbody
  | top h' hx hy => exact absurd (by simp [Expr.Plain]) hplain
  | first h' hx => exact absurd (by simp [Expr.Plain]) hplain
  | last h' hx => exact absurd (by simp [Expr.Plain]) hplain
  | unique h' hx =>
    rw [h'] at hn; cases hn
    simp only [plan.ranking.check_other,uncurry]
    obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
    rw [hi]
    simp only [bind_ok]
    exact rk_check_keyed hMembers hin hAll hRoots hit _ _ (Or.inl hLe) hx _ parts hpids hparts hlt stack hcap copies hbn
  | index h' hx =>
    rw [h'] at hn; cases hn
    simp only [plan.ranking.check_other,uncurry]
    obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
    rw [hi]
    simp only [bind_ok]
    exact rk_check_keyed hMembers hin hAll hRoots hit _ _ (Or.inr hLe) hx _ parts hpids hparts hlt stack hcap copies hbn
  | lookup h' hx he => exact absurd (by simp [Expr.Plain]) hplain
  | sizeOf h' hm hu => exact absurd (by simp [Expr.Plain]) hplain

theorem rk_check (hTy : Decide.typedAs) {P : Program} {A : Annotations}
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L)
    (stack : alloc.vec.Vec plan.ranking.Item) (hS : stack.val.length + L.t.size ≤ nodeLimit)
    (hbn : L.Γ.binders.length + L.t.size < nodeLimit) (hon : L.ops.length + L.t.size < nodeLimit) :
    ∃ r, Checks (fun inst state => plan.ranking.check inst state members roots rp ra item stack) r ∧
      RkStep P A rp ra item L stack r := by
  have hbig := nodeLimit_room.1
  have length := congrArg List.length hit.2.2.1
  simp at length
  have copies : RankCopies item := RankCopies.of_rep hin.2.2.2.2.1.2.2.1 hit.2.2.2.2.1 hit.2.1 (by omega) (by omega)
  unfold plan.ranking.check
  obtain ⟨node, hn⟩ := Lemma.Link.ExprRep.node hit.1
  rw [alloc.vec.Vec.index_slice_index, vec_idx item.expr hn]
  simp only [bind_ok]
  have hPR := ExprRep.parts_rep hit.1 hn
  obtain ⟨hf, hsz⟩ := hit.2.2.2.2.2
  have hpl : (nodeParts node).length < nodeLimit := by
    rw [hPR.length_eq]
    obtain ⟨htl, -⟩ := Lemma.Ir.fits_parts hf
    have h2 := rk_parts_size_le L.t
    have h3 := rk_length_le_sum L.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    omega
  obtain ⟨v, _, hids⟩ := operand_view node (by omega)
  have hparts : List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val w.val e)
      v.val L.e.parts := by
    have hPR' := hPR
    rw [← hids] at hPR'
    simpa [ids, List.forall₂_map_left_iff] using hPR'
  have hwfn := hin.2.1.1.1
  have hlt : ∀ y ∈ v.val, y.val < item.expr.val := by
    intro y hy
    exact hwfn item.expr.val node hn y.val (by rw [← hids]; exact List.mem_map_of_mem hy)
  have hplen : v.val.length ≤ L.t.size := by
    have h1 := hparts.length_eq
    obtain ⟨htl, -⟩ := Lemma.Ir.fits_parts hf
    have h2 := rk_parts_size_le L.t
    have h3 := rk_length_le_sum L.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    omega
  obtain ⟨b, hb, hbiff⟩ := rk_plain_spec hit.1 hn
  rw [hb]
  simp only [bind_ok]
  by_cases hp : b = true
  · simp only [hp, ↓reduceIte]
    have hpush := rk_push_parts_below hin.2.2.2.1 item L.a hit.2.2.2.1
      node (alloc.vec.Vec.deref v) (by simpa [Lemma.Proofs.deref_val, ids] using hids) stack (by simp; omega)
    obtain ⟨r,checked,hr1,hr2⟩ := hpush copies
    refine ⟨r,checked,?_⟩
    refine rk_step_core hit True v.val v.property hparts hlt ⟨?_, ?_⟩ ?_
    · rw [hr1]; simp [hparts.length_eq]
    · simpa [Lemma.Proofs.deref_val] using hr2
    · have := (rkP_plain_iff (P := P) (A := A) (Γ := L.Γ) (ops := L.ops) (e := L.e) (a := L.a)
        (hbiff.mp hp))
      rw [this]
      constructor
      · rintro ⟨hl, hb', hr'⟩
        exact ⟨⟨hl, (rk_zip_snd_forall (fun q => Ann.Below q L.a) L.e.parts L.a.parts hl.symm).mp hb'⟩,
          trivial, hr'⟩
      · rintro ⟨⟨hl, hb'⟩, -, hr'⟩
        exact ⟨hl, (rk_zip_snd_forall (fun q => Ann.Below q L.a) L.e.parts L.a.parts hl.symm).mpr hb', hr'⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    have hplain : ¬ L.e.Plain := fun h => hp (hbiff.mpr h)
    obtain ⟨o, ho, hm⟩ := ExprRep.body_op_rep hit.1 hn
    rw [ho]
    simp only [bind_ok]
    cases o with
    | none =>
      have hbody : L.e.bodyOp? = none := by
        cases hbo : L.e.bodyOp? with
        | none => rfl
        | some q => rw [hbo] at hm; exact absurd hm (by simp)
      exact rk_check_other hTy hin hAll hMembers hRoots hit node hn (alloc.vec.Vec.deref v)
        (by simpa [Lemma.Proofs.deref_val] using hparts) (by simpa [Lemma.Proofs.deref_val, ids] using hids)
        hplain hbody stack hS (by omega) copies
    | some q =>
      obtain ⟨a, b1⟩ := q
      obtain ⟨x, y, hbo, hnp, hxa, hyb⟩ : ∃ x y, L.e.bodyOp? = some (x, y) ∧
          nodeParts node = [a.val, b1.val] ∧ ExprRep rp.exprs.nodes.val a.val x ∧
          ExprRep rp.exprs.nodes.val b1.val y := by
        cases hbo : L.e.bodyOp? with
        | none => rw [hbo] at hm; exact absurd hm (by simp)
        | some q' =>
          obtain ⟨x, y⟩ := q'
          rw [hbo] at hm
          exact ⟨x, y, rfl, hm.1, hm.2.1, hm.2.2⟩
      have hlt1 : a.val < item.expr.val := hwfn _ node hn a.val (by rw [hnp]; simp)
      have hlt2 : b1.val < item.expr.val := hwfn _ node hn b1.val (by rw [hnp]; simp)
      have hep := Lemma.Ir.Expr.parts_of_bodyOp hbo
      obtain ⟨t0, t1, htp, -⟩ := rk_two_fits hit hep
      have hsz3 := rk_parts_size_le L.t
      rw [htp] at hsz3
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz3
      have hp0 := Lemma.Ir.Typing.Ann.size_pos t0
      have hp1 := Lemma.Ir.Typing.Ann.size_pos t1
      exact rk_check_body hMembers hin hit a b1 x y hbo hxa hyb hlt1 hlt2 stack hS (by omega) (by omega) copies

end Lemma.Link
