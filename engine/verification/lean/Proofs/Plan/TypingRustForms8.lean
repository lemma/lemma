module
public import Proofs.Plan.TypingRustForms7
public import Proofs.Plan.PremisesBasic
public import Proofs.CommonRust

/-! `prim` of `Typer::combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- What a node says about the literal that its expression is. -/
theorem typ_lit_rep {nodes : List ir.program.Node} {j : Nat} {e : Expr}
    (h : ExprRep nodes j e) :
    ∃ n, nodes[j]? = some n ∧
      (∀ r, n = .Number r → Rational.Wf r ∧ e.lit? = some (Rational.toQ r)) ∧
      ((∀ r, n ≠ .Number r) → e.lit? = none) := by
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node h
  refine ⟨n, hn, fun r hr => ?_, fun hne => ?_⟩
  · subst hr
    cases h <;> simp_all [Expr.lit?]
  · cases h <;> first | (simp_all [Expr.lit?]; done) | (exfalso; simp_all; done) | (exfalso; exact hne _ (Option.some.inj (hn.symm.trans ‹nodes[j]? = some (ir.program.Node.Number _)›)))

theorem typ_literal_at (N : TypesNeeds) (rp : ir.program.Program) {j : Usize} {e : Expr}
    (h : ExprRep rp.exprs.nodes.val j.val e) :
    ∃ l, plan.typing.forms.literal_at rp j = .ok l ∧ LitRep l e.lit? := by
  unfold plan.typing.forms.literal_at
  obtain ⟨n, hn, hnum, hnot⟩ := typ_lit_rep h
  rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
  simp only [bind_ok]
  cases n with
  | Number q =>
    obtain ⟨hv, hl⟩ := hnum q rfl
    obtain ⟨l, hl', hlr⟩ := N.literalOf q hv
    refine ⟨l, hl', ?_⟩
    rw [hl]; exact hlr
  | _ =>
    have := hnot (fun r h => by cases h)
    exact ⟨_, rfl, by rw [this]; trivial⟩

theorem typ_len1 {ks : List Ty} (h : ks.length = 1) : ∃ K, ks = [K] := by
  match ks, h with
  | [K], _ => exact ⟨K, rfl⟩

theorem typ_len2 {ks : List Ty} (h : ks.length = 2) : ∃ K0 K1, ks = [K0, K1] := by
  match ks, h with
  | [K0, K1], _ => exact ⟨K0, K1, rfl⟩

theorem typ_kid1 {kids : Slice ir.syntax.Ty} {K : Ty} (hk : List.Forall₂ TyRep kids.val [K]) :
    ∃ t, Slice.index_usize kids 0#usize = ok t ∧ TyRep t K := by
  obtain ⟨t, K', ht, hK, hr⟩ := typ_kid hk 0#usize (by simp)
  have : K' = K := by simpa using hK.symm
  subst this
  exact ⟨t, ht, hr⟩

theorem typ_kid2 {kids : Slice ir.syntax.Ty} {K0 K1 : Ty}
    (hk : List.Forall₂ TyRep kids.val [K0, K1]) :
    ∃ t0 t1, Slice.index_usize kids 0#usize = ok t0 ∧ Slice.index_usize kids 1#usize = ok t1 ∧
      TyRep t0 K0 ∧ TyRep t1 K1 := by
  obtain ⟨t0, K0', h0, hK0, hr0⟩ := typ_kid hk 0#usize (by simp)
  obtain ⟨t1, K1', h1, hK1, hr1⟩ := typ_kid hk 1#usize (by simp)
  have e0 : K0' = K0 := by simpa using hK0.symm
  have e1 : K1' = K1 := by simpa using hK1.symm
  subst e0; subst e1
  exact ⟨t0, t1, h0, h1, hr0, hr1⟩

theorem typ_wf_fits64 {P : Program} {d : Dimension} (h : Meas.WF P (.dimension d)) :
    Dimension.Fits64 d := by
  obtain ⟨-, h2⟩ := h
  intro m
  by_cases hm : m ∈ d.support
  · obtain ⟨-, h3, h4⟩ := h2 m hm
    constructor <;> omega
  · have : d m = 0 := by simpa using hm
    rw [this]; constructor <;> norm_num

theorem primitive_arity (op : Op) (args : List (Elem × Option ℚ))
    (h1 : args.length ≠ 1) (h2 : args.length ≠ 2) : opType op args = none := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · cases op <;> rfl
  · exact False.elim (h1 rfl)
  · exact False.elim (h2 rfl)
  · rcases a with ⟨a,la⟩
    rcases b with ⟨b,lb⟩
    cases op <;> simp [opType,roundType]

theorem primitive_rejected (P : Program) (D : Nat) (bs ks : List Ty) (op : Op) (ees : List Expr)
    (hlen : ks.length = ees.length) (h1 : ks.length ≠ 1) (h2 : ks.length ≠ 2) :
    Typing.comb P ⟨D,bs⟩ (.prim op ees) ks = none := by
  simp only [Typing.comb]
  cases h : ks.mapM Typing.elemOf with
  | none => rfl
  | some ts =>
    have length := Lemma.Link.QueryLists.mapM_some_length Typing.elemOf ks ts h
    dsimp only
    have len : (ts.zip (ees.map Expr.lit?)).length = ks.length := by simp [length, ← hlen]
    rw [primitive_arity op _ (by rwa [len]) (by rwa [len])]

theorem typed_literal (N : TypesNeeds) {rp : ir.program.Program} {es : alloc.vec.Vec Usize}
    {ees : List Expr} (hes : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids es) ees)
    (i : Usize) (e : Expr) (idx : ees[i.val]? = some e) :
    ∃ j l, Slice.index_usize es.deref i = ok j ∧
      plan.typing.forms.literal_at rp j = ok l ∧ LitRep l e.lit? := by
  have bound : i.val < (ids es).length := by
    rw [hes.length_eq]
    by_contra h
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)] at idx
    contradiction
  obtain ⟨a,b,ha,hb,hr⟩ := typ_forall₂_nth hes i.val bound
  rw [idx] at hb
  cases hb
  have hi : i.val < es.val.length := by simpa [ids] using bound
  have hab : a = es.val[i.val].val := by simpa [ids,hi] using ha.symm
  subst a
  obtain ⟨v,hv,rep⟩ := typ_literal_at N rp (j := es.val[i.val]) hr
  exact ⟨_,v,typ_slice_index _ i _ (by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]),hv,rep⟩

theorem primitive_result (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    {bs : List Ty} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (op : ir.syntax.Op) {ees : List Expr} {ks : List Ty}
    (hlen : ks.length = ees.length) (elems : Slice ir.syntax.Elem) (lits : Slice plan.types.Literal)
    (ts : List Elem) (hts : ks.mapM Typing.elemOf = some ts)
    (hr1 : List.Forall₂ ElemRep elems.val ts) (hr2 : List.Forall₂ LitRep lits.val (ees.map Expr.lit?)) :
    ∃ o, (do
        let (decision,next) ← plan.types.try_op_type
          (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64)) op elems lits ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch decision
        match cf with
        | .Continue val =>
          match val with
          | none => ok (.Ok none,next)
          | some e => do
            let b ← plan.typing.Typer.wf_elem self rp e
            if b then ok (.Ok (some (ir.syntax.Ty.Elem e)),next) else ok (.Ok none,next)
        | .Break residual => do
          let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
          ok (stop,next) : CopyTrace.Call (Option ir.syntax.Ty) Unit) = .ok (.Ok o,()) ∧
        OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.prim (opIr op) ees) ks) := by
    have htl : ts.length = (ees.map Expr.lit?).length := by
      rw [List.length_map,Lemma.Link.QueryLists.mapM_some_length Typing.elemOf ks ts hts,hlen]
    obtain ⟨o, ho, hom⟩ := N.opType op elems lits ts (ees.map Expr.lit?) hr1 hr2 htl
    unfold plan.types.op_type at ho
    obtain ⟨⟨decision,⟨⟩⟩,call,output⟩ := (HeapSpec.bind_eq_ok ..).mp ho
    have result : decision = .Ok o := by
      cases decision <;> simp_all only [uncurry,plan.types.copied,ok.injEq,reduceCtorEq]
      simp at output
    subst decision
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    have hlen2 : ees.length = ks.length := hlen.symm
    cases o with
    | none =>
      refine ⟨none, by simp, ?_⟩
      simp only [Typing.comb, hts]
      rcases hom with h | h
      · rw [h]; trivial
      · cases hh : Lemma.Ir.opType (opIr op) (ts.zip (ees.map Expr.lit?)) with
        | none => trivial
        | some E =>
          obtain ⟨d, rfl, hnf⟩ := h E hh
          simp only []
          split_ifs with hw
          · exact absurd (typ_wf_fits64 hw.1) hnf
          · trivial
    | some e =>
      obtain ⟨E, her, hopt⟩ := hom
      obtain ⟨b, hb, hbi⟩ := typ_wf_elem N self e hI hD her
      dsimp only
      rw [hb]
      simp only [bind_ok]
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        refine ⟨some (.Elem e), by simp, ?_⟩
        simp only [Typing.comb, hts, hopt]
        split_ifs with hh
        · exact her
        · exact absurd ⟨hbi.mp hbt, by simp [hlen2]⟩ hh
      · have : ¬ E.WF P D := fun h => hbt (hbi.mpr h)
        simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, by simp, ?_⟩
        simp only [Typing.comb, hts, hopt]
        split_ifs with hh
        · exact absurd hh.1 this
        · trivial

open plan.occurrences.Direct.Insts in
theorem typ_prim_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    {bs : List Ty} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (op : ir.syntax.Op) {es : alloc.vec.Vec Usize} {ees : List Expr}
    (hes : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids es) ees)
    {kids : Slice ir.syntax.Ty} {ks : List Ty} (hk : List.Forall₂ TyRep kids.val ks)
    (hlen : ks.length = ees.length) :
    ∃ o, plan.typing.forms.Typer.prim_type (Lemma_irPlanPremisesTableBuffer Usize)
        (Lemma_irPlanPremisesTableBuffer (Usize × I64)) self rp op es.deref kids () = .ok (.Ok o,()) ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.prim (opIr op) ees) ks) := by
  unfold plan.typing.forms.Typer.prim_type
  have one : kids.len = 1#usize ↔ ks.length = 1 := by
    have len : kids.len.val = ks.length := (Slice.len_val kids).trans hk.length_eq
    exact ⟨fun h => len.symm.trans (congrArg UScalar.val h),fun h => UScalar.eq_of_val_eq (len.trans h)⟩
  have two : kids.len = 2#usize ↔ ks.length = 2 := by
    have len : kids.len.val = ks.length := (Slice.len_val kids).trans hk.length_eq
    exact ⟨fun h => len.symm.trans (congrArg UScalar.val h),fun h => UScalar.eq_of_val_eq (len.trans h)⟩
  by_cases a : ks.length = 1
  · simp only [one.mpr a,↓reduceIte]
    obtain ⟨K,rfl⟩ := typ_len1 a
    obtain ⟨t,ht,rep⟩ := typ_kid1 hk
    have single : ∃ e, ees = [e] := by
      match ees, hlen with
      | [e], _ => exact ⟨e, rfl⟩
    obtain ⟨e,rfl⟩ := single
    rw [ht]
    simp only [bind_ok]
    rcases typ_elem_of_cases rep with ⟨E,v,rfl,call,elem⟩ | ⟨absent,call⟩
    · obtain ⟨j,l,index,read,lit⟩ := typed_literal N hes 0#usize e rfl
      simp only [call,bind_ok,direct_element,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        index,read,lift]
      exact primitive_result N self hI hD op hlen _ _ [E] rfl (.cons elem .nil) (.cons lit .nil)
    · refine ⟨none,by simp [call],?_⟩
      cases K <;> simp_all [Typing.comb,Typing.elemOf,OptRep,List.mapM_cons]
  simp only [mt one.mp a,↓reduceIte]
  by_cases b : ks.length = 2
  · simp only [two.mpr b,↓reduceIte]
    obtain ⟨K,L,rfl⟩ := typ_len2 b
    obtain ⟨t,u,ht,hu,r,s⟩ := typ_kid2 hk
    have pair : ∃ e f, ees = [e,f] := by
      match ees, hlen with
      | [e,f], _ => exact ⟨e,f,rfl⟩
    obtain ⟨e,f,rfl⟩ := pair
    simp only [ht,hu,bind_ok]
    obtain ⟨x,cx,rx⟩ := typ_elem_of r
    obtain ⟨y,cy,ry⟩ := typ_elem_of s
    simp only [cx,cy,bind_ok]
    cases x with
    | none =>
      have hn := typ_optRep_none rx
      refine ⟨none,by cases y <;> rfl,?_⟩
      simp [Typing.comb,List.mapM_cons,hn,OptRep]
    | some v =>
      cases y with
      | none =>
        have hn := typ_optRep_none ry
        refine ⟨none,rfl,?_⟩
        obtain ⟨E,hE,-⟩ := typ_optRep_some rx
        simp [Typing.comb,List.mapM_cons,hE,hn,OptRep]
      | some w =>
        obtain ⟨E,hE,repE⟩ := typ_optRep_some rx
        obtain ⟨F,hF,repF⟩ := typ_optRep_some ry
        obtain ⟨i,l,ix,ri,li⟩ := typed_literal N hes 0#usize e rfl
        obtain ⟨j,m,jx,rj,lj⟩ := typed_literal N hes 1#usize f rfl
        simp only [direct_element,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          ix,jx,ri,rj,lift]
        exact primitive_result N self hI hD op hlen _ _ [E,F] (by simp [List.mapM_cons,hE,hF])
          (.cons repE (.cons repF .nil)) (.cons li (.cons lj .nil))
  · simp only [mt two.mp b,↓reduceIte]
    exact ⟨none,rfl,by rw [primitive_rejected _ _ _ _ _ _ hlen a b]; trivial⟩

end Lemma.Link
