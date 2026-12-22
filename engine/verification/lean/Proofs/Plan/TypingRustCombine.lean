module
public import Proofs.Plan.TypingRustForms10
public import Proofs.Plan.TypeCopy
public import Proofs.Plan.TypeBody
public import Proofs.Plan.TypingRustCombineEq

/-! `Typer::combine` against `Typing.comb`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

theorem typ_len_lt_bits {n : Nat} (h : n ≤ Usize.max) : n < 2 ^ Lemma.Ir.bits := by
  rw [Usize.max] at h
  have h1 : n < 2 ^ Usize.numBits := by
    have := Nat.one_le_two_pow (n := Usize.numBits)
    omega
  have h2 : Usize.numBits ≤ 64 := by
    simp only [Usize.numBits]
    cases System.Platform.numBits_eq <;> simp [*]
  calc n < 2 ^ Usize.numBits := h1
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) h2
    _ ≤ 2 ^ Lemma.Ir.bits := Nat.pow_le_pow_right (by norm_num) (by show 64 ≤ 32768; norm_num)

theorem combine_cases (N : TypesNeeds) (hR : NeedRatFits) {rp ra P A} (self : plan.typing.Typer) (expr scope : Usize)
    {e : Expr} {kids : Slice ir.syntax.Ty} {ks : List Ty} {D : Nat} {bs : List Ty}
    (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (he : ExprRep rp.exprs.nodes.val expr.val e)
    (hD : NatRep self.definition D) (hs : ScopeIdRep self.scopes.val scope.val bs)
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = e.parts.length) :
    ∃ o, directCombine self index rp expr scope kids () = .ok (.Ok o,()) ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ e ks) := by
  unfold directCombine plan.typing.forms.Typer.try_combine
  cases he with
  | boolean hn =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    exact ⟨_, rfl, by simp [Typing.comb, OptRep, TyRep, ElemRep]⟩
  | @number _ _ q hn hv hq hs =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨b, hf, hb⟩ := hR _ hv
    simp only [plan.typing.forms.number_fits, hf, bind_ok]
    rw [hq] at hb
    by_cases hF : Fits q
    · have hbt := hb.mpr hF
      subst hbt
      refine ⟨some (.Elem .Number), by simp, ?_⟩
      simp [Typing.comb, hF, OptRep, TyRep, ElemRep]
    · have hbf : b = false := by
        cases b
        · rfl
        · exact absurd (hb.mp rfl) hF
      subst hbf
      refine ⟨none, by simp, ?_⟩
      simp [Typing.comb, hF, OptRep]
  | @text i v ps hn hp =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists (typ_valid_points (alloc.vec.Vec.deref v))
    rw [hb]
    simp only [bind_ok]
    have hlt : ps.length < 2 ^ Lemma.Ir.bits := by
      rw [← hp]; simp only [List.length_map]; exact typ_len_lt_bits v.property
    have hvp : (alloc.vec.Vec.deref v).val.map (·.val) = ps := by
      rw [← hp]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      refine ⟨some (.Elem .Text), by simp, ?_⟩
      have := hbi.mp hbt
      rw [hvp] at this
      simp only [Typing.comb, hlt, true_and]
      split_ifs
      trivial
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, by simp, ?_⟩
      have : ¬ ∀ x ∈ ps, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000) := by
        intro h; apply hbt; apply hbi.mpr; rw [hvp]; exact h
      simp [Typing.comb, this, OptRep]
  | @givenNone i u l hn hl =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    have := typ_given_type N self (bs := bs) (fb := none) hI hxidx hD hl hk
      (by simpa [Expr.parts] using hlen)
    obtain ⟨o,call,rep⟩ := this
    simp only [Option.isSome] at call
    exact ⟨o,by simp [core.option.Option.is_some,call,CopyTrace.inferred_direct,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @givenSome i u j l e hn hl he' =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    have := typ_given_type N self (bs := bs) (fb := some e) hI hxidx hD hl hk
      (by simpa [Expr.parts] using hlen)
    obtain ⟨o,call,rep⟩ := this
    simp only [Option.isSome] at call
    exact ⟨o,by simp [core.option.Option.is_some,call,CopyTrace.inferred_direct,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | self hn =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨v, hv, hvr, b, hb, hbi⟩ := typ_single_wf (D := D) self hI hD
    simp only [lift,bind_ok,CopyTrace.singleton_direct hv,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [hb]
    simp only [bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      refine ⟨some _, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact hvr (hbi.mp hbt)
      · exact absurd (hbi.mp hbt) hh
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact absurd (hbi.mpr hh) hbt
      · trivial
  | @«name» i u l hn hl =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    simp only [Typing.comb]
    obtain ⟨o,call,rep⟩ := typ_declared_type N self hI hxidx hD hl
    exact ⟨o,by simp [call,CopyTrace.inferred_direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @binder i u k hn hk' =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    have := typ_binder self scope u bs hs
    have hku : u.val = k := hk'.1
    rw [hku] at this
    obtain ⟨o,call,rep⟩ := this
    exact ⟨o,by simp [call,CopyTrace.inferred_direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
      by simpa [Typing.comb] using rep⟩
  | @project i j u ds t x l s ty hn hx hl hs' ht =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    obtain ⟨t1, h1, r1⟩ := typ_kid1 hk
    obtain ⟨b,check,o,call,rep⟩ := typ_project_type N self hI hxidx hD hl r1 ht hs'
    exact ⟨o,by simp [CopyTrace.instance_direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      h1,check,call,CopyTrace.inferred_direct],rep⟩
  | @apply i d n args dl nl ars hn hd hn' ha =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨v,hv,o,call,rep⟩ := typ_apply_type N self hI hxidx hD hd ha hk
      (by simpa [Expr.parts] using hlen)
    exact ⟨o,by simp [lift,CopyTrace.singleton_direct hv,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,call],rep⟩
  | @unit i fs fl hn hf =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨o,call,rep⟩ := typ_unit_type N self hI hD hf hk (by simpa [Expr.parts] using hlen)
    exact ⟨o,by simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @prim i o v es hn he' =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨o,call,rep⟩ := typ_prim_type N self hI hD o he' hk (by simpa [Expr.parts] using hlen)
    exact ⟨o,by simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @range i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    rw [h0, h1]
    simp only [bind_ok]
    rw [comb_range]
    obtain ⟨o,call,rep⟩ := typ_range_type N r0 r1
    refine ⟨inferredRange o, ?_, rep⟩
    rw [call]
    cases o with
    | none => simp [inferredRange]
    | some e =>
      cases e <;>
        simp [inferredRange,direct_measure,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  | isVeto hn _ =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    exact ⟨_, rfl, by simp [Typing.comb, OptRep, TyRep, ElemRep]⟩
  | @lower i a x hn hx =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    obtain ⟨t1, h1, r1⟩ := typ_kid1 hk
    rw [h1]
    simp only [bind_ok]
    rw [comb_lower]
    obtain ⟨o,call,rep⟩ := typ_lower_type r1
    refine ⟨inferredEnd o, ?_, rep⟩
    rw [call]
    cases o with
    | none => simp [inferredEnd]
    | some e =>
      cases e <;> (try cases ‹ir.syntax.RangeOf›) <;>
        simp [inferredEnd,direct_measure,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  | @upper i a x hn hx =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    obtain ⟨t1, h1, r1⟩ := typ_kid1 hk
    rw [h1]
    simp only [bind_ok]
    rw [comb_upper]
    obtain ⟨o,call,rep⟩ := typ_lower_type r1
    refine ⟨inferredEnd o, ?_, rep⟩
    rw [call]
    cases o with
    | none => simp [inferredEnd]
    | some e =>
      cases e <;> (try cases ‹ir.syntax.RangeOf›) <;>
        simp [inferredEnd,direct_measure,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  | @member i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    rw [h0, h1]
    simp only [bind_ok]
    rw [comb_member]
    obtain ⟨o,call,rep⟩ := typ_member_type N r0 r1
    exact ⟨o,by simp only [call,bind_ok],rep⟩
  | @and i v es hn he' =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists (typ_all_boolean hk)
    rw [hb]
    simp only [bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      refine ⟨some _, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · trivial
      · exact absurd (hbi.mp hbt) hh
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact absurd (hbi.mpr hh) hbt
      · trivial
  | @or i v es hn he' =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists (typ_all_boolean hk)
    rw [hb]
    simp only [bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      refine ⟨some _, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · trivial
      · exact absurd (hbi.mp hbt) hh
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact absurd (hbi.mpr hh) hbt
      · trivial
  | @choose i d bs' t x bl ty hn hd hb ht =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    have hfl : ∀ l : List (Expr × Expr), (l.flatMap fun b => [b.1, b.2]).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, ih]; omega
    obtain ⟨o,call,rep⟩ := typ_choose_type N self hI hD ht hb hk (by simpa [Expr.parts, hfl, add_comm] using hlen)
    exact ⟨o,by simp [call,CopyTrace.inferred_direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @violate i g v t gl es ty hn hg he' ht =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨o,call,rep⟩ := typ_violate_type N self hI hD ht hk (by simpa [Expr.parts] using hlen)
    exact ⟨o,by simp [call,CopyTrace.inferred_direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @list i v t es ty hn he' ht =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨o,call,rep⟩ := typ_list_type N self hI hD ht hk (by simpa [Expr.parts] using hlen)
    exact ⟨o,by simp [direct_element,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @append i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    rw [h0, h1]
    simp only [bind_ok]
    simp only [Typing.comb]
    obtain ⟨o,call,rep⟩ := typ_append_type N self hI hD r0 r1
    unfold directAppend at call
    exact ⟨o,by simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @map i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o,call,rep⟩ := typ_map_type N self hI hD r0 r1
    have checked := baseCall
    unfold directBase at checked
    refine ⟨o.map ir.syntax.Ty.List,?_,rep⟩
    cases o <;> simp [h0,h1,checked,call,direct_element,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  | @filter i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o, ho, hor⟩ := typ_with_list N self hI hD r0 r1 0#usize
    have checked := baseCall
    unfold directBase at checked
    refine ⟨o, by simp [h0,h1,checked,ho,uncurry,core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
    rw [comb_withList P ⟨D, bs⟩ x y 0 K0 K1 (by omega) _ ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩]
    convert hor using 4
    rfl
  | @find i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o, ho, hor⟩ := typ_with_list N self hI hD r0 r1 1#usize
    have checked := baseCall
    unfold directBase at checked
    refine ⟨o, by simp [h0,h1,checked,ho,uncurry,core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
    rw [comb_withList P ⟨D, bs⟩ x y 1 K0 K1 (by omega) _ ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩]
    convert hor using 4
    rfl
  | @any i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o, ho, hor⟩ := typ_with_list N self hI hD r0 r1 2#usize
    have checked := baseCall
    unfold directBase at checked
    refine ⟨o, by simp [h0,h1,checked,ho,uncurry,core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
    rw [comb_withList P ⟨D, bs⟩ x y 2 K0 K1 (by omega) _ ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => Or.inl rfl⟩]
    convert hor using 4
    rfl
  | @all i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o, ho, hor⟩ := typ_with_list N self hI hD r0 r1 2#usize
    have checked := baseCall
    unfold directBase at checked
    refine ⟨o, by simp [h0,h1,checked,ho,uncurry,core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
    rw [comb_withList P ⟨D, bs⟩ x y 2 K0 K1 (by omega) _ ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => Or.inr rfl⟩]
    convert hor using 4
    rfl
  | @sort i a b x y d hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o,call,rep⟩ := typ_sort_type N self hI hD r0 r1
    have checked := baseCall
    unfold directBase at checked
    exact ⟨o,by simp [h0,h1,checked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @sum i a b x y t ty hn hx hy ht =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o,call,rep⟩ := typ_sum_type N self hI hD ht r0 r1
    have checked := baseCall
    unfold directBase at checked
    exact ⟨o,by simp [h0,h1,direct_element,checked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @product i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o,call,rep⟩ := typ_product_type N self hI hD r0 r1
    have checked := baseCall
    unfold directBase at checked
    exact ⟨o,by simp [h0,h1,checked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @top i a b x y hn hx hy =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K0, K1, rfl⟩ := typ_len2 (by simpa [Expr.parts] using hlen)
    obtain ⟨t0, t1, h0, h1, r0, r1⟩ := typ_kid2 hk
    obtain ⟨base,baseCall,o,call,rep⟩ := typ_top_type N self hI hD r0 r1
    have checked := baseCall
    unfold directBase at checked
    exact ⟨o,by simp [h0,h1,checked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @first i a x hn hx =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    obtain ⟨t1, h1, r1⟩ := typ_kid1 hk
    simp only [Typing.comb]
    obtain ⟨base,baseCall,o,call,rep⟩ := typ_first_type N self hI hD r1
    have checked := baseCall
    unfold directBase at checked
    exact ⟨o,by simp [h1,checked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @last i a x hn hx =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    obtain ⟨t1, h1, r1⟩ := typ_kid1 hk
    simp only [Typing.comb]
    obtain ⟨base,baseCall,o,call,rep⟩ := typ_first_type N self hI hD r1
    have checked := baseCall
    unfold directBase at checked
    exact ⟨o,by simp [h1,checked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @unique i a x hn hx =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    obtain ⟨t1, h1, r1⟩ := typ_kid1 hk
    rw [h1]
    simp only [bind_ok]
    rw [comb_unique]
    obtain ⟨o,call,rep⟩ := typ_unique_type N self hI hD r1 false
    unfold directUnique at call
    exact ⟨o,by simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @index i a x hn hx =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, rfl⟩ := typ_len1 (by simpa [Expr.parts] using hlen)
    obtain ⟨t1, h1, r1⟩ := typ_kid1 hk
    rw [h1]
    simp only [bind_ok]
    rw [comb_index]
    obtain ⟨o,call,rep⟩ := typ_unique_type N self hI hD r1 true
    unfold directUnique at call
    exact ⟨o,by simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rep⟩
  | @lookup i t v x es hn hx he' =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    obtain ⟨K, tl, rfl⟩ : ∃ K tl, ks = K :: tl := by
      cases ks with
      | nil => simp [Expr.parts] at hlen
      | cons a b => exact ⟨a, b, rfl⟩
    obtain ⟨t,read,b,valid,base,call,rep⟩ := typ_lookup_type N self hI hD hk
    have checked := call
    unfold directBase at checked
    refine ⟨_, ?_, rep⟩
    cases b <;> cases base <;>
      simp [read,valid,checked,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        plan.typing.forms.Typer.first_type]
  | @sizeOf i m u ml ul hn hm hu =>
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hn]
    simp only [bind_ok]
    exact ⟨none, rfl, by simp [Typing.comb, OptRep]⟩

theorem combine_proof (N : TypesNeeds) (hR : NeedRatFits) : Typer.Combine := by
  intro rp ra P A self expr scope e kids ks D bs hI index hxidx he hD hs hk hlen
  obtain ⟨o, ho, hor⟩ := combine_cases N hR self expr scope hI hxidx he hD hs hk hlen
  refine ⟨o, ho, ?_⟩
  cases o with
  | none =>
    cases hc : Typing.comb P ⟨D, bs⟩ e ks with
    | none => rfl
    | some T => rw [hc] at hor; exact absurd hor (by simp [OptRep])
  | some t =>
    cases hc : Typing.comb P ⟨D, bs⟩ e ks with
    | none => rw [hc] at hor; exact absurd hor (by simp [OptRep])
    | some T => rw [hc] at hor; exact ⟨T, hor, rfl⟩

end Lemma.Link
