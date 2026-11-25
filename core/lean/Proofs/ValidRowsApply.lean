import Proofs.ValidRowsLists

/-! Part 3e of `TreesValid`: the types of applications (6.3), and what must be provided (6.4). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidRowsApply

open Specification Arranging ir.program
open Valid (Shown NodeAt Hyp)

theorem both {A B : Type} {R R' : A → B → Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) (h' : List.Forall₂ R' xs ys) :
    List.Forall₂ (fun a b => R a b ∧ R' a b) xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    cases h' with
    | cons h' hs' => exact .cons ⟨h, h'⟩ (ih hs')

/-- Arguments that are parts, with what is asked of them, and what comes after them. -/
theorem filtered {R : Argument → Nat × Bool × Meaning.Term → Prop} {Q : Usize → Hyp → Prop}
    {g : Nat × Bool × Meaning.Term → Hyp} {bs : List Argument} {xs : List (Nat × Bool × Meaning.Term)}
    (h : List.Forall₂ R bs xs) (hl : ∀ b x, R b x → b.literal = x.2.1) {rest : List Usize}
    {rest' : List Hyp}
    (hq : List.Forall₂ Q ((bs.filter fun x => !x.literal).map (·.term) ++ rest)
      ((xs.filter fun a => !a.2.1).map g ++ rest')) :
    List.Forall₂ (fun b x => R b x ∧ (b.literal = false → Q b.term (g x))) bs xs ∧
      List.Forall₂ Q rest rest' := by
  induction h with
  | nil => exact ⟨.nil, hq⟩
  | @cons b x bs xs hbx _ ih =>
    have := hl b x hbx
    cases hlit : b.literal with
    | true =>
      rw [hlit] at this
      rw [List.filter_cons_of_neg (by simp [hlit]), List.filter_cons_of_neg (by simp [← this])] at hq
      obtain ⟨h1, h2⟩ := ih hq
      exact ⟨.cons ⟨hbx, fun h => by rw [hlit] at h; cases h⟩ h1, h2⟩
    | false =>
      rw [hlit] at this
      rw [List.filter_cons_of_pos (by simp [hlit]), List.filter_cons_of_pos (by simp [← this])] at hq
      simp only [List.map_cons, List.cons_append] at hq
      cases hq with
      | cons hq hqs =>
        obtain ⟨h1, h2⟩ := ih hqs
        exact ⟨.cons ⟨hbx, fun _ => hq⟩ h1, h2⟩

/-- An argument binds a parameter. -/
theorem argument_of {arguments : List Argument} {x : Usize}
    (h : x.val ∈ arguments.map (·.parameter.val)) : argumentOf arguments x ≠ none := by
  obtain ⟨b, hb, hbx⟩ := List.mem_map.mp h
  unfold argumentOf
  rw [Ne, List.find?_eq_none]
  intro hall
  refine hall b hb ?_
  simp only [decide_eq_true_eq]
  exact UScalar.eq_of_val_eq hbx

/-- What is written for a veto term is one. -/
theorem veto_of {p : Program} {count : Nat} {a : Usize} {t : Meaning.Term}
    (hw : WrittenTerm p count a t) (ht : Meaning.IsVeto t) :
    ∃ n k m, p.terms.val[a.val]? = some n ∧ n.term = .Veto k m := by
  obtain ⟨kind, message, rfl⟩ := ht
  obtain ⟨n, hn, hf⟩ := WrittenTypes.form_of hw
  generalize hx : n.term = x at hf
  cases hf with
  | veto => exact ⟨n, _, _, hn, hx⟩

end Lemma.Proofs.ValidRowsApply

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {e : Usize}
  {node : Node} {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
  {literals : List LiteralUse}

/-- What an application leaves unbound of the instances that it needs is a default: by
`InstancesGiven`, an application binds the parameter when nothing else does. -/
theorem provided_of (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hT : Meaning.TypedWith P S (some R)) {callee : Definition} {f : Usize}
    (hc : p.definitions.val[f.val]? = some callee) {arguments : List Argument}
    (h : (∃ d n xs providers, Meaning.Applies P d f.val n xs providers ∧
        arguments.map (·.parameter.val) = xs.map (·.1)) ∨
      (∃ f' D' y, P.definitions[f']? = some D' ∧ y < D'.parameters.length ∧
        Meaning.RowsOf (S.parameter f' y) f.val) ∨ f.val = P.root) :
    Provided callee arguments := by
  intro x parameter hx
  by_cases hi : IsInstanceType parameter.declared
  · obtain ⟨hl, ds, hb⟩ := hi
    obtain ⟨D, hD, hw⟩ := written_definition hP hc
    obtain ⟨q, hq, hwq⟩ := written_parameter hw hx
    have hp : S.parameter f.val x.val = .item (.inst (numbersOf ds.val)) := by
      rw [hS.parameter _ _ _ _ hc hx, WrittenTypes.item_type hl, hb]
      rfl
    rcases hT.instances f.val D x.val q _ hD hq hp with hd | ⟨h1, h2, h3⟩
    · refine .inr (.inl fun hnone => ?_)
      have := hwq.default
      rw [hnone] at this
      cases hqd : q.default with
      | none => exact hd hqd
      | some t => rw [hqd] at this; exact this
    · rcases h with ⟨d, n, xs, providers, ha, hxs⟩ | ⟨f', D', y, hD', hy, hr⟩ | hroot
      · exact .inl (ValidRowsApply.argument_of (by rw [hxs]; exact h1 d n xs providers ha))
      · exact absurd hr (h2 f' D' y hD' hy)
      · exact absurd hroot h3
  · exact .inr (.inr hi)

/-- An application. The converse of `WrittenTypes.apply_typed`. An argument without a literal has a type
without a path and without a row, which is the same in both definitions, or is a veto term. A literal
argument is in the scope of the definition that is applied, so its type is written for that. A veto term
is written as one (`WrittenTypes.form_at`). -/
theorem typed_apply (h : NodeAt p P S R e node Γ T parts body literals) {a : Application}
    (ht : node.term = .Apply a) : Typed p node := by
  have hP := h.written
  have hS := h.signature
  have hf := WrittenTypes.form_at h.term h.found
  rw [ht] at hf
  have hops := h.operands
  rw [ht] at hops
  have hr := h.rule
  have happ := h.applies
  have hliteral := h.literal a ht
  simp only [operandsOf] at hops
  generalize hτ : writtenType (WrittenTypes.countOf p Γ) node.ty = τ at hr
  cases hf with
  | @apply _ args providers hargs hprov =>
    have happ := happ _ _ _ _ rfl
    cases hr with
    | @apply _ _ _ _ D ls ms hD hbody hbefore hnd hnd' hlt hpath hlits hbelow hgs hgb =>
      unfold applyParts at hops
      obtain ⟨hargs', hprov'⟩ := ValidRowsApply.filtered hargs (fun b x hbx => hbx.1) hops
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hprov'
      obtain ⟨callee, hc, hcw⟩ := ValidRowsLists.definition_of hP hD
      unfold Typed
      rw [ht]
      refine ⟨?_, ?_, callee, hc, ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := ValidRowsLists.item_of hτ
        obtain ⟨ds, h3, h4⟩ := ValidRowsLists.inst_of h2
        exact ⟨h1, ds, h3, WrittenTypes.mem_numbers.mp (by rw [h4]; simp)⟩
      · intro b hb
        obtain ⟨x, hx, ⟨hbx, hwx⟩, hshown⟩ :=
          WrittenTypes.forall_mem' (ValidRowsApply.both hprov hprov') hb
        obtain ⟨hg, -⟩ := hgs x.1 x.2 hx
        obtain ⟨i, hi, -⟩ := ValidRowsLists.nth_of hP.implicits
          (List.getElem?_eq_getElem hg)
        rw [← hbx] at hi
        refine ⟨i, hi, shown_type hshown ?_⟩
        obtain ⟨⟨-, hfree⟩, -⟩ := h.typed.implicits x.1 _ (List.getElem?_eq_getElem hg)
        rw [← hbx, hS.implicit _ _ hi] at hfree
        show S.implicit x.1 = _
        rw [← hbx, hS.implicit _ _ hi]
        exact (free_written hfree).symm
      · refine provided_of hP hS h.typed hc (.inl ⟨_, _, _, _, happ, ?_⟩)
        exact WrittenTypes.forall_map hargs fun b x hbx => hbx.2.1
      · intro b hb
        obtain ⟨x, hx, ⟨hblit, hbx, hw1, -⟩, hshown⟩ := WrittenTypes.forall_mem' hargs' hb
        obtain ⟨hxlt, hrow⟩ := hlt x.1 x.2.1 x.2.2 hx
        obtain ⟨q, hq, -⟩ := ValidRowsLists.nth_of hcw.parameters (List.getElem?_eq_getElem hxlt)
        have hSq : S.parameter a.definition.val x.1 =
            writtenType callee.parameters.val.length q.declared := hS.parameter _ _ _ _ hc hq
        refine ⟨q, by rw [hbx]; exact hq, rowless_of (by rw [← hSq]; exact hrow), ?_⟩
        cases hlit : b.literal with
        | true =>
          obtain ⟨u, hu, hub, callee', hc', hshown⟩ := hliteral b hb hlit
          rw [hc] at hc'
          obtain rfl := Option.some.inj hc'
          refine .inl ⟨shown_type hshown ?_, .inl rfl⟩
          unfold applyLiterals at hu
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
          simp only at hub ⊢
          rw [hub, hbx, hSq]
        | false =>
          have hshown := hshown hlit
          have hxlit : x.2.1 = false := by rw [← hblit, hlit]
          by_cases hv : Meaning.IsVeto x.2.2
          · exact .inr (ValidRowsApply.veto_of (hw1 hxlit) hv)
          · have hmem : (x.1, false, x.2.2) ∈ args := by
              rw [← hxlit]
              exact hx
            have hpl := hpath x.1 x.2.2 hmem hv
            rw [hSq] at hpl
            refine .inl ⟨shown_type hshown ?_, .inr ?_⟩
            · simp only [argumentTy, ite_eq_right hv]
              rw [hSq]
              exact (free_written hpl).symm
            · rw [hSq] at hrow
              exact free_of (c := callee.parameters.val.length) ⟨hrow, hpl⟩

end Lemma.Proofs.Valid
