import Proofs.WrittenTypesPrograms

/-! An accepted program is accepted with the types it is written with, and an accepted request has
their shapes (`CORE.md` 4, 6 and 7.2). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

namespace WrittenTypes

open WrittenRequests

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature} {Γ : Meaning.Scope}
  {r : Meaning.Reader} {e : Usize} {node : Node}

/-! ## Names -/

theorem operator_one {a b : Meaning.Operator} (h : writtenOperator a = writtenOperator b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem list_one {o : ListOperator} {a b : Meaning.ListOperator} (h : WrittenList o a)
    (h' : WrittenList o b) : a = b := by
  cases h with
  | @sum k =>
    generalize ho : ListOperator.Sum (.Amount (writtenAmount k)) = o at h'
    cases h' with
    | @sum k' => cases k <;> cases k' <;> first | rfl | cases ho
    | _ => cases ho
  | @product k =>
    generalize ho : ListOperator.Product (writtenAmount k) = o at h'
    cases h' with
    | @product k' => cases k <;> cases k' <;> first | rfl | cases ho
    | _ => cases ho
  | _ => cases h'; rfl

theorem each_one {A B : Type} {R : A → B → Prop} {xs : List A} {ys zs : List B}
    (hl : xs.length = ys.length)
    (h : ∀ (i : Nat) (a : A) (b : B), xs[i]? = some a → ys[i]? = some b →
      ∀ b', b' ∈ zs → R a b' → b = b')
    (hz : List.Forall₂ R xs zs) : ys = zs := by
  induction hz generalizing ys with
  | nil => exact List.length_eq_zero_iff.mp hl.symm
  | @cons a z xs zs hr _ ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hys : ys = zs := ih (by simpa using hl) fun i a b ha hb b' hb' hr =>
        h (i + 1) a b (by simpa using ha) (by simpa using hb) b' (by simp [hb']) hr
      rw [h 0 a y rfl rfl z (by simp) hr, hys]

/-- A term is written for one term. -/
theorem written_one (hp : Premises p) {count : Nat} {a : Usize} {t : Meaning.Term}
    (h : WrittenTerm p count a t) : ∀ t', WrittenTerm p count a t' → t = t' := by
  induction h with
  | boolean hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | number hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | ratio hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | text hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | date hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | time hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | instant hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | own hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | parameter hn ht hl =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | parameter => rfl
    | result h => omega
  | result hn ht hl =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | parameter h => omega
    | result h => exact congrArg Meaning.Term.result (by omega)
  | binder hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | primitive hn ht hl hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | primitive ho hts =>
      rw [operator_one ho, each_one hl (fun i a b ha hb b' _ hr => ih i a b ha hb b' hr) hts]
  | junction hn ht hl hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | junction hts => rw [each_one hl (fun i a b ha hb b' _ hr => ih i a b ha hb b' hr) hts]
  | choose hn ht hd hl hc hb ihd ihc ihb =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | choose hd' hbs =>
      rw [ihd _ hd', each_one hl (fun i a b ha hb' b' _ hr =>
        Prod.ext (ihc i a b ha hb' _ hr.1) (ihb i a b ha hb' _ hr.2)) hbs]
  | veto hn ht =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | veto => rfl
  | isVeto hn ht hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | isVeto ha => rw [ih _ ha]
  | self hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | project hn ht hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | project ha => rw [ih _ ha]
  | list hn ht hl hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | list hts => rw [each_one hl (fun i a b ha hb b' _ hr => ih i a b ha hb b' hr) hts]
  | each hn ht hop hl hb ihl ihb =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | each ho hl' hb' => rw [list_one hop ho, ihl _ hl', ihb _ hb']
    | loose ho => rw [ho] at hop; cases hop
    | total ho => rw [ho] at hop; cases hop
  | end' hn ht hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | end' ha => rw [ih _ ha]
  | quantity hn ht ho =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | @quantity _ ω hω =>
      rw [ho] at hω
      cases ω with
      | none => rfl
      | some => cases hω
  | owned hn ht ho hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | @quantity _ ω hω =>
      rw [ho] at hω
      cases ω with
      | none => cases hω
      | some t =>
        obtain ⟨x, hx, hwx⟩ := single (a := _) hω
        obtain rfl : t = x := by simpa using hx
        rw [ih _ hwx]
  | magnitude hn ht hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | magnitude ha => rw [ih _ ha]
  | keep hn ht hl hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | keep ho hts =>
      rw [operator_one ho, each_one hl (fun i a b ha hb b' _ hr => ih i a b ha hb b' hr) hts]
  | fresh hn ht hl hw ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | @fresh _ _ _ _ _ _ ω ho hts hω =>
      cases ω with
      | none =>
        rw [operator_one ho, each_one hl (fun i a b ha hb b' _ hr => ih i a b ha hb b' hr) hts]
      | some => cases hω
  | freshOwned hn ht hl hωw hw ihω ih =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | @fresh _ _ _ _ _ _ ω ho hts hω =>
      cases ω with
      | none => cases hω
      | some t =>
        obtain ⟨x, hx, hwx⟩ := single (a := _) hω
        obtain rfl : t = x := by simpa using hx
        rw [operator_one ho, ihω _ hwx,
          each_one hl (fun i a b ha hb b' _ hr => ih i a b ha hb b' hr) hts]
  | total hn ht ho hl hb ihl ihb =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | each hop => rw [ho] at hop; cases hop
    | loose ho' hl' hb' =>
      rw [ho] at ho'
      cases ho'
      rw [ihl _ hl', ihb _ hb']
    | total ho' => rw [ho] at ho'; cases ho'
  | totalOwned hn ht ho hω hl hb ihω ihl ihb =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    cases hf with
    | each hop => rw [ho] at hop; cases hop
    | loose ho' => rw [ho] at ho'; cases ho'
    | total ho' hω' hl' hb' =>
      rw [ho] at ho'
      cases ho'
      rw [ihω _ hω', ihl _ hl', ihb _ hb']
  | implicit hn ht => intro t' h'; have hf := form_at h' hn; rw [ht] at hf; cases hf; rfl
  | apply hn ht hl h1 h2 h3 hl' h4 h5 ih2 ih3 ih5 =>
    intro t' h'
    have hf := form_at h' hn
    rw [ht] at hf
    obtain ⟨⟨scope, hs, -, hsc⟩, -⟩ := premises_term hp hn
    rw [ht] at hsc
    obtain ⟨-, -, callee, hc, -⟩ := hsc
    cases hf with
    | apply hargs hprov =>
      rw [each_one hl (fun i a b ha hb b' _ hr => ?_) hargs,
        each_one hl' (fun i a b ha hb b' _ hr =>
          Prod.ext ((h4 i a b ha hb).symm.trans hr.1) (ih5 i a b ha hb _ hr.2)) hprov]
      obtain ⟨g1, g2⟩ := h1 i a b ha hb
      obtain ⟨r1, r2, r3, r4⟩ := hr
      refine Prod.ext (g2.symm.trans r2) (Prod.ext (g1.symm.trans r1) ?_)
      cases hb' : b.2.1 with
      | false => exact ih2 i a b ha hb hb' _ (r3 (by rw [← r1, g1, hb']))
      | true => exact ih3 i a b ha hb hb' callee hc _ (r4 (by rw [← r1, g1, hb']) callee hc)

/-- The term is at a place in the list of the applications of a definition, or of the root. -/
def Listed (p : Program) (d : Option Nat) (n : Nat) (e : Usize) : Prop :=
  match d with
  | none => p.applications.val[n]? = some e
  | some d => ∃ definition, p.definitions.val[d]? = some definition ∧
      definition.applications.val[n]? = some e

/-- An application of a definition, or of the root, is at its name in the list of those. -/
theorem applies_listed (hp : Premises p) (hP : WrittenProgram p P) {d : Option Nat} {f n : Nat}
    {arguments : List (Nat × Bool × Meaning.Term)} {providers : List (Nat × Meaning.Term)}
    (h : Meaning.Applies P d f n arguments providers) : ∃ e node a,
      WrittenTerm p (countAtD p d) e (.apply f n arguments providers) ∧
      p.terms.val[e.val]? = some node ∧ node.term = .Apply a ∧ a.definition.val = f ∧
      Listed p d n e := by
  obtain ⟨e, node, scope, hw, hn, hs, hd⟩ := applies_node hp hP h
  obtain ⟨node', a, hn', ht, ha, hname, -⟩ := written_apply hw
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨scope', hs', ⟨-, hm⟩, -⟩ := applied_scoped hp hn ht
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  refine ⟨e, node, a, hw, hn, ht, ha, ?_⟩
  cases hds : definitionOf scope with
  | none =>
    rw [hds] at hm hd
    simp only [Option.map_none] at hd
    subst hd
    rw [← hname]
    exact hm.2
  | some d' =>
    rw [hds] at hm hd
    simp only [Option.map_some] at hd
    subst hd
    obtain ⟨-, definition, hdef, hl⟩ := hm
    rw [← hname]
    exact ⟨definition, hdef, hl⟩

theorem names_mean (hp : Premises p) (hP : WrittenProgram p P) {d : Option Nat} {f f' n : Nat}
    {arguments arguments' : List (Nat × Bool × Meaning.Term)}
    {providers providers' : List (Nat × Meaning.Term)}
    (h : Meaning.Applies P d f n arguments providers)
    (h' : Meaning.Applies P d f' n arguments' providers') :
    f = f' ∧ arguments = arguments' ∧ providers = providers' := by
  obtain ⟨e, -, -, hw, -, -, -, hl⟩ := applies_listed hp hP h
  obtain ⟨e', -, -, hw', -, -, -, hl'⟩ := applies_listed hp hP h'
  have he : e = e' := by
    cases d with
    | none =>
      unfold Listed at hl hl'
      simp only at hl hl'
      rw [hl] at hl'
      exact Option.some.inj hl'
    | some d =>
      obtain ⟨D, hD, hl⟩ := hl
      obtain ⟨D', hD', hl'⟩ := hl'
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hl] at hl'
      exact Option.some.inj hl'
  subst he
  have := written_one hp hw _ hw'
  simp only [Meaning.Term.apply.injEq, true_and] at this
  exact this

/-! ## Signatures -/

open Classical in
/-- The signature that a program is written with. -/
noncomputable def signature (p : Program) : Meaning.Signature where
  kind F := match p.families.val[F]? with
    | some f => writtenKind f.kind
    | none => .plain
  parameter f x := match p.definitions.val[f]? with
    | some d => match d.parameters.val[x]? with
      | some q => writtenType d.parameters.val.length q.declared
      | none => .item .boolean
    | none => .item .boolean
  result f n := match p.definitions.val[f]? with
    | some d => match d.outlets.val[n]? with
      | some o => writtenType d.parameters.val.length o.declared
      | none => .item .boolean
    | none => .item .boolean
  implicit g := match p.implicits.val[g]? with
    | some i => writtenType 0 i.declared
    | none => .item .boolean
  fixed g := ∃ i, p.implicits.val[g]? = some i ∧ i.fixed = true

theorem signature_written : WrittenSignature p (signature p) := by
  refine ⟨fun F f h => ?_, fun f x d q h h' => ?_, fun f x d q h h' => ?_, fun g i h => ?_,
    fun g i h => ?_⟩
  · simp only [signature, h]
  · simp only [signature, h, h']
  · simp only [signature, h, h']
  · simp only [signature, h]
  · simp only [signature, h, Option.some.injEq, exists_eq_left']

/-! ## Requests -/

section Requests

variable {request : Request} {σ : Meaning.Request} {rows : Nat}
  {owners : List evaluation.intake.Owner}

theorem end_shape (hP : WrittenProgram p P) {c : Nat} {m : Prop} {g : GivenEnd} {v : Meaning.GivenItem}
    {x : EndType} (h : EndShape p g x) (hw : WrittenEnd m g v) :
    Meaning.ItemShape P v (writtenEnd c x).base := by
  cases h with
  | number hx => cases hw; exact .number (fits_iff_meaning.mp (exact_fits hx))
  | ratio hx => cases hw; exact .ratio (fits_iff_meaning.mp (exact_fits hx))
  | date hx => cases hw; exact .date (date_placed hx)
  | time hx => cases hw; exact .time (time_placed hx)
  | magnitude hx hu =>
    cases hw
    refine .magnitude (fits_iff_meaning.mp (exact_fits hx)) (mem_numbers.mpr hu.1) ?_
    rcases hu.2.2 with h | h
    · exact .inr (by_one h)
    · exact .inl (literal_unit hP h)

theorem item_shape (hP : WrittenProgram p P) {c : Nat} {m : Prop} {g : GivenItem}
    {v : Meaning.GivenItem} {E : Base} (h : Specification.ItemShape p g E) (hw : WrittenItem m g v) :
    Meaning.ItemShape P v (writtenBase c E) := by
  cases h with
  | boolean hE => cases hw; rw [base_kind hE]; exact .boolean
  | number hE hx =>
    cases hw; rw [base_kind hE]; exact .number (fits_iff_meaning.mp (exact_fits hx))
  | ratio hE hx =>
    cases hw; rw [base_kind hE]; exact .ratio (fits_iff_meaning.mp (exact_fits hx))
  | text hE hx => cases hw; rw [base_kind hE]; exact .text (text_written hx)
  | date hE hx => cases hw; rw [base_kind hE]; exact .date (date_placed hx)
  | time hE hx => cases hw; rw [base_kind hE]; exact .time (time_placed hx)
  | magnitude hx hu =>
    cases hw
    refine .magnitude (fits_iff_meaning.mp (exact_fits hx)) (mem_numbers.mpr hu.1) ?_
    rcases hu.2.2 with h | h
    · exact .inr (by_one h)
    · exact .inl (literal_unit hP h)
  | range ha hb =>
    cases hw with
    | range ha' hb' => exact .range (end_shape hP ha ha') (end_shape hP hb hb')

theorem given_shaped (hP : WrittenProgram p P) {c : Nat} {m : Prop} {g : Given} {v : Meaning.Given}
    {T : Ty} (h : Specification.Shape p g T) (hw : WrittenGiven m g v) :
    Meaning.Shape P v (writtenType c T) := by
  cases h with
  | item hl hi =>
    cases hw with
    | item hw =>
      rw [item_type hl]
      exact .item (item_shape hP hi hw)
  | list hl hr hn hle hall =>
    cases hw with
    | list hw =>
      rw [list_type hl]
      refine .list ?_ ?_ (by rw [← hw.length_eq]; exact hle) ?_
      · intro ds hds
        generalize T.base = E at *
        cases E <;> simp only [writtenBase, reduceCtorEq] at hds
        exact hn _ rfl
      · intro d hd
        unfold Specification.Rowless at hr
        generalize T.base = E at *
        cases E <;> simp only [writtenBase, reduceCtorEq] at hd
        exact hr _ rfl
      · intro v hv
        obtain ⟨i, hi, hwi⟩ := forall_mem hw hv
        exact item_shape hP (hall i hi) hwi
  | rows hr hle =>
    cases hw
    cases hd : rowDefinition T with
    | none => exact absurd hd hr
    | some d =>
      have hro := rows_of (c := c) hd
      have hl : T.list ≠ none := by
        intro hl
        rw [item_type hl] at hro
        cases hro
      rw [list_type hl] at hro ⊢
      exact .rows hro hle

theorem rows_one {T : Meaning.Ty} {a b : Nat} (h : Meaning.RowsOf T a) (h' : Meaning.RowsOf T b) :
    a = b := by
  cases h with
  | inst =>
    generalize hT : Meaning.Ty.list _ _ = T at h'
    cases h' with
    | inst =>
      simp only [Meaning.Ty.list.injEq, Meaning.Base.inst.injEq, Finset.singleton_inj] at hT
      exact hT.1
    | row => simp at hT
  | row =>
    cases h'
    rfl

theorem site_not_root {path : Meaning.Key} {d : Nat} {bound : List Nat}
    (h : Meaning.InstanceSite P S path d bound) : path ≠ [.root] := by
  intro hr
  cases h with
  | root => cases hr
  | application =>
    have := (List.append_eq_singleton_iff.mp hr)
    simp at this
  | row =>
    have := congrArg List.length hr
    simp at this
  | binding => simp at hr

/-- What a request may reach is of the definition of its part. -/
theorem site_definition (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    {part : Option Usize} {path : Meaning.Key} {d : Usize} (h : PartOf p request part path d) :
    ∀ {path' : Meaning.Key} {d' : Nat} {bound : List Nat}, Meaning.InstanceSite P S path' d' bound →
      path = path' → d' = d.val := by
  induction h with
  | root =>
    intro path' d' bound h he
    cases h with
    | root => exact hP.root.symm
    | binding => cases he
    | application => simp at he
    | row => simp at he
  | @child part path d definition k e node a hpart hd hk hn ha ih =>
    intro path' d' bound h he
    cases h with
    | root => simp at he
    | binding =>
      have he' : _ ++ [Meaning.Segment.application _] = [.root] ++ [.application _] := he
      exact absurd (List.append_inj' he' rfl).1 (path_not_root hpart)
    | application h happ =>
      obtain ⟨hpath, hs⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, Meaning.Segment.application.injEq, and_true] at hs
      subst hs
      have hd' := ih h hpath
      subst hd'
      obtain ⟨e', node', a', -, hn', ha', hf, D, hD, hl⟩ := applies_listed hp hP happ
      rw [hd] at hD
      obtain rfl := Option.some.inj hD
      rw [hk] at hl
      obtain rfl := Option.some.inj hl
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [ha] at ha'
      obtain rfl := Term.Apply.inj ha'
      exact hf.symm
    | row =>
      have := congrArg List.getLast? he
      simp at this
  | @row part path d definition d₁ x j n parameter hpart hd hx hr hj ih =>
    intro path' d' bound h he
    cases h with
    | root => simp at he
    | binding =>
      have := congrArg List.getLast? he
      simp at this
    | application =>
      have := congrArg List.getLast? he
      simp at this
    | row j' h hD hx' _ hro =>
      obtain ⟨hpath, hs⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, Meaning.Segment.label.injEq, and_true] at hs
      have hd' := ih h hpath
      subst hd'
      obtain ⟨D, hD', hw⟩ := written_definition hP hd
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      have hlt := (List.getElem?_eq_some_iff.mp hx').1
      rw [← hw.parameters.length_eq] at hlt
      have hy := List.getElem?_eq_getElem hlt
      obtain ⟨q', hq', hwq⟩ := written_parameter hw hy
      rw [hx'] at hq'
      obtain rfl := Option.some.inj hq'
      obtain rfl := label_place hp hd hx hy (hs.1.trans hwq.label.symm)
      rw [hS.parameter _ _ _ _ hd hy] at hro
      rw [hx] at hy
      rw [← Option.some.inj hy] at hro
      exact rows_one hro (rows_of hr)
  | @rootChild k e node a hk hn ha =>
    intro path' d' bound h he
    cases h with
    | root => cases he
    | binding happ =>
      simp only [List.cons.injEq, Meaning.Segment.application.injEq, and_true, true_and] at he
      subst he
      obtain ⟨e', node', a', -, hn', ha', hf, hl⟩ := applies_listed hp hP happ
      unfold Listed at hl
      simp only at hl
      rw [hk] at hl
      obtain rfl := Option.some.inj hl
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [ha] at ha'
      obtain rfl := Term.Apply.inj ha'
      exact hf.symm
    | application h =>
      have he' : [.root] ++ [.application _] = _ ++ [Meaning.Segment.application _] := he
      exact absurd (List.append_inj' he' rfl).1.symm (site_not_root h)
    | row =>
      have := congrArg List.getLast? he
      simp at this

/-- A part that a request refers to is after that of the root instance, and has the owner that the
one that refers to it says. -/
theorem referred (ho : OwnersOk p rows request owners) {ref : Ref} {c : Usize}
    (h : refOf request ref = some c) : 2 ≤ c.val ∧ ∃ owner other,
      owners[ref.part]? = some owner ∧ owners[c.val]? = some other ∧ OwnerFits p owner ref other := by
  have hl := Intake.ref_part h
  rw [← ho.length] at hl
  obtain ⟨-, h2, other, hother, hfit⟩ := ho.ref ref c _ h (List.getElem?_eq_getElem hl)
  exact ⟨h2, _, other, List.getElem?_eq_getElem hl, hother, hfit⟩

/-- A part is of an instance that the request may reach, and its owner binds what is bound there. -/
theorem part_site (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (ho : OwnersOk p rows request owners) (hused : ApplicationsUsed p P) {part : Option Usize}
    {path : Meaning.Key} {d : Usize} (h : PartOf p request part path d) :
    ∃ bound, Meaning.InstanceSite P S path d.val bound ∧ ∀ n : Usize, part = some n →
      ∃ owner, owners[n.val]? = some owner ∧ owner.definition = some d ∧
        ∀ x : Usize, x.val ∈ bound → Binds p owner x := by
  -- What an application binds, the owner of its part binds.
  have bound_by : ∀ {d : Option Nat} {k f : Nat} {e d' : Usize} {node : Node} {a : Application}
      {arguments : List (Nat × Bool × Meaning.Term)} {providers : List (Nat × Meaning.Term)},
      Meaning.Applies P d f k arguments providers → Listed p d k e →
      p.terms.val[e.val]? = some node → node.term = .Apply a → f = a.definition.val ∧
        ∀ x : Usize, x.val ∈ arguments.map (·.1) → Binds p ⟨some d', some e⟩ x := by
    intro d k f e d' node a arguments providers happ hl hn ha
    obtain ⟨e', node', a', hw, hn', ha', hf, hl'⟩ := applies_listed hp hP happ
    have he : e = e' := by
      unfold Listed at hl hl'
      cases d with
      | none =>
        simp only at hl hl'
        rw [hl] at hl'
        exact Option.some.inj hl'
      | some d =>
        obtain ⟨D, hD, hl⟩ := hl
        obtain ⟨D', hD', hl'⟩ := hl'
        rw [hD] at hD'
        obtain rfl := Option.some.inj hD'
        rw [hl] at hl'
        exact Option.some.inj hl'
    subst he
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    rw [ha] at ha'
    obtain rfl := Term.Apply.inj ha'
    refine ⟨hf.symm, fun x hx => ⟨e, node, a, rfl, hn, ha, ?_⟩⟩
    obtain ⟨node', a', hn', ha', -, -, hargs, -⟩ := written_apply hw
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    rw [ha] at ha'
    obtain rfl := Term.Apply.inj ha'
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, -, hby, -⟩ := forall_mem hargs hy
    unfold argumentOf
    rw [Ne, List.find?_eq_none]
    intro hall
    refine hall b hb ?_
    simp only [decide_eq_true_eq]
    exact UScalar.eq_of_val_eq (hby.trans hyx)
  induction h with
  | root =>
    refine ⟨[], hP.root ▸ .root, fun n hn => ?_⟩
    obtain rfl := Option.some.inj hn
    exact ⟨_, ho.instance', rfl, by simp⟩
  | @child part path d definition k e node a hpart hd hk hn ha ih =>
    obtain ⟨bound, hsite, hown⟩ := ih
    obtain ⟨f, arguments, providers, happ⟩ := hused.2 _ _ _ _ hd hk
    obtain ⟨rfl, hb⟩ := bound_by (d' := a.definition) happ ⟨definition, hd, hk⟩ hn ha
    refine ⟨_, .application hsite happ, fun n hc => ?_⟩
    obtain ⟨m, hm, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨owner, hown, hod, -⟩ := hown m hm
    obtain ⟨-, owner', other, hown', hother, e', d', he', hd', rfl⟩ :=
      referred ho (ref := .child m.val k) hc
    rw [Ref.part, hown] at hown'
    obtain rfl := Option.some.inj hown'
    simp only [ownApplications, hod, hd, hk] at he'
    obtain rfl := Option.some.inj he'
    rw [applied_by hn ha] at hd'
    obtain rfl := Option.some.inj hd'
    exact ⟨_, hother, rfl, hb⟩
  | @row part path d definition d' x j m parameter hpart hd hx hr hj ih =>
    obtain ⟨bound, hsite, hown⟩ := ih
    obtain ⟨D, hD, hw⟩ := written_definition hP hd
    obtain ⟨q, hq, hwq⟩ := written_parameter hw hx
    obtain ⟨owner, hown, hod, hbinds⟩ := hown part rfl
    have hlt : x < definition.parameters.val.length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨y, rfl⟩ := exists_index definition.parameters hlt
    have hopen : y.val ∉ bound := by
      intro hy
      have hb := hbinds y hy
      unfold rowsIn at hj
      cases hprt : request.parts.val[part.val]? with
      | none => rw [hprt] at hj; simp at hj
      | some prt =>
        rw [hprt] at hj
        simp only at hj
        cases hv : prt.values.val[y.val]? with
        | none => rw [hv] at hj; simp at hj
        | some value =>
          rw [hv] at hj
          cases value with
          | none => simp at hj
          | some g =>
            obtain ⟨-, hfit⟩ := ho.fits part.val prt owner hprt hown
            rw [hod] at hfit
            obtain ⟨D', hD', -, hall⟩ := hfit
            rw [hd] at hD'
            obtain rfl := Option.some.inj hD'
            exact (hall y parameter g hx hv).1 hb
    refine ⟨[], ?_, fun n hc => ?_⟩
    · rw [hwq.label]
      refine .row (j + 1) hsite hD hq hopen ?_
      rw [hS.parameter _ _ _ _ hd hx]
      exact rows_of hr
    · obtain rfl := Option.some.inj hc
      obtain ⟨-, owner', other, hown', hother, d₁, D₁, q₁, d₂, h1, h2, h3, h4, rfl⟩ :=
        referred ho (ref := .row part.val y.val j) hj
      rw [Ref.part, hown] at hown'
      obtain rfl := Option.some.inj hown'
      rw [hod] at h1
      obtain rfl := Option.some.inj h1
      rw [hd] at h2
      obtain rfl := Option.some.inj h2
      rw [hx] at h3
      obtain rfl := Option.some.inj h3
      rw [hr] at h4
      exact ⟨_, hother, h4.symm, by simp⟩
  | @rootChild k e node a hk hn ha =>
    obtain ⟨f, arguments, providers, happ⟩ := hused.1 _ _ hk
    obtain ⟨rfl, hb⟩ := bound_by (d' := a.definition) happ hk hn ha
    refine ⟨_, .binding happ, fun n hc => ?_⟩
    obtain ⟨-, owner', other, hown', hother, e', d', he', hd', rfl⟩ :=
      referred ho (ref := .child 0 k) hc
    rw [Ref.part, ho.root] at hown'
    obtain rfl := Option.some.inj hown'
    simp only [ownApplications, hk] at he'
    obtain rfl := Option.some.inj he'
    rw [applied_by hn ha] at hd'
    obtain rfl := Option.some.inj hd'
    exact ⟨_, hother, rfl, hb⟩

theorem part_after (ho : OwnersOk p rows request owners) {part : Option Usize}
    {path : Meaning.Key} {d : Usize} (h : PartOf p request part path d) {n : Usize}
    (hn : part = some n) : 1 ≤ n.val := by
  cases h with
  | root => obtain rfl := Option.some.inj hn; decide
  | @child part _ _ _ k =>
    obtain ⟨m, -, hc⟩ := Option.bind_eq_some_iff.mp hn
    have := (referred ho (ref := .child m.val k) hc).1
    omega
  | @row m _ _ _ _ x j _ _ _ _ _ _ hj =>
    obtain rfl := Option.some.inj hn
    have := (referred ho (ref := .row m.val x j) hj).1
    omega
  | @rootChild k =>
    have := (referred ho (ref := .child 0 k) hn).1
    omega

/-- A part is of one path. -/
theorem path_one (hp : Premises p) (ho : OwnersOk p rows request owners) {part : Option Usize}
    {path : Meaning.Key} {d : Usize} (h : PartOf p request part path d) :
    ∀ {part' : Option Usize} {path' : Meaning.Key} {d' n : Usize}, PartOf p request part' path' d' →
      part = some n → part' = some n → path = path' := by
  have two_le : ∀ {ref : Ref} {c : Usize}, refOf request ref = some c → 2 ≤ c.val :=
    fun h => (referred ho h).1
  induction h with
  | root =>
    intro part' path' d' n h hn hn'
    obtain rfl := Option.some.inj hn
    cases h with
    | root => rfl
    | @child part _ _ _ k =>
      obtain ⟨m, -, hc⟩ := Option.bind_eq_some_iff.mp hn'
      exact absurd (two_le (ref := .child m.val k) hc) (by decide)
    | @row m _ _ _ _ x j _ _ _ _ _ _ hj =>
      obtain rfl := Option.some.inj hn'
      exact absurd (two_le (ref := .row m.val x j) hj) (by decide)
    | @rootChild k => exact absurd (two_le (ref := .child 0 k) hn') (by decide)
  | @child part path d definition k e node a hpart hd hk hn ha ih =>
    intro part' path' d' n h hc hn'
    obtain ⟨m, hm, hc⟩ := Option.bind_eq_some_iff.mp hc
    have hr : refOf request (.child m.val k) = some n := hc
    cases h with
    | root =>
      obtain rfl := Option.some.inj hn'
      exact absurd (two_le hr) (by decide)
    | @child part' _ _ _ k' _ _ _ hpart' =>
      obtain ⟨m', hm', hc'⟩ := Option.bind_eq_some_iff.mp hn'
      have he := ho.once _ _ _ hr (show refOf request (.child m'.val k') = some n from hc')
      simp only [Ref.child.injEq] at he
      obtain ⟨he, rfl⟩ := he
      obtain rfl := UScalar.eq_of_val_eq he
      rw [ih hpart' hm hm']
    | @row m' _ _ _ _ x j _ _ _ _ _ _ hj =>
      obtain rfl := Option.some.inj hn'
      have he := ho.once _ _ _ hr (show refOf request (.row m'.val x j) = some _ from hj)
      cases he
    | @rootChild k' =>
      have he := ho.once _ _ _ hr (show refOf request (.child 0 k') = some n from hn')
      simp only [Ref.child.injEq] at he
      have := part_after ho hpart hm
      omega
  | @row m path d definition d₁ x j c parameter hpart hd hx hr hj ih =>
    intro part' path' d' n h hc hn'
    obtain rfl := Option.some.inj hc
    have hr' : refOf request (.row m.val x j) = some c := hj
    cases h with
    | root =>
      obtain rfl := Option.some.inj hn'
      exact absurd (two_le hr') (by decide)
    | @child part' _ _ _ k' =>
      obtain ⟨m', hm', hc'⟩ := Option.bind_eq_some_iff.mp hn'
      have he := ho.once _ _ _ hr' (show refOf request (.child m'.val k') = some c from hc')
      cases he
    | @row m' _ _ _ _ x' j' _ _ hpart' hd' hx' _ hj' =>
      obtain rfl := Option.some.inj hn'
      have he := ho.once _ _ _ hr' (show refOf request (.row m'.val x' j') = some _ from hj')
      simp only [Ref.row.injEq] at he
      obtain ⟨he, rfl, rfl⟩ := he
      obtain rfl := UScalar.eq_of_val_eq he
      have hpath := ih hpart' rfl rfl
      obtain ⟨-, rfl⟩ := part_unique hp hpart hpart' hpath
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      rw [hpath]
    | @rootChild k' =>
      have he := ho.once _ _ _ hr' (show refOf request (.child 0 k') = some c from hn')
      cases he
  | @rootChild k e node a hk hn ha =>
    intro part' path' d' n h hc hn'
    have hr : refOf request (.child 0 k) = some n := hc
    cases h with
    | root =>
      obtain rfl := Option.some.inj hn'
      exact absurd (two_le hr) (by decide)
    | @child part' _ _ _ k' _ _ _ hpart' =>
      obtain ⟨m', hm', hc'⟩ := Option.bind_eq_some_iff.mp hn'
      have he := ho.once _ _ _ hr (show refOf request (.child m'.val k') = some n from hc')
      simp only [Ref.child.injEq] at he
      have := part_after ho hpart' hm'
      omega
    | @row m' _ _ _ _ x j _ _ _ _ _ _ hj =>
      obtain rfl := Option.some.inj hn'
      have he := ho.once _ _ _ hr (show refOf request (.row m'.val x j) = some _ from hj)
      cases he
    | @rootChild k' =>
      have he := ho.once _ _ _ hr (show refOf request (.child 0 k') = some n from hn')
      simp only [Ref.child.injEq, true_and] at he
      rw [he]

/-- A request gives finitely many values. -/
theorem keys_finite (hp : Premises p) (ho : OwnersOk p rows request owners)
    (hg : OnlyGiven p request σ) : {k | σ k ≠ none}.Finite := by
  let labels : Set Nat := {l | ∃ definition ∈ p.definitions.val,
    ∃ q ∈ definition.parameters.val, q.label.val = l}
  have hlabels : labels.Finite := by
    refine Set.Finite.subset (List.finite_toSet
      (p.definitions.val.flatMap fun d => d.parameters.val.map fun q => q.label.val)) ?_
    rintro l ⟨definition, hd, q, hq, rfl⟩
    simp only [List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq]
    exact ⟨definition, hd, q, hq, rfl⟩
  let paths : Nat → Set Meaning.Key := fun n =>
    {path | ∃ (m : Usize) (d : Usize), m.val = n ∧ PartOf p request (some m) path d}
  have hpaths : ∀ n, (paths n).Finite := by
    intro n
    refine Set.Subsingleton.finite ?_
    rintro path ⟨m, d, rfl, h⟩ path' ⟨m', d', hm, h'⟩
    obtain rfl := UScalar.eq_of_val_eq hm
    exact path_one hp ho h h' rfl rfl
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Iio request.parts.val.length)
    fun n _ => Set.Finite.image2 (fun path l => path ++ [Meaning.Segment.label l]) (hpaths n)
      hlabels) ?_
  intro key hkey
  obtain ⟨part, path, d, definition, x, q, h, hd, hx, rfl, hgiven⟩ := hg key hkey
  cases part with
  | none => simp [givenIn] at hgiven
  | some n =>
    simp only [Set.mem_iUnion, Set.mem_Iio]
    refine ⟨n.val, ?_, path, ⟨n, d, rfl, h⟩, q.label.val,
      ⟨definition, List.mem_of_getElem? hd, q, List.mem_of_getElem? hx, rfl⟩, rfl⟩
    by_contra hlt
    rw [not_lt] at hlt
    exact hgiven (by simp [givenIn, List.getElem?_eq_none hlt])

/-- A position in the path of a part is of a row that the request gives. -/
theorem path_rows (hσ : WrittenRequest p request σ) {part : Option Usize} {path : Meaning.Key}
    {d : Usize} (h : PartOf p request part path d) : ∀ (k : Meaning.Key) (j : Nat)
      (k' : Meaning.Key), path = k ++ .position j :: k' →
      ∃ n, σ k = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n := by
  induction h with
  | root =>
    intro k j k' hk
    simp at hk
  | child _ _ _ _ _ ih =>
    intro k j k' hk
    rcases List.eq_nil_or_concat k' with rfl | ⟨k₂, s, rfl⟩
    · have := congrArg List.getLast? hk
      simp at this
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hk
      exact ih k j k₂ (List.append_inj' hk rfl).1
  | @row part path d definition d' x i n parameter hpart hd hx hr hi ih =>
    intro k j k' hk
    rcases List.eq_nil_or_concat k' with rfl | ⟨k₂, s, rfl⟩
    · have hk' : (path ++ [.label parameter.label.val]) ++ [.position (i + 1)] =
          k ++ [.position j] := by simpa using hk
      obtain ⟨rfl, hj⟩ := List.append_inj' hk' rfl
      simp only [List.cons.injEq, Meaning.Segment.position.injEq, and_true] at hj
      have hlt : x < definition.parameters.val.length := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨y, rfl⟩ := exists_index definition.parameters hlt
      have hw := hσ.2 (some part) path d definition y parameter hpart hd hx
      unfold rowsIn at hi
      cases hprt : request.parts.val[part.val]? with
      | none => rw [hprt] at hi; simp at hi
      | some prt =>
        rw [hprt] at hi
        simp only at hi
        cases hv : prt.values.val[y.val]? with
        | none => rw [hv] at hi; simp at hi
        | some value =>
          rw [hv] at hi
          have hgiven : givenIn request (some part) y = value := by
            simp [givenIn, hprt, hv]
          rw [hgiven] at hw
          cases value with
          | none => simp at hi
          | some g =>
            cases hs : σ (path ++ [.label parameter.label.val]) with
            | none => rw [hs] at hw; exact absurd hw id
            | some v =>
              rw [hs] at hw
              cases g with
              | Rows ns =>
                simp only at hi hw
                cases hw
                have := (List.getElem?_eq_some_iff.mp hi).1
                exact ⟨_, rfl, by omega, by omega⟩
              | Item => simp at hi
              | List => simp at hi
              | Invalid => simp at hi
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hk
      have hk' : (path ++ [.label parameter.label.val]) ++ [.position (i + 1)] =
          (k ++ .position j :: k₂) ++ [s] := by simpa using hk
      have hk' := (List.append_inj' hk' rfl).1
      rcases List.eq_nil_or_concat k₂ with rfl | ⟨k₃, s', rfl⟩
      · have := congrArg List.getLast? hk'
        simp at this
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hk'
        exact ih k j k₃ (List.append_inj' hk' rfl).1
  | @rootChild n =>
    intro k j k' hk
    have : Meaning.Segment.position j ∈ [Meaning.Segment.root, .application n] := by
      rw [hk]
      simp
    simp at this

/-- The type that constrains the key of a parameter is the type of the parameter. -/
theorem constrained_type (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    {part : Option Usize} {path : Meaning.Key} {d x : Usize} {definition : Definition}
    {q : Parameter} {T : Meaning.Ty} (h : PartOf p request part path d)
    (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some q)
    (hc : Meaning.Constrains P S (path ++ [.label q.label.val]) T) :
    T = writtenType definition.parameters.val.length q.declared := by
  generalize hk : path ++ [Meaning.Segment.label q.label.val] = key' at hc
  cases hc with
  | mk hsite hD hy hb =>
    obtain ⟨hpath, hl⟩ := List.append_inj' hk rfl
    simp only [List.cons.injEq, Meaning.Segment.label.injEq, and_true] at hl
    obtain rfl := site_definition hp hP hS h hsite hpath
    obtain ⟨D, hD', hw⟩ := written_definition hP hd
    rw [hD] at hD'
    obtain rfl := Option.some.inj hD'
    have hlt := (List.getElem?_eq_some_iff.mp hy).1
    rw [← hw.parameters.length_eq] at hlt
    have hz := List.getElem?_eq_getElem hlt
    obtain ⟨q', hq', hwq⟩ := written_parameter hw hz
    rw [hy] at hq'
    obtain rfl := Option.some.inj hq'
    obtain rfl := label_place hp hd hx hz (hl.trans hwq.label.symm)
    exact hS.parameter _ _ _ _ hd hx

/-- 7.2: the request is well formed. -/
theorem request_typed (hp : Premises p) (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hinstant : Calendar.ValidDate request.instant) (ho : OwnersOk p rows request owners)
    (hσ : WrittenRequest p request σ) (hused : ApplicationsUsed p P)
    (hg : OnlyGiven p request σ) : Meaning.RequestTyped P S σ := by
  -- A parameter that is given is not bound, and its type can be given.
  have hopen : ∀ {part path d definition} {x : Usize} {q : Parameter},
      PartOf p request part path d → p.definitions.val[d.val]? = some definition →
      definition.parameters.val[x.val]? = some q → givenIn request part x ≠ none →
      Givable p q.declared ∧ ∃ bound, Meaning.InstanceSite P S path d.val bound ∧
        x.val ∉ bound := by
    intro part path d definition x q h hd hx hgiven
    obtain ⟨bound, hsite, hown⟩ := part_site hp hP hS ho hused h
    cases part with
    | none => simp [givenIn] at hgiven
    | some n =>
      obtain ⟨owner, hown, hod, hbinds⟩ := hown n rfl
      unfold givenIn at hgiven
      simp only [Option.bind_eq_bind, Option.bind_some] at hgiven
      obtain ⟨g, hgv⟩ := Option.ne_none_iff_exists'.mp hgiven
      simp only [Option.bind_eq_some_iff] at hgv
      obtain ⟨prt, hprt, value, hv, rfl⟩ := hgv
      obtain ⟨-, hfit⟩ := ho.fits n.val prt owner hprt hown
      rw [hod] at hfit
      obtain ⟨D', hD', -, hall⟩ := hfit
      rw [hd] at hD'
      obtain rfl := Option.some.inj hD'
      obtain ⟨hnot, hgivable⟩ := hall x q g hx hv
      exact ⟨hgivable, bound, hsite, fun hb => hnot (hbinds x hb)⟩
  refine ⟨?_, keys_finite hp ho hg, ?_, ?_, ?_, ?_⟩
  · rw [← hσ.1]
    exact (valid_means _).mpr hinstant
  · intro key hkey
    obtain ⟨part, path, d, definition, x, q, h, hd, hx, rfl, hgiven⟩ := hg key hkey
    obtain ⟨-, bound, hsite, hb⟩ := hopen h hd hx hgiven
    obtain ⟨D, hD, hw⟩ := written_definition hP hd
    obtain ⟨q', hq', hwq⟩ := written_parameter hw hx
    rw [hwq.label]
    exact ⟨_, .mk hsite hD hq' hb⟩
  · intro key T hkey hc
    obtain ⟨part, path, d, definition, x, q, h, hd, hx, rfl, hgiven⟩ := hg key hkey
    obtain ⟨⟨g, hs⟩, -⟩ := hopen h hd hx hgiven
    obtain ⟨v, hv⟩ := written_given (.inr hs)
    rw [constrained_type hp hP hS h hd hx hc]
    exact ⟨v, given_shaped hP hs hv⟩
  · intro key g T hkey hc
    obtain ⟨part, path, d, definition, x, q, h, hd, hx, rfl, hgiven⟩ := hg key (by simp [hkey])
    rw [constrained_type hp hP hS h hd hx hc]
    have hw' := hσ.2 part path d definition x q h hd hx
    obtain ⟨g', hg'⟩ := Option.ne_none_iff_exists'.mp hgiven
    rw [hg', hkey] at hw'
    rcases given_shape ho h hd hx hg' with ⟨n, rfl⟩ | hs
    · cases hw'
      exact .inl rfl
    · exact .inr (given_shaped hP hs hw')
  · intro k j k' hkey
    obtain ⟨part, path, d, definition, x, q, h, hd, hx, hk, -⟩ := hg _ hkey
    rcases List.eq_nil_or_concat k' with rfl | ⟨k₂, s, rfl⟩
    · have := congrArg List.getLast? hk
      simp at this
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hk
      exact path_rows hσ h k j k₂ (List.append_inj' hk rfl).1.symm

end Requests

end WrittenTypes

/-! ## The theorems -/

/-- An accepted program that names applications once is accepted with the types it is written with. -/
theorem accepted_means : AcceptedMeans := by
  intro p rk limits plan P S hplan hP hnames hS
  obtain ⟨-, -, ha, -⟩ := plan_accepts hplan
  have hrows : WrittenTypes.RowsListed p := by
    intro definition hd x hx ds _ hds
    obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨d, rfl⟩ := exists_index p.definitions (List.getElem?_eq_some_iff.mp hd).1
    obtain ⟨-, -, htyped⟩ := premises_definition (premises_of ha.premises) (d := d) hd
    have hwf := (htyped.1 x hx).1.1
    unfold WellFormedType at hwf
    rw [hds] at hwf
    exact hwf.2.2.imp fun h e => by subst e; omega
  exact ⟨_, WrittenTypes.typed_with (premises_of ha.premises) hP hS hrows hnames⟩

/-- Every program has a signature that it is written with. -/
theorem signature_exists (p : Program) : ∃ S, WrittenSignature p S :=
  ⟨_, WrittenTypes.signature_written⟩

/-- The applications of a definition, or of the root, with one name are one application. -/
theorem names_mean : NamesMean := by
  intro p rk limits plan P hplan hP d f f' n arguments arguments' providers providers' h h'
  obtain ⟨-, -, ha, -⟩ := plan_accepts hplan
  exact WrittenTypes.names_mean (premises_of ha.premises) hP h h'

/-- An accepted request is well formed. -/
theorem request_types : RequestTypes := by
  intro p rk limits plan sent request P S σ hplan hintake hP hσ hS hused hg
  obtain ⟨rfl, -, owners, hs⟩ := accepted_setting hplan hintake
  exact WrittenTypes.request_typed hs.premises hP hS hs.instant hs.owners hσ hused hg

/-- The meaning of an accepted request has no key but those of what is given. -/
theorem meant_given {p : Program} {request : Request} :
    OnlyGiven p request (WrittenRequests.meant p request) := by
  intro key hkey
  by_cases hv : ∃ v, WrittenRequests.Gives p request key v
  · obtain ⟨v, part, path, d, definition, x, q, g, h, hd, hx, hk, hg, -⟩ := hv
    exact ⟨part, path, d, definition, x, q, h, hd, hx, hk, by simp [hg]⟩
  · simp [WrittenRequests.meant, hv] at hkey

end Lemma.Proofs
