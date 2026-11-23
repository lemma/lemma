import LemmaVerified.Basic
import LemmaVerified.Rules
import LemmaVerified.Numbers

/-! Planning (`core/src/planning.rs`): what it accepts and what it reports. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs planning Rules

/-! ## The typing rules, read from the term -/

variable {p : Program} {e : Usize}

theorem hasType_boolean {b T} (h : p.terms.val[e.val]? = some (.Boolean b)) :
    HasType p e T ↔ T = .Boolean := by
  constructor
  · intro ht
    cases ht <;> simp_all
  · rintro rfl; exact .boolean h

theorem hasType_number {r T} (h : p.terms.val[e.val]? = some (.Number r)) :
    HasType p e T ↔ Exact r ∧ T = .Number := by
  constructor
  · intro ht
    cases ht <;> simp_all
  · rintro ⟨hr, rfl⟩; exact .number h hr

theorem hasType_ratio {r T} (h : p.terms.val[e.val]? = some (.Ratio r)) :
    HasType p e T ↔ Exact r ∧ T = .Ratio := by
  constructor
  · intro ht
    cases ht <;> simp_all
  · rintro ⟨hr, rfl⟩; exact .ratio h hr

theorem hasType_parameter {x T} (h : p.terms.val[e.val]? = some (.Parameter x)) :
    HasType p e T ↔ ∃ d, p.parameters.val[x.val]? = some d ∧ T = d.declared := by
  constructor
  · intro ht
    cases ht <;> simp_all
  · rintro ⟨d, hd, rfl⟩; exact .parameter h hd

theorem hasType_primitive {op es T} (h : p.terms.val[e.val]? = some (.Primitive op es)) :
    HasType p e T ↔ (∀ a ∈ es.val, a.val < e.val) ∧
      ∃ ts, List.Forall₂ (HasType p) es.val ts ∧ Row op ts T := by
  constructor
  · intro ht
    cases ht with
    | primitive h' hl hf hr =>
      rw [h] at h'
      injection h' with h'
      injection h' with h1 h2
      subst h1 h2
      exact ⟨hl, _, hf, hr⟩
    | _ => simp_all
  · rintro ⟨hl, ts, hf, hr⟩; exact .primitive h hl hf hr

theorem hasType_junction {β es T} (h : p.terms.val[e.val]? = some (.Junction β es)) :
    HasType p e T ↔ (∀ a ∈ es.val, a.val < e.val) ∧ (∀ a ∈ es.val, HasType p a .Boolean) ∧
      T = .Boolean := by
  constructor
  · intro ht
    cases ht with
    | junction h' hl hb =>
      rw [h] at h'
      injection h' with h'
      injection h' with h1 h2
      subst h1 h2
      exact ⟨hl, hb, rfl⟩
    | _ => simp_all
  · rintro ⟨hl, hb, rfl⟩; exact .junction h hl hb

theorem hasType_choose {d bs T} (h : p.terms.val[e.val]? = some (.Choose d bs)) :
    HasType p e T ↔ (∀ a ∈ parts (.Choose d bs), a.val < e.val) ∧
      (∀ b ∈ bs.val, HasType p b.condition .Boolean) ∧ HasType p d T ∧
      (∀ b ∈ bs.val, HasType p b.body T) := by
  constructor
  · intro ht
    cases ht with
    | choose h' hl hc hd hb =>
      rw [h] at h'
      injection h' with h'
      injection h' with h1 h2
      subst h1 h2
      exact ⟨hl, hc, hd, hb⟩
    | _ => simp_all
  · rintro ⟨hl, hc, hd, hb⟩; exact .choose h hl hc hd hb

theorem hasType_veto {k m T' T} (h : p.terms.val[e.val]? = some (.Veto k m T')) :
    HasType p e T ↔ m.val < p.messages.val ∧ T = T' := by
  constructor
  · intro ht
    cases ht <;> simp_all
  · rintro ⟨hm, rfl⟩; exact .veto h hm

theorem hasType_probe {a T} (h : p.terms.val[e.val]? = some (.Probe a)) :
    HasType p e T ↔ a.val < e.val ∧ Typed p a ∧ T = .Boolean := by
  constructor
  · intro ht
    cases ht with
    | probe h' hl ha =>
      rw [h] at h'
      injection h' with h'
      injection h' with h'
      subst h'
      exact ⟨hl, ⟨_, ha⟩, rfl⟩
    | _ => simp_all
  · rintro ⟨hl, ⟨T', ha⟩, rfl⟩; exact .probe h hl ha

/-! ## The operator table (8.2) -/

@[step]
theorem same_spec (a b : Ty) : operators.same a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold operators.same
  cases a <;> cases b <;> simp

/-- 8.2 as a function. -/
def rowOf : Operator → List Ty → Option Ty
  | .Not, [.Boolean] => some .Boolean
  | .ToNumber, [.Ratio] => some .Number
  | .ToRatio, [.Number] => some .Ratio
  | .Absolute, [.Number] => some .Number
  | .Absolute, [.Ratio] => some .Ratio
  | .Round, [.Number] => some .Number
  | .Round, [.Ratio] => some .Ratio
  | .Floor, [.Number] => some .Number
  | .Floor, [.Ratio] => some .Ratio
  | .Ceiling, [.Number] => some .Number
  | .Ceiling, [.Ratio] => some .Ratio
  | .Is, [a, b] => if a = b then some .Boolean else none
  | .Multiply, [.Number, .Number] => some .Number
  | .Multiply, [.Number, .Ratio] => some .Number
  | .Multiply, [.Ratio, .Number] => some .Number
  | .Multiply, [.Ratio, .Ratio] => some .Ratio
  | .Divide, [.Number, .Number] => some .Number
  | .Divide, [.Number, .Ratio] => some .Number
  | .Divide, [.Ratio, .Number] => some .Ratio
  | .Divide, [.Ratio, .Ratio] => some .Ratio
  | .Add, [.Number, .Number] => some .Number
  | .Add, [.Ratio, .Ratio] => some .Ratio
  | .Subtract, [.Number, .Number] => some .Number
  | .Subtract, [.Ratio, .Ratio] => some .Ratio
  | .Modulo, [.Number, .Number] => some .Number
  | .Modulo, [.Ratio, .Ratio] => some .Ratio
  | .Round, [.Number, .Number] => some .Number
  | .Round, [.Ratio, .Ratio] => some .Ratio
  | .Floor, [.Number, .Number] => some .Number
  | .Floor, [.Ratio, .Ratio] => some .Ratio
  | .Ceiling, [.Number, .Number] => some .Number
  | .Ceiling, [.Ratio, .Ratio] => some .Ratio
  | .Less, [.Number, .Number] => some .Boolean
  | .Less, [.Ratio, .Ratio] => some .Boolean
  | .AtMost, [.Number, .Number] => some .Boolean
  | .AtMost, [.Ratio, .Ratio] => some .Boolean
  | .Greater, [.Number, .Number] => some .Boolean
  | .Greater, [.Ratio, .Ratio] => some .Boolean
  | .AtLeast, [.Number, .Number] => some .Boolean
  | .AtLeast, [.Ratio, .Ratio] => some .Boolean
  | _, _ => none

theorem row_rowOf {op ts T} (h : Row op ts T) : rowOf op ts = some T := by
  cases h with
  | additive ho hk => rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl <;> rfl
  | product hk => rcases hk with rfl | rfl <;> rfl
  | productRight => rfl
  | productRatio => rfl
  | quotient hk hl => rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> rfl
  | absolute hk => rcases hk with rfl | rfl <;> rfl
  | rounding ho hk => rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl <;> rfl
  | stepping ho hk => rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl <;> rfl
  | ordering ho hk =>
    rcases hk with rfl | rfl <;> simp at ho <;> rcases ho with rfl | rfl | rfl | rfl <;> rfl
  | is => simp [rowOf]
  | not => rfl
  | toNumber => rfl
  | toRatio => rfl

theorem rowOf_row {op ts T} (h : rowOf op ts = some T) : Row op ts T := by
  unfold rowOf at h
  split at h <;> first
    | (injection h with h; subst h;
       first
       | exact .not | exact .toNumber | exact .toRatio | exact .productRight
       | exact .productRatio | exact .product (.inl rfl) | exact .product (.inr rfl)
       | exact .absolute (.inl rfl) | exact .absolute (.inr rfl)
       | (refine .rounding ?_ (.inl rfl); decide) | (refine .rounding ?_ (.inr rfl); decide)
       | (refine .stepping ?_ (.inl rfl); decide) | (refine .stepping ?_ (.inr rfl); decide)
       | (refine .additive ?_ (.inl rfl); decide) | (refine .additive ?_ (.inr rfl); decide)
       | (refine .ordering ?_ (.inl rfl); decide) | (refine .ordering ?_ (.inr rfl); decide)
       | exact .quotient (.inl rfl) (.inl rfl) | exact .quotient (.inl rfl) (.inr rfl)
       | exact .quotient (.inr rfl) (.inl rfl) | exact .quotient (.inr rfl) (.inr rfl))
    | (split_ifs at h with hab; subst hab; injection h with h; subst h; exact .is)
    | simp at h

theorem row_iff {op ts T} : Row op ts T ↔ rowOf op ts = some T := ⟨row_rowOf, rowOf_row⟩

theorem when_eq (b : Bool) (T : Ty) : operators.when b T = ok (if b then some T else none) := by
  cases b <;> rfl

theorem same_eq (a b : Ty) : operators.same a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

theorem unary_eq (op : Operator) (a : Ty) : operators.unary op a = ok (rowOf op [a]) := by
  cases op <;> cases a <;> simp [operators.unary, operators.is_numeric, same_eq, when_eq, rowOf]

theorem binary_eq (op : Operator) (a b : Ty) : operators.binary op a b = ok (rowOf op [a, b]) := by
  cases op <;> cases a <;> cases b <;>
    simp [operators.binary, operators.is_numeric, operators.is_ordered, operators.both_numeric,
      operators.product, same_eq, when_eq, rowOf]

/-- `row` gives the row of the table. -/
@[step]
theorem row_spec (op : Operator) (ts : Slice Ty) :
    operators.row op ts ⦃ r => r = rowOf op ts.val ⦄ := by
  unfold operators.row
  simp only
  split_ifs with h1 h2
  · have hl : ts.val.length = 1 := by scalar_tac
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    step as ⟨x, hx⟩
    have : x = a := by simpa [ha] using hx
    rw [this, unary_eq, ha]
    simp
  · have hl : ts.val.length = 2 := by scalar_tac
    obtain ⟨a, b, ha⟩ := List.length_eq_two.mp hl
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hxa : x = a := by simpa [ha] using hx
    have hyb : y = b := by simpa [ha] using hy
    rw [hxa, hyb, binary_eq, ha]
    simp
  · simp only [spec_ok]
    have hl1 : ts.val.length ≠ 1 := by scalar_tac
    have hl2 : ts.val.length ≠ 2 := by scalar_tac
    match hts : ts.val with
    | [] => cases op <;> rfl
    | [a] => simp [hts] at hl1
    | [a, b] => simp [hts] at hl2
    | a :: b :: c :: l => cases op <;> simp [rowOf]

/-- A term has one type. -/
theorem hasType_unique {T T' : Ty} (h : HasType p e T) (h' : HasType p e T') : T = T' := by
  induction hn : e.val using Nat.strong_induction_on generalizing e T T' with
  | _ n ih =>
    subst hn
    have hlist : ∀ (es : List Usize), (∀ a ∈ es, a.val < e.val) → ∀ ts ts',
        List.Forall₂ (HasType p) es ts → List.Forall₂ (HasType p) es ts' → ts = ts' := by
      intro es hes
      induction es with
      | nil => intro ts ts' h1 h2; cases h1; cases h2; rfl
      | cons a es ihe =>
        intro ts ts' h1 h2
        cases h1 with
        | cons ha hr =>
          cases h2 with
          | cons ha' hr' =>
            rw [ih _ (hes a List.mem_cons_self) ha ha' rfl,
              ihe (fun x hx => hes x (List.mem_cons_of_mem _ hx)) _ _ hr hr']
    cases h with
    | boolean ht => exact ((hasType_boolean ht).mp h').symm
    | number ht _ => exact ((hasType_number ht).mp h').2.symm
    | ratio ht _ => exact ((hasType_ratio ht).mp h').2.symm
    | parameter ht hd =>
      obtain ⟨d, hd', rfl⟩ := (hasType_parameter ht).mp h'
      rw [hd] at hd'
      injection hd' with hd'
      rw [hd']
    | primitive ht hl hf hr =>
      obtain ⟨-, ts, hf', hr'⟩ := (hasType_primitive ht).mp h'
      rw [hlist _ hl _ _ hf hf'] at hr
      have h1 := row_rowOf hr
      rw [row_rowOf hr'] at h1
      exact (Option.some.inj h1).symm
    | junction ht _ _ => exact ((hasType_junction ht).mp h').2.2.symm
    | choose ht hl hc hd hb =>
      exact ih _ (hl _ (by simp [parts])) hd ((hasType_choose ht).mp h').2.2.1 rfl
    | veto ht _ => exact ((hasType_veto ht).mp h').2.symm
    | probe ht _ _ => exact ((hasType_probe ht).mp h').2.2.symm

/-! ## What is found of a term -/

/-- What is found of a term says which type it has. -/
def FoundOk (p : Program) (e : Usize) : Option Ty → Prop
  | none => ¬ Typed p e
  | some t => HasType p e t

/-- What is found of the terms so far. -/
structure Founds (p : Program) (found : List (Option Ty)) : Prop where
  length : found.length ≤ p.terms.val.length
  ok : ∀ e : Usize, ∀ h : e.val < found.length, FoundOk p e found[e.val]

theorem FoundOk.typed {f : Option Ty} (h : FoundOk p e f) : Typed p e ↔ f ≠ none := by
  cases f with
  | none => simpa [FoundOk] using h
  | some t => simpa using ⟨t, h⟩

@[step]
theorem has_spec (f : Option Ty) (T : Ty) (h : FoundOk p e f) :
    has f T ⦃ b => b = true ↔ HasType p e T ⦄ := by
  unfold has
  cases f with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun ht => h ⟨T, ht⟩
  | some t =>
    simp only
    step as ⟨b, hb⟩
    rw [hb]
    exact ⟨fun hx => hx ▸ h, fun ht => hasType_unique h ht⟩

/-- What the parts of a term so far say. -/
def PartsOk (p : Program) (n : Nat) (ps : List Usize) : Parts → Prop
  | .Typed => ∀ a ∈ ps, a.val < n ∧ Typed p a
  | .Rejected => (∀ a ∈ ps, a.val < n) ∧ ∃ a ∈ ps, ¬ Typed p a
  | .OutOfScope => ∃ a ∈ ps, ¬ a.val < n

@[step]
theorem part_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (a : Usize) (ps : List Usize)
    (before : Parts) (h : PartsOk p found.length ps before) :
    planning.part found a before ⦃ r => PartsOk p found.length (ps ++ [a]) r ⦄ := by
  unfold planning.part
  cases before with
  | OutOfScope =>
    obtain ⟨b, hb, hn⟩ := h
    simp only [spec_ok, PartsOk]
    exact ⟨b, by simp [hb], hn⟩
  | Rejected =>
    obtain ⟨h1, b, hb, hn⟩ := h
    simp only
    split_ifs with hi
    · simp only [spec_ok, PartsOk, List.mem_append, List.mem_singleton]
      refine ⟨?_, b, Or.inl hb, hn⟩
      rintro x (hx | rfl)
      · exact h1 x hx
      · scalar_tac
    · simp only [spec_ok, PartsOk, List.mem_append, List.mem_singleton]
      exact ⟨a, Or.inr rfl, by scalar_tac⟩
  | Typed =>
    simp only [PartsOk] at h
    simp only
    split_ifs with hi
    · have hi' : a.val < found.val.length := by scalar_tac
      have hok := hf.ok a hi'
      step as ⟨f, hfe⟩
      rw [← hfe] at hok
      cases f with
      | none =>
        simp only [spec_ok, PartsOk, List.mem_append, List.mem_singleton]
        refine ⟨?_, a, Or.inr rfl, hok⟩
        rintro x (hx | rfl)
        · exact (h x hx).1
        · exact hi'
      | some t =>
        simp only [spec_ok, PartsOk, List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        · exact h x hx
        · exact ⟨hi', hok.typed.mpr (by simp)⟩
    · simp only [spec_ok, PartsOk, List.mem_append, List.mem_singleton]
      exact ⟨a, Or.inr rfl, by scalar_tac⟩

@[step]
theorem operand_parts_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (es : Slice Usize) :
    planning.operand_parts found es ⦃ r => PartsOk p found.length es.val r ⦄ := by
  unfold planning.operand_parts planning.operand_parts_loop
  apply loop.spec_decr_nat (measure := fun (q : Parts × Usize) => es.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.length ∧ PartsOk p found.length (es.val.take q.2.val) q.1)
  · rintro ⟨parts, i⟩ ⟨hi, h⟩
    unfold planning.operand_parts_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · step as ⟨a, ha⟩
      step as ⟨r, hr⟩
      step as ⟨i', hi'⟩
      rw [hi', List.take_succ_eq_append_getElem (by scalar_tac), ← ha]
      exact ⟨by scalar_tac, hr, by scalar_tac⟩
    · have : i.val = es.val.length := by scalar_tac
      simpa [this] using h
  · simp [PartsOk]

theorem append_two {α : Type} (l : List α) (a b : α) : l ++ [a, b] = l ++ [a] ++ [b] := by simp

@[step]
theorem branch_parts_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (bs : Slice Branch)
    (d : Usize) :
    planning.branch_parts found bs d ⦃ r => PartsOk p found.length
      (bs.val.flatMap (fun b => [b.condition, b.body]) ++ [d]) r ⦄ := by
  unfold planning.branch_parts
  have hloop : planning.branch_parts_loop found bs .Typed 0#usize ⦃ r => PartsOk p found.length
      (bs.val.flatMap (fun b => [b.condition, b.body])) r ⦄ := by
    unfold planning.branch_parts_loop
    apply loop.spec_decr_nat (measure := fun (q : Parts × Usize) => bs.length - q.2.val)
      (inv := fun q => q.2.val ≤ bs.length ∧ PartsOk p found.length
        ((bs.val.take q.2.val).flatMap (fun b => [b.condition, b.body])) q.1)
    · rintro ⟨parts, i⟩ ⟨hi, h⟩
      unfold planning.branch_parts_loop.body
      simp only at hi h ⊢
      split_ifs with hc
      · step as ⟨a, ha⟩
        step as ⟨r, hr⟩
        step as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        rw [hi', List.take_succ_eq_append_getElem (by scalar_tac), ← ha, List.flatMap_append,
          List.flatMap_singleton, append_two]
        exact ⟨by scalar_tac, hr', by scalar_tac⟩
      · have : i.val = bs.val.length := by scalar_tac
        simpa [this] using h
    · simp [PartsOk]
  step with hloop as ⟨r, hr⟩
  step as ⟨r', hr'⟩
  exact hr'

/-- What typing one term says of it. -/
def TypingOk (p : Program) (limits : Limits) (e : Usize) : Typing → Prop
  | .Found f => FoundOk p e f ∧ ∀ pr, ¬ Fails p limits (.Term e) pr
  | .Fails pr => ¬ Typed p e ∧ ∀ pr', Fails p limits (.Term e) pr' ↔ pr' = pr

theorem forall2_hasType {es : List Usize} (h : ∀ a ∈ es, Typed p a) :
    ∃ ts, List.Forall₂ (HasType p) es ts := by
  induction es with
  | nil => exact ⟨[], .nil⟩
  | cons a es ih =>
    obtain ⟨ts, hts⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨t, ht⟩ := h a List.mem_cons_self
    exact ⟨t :: ts, .cons ht hts⟩

theorem forall2_typed {es : List Usize} {ts : List Ty} (h : List.Forall₂ (HasType p) es ts) :
    ∀ a ∈ es, Typed p a := by
  induction h with
  | nil => simp
  | cons ht _ ih => simpa using ⟨⟨_, ht⟩, ih⟩

theorem forall2_unique {es : List Usize} {ts ts' : List Ty}
    (h : List.Forall₂ (HasType p) es ts) (h' : List.Forall₂ (HasType p) es ts') : ts = ts' := by
  induction h generalizing ts' with
  | nil => cases h'; rfl
  | cons ht _ ih =>
    cases h' with
    | cons ht' hr' => rw [hasType_unique ht ht', ih hr']

variable {limits : Limits}

/-! The failing premises, read from the term. -/

theorem fails_primitive {op es pr} (h : p.terms.val[e.val]? = some (.Primitive op es)) :
    Fails p limits (.Term e) pr ↔
      pr = .Part ∧ (∃ a ∈ es.val, ¬ a.val < e.val) ∨
      pr = .Operands ∧ (∀ a ∈ es.val, a.val < e.val) ∧ (∀ a ∈ es.val, Typed p a) ∧
        ¬ ∃ ts T, List.Forall₂ (HasType p) es.val ts ∧ Row op ts T := by
  constructor
  · intro hf
    cases hf with
    | part h' hp => rw [h] at h'; injection h' with h'; subst h'; exact .inl ⟨rfl, hp⟩
    | operands h' h1 h2 h3 =>
      rw [h] at h'
      injection h' with h'
      injection h' with e1 e2
      subst e1 e2
      exact .inr ⟨rfl, h1, h2, h3⟩
    | _ => simp_all
  · rintro (⟨rfl, hp⟩ | ⟨rfl, h1, h2, h3⟩)
    · exact .part h hp
    · exact .operands h h1 h2 h3

theorem fails_junction {β es pr} (h : p.terms.val[e.val]? = some (.Junction β es)) :
    Fails p limits (.Term e) pr ↔
      pr = .Part ∧ (∃ a ∈ es.val, ¬ a.val < e.val) ∨
      pr = .Junction ∧ (∀ a ∈ es.val, a.val < e.val) ∧ (∀ a ∈ es.val, Typed p a) ∧
        ¬ ∀ a ∈ es.val, HasType p a .Boolean := by
  constructor
  · intro hf
    cases hf with
    | part h' hp => rw [h] at h'; injection h' with h'; subst h'; exact .inl ⟨rfl, hp⟩
    | junction h' h1 h2 h3 =>
      rw [h] at h'
      injection h' with h'
      injection h' with e1 e2
      subst e1 e2
      exact .inr ⟨rfl, h1, h2, h3⟩
    | _ => simp_all
  · rintro (⟨rfl, hp⟩ | ⟨rfl, h1, h2, h3⟩)
    · exact .part h hp
    · exact .junction h h1 h2 h3

theorem fails_choose {d bs pr} (h : p.terms.val[e.val]? = some (.Choose d bs)) :
    Fails p limits (.Term e) pr ↔
      pr = .Part ∧ (∃ a ∈ parts (.Choose d bs), ¬ a.val < e.val) ∨
      pr = .Condition ∧ (∀ a ∈ parts (.Choose d bs), a.val < e.val) ∧
        (∀ a ∈ parts (.Choose d bs), Typed p a) ∧
        (¬ ∀ b ∈ bs.val, HasType p b.condition .Boolean) ∨
      pr = .Common ∧ (∀ a ∈ parts (.Choose d bs), a.val < e.val) ∧
        (∀ a ∈ parts (.Choose d bs), Typed p a) ∧
        (∀ b ∈ bs.val, HasType p b.condition .Boolean) ∧
        ¬ ∃ T, HasType p d T ∧ ∀ b ∈ bs.val, HasType p b.body T := by
  constructor
  · intro hf
    cases hf with
    | part h' hp => rw [h] at h'; injection h' with h'; subst h'; exact .inl ⟨rfl, hp⟩
    | condition h' h1 h2 h3 =>
      rw [h] at h'
      injection h' with h'
      injection h' with e1 e2
      subst e1 e2
      exact .inr (.inl ⟨rfl, h1, h2, h3⟩)
    | common h' h1 h2 h3 h4 =>
      rw [h] at h'
      injection h' with h'
      injection h' with e1 e2
      subst e1 e2
      exact .inr (.inr ⟨rfl, h1, h2, h3, h4⟩)
    | _ => simp_all
  · rintro (⟨rfl, hp⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3, h4⟩)
    · exact .part h hp
    · exact .condition h h1 h2 h3
    · exact .common h h1 h2 h3 h4

theorem fails_probe {a pr} (h : p.terms.val[e.val]? = some (.Probe a)) :
    Fails p limits (.Term e) pr ↔ pr = .Part ∧ ¬ a.val < e.val := by
  constructor
  · intro hf
    cases hf with
    | part h' hp =>
      rw [h] at h'; injection h' with h'; subst h'
      simpa [parts] using hp
    | _ => simp_all
  · rintro ⟨rfl, hp⟩
    exact .part h ⟨a, by simp [parts], hp⟩

theorem fails_number {r pr} (h : p.terms.val[e.val]? = some (.Number r)) :
    Fails p limits (.Term e) pr ↔ pr = .Literal ∧ ¬ Exact r := by
  constructor
  · intro hf
    cases hf with
    | part h' hp => rw [h] at h'; injection h' with h'; subst h'; simp [parts] at hp
    | literal h' hx =>
      rw [h] at h'
      rcases h' with h' | h'
      · injection h' with h'; injection h' with h'; subst h'; exact ⟨rfl, hx⟩
      · simp at h'
    | _ => simp_all
  · rintro ⟨rfl, hp⟩
    exact .literal (.inl h) hp

theorem fails_ratio {r pr} (h : p.terms.val[e.val]? = some (.Ratio r)) :
    Fails p limits (.Term e) pr ↔ pr = .Literal ∧ ¬ Exact r := by
  constructor
  · intro hf
    cases hf with
    | part h' hp => rw [h] at h'; injection h' with h'; subst h'; simp [parts] at hp
    | literal h' hx =>
      rw [h] at h'
      rcases h' with h' | h'
      · simp at h'
      · injection h' with h'; injection h' with h'; subst h'; exact ⟨rfl, hx⟩
    | _ => simp_all
  · rintro ⟨rfl, hp⟩
    exact .literal (.inr h) hp

theorem fails_boolean {b pr} (h : p.terms.val[e.val]? = some (.Boolean b)) :
    ¬ Fails p limits (.Term e) pr := by
  intro hf
  cases hf with
  | part h' hp => rw [h] at h'; injection h' with h'; subst h'; simp [parts] at hp
  | _ => simp_all

theorem fails_parameter {x pr} (h : p.terms.val[e.val]? = some (.Parameter x)) :
    Fails p limits (.Term e) pr ↔ pr = .Parameter ∧ ¬ x.val < p.parameters.val.length := by
  constructor
  · intro hf
    cases hf with
    | part h' hp => rw [h] at h'; injection h' with h'; subst h'; simp [parts] at hp
    | parameter h' hx =>
      rw [h] at h'; injection h' with h'; injection h' with h'; subst h'; exact ⟨rfl, hx⟩
    | _ => simp_all
  · rintro ⟨rfl, hp⟩
    exact .parameter h hp

theorem fails_veto {k m T pr} (h : p.terms.val[e.val]? = some (.Veto k m T)) :
    Fails p limits (.Term e) pr ↔ pr = .Message ∧ ¬ m.val < p.messages.val := by
  constructor
  · intro hf
    cases hf with
    | part h' hp => rw [h] at h'; injection h' with h'; subst h'; simp [parts] at hp
    | message h' hx =>
      rw [h] at h'; injection h' with h'; injection h' with _ h' _; subst h'; exact ⟨rfl, hx⟩
    | _ => simp_all
  · rintro ⟨rfl, hp⟩
    exact .message h hp

@[step]
theorem typed_spec (T : Ty) : planning.typed T ⦃ r => r = .Found (some T) ⦄ := by
  unfold planning.typed
  simp

theorem typed_when_spec (b : Bool) (T : Ty) (pr : Premise)
    (h1 : b = true → HasType p e T ∧ ∀ pr', ¬ Fails p limits (.Term e) pr')
    (h2 : b = false → ¬ Typed p e ∧ ∀ pr', Fails p limits (.Term e) pr' ↔ pr' = pr) :
    planning.typed_when b T pr ⦃ r => TypingOk p limits e r ⦄ := by
  unfold planning.typed_when
  cases b with
  | true =>
    simp only [ite_true]
    step as ⟨r, hr⟩
    rw [hr]
    exact h1 rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, spec_ok]
    exact h2 rfl

/-- The types of operands that are typed. -/
theorem operand_types_spec (found : Slice (Option Ty)) (hf : Founds p found.val)
    (es : Slice Usize) (hes : ∀ a ∈ es.val, a.val < found.val.length ∧ Typed p a) :
    planning.operand_types found es ⦃ ts => List.Forall₂ (HasType p) es.val ts.val ⦄ := by
  unfold planning.operand_types planning.operand_types_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Ty × Usize) => es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧
      List.Forall₂ (HasType p) (es.val.take q.2.val) q.1.val)
  · rintro ⟨ts, i⟩ ⟨hi, h⟩
    unfold planning.operand_types_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < es.val.length := by scalar_tac
      step as ⟨a, ha⟩
      obtain ⟨hl, hty⟩ := hes a (ha ▸ List.getElem_mem hi')
      have hok := hf.ok a hl
      step as ⟨f, hfe⟩
      rw [← hfe] at hok
      cases f with
      | none => exact absurd hty hok
      | some T =>
        unfold planning.with_type
        have hlen := h.length_eq
        rw [List.length_take] at hlen
        have : ts.length < Usize.max := by scalar_tac
        step as ⟨ts', hts'⟩
        step as ⟨i', hi''⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi'', List.take_succ_eq_append_getElem hi', hts', ← ha]
        exact List.rel_append h (.cons hok .nil)
    · have : i.val = es.val.length := by scalar_tac
      simpa [this] using h
  · simp

@[step]
theorem type_primitive_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (op : Operator)
    (es : alloc.vec.Vec Usize) (he : found.length = e.val)
    (h : p.terms.val[e.val]? = some (.Primitive op es)) :
    planning.type_primitive found op (alloc.vec.Vec.deref es) ⦃ r => TypingOk p limits e r ⦄ := by
  unfold planning.type_primitive
  step as ⟨ps, hps⟩
  rw [deref_val, he] at hps
  cases ps with
  | OutOfScope =>
    obtain ⟨a, ha, hn⟩ := hps
    simp only [spec_ok, TypingOk]
    refine ⟨?_, fun pr => ?_⟩
    · rintro ⟨T, hT⟩
      exact hn (((hasType_primitive h).mp hT).1 a ha)
    · rw [fails_primitive h]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨-, h1, -⟩)
        · rfl
        · exact absurd (h1 a ha) hn
      · rintro rfl; exact .inl ⟨rfl, a, ha, hn⟩
  | Rejected =>
    obtain ⟨h1, a, ha, hn⟩ := hps
    simp only [spec_ok, TypingOk, FoundOk]
    refine ⟨?_, fun pr hpr => ?_⟩
    · rintro ⟨T, hT⟩
      obtain ⟨-, ts, hts, -⟩ := (hasType_primitive h).mp hT
      exact hn (forall2_typed hts a ha)
    · rcases (fails_primitive h).mp hpr with ⟨rfl, b, hb, hb'⟩ | ⟨rfl, -, h2, -⟩
      · exact hb' (h1 b hb)
      · exact hn (h2 a ha)
  | Typed =>
    simp only [PartsOk] at hps
    have hscope : ∀ a ∈ es.val, a.val < e.val := fun a ha => (hps a ha).1
    have htyped : ∀ a ∈ es.val, Typed p a := fun a ha => (hps a ha).2
    have hot := operand_types_spec found hf (alloc.vec.Vec.deref es) (by
      intro a ha
      rw [deref_val] at ha
      exact ⟨by rw [show found.val.length = e.val from he]; exact hscope a ha, htyped a ha⟩)
    simp only
    step with hot as ⟨ts, hts⟩
    rw [deref_val] at hts
    unfold planning.type_row
    step as ⟨r, hr⟩
    rw [deref_val] at hr
    cases hrow : rowOf op ts.val with
    | none =>
      rw [hr, hrow]
      simp only [spec_ok, TypingOk]
      have hno : ¬ ∃ ts T, List.Forall₂ (HasType p) es.val ts ∧ Row op ts T := by
        rintro ⟨ts', T, hts', hrw⟩
        rw [forall2_unique hts' hts] at hrw
        rw [row_rowOf hrw] at hrow
        simp at hrow
      refine ⟨?_, fun pr => ?_⟩
      · rintro ⟨T, hT⟩
        exact hno ⟨_, T, ((hasType_primitive h).mp hT).2.choose_spec⟩
      · rw [fails_primitive h]
        constructor
        · rintro (⟨-, b, hb, hb'⟩ | ⟨rfl, -⟩)
          · exact absurd (hscope b hb) hb'
          · rfl
        · rintro rfl; exact .inr ⟨rfl, hscope, htyped, hno⟩
    | some T =>
      rw [hr, hrow]
      simp only
      step as ⟨r', hr'⟩
      rw [hr']
      have hrw := rowOf_row hrow
      refine ⟨(hasType_primitive h).mpr ⟨hscope, ts.val, hts, hrw⟩, fun pr hpr => ?_⟩
      rcases (fails_primitive h).mp hpr with ⟨rfl, c, hc, hc'⟩ | ⟨rfl, -, -, h3⟩
      · exact hc' (hscope c hc)
      · exact h3 ⟨ts.val, T, hts, hrw⟩

/-- A loop over indices that checks a type. -/
theorem all_have_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (es : Slice Usize)
    (hes : ∀ a ∈ es.val, a.val < found.val.length) (T : Ty) :
    planning.all_have found es T ⦃ b => b = true ↔ ∀ a ∈ es.val, HasType p a T ⦄ := by
  unfold planning.all_have planning.all_have_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧
      (q.1 = true ↔ ∀ a ∈ es.val.take q.2.val, HasType p a T))
  · rintro ⟨b, i⟩ ⟨hi, h⟩
    unfold planning.all_have_loop.body
    simp only at hi h ⊢
    split_ifs with hc hb
    · have hi' : i.val < es.val.length := by scalar_tac
      step as ⟨a, ha⟩
      have hl := hes a (ha ▸ List.getElem_mem hi')
      have hok := hf.ok a hl
      step as ⟨f, hfe⟩
      rw [← hfe] at hok
      step as ⟨b', hb'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hb', hi'', List.take_succ_eq_append_getElem hi', ← ha]
      have := h.mp hb
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro hw x (hx | rfl)
        · exact this x hx
        · exact hw
      · intro hx; exact hx a (.inr rfl)
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hb
      · intro hx; exact h.mpr (fun a ha => hx a (List.mem_of_mem_take ha))
    · have : i.val = es.val.length := by scalar_tac
      simpa [this] using h
  · simp

theorem conditions_have_spec (found : Slice (Option Ty)) (hf : Founds p found.val)
    (bs : Slice Branch) (hbs : ∀ b ∈ bs.val, b.condition.val < found.val.length) (T : Ty) :
    planning.conditions_have found bs T ⦃ r => r = true ↔
      ∀ b ∈ bs.val, HasType p b.condition T ⦄ := by
  unfold planning.conditions_have planning.conditions_have_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => bs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ bs.val.length ∧
      (q.1 = true ↔ ∀ b ∈ bs.val.take q.2.val, HasType p b.condition T))
  · rintro ⟨b, i⟩ ⟨hi, h⟩
    unfold planning.conditions_have_loop.body
    simp only at hi h ⊢
    split_ifs with hc hb
    · have hi' : i.val < bs.val.length := by scalar_tac
      step as ⟨a, ha⟩
      have hl := hbs a (ha ▸ List.getElem_mem hi')
      have hok := hf.ok a.condition hl
      step as ⟨f, hfe⟩
      rw [← hfe] at hok
      step as ⟨b', hb'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hb', hi'', List.take_succ_eq_append_getElem hi', ← ha]
      have := h.mp hb
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro hw x (hx | rfl)
        · exact this x hx
        · exact hw
      · intro hx; exact hx a (.inr rfl)
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hb
      · intro hx; exact h.mpr (fun a ha => hx a (List.mem_of_mem_take ha))
    · have : i.val = bs.val.length := by scalar_tac
      simpa [this] using h
  · simp

theorem bodies_have_spec (found : Slice (Option Ty)) (hf : Founds p found.val)
    (bs : Slice Branch) (hbs : ∀ b ∈ bs.val, b.body.val < found.val.length) (T : Ty) :
    planning.bodies_have found bs T ⦃ r => r = true ↔ ∀ b ∈ bs.val, HasType p b.body T ⦄ := by
  unfold planning.bodies_have planning.bodies_have_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => bs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ bs.val.length ∧
      (q.1 = true ↔ ∀ b ∈ bs.val.take q.2.val, HasType p b.body T))
  · rintro ⟨b, i⟩ ⟨hi, h⟩
    unfold planning.bodies_have_loop.body
    simp only at hi h ⊢
    split_ifs with hc hb
    · have hi' : i.val < bs.val.length := by scalar_tac
      step as ⟨a, ha⟩
      have hl := hbs a (ha ▸ List.getElem_mem hi')
      have hok := hf.ok a.body hl
      step as ⟨f, hfe⟩
      rw [← hfe] at hok
      step as ⟨b', hb'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hb', hi'', List.take_succ_eq_append_getElem hi', ← ha]
      have := h.mp hb
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro hw x (hx | rfl)
        · exact this x hx
        · exact hw
      · intro hx; exact hx a (.inr rfl)
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hb
      · intro hx; exact h.mpr (fun a ha => hx a (List.mem_of_mem_take ha))
    · have : i.val = bs.val.length := by scalar_tac
      simpa [this] using h
  · simp

@[step]
theorem type_junction_spec (found : Slice (Option Ty)) (hf : Founds p found.val) {β : Bool}
    (es : alloc.vec.Vec Usize) (he : found.length = e.val)
    (h : p.terms.val[e.val]? = some (.Junction β es)) :
    planning.type_junction found (alloc.vec.Vec.deref es) ⦃ r => TypingOk p limits e r ⦄ := by
  unfold planning.type_junction
  step as ⟨ps, hps⟩
  rw [deref_val, he] at hps
  cases ps with
  | OutOfScope =>
    obtain ⟨a, ha, hn⟩ := hps
    simp only [spec_ok, TypingOk]
    refine ⟨?_, fun pr => ?_⟩
    · rintro ⟨T, hT⟩
      exact hn (((hasType_junction h).mp hT).1 a ha)
    · rw [fails_junction h]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨-, h1, -⟩)
        · rfl
        · exact absurd (h1 a ha) hn
      · rintro rfl; exact .inl ⟨rfl, a, ha, hn⟩
  | Rejected =>
    obtain ⟨h1, a, ha, hn⟩ := hps
    simp only [spec_ok, TypingOk, FoundOk]
    refine ⟨?_, fun pr hpr => ?_⟩
    · rintro ⟨T, hT⟩
      exact hn ⟨_, ((hasType_junction h).mp hT).2.1 a ha⟩
    · rcases (fails_junction h).mp hpr with ⟨rfl, b, hb, hb'⟩ | ⟨rfl, -, h2, -⟩
      · exact hb' (h1 b hb)
      · exact hn (h2 a ha)
  | Typed =>
    simp only [PartsOk] at hps
    have hscope : ∀ a ∈ es.val, a.val < e.val := fun a ha => (hps a ha).1
    have htyped : ∀ a ∈ es.val, Typed p a := fun a ha => (hps a ha).2
    have hah := all_have_spec found hf (alloc.vec.Vec.deref es) (by
      intro a ha
      rw [deref_val] at ha
      rw [show found.val.length = e.val from he]; exact hscope a ha) .Boolean
    simp only
    step with hah as ⟨b, hb⟩
    rw [deref_val] at hb
    apply typed_when_spec
    · intro hbt
      refine ⟨(hasType_junction h).mpr ⟨hscope, hb.mp hbt, rfl⟩, fun pr hpr => ?_⟩
      rcases (fails_junction h).mp hpr with ⟨-, c, hc, hc'⟩ | ⟨-, -, -, h3⟩
      · exact hc' (hscope c hc)
      · exact h3 (hb.mp hbt)
    · intro hbf
      have hno : ¬ ∀ a ∈ es.val, HasType p a .Boolean := fun hx => by
        rw [hb.mpr hx] at hbf; simp at hbf
      refine ⟨?_, fun pr => ?_⟩
      · rintro ⟨T, hT⟩
        exact hno ((hasType_junction h).mp hT).2.1
      · rw [fails_junction h]
        constructor
        · rintro (⟨-, c, hc, hc'⟩ | ⟨rfl, -⟩)
          · exact absurd (hscope c hc) hc'
          · rfl
        · rintro rfl; exact .inr ⟨rfl, hscope, htyped, hno⟩

theorem mem_parts_choose {d : Usize} {bs : alloc.vec.Vec Branch} {a : Usize} :
    a ∈ parts (.Choose d bs) ↔ a = d ∨ ∃ b ∈ bs.val, a = b.condition ∨ a = b.body := by
  simp only [parts, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact or_comm

@[step]
theorem type_choose_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (d : Usize)
    (bs : alloc.vec.Vec Branch) (he : found.length = e.val)
    (h : p.terms.val[e.val]? = some (.Choose d bs)) :
    planning.type_choose found d (alloc.vec.Vec.deref bs) ⦃ r => TypingOk p limits e r ⦄ := by
  unfold planning.type_choose
  step as ⟨ps, hps⟩
  rw [deref_val, he] at hps
  have hparts : parts (.Choose d bs) =
    bs.val.flatMap (fun b => [b.condition, b.body]) ++ [d] := rfl
  rw [← hparts] at hps
  cases ps with
  | OutOfScope =>
    obtain ⟨a, ha, hn⟩ := hps
    simp only [spec_ok, TypingOk]
    refine ⟨?_, fun pr => ?_⟩
    · rintro ⟨T, hT⟩
      exact hn (((hasType_choose h).mp hT).1 a ha)
    · rw [fails_choose h]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩)
        · rfl
        · exact absurd (h1 a ha) hn
        · exact absurd (h1 a ha) hn
      · rintro rfl; exact .inl ⟨rfl, a, ha, hn⟩
  | Rejected =>
    obtain ⟨h1, a, ha, hn⟩ := hps
    simp only [spec_ok, TypingOk, FoundOk]
    refine ⟨?_, fun pr hpr => ?_⟩
    · rintro ⟨T, hT⟩
      obtain ⟨-, hc, hd, hb⟩ := (hasType_choose h).mp hT
      apply hn
      rcases mem_parts_choose.mp ha with rfl | ⟨b, hbm, rfl | rfl⟩
      · exact ⟨_, hd⟩
      · exact ⟨_, hc b hbm⟩
      · exact ⟨_, hb b hbm⟩
    · rcases (fails_choose h).mp hpr with ⟨-, b, hb, hb'⟩ | ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩
      · exact hb' (h1 b hb)
      · exact hn (h2 a ha)
      · exact hn (h2 a ha)
  | Typed =>
    simp only [PartsOk] at hps
    have hscope : ∀ a ∈ parts (.Choose d bs), a.val < e.val := fun a ha => (hps a ha).1
    have htyped : ∀ a ∈ parts (.Choose d bs), Typed p a := fun a ha => (hps a ha).2
    have hlen : found.val.length = e.val := he
    have hch := conditions_have_spec found hf (alloc.vec.Vec.deref bs) (by
      intro b hb
      rw [deref_val] at hb
      rw [hlen]
      exact hscope _ (mem_parts_choose.mpr (.inr ⟨b, hb, .inl rfl⟩))) .Boolean
    simp only
    step with hch as ⟨cs, hcs⟩
    rw [deref_val] at hcs
    split_ifs with hcb
    · have hcond := hcs.mp hcb
      unfold planning.type_bodies
      have hd : d.val < found.val.length := by
        rw [hlen]; exact hscope _ (mem_parts_choose.mpr (.inl rfl))
      have hok := hf.ok d hd
      step as ⟨f, hfe⟩
      rw [← hfe] at hok
      cases f with
      | none => exact absurd (htyped d (mem_parts_choose.mpr (.inl rfl))) hok
      | some T =>
        have hdT : HasType p d T := hok
        have hbh := bodies_have_spec found hf (alloc.vec.Vec.deref bs) (by
          intro b hb
          rw [deref_val] at hb
          rw [hlen]
          exact hscope _ (mem_parts_choose.mpr (.inr ⟨b, hb, .inr rfl⟩))) T
        simp only
        step with hbh as ⟨b, hb⟩
        rw [deref_val] at hb
        apply typed_when_spec
        · intro hbt
          refine ⟨(hasType_choose h).mpr ⟨hscope, hcond, hdT, hb.mp hbt⟩, fun pr hpr => ?_⟩
          rcases (fails_choose h).mp hpr with ⟨-, c, hc, hc'⟩ | ⟨-, -, -, h3⟩ | ⟨-, -, -, -, h3⟩
          · exact hc' (hscope c hc)
          · exact h3 hcond
          · exact h3 ⟨T, hdT, hb.mp hbt⟩
        · intro hbf
          have hno : ¬ ∃ T, HasType p d T ∧ ∀ b ∈ bs.val, HasType p b.body T := by
            rintro ⟨T', hT', hall⟩
            rw [← hasType_unique hdT hT'] at hall
            rw [hb.mpr hall] at hbf
            simp at hbf
          refine ⟨?_, fun pr => ?_⟩
          · rintro ⟨T', hT'⟩
            exact hno ⟨T', ((hasType_choose h).mp hT').2.2⟩
          · rw [fails_choose h]
            constructor
            · rintro (⟨-, c, hc, hc'⟩ | ⟨-, -, -, h3⟩ | ⟨rfl, -⟩)
              · exact absurd (hscope c hc) hc'
              · exact absurd hcond h3
              · rfl
            · rintro rfl; exact .inr (.inr ⟨rfl, hscope, htyped, hcond, hno⟩)
    · have hno : ¬ ∀ b ∈ bs.val, HasType p b.condition .Boolean := fun hx => hcb (hcs.mpr hx)
      simp only [spec_ok, TypingOk]
      refine ⟨?_, fun pr => ?_⟩
      · rintro ⟨T, hT⟩
        exact hno ((hasType_choose h).mp hT).2.1
      · rw [fails_choose h]
        constructor
        · rintro (⟨-, c, hc, hc'⟩ | ⟨rfl, -⟩ | ⟨-, -, -, h3, -⟩)
          · exact absurd (hscope c hc) hc'
          · rfl
          · exact absurd h3 hno
        · rintro rfl; exact .inr (.inl ⟨rfl, hscope, htyped, hno⟩)

@[step]
theorem type_probe_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (a : Usize)
    (he : found.length = e.val) (h : p.terms.val[e.val]? = some (.Probe a)) :
    planning.type_probe found a ⦃ r => TypingOk p limits e r ⦄ := by
  unfold planning.type_probe
  have hpt := part_spec found hf a [] .Typed (by simp [PartsOk])
  step with hpt as ⟨ps, hps⟩
  rw [he] at hps
  cases ps with
  | OutOfScope =>
    simp only [PartsOk, List.nil_append, List.mem_singleton, exists_eq_left] at hps
    simp only [spec_ok, TypingOk]
    refine ⟨?_, fun pr => ?_⟩
    · rintro ⟨T, hT⟩
      exact hps ((hasType_probe h).mp hT).1
    · rw [fails_probe h]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hps⟩⟩
  | Rejected =>
    simp only [PartsOk, List.nil_append, List.mem_singleton, forall_eq, exists_eq_left] at hps
    simp only [spec_ok, TypingOk, FoundOk]
    refine ⟨?_, fun pr hpr => ?_⟩
    · rintro ⟨T, hT⟩
      exact hps.2 ((hasType_probe h).mp hT).2.1
    · exact ((fails_probe h).mp hpr).2 hps.1
  | Typed =>
    simp only [PartsOk, List.nil_append, List.mem_singleton, forall_eq] at hps
    simp only
    step as ⟨r, hr⟩
    rw [hr]
    refine ⟨(hasType_probe h).mpr ⟨hps.1, hps.2, rfl⟩, fun pr hpr => ?_⟩
    exact ((fails_probe h).mp hpr).2 hps.1

@[step]
theorem type_term_spec (found : Slice (Option Ty)) (hf : Founds p found.val) (t : Term)
    (he : found.length = e.val) (h : p.terms.val[e.val]? = some t) :
    planning.type_term (alloc.vec.Vec.deref p.parameters) p.messages found t
      ⦃ r => TypingOk p limits e r ⦄ := by
  unfold planning.type_term
  cases t with
  | Boolean b =>
    simp only
    step as ⟨r, hr⟩
    rw [hr]
    exact ⟨.boolean h, fun pr => fails_boolean h⟩
  | Number q =>
    simp only
    step as ⟨b, hb⟩
    apply typed_when_spec
    · intro hbt
      exact ⟨.number h (hb.mp hbt), fun pr hpr => ((fails_number h).mp hpr).2 (hb.mp hbt)⟩
    · intro hbf
      have hno : ¬ Exact q := fun hx => by rw [hb.mpr hx] at hbf; simp at hbf
      refine ⟨?_, fun pr => ?_⟩
      · rintro ⟨T, hT⟩; exact hno ((hasType_number h).mp hT).1
      · rw [fails_number h]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hno⟩⟩
  | Ratio q =>
    simp only
    step as ⟨b, hb⟩
    apply typed_when_spec
    · intro hbt
      exact ⟨.ratio h (hb.mp hbt), fun pr hpr => ((fails_ratio h).mp hpr).2 (hb.mp hbt)⟩
    · intro hbf
      have hno : ¬ Exact q := fun hx => by rw [hb.mpr hx] at hbf; simp at hbf
      refine ⟨?_, fun pr => ?_⟩
      · rintro ⟨T, hT⟩; exact hno ((hasType_ratio h).mp hT).1
      · rw [fails_ratio h]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hno⟩⟩
  | Parameter x =>
    simp only [planning.type_parameter]
    split_ifs with hx
    · have hx' : x.val < p.parameters.val.length := by simpa using hx
      step as ⟨d, hd⟩
      have hd' : p.parameters.val[x.val]? = some d := by
        rw [hd, List.getElem?_eq_getElem hx']
        simp
      step as ⟨r, hr⟩
      rw [hr]
      exact ⟨.parameter h hd', fun pr hpr => ((fails_parameter h).mp hpr).2 hx'⟩
    · have hx' : ¬ x.val < p.parameters.val.length := by
        simpa using hx
      simp only [spec_ok, TypingOk]
      refine ⟨?_, fun pr => ?_⟩
      · rintro ⟨T, hT⟩
        obtain ⟨d, hd, -⟩ := (hasType_parameter h).mp hT
        exact hx' (List.getElem?_eq_some_iff.mp hd).1
      · rw [fails_parameter h]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx'⟩⟩
  | Primitive op es => exact type_primitive_spec found hf op es he h
  | Junction β es => exact type_junction_spec found hf es he h
  | Choose d bs => exact type_choose_spec found hf d bs he h
  | Veto k m T =>
    simp only
    apply typed_when_spec
    · intro hbt
      have hm : m.val < p.messages.val := by simpa using hbt
      exact ⟨.veto h hm, fun pr hpr => ((fails_veto h).mp hpr).2 hm⟩
    · intro hbf
      have hm : ¬ m.val < p.messages.val := by simpa using hbf
      refine ⟨?_, fun pr => ?_⟩
      · rintro ⟨T, hT⟩; exact hm ((hasType_veto h).mp hT).1
      · rw [fails_veto h]; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hm⟩⟩
  | Probe a => exact type_probe_spec found hf a he h

/-- Where checking the terms stands: the first `n` terms are checked. -/
structure Checking (p : Program) (limits : Limits) (n : Nat) (c : Checked) : Prop where
  length : c.found.val.length = n
  found : Founds p c.found.val
  nodup : c.rejections.val.Nodup
  room : c.rejections.val.length ≤ n
  mem : ∀ r, r ∈ c.rejections.val ↔ ∃ e : Usize, e.val < n ∧ r.site = .Term e ∧
    Fails p limits (.Term e) r.premise

theorem Founds.push {found : List (Option Ty)} (h : Founds p found) {f : Option Ty}
    (he : found.length = e.val) (hlt : e.val < p.terms.val.length) (hf : FoundOk p e f) :
    Founds p (found ++ [f]) where
  length := by simp; omega
  ok a ha := by
    rcases Nat.lt_or_ge a.val found.length with hl | hl
    · rw [List.getElem_append_left hl]; exact h.ok a hl
    · have hae : a = e := by
        simp at ha
        scalar_tac
      subst hae
      simp [he, hf]

@[step]
theorem check_term_spec (hs : Sized p) (c : Checked) (he : e.val < p.terms.val.length)
    (h : Checking p limits e.val c) :
    planning.check_term p e c ⦃ r => Checking p limits (e.val + 1) r ⦄ := by
  unfold planning.check_term
  have hsz := hs.terms
  have hlen := h.length
  step as ⟨t, ht⟩
  have ht' : p.terms.val[e.val]? = some t := by
    rw [ht, List.getElem?_eq_getElem he]
  have hspec := type_term_spec (limits := limits) (alloc.vec.Vec.deref c.found)
    (by simpa using h.found) t (by simpa using hlen) ht'
  step with hspec as ⟨r, hr⟩
  cases r with
  | Found f =>
    obtain ⟨hf, hno⟩ := hr
    have hroom : c.found.length < Usize.max := by scalar_tac
    step as ⟨v, hv⟩
    refine ⟨by simp [hv, hlen], hv ▸ h.found.push hlen he hf, h.nodup,
      Nat.le_succ_of_le h.room, fun r => ?_⟩
    rw [h.mem]
    constructor
    · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, by omega, h1, h2⟩
    · rintro ⟨a, ha, h1, h2⟩
      refine ⟨a, ?_, h1, h2⟩
      by_contra hn
      have : a = e := by scalar_tac
      exact hno _ (this ▸ h2)
  | Fails pr =>
    obtain ⟨hnt, hiff⟩ := hr
    have hroom : c.found.length < Usize.max := by scalar_tac
    have hroom2 : c.rejections.length < Usize.max := by have := h.room; scalar_tac
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    refine ⟨by simp [hv, hlen], hv ▸ h.found.push hlen he hnt, ?_, ?_, fun r => ?_⟩
    · rw [hv1, List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      rintro a ha b hb rfl
      rw [List.mem_singleton] at hb
      obtain ⟨x, hx, h1, -⟩ := (h.mem a).mp ha
      rw [hb] at h1
      injection h1 with h1
      subst h1
      exact absurd hx (by omega)
    · simp [hv1, h.room]
    · rw [hv1, List.mem_append, List.mem_singleton, h.mem]
      constructor
      · rintro (⟨a, ha, h1, h2⟩ | rfl)
        · exact ⟨a, by omega, h1, h2⟩
        · exact ⟨e, by omega, rfl, (hiff _).mpr rfl⟩
      · rintro ⟨a, ha, h1, h2⟩
        rcases Nat.lt_or_ge a.val e.val with hl | hl
        · exact .inl ⟨a, hl, h1, h2⟩
        · have hae : a = e := by scalar_tac
          subst hae
          right
          obtain ⟨site, premise⟩ := r
          simp only at h1 h2
          rw [h1, (hiff _).mp h2]

@[step]
theorem check_terms_spec (hs : Sized p) :
    planning.check_terms p ⦃ r => Checking p limits p.terms.val.length r ⦄ := by
  unfold planning.check_terms planning.check_terms_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Checked × Usize) => p.terms.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.terms.val.length ∧ Checking p limits q.2.val q.1)
  · rintro ⟨c, i⟩ ⟨hi, h⟩
    unfold planning.check_terms_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < p.terms.val.length := by scalar_tac
      have := check_term_spec hs c hi' h
      step with this as ⟨c', hc'⟩
      step as ⟨i', hi''⟩
      rw [hi'']
      exact ⟨by scalar_tac, hc', by scalar_tac⟩
    · have : i.val = p.terms.val.length := by scalar_tac
      simpa [this] using h
  · refine ⟨by scalar_tac, ?_⟩
    constructor
    · simp
    · exact ⟨by simp, by simp⟩
    · simp
    · simp
    · simp

/-- Where checking the results stands: the first `n` are checked. -/
structure CheckingOutlets (p : Program) (limits : Limits) (n : Nat) (c : Checked) : Prop where
  length : c.found.val.length = p.terms.val.length
  found : Founds p c.found.val
  nodup : c.rejections.val.Nodup
  room : c.rejections.val.length ≤ p.terms.val.length + n
  mem : ∀ r, r ∈ c.rejections.val ↔
    (∃ e : Usize, e.val < p.terms.val.length ∧ r.site = .Term e ∧
      Fails p limits (.Term e) r.premise) ∨
    ∃ i : Usize, i.val < n ∧ r.site = .Outlet i ∧ Fails p limits (.Outlet i) r.premise

theorem fails_outlet {i : Usize} {o : Outlet} {pr} (h : p.outlets.val[i.val]? = some o) :
    Fails p limits (.Outlet i) pr ↔ pr = .Declared ∧ (¬ o.body.val < p.terms.val.length ∨
      Typed p o.body ∧ ¬ HasType p o.body o.declared) := by
  constructor
  · intro hf
    cases hf with
    | declared h' hd => rw [h] at h'; injection h' with h'; subst h'; exact ⟨rfl, hd⟩
  · rintro ⟨rfl, hd⟩; exact .declared h hd

@[step]
theorem check_outlet_spec (hs : Sized p) (c : Checked) (i : Usize)
    (hi : i.val < p.outlets.val.length) (h : CheckingOutlets p limits i.val c) :
    planning.check_outlet p i c ⦃ r => CheckingOutlets p limits (i.val + 1) r ⦄ := by
  unfold planning.check_outlet
  have hsz := hs.terms
  have hsz2 := hs.outlets
  have hlen := h.length
  step as ⟨o, ho⟩
  have ho' : p.outlets.val[i.val]? = some o := by
    rw [ho, List.getElem?_eq_getElem hi]
  have hholds : planning.outlet_holds (alloc.vec.Vec.deref c.found) o ⦃ b => b = true ↔
      ¬ (¬ o.body.val < p.terms.val.length ∨
        Typed p o.body ∧ ¬ HasType p o.body o.declared) ⦄ := by
    unfold planning.outlet_holds
    simp only
    split_ifs with hb
    · have hb' : o.body.val < c.found.val.length := by simpa using hb
      have hok := h.found.ok o.body hb'
      step as ⟨f, hf⟩
      simp only [deref_val] at hf
      rw [← hf] at hok
      cases f with
      | none =>
        have : ¬ Typed p o.body := hok
        simp [this, ← hlen, hb']
      | some t =>
        simp only
        step as ⟨b, hb⟩
        rw [hb]
        have : Typed p o.body := hok.typed.mpr (by simp)
        simp [this, ← hlen, hb']
    · have hb' : ¬ o.body.val < p.terms.val.length := by rw [← hlen]; simpa using hb
      simp [hb']
  step with hholds as ⟨holds, hh⟩
  split_ifs with hc
  · simp only [spec_ok]
    refine ⟨h.length, h.found, h.nodup, by have := h.room; omega, fun r => ?_⟩
    rw [h.mem]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, by omega, h1, h2⟩
    · rintro ⟨a, ha, h1, h2⟩
      refine ⟨a, ?_, h1, h2⟩
      by_contra hn
      have : a = i := by scalar_tac
      subst this
      exact hh.mp hc ((fails_outlet ho').mp h2).2
  · have hroom2 : c.rejections.length < Usize.max := by have := h.room; scalar_tac
    have hbad := fun hx => hc (hh.mpr hx)
    rw [imp_false, not_not] at hbad
    step as ⟨v, hv⟩
    refine ⟨h.length, h.found, ?_, ?_, fun r => ?_⟩
    · rw [hv, List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      rintro a ha b hb rfl
      rw [List.mem_singleton] at hb
      rcases (h.mem a).mp ha with ⟨x, hx, h1, -⟩ | ⟨x, hx, h1, -⟩
      · rw [hb] at h1; cases h1
      · rw [hb] at h1
        injection h1 with h1
        subst h1
        exact absurd hx (by omega)
    · have := h.room
      simp [hv]; omega
    · rw [hv, List.mem_append, List.mem_singleton, h.mem]
      constructor
      · rintro ((h1 | ⟨a, ha, h1, h2⟩) | rfl)
        · exact .inl h1
        · exact .inr ⟨a, by omega, h1, h2⟩
        · exact .inr ⟨i, by omega, rfl, .declared ho' hbad⟩
      · rintro (h1 | ⟨a, ha, h1, h2⟩)
        · exact .inl (.inl h1)
        · rcases Nat.lt_or_ge a.val i.val with hl | hl
          · exact .inl (.inr ⟨a, hl, h1, h2⟩)
          · have hae : a = i := by scalar_tac
            subst hae
            right
            obtain ⟨site, premise⟩ := r
            simp only at h1 h2
            rw [h1, ((fails_outlet ho').mp h2).1]

@[step]
theorem check_outlets_spec (hs : Sized p) (c : Checked)
    (h : Checking p limits p.terms.val.length c) :
    planning.check_outlets p c ⦃ r => CheckingOutlets p limits p.outlets.val.length r ⦄ := by
  unfold planning.check_outlets planning.check_outlets_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Checked × Usize) => p.outlets.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.outlets.val.length ∧ CheckingOutlets p limits q.2.val q.1)
  · rintro ⟨c, i⟩ ⟨hi, h⟩
    unfold planning.check_outlets_loop.body
    simp only at hi h ⊢
    split_ifs with hc
    · have hi' : i.val < p.outlets.val.length := by scalar_tac
      have := check_outlet_spec hs c i hi' h
      step with this as ⟨c', hc'⟩
      step as ⟨i', hi''⟩
      rw [hi'']
      exact ⟨by scalar_tac, hc', by scalar_tac⟩
    · have : i.val = p.outlets.val.length := by scalar_tac
      simpa [this] using h
  · refine ⟨by scalar_tac, h.length, h.found, h.nodup, h.room, fun r => ?_⟩
    rw [h.mem]
    simp

theorem fails_term_scope {pr : Premise} (h : Fails p limits (.Term e) pr) :
    e.val < p.terms.val.length := by
  cases h with
  | literal h' _ => rcases h' with h' | h' <;> exact (List.getElem?_eq_some_iff.mp h').1
  | part h' _ => exact (List.getElem?_eq_some_iff.mp h').1
  | parameter h' _ => exact (List.getElem?_eq_some_iff.mp h').1
  | message h' _ => exact (List.getElem?_eq_some_iff.mp h').1
  | operands h' _ _ _ => exact (List.getElem?_eq_some_iff.mp h').1
  | junction h' _ _ _ => exact (List.getElem?_eq_some_iff.mp h').1
  | condition h' _ _ _ => exact (List.getElem?_eq_some_iff.mp h').1
  | common h' _ _ _ _ => exact (List.getElem?_eq_some_iff.mp h').1

theorem reported_steps (hs : Sized p) {r : Rejection} :
    Reported p limits r ↔
      (∃ e : Usize, e.val < p.terms.val.length ∧ r.site = .Term e ∧
        Fails p limits (.Term e) r.premise) ∨
      (∃ i : Usize, i.val < p.outlets.val.length ∧ r.site = .Outlet i ∧
        Fails p limits (.Outlet i) r.premise) ∨
      r = ⟨.Program, .Steps⟩ ∧ ¬ bound p ≤ limits.steps.val := by
  obtain ⟨site, premise⟩ := r
  simp only [Reported, ite_eq_left hs, Rejection.mk.injEq]
  constructor
  · intro hf
    cases site with
    | Term e => exact .inl ⟨e, fails_term_scope hf, rfl, hf⟩
    | Outlet i =>
      right; left
      refine ⟨i, ?_, rfl, hf⟩
      cases hf with
      | declared h' h => exact (List.getElem?_eq_some_iff.mp h').1
    | Program =>
      cases hf with
      | steps h => exact .inr (.inr ⟨⟨rfl, rfl⟩, h⟩)
  · rintro (⟨e, -, rfl, h⟩ | ⟨i, -, rfl, h⟩ | ⟨⟨rfl, rfl⟩, h⟩)
    · exact h
    · exact h
    · exact .steps h

@[step]
theorem is_term_sized_spec (t : Term) :
    planning.is_term_sized t ⦃ b => b = true ↔ width t ≤ 1048576 ⦄ := by
  unfold planning.is_term_sized planning.SIZE
  cases t with
  | Primitive op es =>
    simp only [spec_ok, decide_eq_true_eq, width]
    constructor <;> intro h <;> scalar_tac
  | Choose d bs =>
    simp only [spec_ok, decide_eq_true_eq, width]
    constructor <;> intro h <;> scalar_tac
  | _ => simp [width]

@[step]
theorem are_terms_sized_spec (ts : Slice Term) :
    planning.are_terms_sized ts ⦃ b => b = true ↔ ∀ t ∈ ts.val, width t ≤ 1048576 ⦄ := by
  unfold planning.are_terms_sized planning.are_terms_sized_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => ts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ts.val.length ∧
      (q.1 = true ↔ ∀ t ∈ ts.val.take q.2.val, width t ≤ 1048576))
  · rintro ⟨b, i⟩ ⟨hi, h⟩
    unfold planning.are_terms_sized_loop.body
    simp only at hi h ⊢
    have hsub : ∀ {n}, (∀ t ∈ ts.val, width t ≤ 1048576) →
        ∀ t ∈ ts.val.take n, width t ≤ 1048576 :=
      fun hx t ht => hx t (List.mem_of_mem_take ht)
    split_ifs with hc hb
    · have hi' : i.val < ts.val.length := by scalar_tac
      step as ⟨t, ht⟩
      step as ⟨b', hb'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hb', hi'', List.take_succ_eq_append_getElem hi', ← ht]
      have := h.mp hb
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro hw x (hx | rfl)
        · exact this x hx
        · exact hw
      · intro hx; exact hx t (.inr rfl)
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hb
      · intro hx; exact h.mpr (hsub hx)
    · have : i.val = ts.val.length := by scalar_tac
      simpa [this] using h
  · simp

@[step]
theorem is_sized_spec : planning.is_sized p ⦃ b => b = true ↔ Sized p ⦄ := by
  unfold planning.is_sized planning.SIZE
  step*
  · constructor
    · intro h
      exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by simp_all⟩
    · intro h; have := h.widths; simp_all
  · simp only [Bool.false_eq_true, false_iff]
    intro h; have := h.outlets; scalar_tac
  · simp only [Bool.false_eq_true, false_iff]
    intro h; have := h.parameters; scalar_tac
  · simp only [Bool.false_eq_true, false_iff]
    intro h; have := h.terms; scalar_tac

@[step]
theorem rejections_spec (hs : Sized p) :
    planning.rejections p (alloc.vec.Vec.len p.terms) limits ⦃ rs => rs.val.Nodup ∧
      ∀ r, r ∈ rs.val ↔ Reported p limits r ⦄ := by
  unfold planning.rejections
  have hsz := hs.terms
  have hsz2 := hs.outlets
  have h1 := check_terms_spec (limits := limits) hs
  step with h1 as ⟨c, hc⟩
  have h2 := check_outlets_spec hs c hc
  step with h2 as ⟨c', hc'⟩
  split_ifs with hb
  · have hroom : c'.rejections.length < Usize.max := by have := hc'.room; scalar_tac
    step as ⟨v, hv⟩
    refine ⟨?_, fun r => ?_⟩
    · rw [hv, List.nodup_append]
      refine ⟨hc'.nodup, by simp, ?_⟩
      rintro a ha b hb' rfl
      rw [List.mem_singleton] at hb'
      rcases (hc'.mem a).mp ha with ⟨x, hx, h1, -⟩ | ⟨x, hx, h1, -⟩ <;>
      · rw [hb'] at h1; cases h1
    · rw [reported_steps hs, hv, List.mem_append, List.mem_singleton, hc'.mem, or_assoc]
      have : ¬ bound p ≤ limits.steps.val := by unfold bound; scalar_tac
      simp [this]
  · simp only [spec_ok]
    refine ⟨hc'.nodup, fun r => ?_⟩
    rw [reported_steps hs, hc'.mem]
    have : bound p ≤ limits.steps.val := by unfold bound; scalar_tac
    simp [this]

theorem typed_of_parts {t : Term} (h : p.terms.val[e.val]? = some t)
    (hp : ∀ a ∈ parts t, Typed p a) (hno : ∀ pr, ¬ Fails p limits (.Term e) pr) :
    Typed p e := by
  have hs : ∀ a ∈ parts t, a.val < e.val := by
    by_contra hx
    push Not at hx
    obtain ⟨a, ha, hn⟩ := hx
    exact hno _ (.part h ⟨a, ha, by omega⟩)
  cases t with
  | Boolean b => exact ⟨_, .boolean h⟩
  | Number q =>
    by_cases hq : Exact q
    · exact ⟨_, .number h hq⟩
    · exact absurd (.literal (.inl h) hq) (hno _)
  | Ratio q =>
    by_cases hq : Exact q
    · exact ⟨_, .ratio h hq⟩
    · exact absurd (.literal (.inr h) hq) (hno _)
  | Parameter x =>
    by_cases hx : x.val < p.parameters.val.length
    · exact ⟨_, .parameter h (List.getElem?_eq_getElem hx)⟩
    · exact absurd (.parameter h hx) (hno _)
  | Primitive op es =>
    by_cases hx : ∃ ts T, List.Forall₂ (HasType p) es.val ts ∧ Row op ts T
    · obtain ⟨ts, T, hf, hr⟩ := hx
      exact ⟨T, .primitive h hs hf hr⟩
    · exact absurd (.operands h hs hp hx) (hno _)
  | Junction β es =>
    by_cases hx : ∀ a ∈ es.val, HasType p a .Boolean
    · exact ⟨_, .junction h hs hx⟩
    · exact absurd (.junction h hs hp hx) (hno _)
  | Choose d bs =>
    by_cases hc : ∀ b ∈ bs.val, HasType p b.condition .Boolean
    · by_cases hx : ∃ T, HasType p d T ∧ ∀ b ∈ bs.val, HasType p b.body T
      · obtain ⟨T, hd, hb⟩ := hx
        exact ⟨T, .choose h hs hc hd hb⟩
      · exact absurd (.common h hs hp hc hx) (hno _)
    · exact absurd (.condition h hs hp hc) (hno _)
  | Veto k m T =>
    by_cases hm : m.val < p.messages.val
    · exact ⟨T, .veto h hm⟩
    · exact absurd (.message h hm) (hno _)
  | Probe a =>
    obtain ⟨T, hT⟩ := hp a (by simp [parts])
    exact ⟨_, .probe h (hs a (by simp [parts])) hT⟩

theorem hasType_scope {T : Ty} (h : HasType p e T) : e.val < p.terms.val.length := by
  cases h with
  | boolean h => exact (List.getElem?_eq_some_iff.mp h).1
  | number h _ => exact (List.getElem?_eq_some_iff.mp h).1
  | ratio h _ => exact (List.getElem?_eq_some_iff.mp h).1
  | parameter h _ => exact (List.getElem?_eq_some_iff.mp h).1
  | primitive h _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  | junction h _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  | choose h _ _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  | veto h _ => exact (List.getElem?_eq_some_iff.mp h).1
  | probe h _ _ => exact (List.getElem?_eq_some_iff.mp h).1

theorem parts_scope {t : Term} {T : Ty} (h : p.terms.val[e.val]? = some t) (hT : HasType p e T) :
    ∀ a ∈ parts t, a.val < e.val := by
  cases t with
  | Primitive op es => exact ((hasType_primitive h).mp hT).1
  | Junction β es => exact ((hasType_junction h).mp hT).1
  | Choose d bs => exact ((hasType_choose h).mp hT).1
  | Probe a => simpa [parts] using ((hasType_probe h).mp hT).1
  | _ => simp [parts]

theorem no_fails {pr : Premise} (h : Typed p e) : ¬ Fails p limits (.Term e) pr := by
  obtain ⟨T, hT⟩ := h
  intro hf
  have ht := List.getElem?_eq_getElem (fails_term_scope hf)
  generalize p.terms.val[e.val]'(fails_term_scope hf) = t at ht
  have hscope := parts_scope ht hT
  cases t with
  | Boolean b => exact fails_boolean ht hf
  | Number q => exact ((fails_number ht).mp hf).2 ((hasType_number ht).mp hT).1
  | Ratio q => exact ((fails_ratio ht).mp hf).2 ((hasType_ratio ht).mp hT).1
  | Parameter x =>
    obtain ⟨d, hd, -⟩ := (hasType_parameter ht).mp hT
    exact ((fails_parameter ht).mp hf).2 (List.getElem?_eq_some_iff.mp hd).1
  | Primitive op es =>
    obtain ⟨-, ts, hts⟩ := (hasType_primitive ht).mp hT
    rcases (fails_primitive ht).mp hf with ⟨-, a, ha, hn⟩ | ⟨-, -, -, h3⟩
    · exact hn (hscope a ha)
    · exact h3 ⟨ts, T, hts⟩
  | Junction β es =>
    rcases (fails_junction ht).mp hf with ⟨-, a, ha, hn⟩ | ⟨-, -, -, h3⟩
    · exact hn (hscope a ha)
    · exact h3 ((hasType_junction ht).mp hT).2.1
  | Choose d bs =>
    obtain ⟨-, hc, hd, hb⟩ := (hasType_choose ht).mp hT
    rcases (fails_choose ht).mp hf with ⟨-, a, ha, hn⟩ | ⟨-, -, -, h3⟩ | ⟨-, -, -, -, h3⟩
    · exact hn (hscope a ha)
    · exact h3 hc
    · exact h3 ⟨T, hd, hb⟩
  | Veto k m T' => exact ((fails_veto ht).mp hf).2 ((hasType_veto ht).mp hT).1
  | Probe a => exact ((fails_probe ht).mp hf).2 ((hasType_probe ht).mp hT).1

/-- Nothing is reported of exactly the accepted programs. -/
theorem accepts_iff : Accepts p limits ↔ ∀ r, ¬ Reported p limits r := by
  constructor
  · intro h r
    rw [reported_steps h.size]
    rintro (⟨e, he, -, hf⟩ | ⟨i, hi, -, hf⟩ | ⟨-, hn⟩)
    · exact no_fails (h.terms e he) hf
    · obtain ⟨-, hd⟩ := (fails_outlet (List.getElem?_eq_getElem hi)).mp hf
      have hT := h.outlets _ (List.getElem_mem hi)
      rcases hd with hd | ⟨-, hd⟩
      · exact hd (hasType_scope hT)
      · exact hd hT
    · exact hn h.steps
  · intro h
    have hs : Sized p := by
      by_contra hs
      apply h ⟨.Program, .Size⟩
      simp [Reported, hs]
    have hf : ∀ site pr, ¬ Fails p limits site pr := by
      intro site pr hf
      apply h ⟨site, pr⟩
      simpa [Reported, hs] using hf
    have hterms : ∀ n, ∀ e : Usize, e.val = n → e.val < p.terms.val.length → Typed p e := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro e hen he
        have ht := List.getElem?_eq_getElem he
        refine typed_of_parts (limits := limits) ht (fun a ha => ?_) (hf _)
        have hlt : a.val < e.val := by
          by_contra hn
          exact hf _ _ (.part ht ⟨a, ha, hn⟩)
        exact ih a.val (hen ▸ hlt) a rfl (by omega)
    refine ⟨hs, fun e he => hterms _ e rfl he, fun o ho => ?_, ?_⟩
    · obtain ⟨i, hi, hio⟩ := List.getElem_of_mem ho
      obtain ⟨u, rfl⟩ := exists_index p.outlets hi
      by_contra hn
      apply hf (.Outlet u) .Declared
      rw [fails_outlet (List.getElem?_eq_getElem hi), hio]
      refine ⟨rfl, ?_⟩
      by_cases hb : o.body.val < p.terms.val.length
      · exact .inr ⟨hterms _ o.body rfl hb, hn⟩
      · exact .inl hb
    · by_contra hn
      exact hf _ _ (.steps hn)

/-- `PlanLaw` holds. -/
theorem plan_law : PlanLaw := by
  intro p limits
  have hspec : planning.plan p limits ⦃ r =>
      (Accepts p limits ∧ ∃ plan, r = .Accepted plan ∧
        plan.program = p ∧ plan.limits = limits ∧ plan.bound.val = bound p) ∨
      (¬ Accepts p limits ∧ ∃ rs, r = .Rejected rs ∧ rs.val.Nodup ∧
        ∀ r, r ∈ rs.val ↔ Reported p limits r) ⦄ := by
    unfold planning.plan
    step as ⟨b, hb⟩
    have hrej : (if b = true then planning.rejections p (alloc.vec.Vec.len p.terms) limits
        else planning.too_large) ⦃ rs => rs.val.Nodup ∧
          ∀ r, r ∈ rs.val ↔ Reported p limits r ⦄ := by
      split_ifs with hc
      · exact rejections_spec (hb.mp hc)
      · have hn : ¬ Sized p := fun hs => hc (hb.mpr hs)
        unfold planning.too_large planning.with_rejection
        step as ⟨v, hv⟩
        simp [hv, Reported, hn]
    step with hrej as ⟨rs, hnd, hmem⟩
    step as ⟨b1, hb1⟩
    split_ifs with hc
    · simp only [spec_ok]
      left
      refine ⟨accepts_iff.mpr fun r hr => ?_, _, rfl, rfl, rfl, by simp [bound]⟩
      have := (hmem r).mpr hr
      simp_all
    · simp only [spec_ok]
      right
      refine ⟨fun ha => ?_, _, rfl, hnd, hmem⟩
      apply hc
      rw [hb1]
      have : rs.val = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        exact fun r hr => accepts_iff.mp ha r ((hmem r).mp hr)
      simp [this]
  obtain ⟨r, hr, ⟨ha, plan, rfl, h⟩ | ⟨ha, rs, rfl, h⟩⟩ := spec_imp_exists hspec
  · exact .inl ⟨ha, plan, hr, h⟩
  · exact .inr ⟨ha, rs, hr, h⟩

end Lemma.Proofs

/-! ## Intake -/

namespace Lemma.Proofs

open programs planning Rules

/-- Where checking the request stands: the first `n` parameters are checked. -/
structure CheckingShapes (p : Program) (request : Request) (n : Nat) (fs : List Fault) :
    Prop where
  nodup : fs.Nodup
  room : fs.length ≤ n
  mem : ∀ f, f ∈ fs ↔ ∃ x : Usize, x.val < n ∧ f = .Shape x ∧ Faulty p request (.Shape x)

@[step]
theorem has_shape_spec (g : Given) (T : Ty) :
    planning.has_shape g T ⦃ b => b = true ↔ Shape g T ⦄ := by
  unfold planning.has_shape
  cases g with
  | Boolean b =>
    simp only
    step as ⟨r, hr⟩
    rw [hr]
    exact ⟨fun h => h ▸ .boolean, fun h => by cases h; rfl⟩
  | Number q =>
    simp only
    step as ⟨r, hr⟩
    split_ifs with h
    · step as ⟨x, hx⟩
      rw [hx, hr.mp h]
      exact ⟨.number, fun h => by cases h; assumption⟩
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro hs
      cases hs
      exact h (hr.mpr rfl)
  | Ratio q =>
    simp only
    step as ⟨r, hr⟩
    split_ifs with h
    · step as ⟨x, hx⟩
      rw [hx, hr.mp h]
      exact ⟨.ratio, fun h => by cases h; assumption⟩
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro hs
      cases hs
      exact h (hr.mpr rfl)

theorem check_given_spec (p : Program) (request : Request) (x : Usize)
    (fs : alloc.vec.Vec Fault) (hx : x.val < p.parameters.val.length)
    (hlen : request.values.val.length = p.parameters.val.length)
    (h : CheckingShapes p request x.val fs.val) :
    planning.check_given (alloc.vec.Vec.deref p.parameters) request x fs ⦃ r =>
      CheckingShapes p request (x.val + 1) r.val ⦄ := by
  unfold planning.check_given
  have hroom := h.room
  have hcap := p.parameters.property
  have hg : request.values.val[x.val]? = some (request.values.val[x.val]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hd : p.parameters.val[x.val]? = some (p.parameters.val[x.val]) :=
    List.getElem?_eq_getElem hx
  have skip : ¬ Faulty p request (.Shape x) → CheckingShapes p request (x.val + 1) fs.val := by
    intro hn
    refine ⟨h.nodup, by omega, fun f => ?_⟩
    rw [h.mem]
    constructor
    · rintro ⟨y, hy, h1, h2⟩; exact ⟨y, by omega, h1, h2⟩
    · rintro ⟨y, hy, h1, h2⟩
      refine ⟨y, ?_, h1, h2⟩
      by_contra hc
      have : y = x := by scalar_tac
      exact hn (this ▸ h2)
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    apply skip
    intro hf
    cases hf with
    | shape _ _ h3 _ =>
      rw [hg, ← ho] at h3
      simp at h3
  | some g =>
    simp only
    have hx2 : x.val < (alloc.vec.Vec.deref p.parameters).length := by simpa using hx
    step with Slice.index_usize_spec as ⟨d, hde⟩
    step with has_shape_spec as ⟨b, hb⟩
    simp only [deref_val] at hde
    split_ifs with hc
    · simp only [spec_ok]
      apply skip
      intro hf
      cases hf with
      | shape _ h2 h3 h4 =>
        rw [hg, ← ho] at h3
        rw [hd, ← hde] at h2
        simp only [Option.some.injEq] at h2 h3
        subst h2 h3
        exact h4 (hb.mp hc)
    · have hbad : Faulty p request (.Shape x) :=
        .shape hlen (hde ▸ hd) (ho ▸ hg) (fun hs => hc (hb.mpr hs))
      unfold planning.with_fault
      have : fs.length < Usize.max := by scalar_tac
      step as ⟨v, hv⟩
      refine ⟨?_, by simp [hv]; omega, fun f => ?_⟩
      · rw [hv, List.nodup_append]
        refine ⟨h.nodup, by simp, ?_⟩
        rintro a ha b hb rfl
        rw [List.mem_singleton] at hb
        obtain ⟨y, hy, h1, -⟩ := (h.mem a).mp ha
        rw [hb] at h1
        injection h1 with h1
        subst h1
        exact absurd hy (by omega)
      · rw [hv, List.mem_append, List.mem_singleton, h.mem]
        constructor
        · rintro (⟨y, hy, h1, h2⟩ | rfl)
          · exact ⟨y, by omega, h1, h2⟩
          · exact ⟨x, by omega, rfl, hbad⟩
        · rintro ⟨y, hy, rfl, h2⟩
          rcases Nat.lt_or_ge y.val x.val with hl | hl
          · exact .inl ⟨y, hl, rfl, h2⟩
          · have : y = x := by scalar_tac
            exact .inr (this ▸ rfl)

theorem check_shapes_spec (p : Program) (request : Request)
    (hlen : request.values.val.length = p.parameters.val.length) :
    planning.check_shapes (alloc.vec.Vec.deref p.parameters) request ⦃ r =>
      CheckingShapes p request p.parameters.val.length r.val ⦄ := by
  unfold planning.check_shapes planning.check_shapes_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Fault × Usize) => p.parameters.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.parameters.val.length ∧
      CheckingShapes p request q.2.val q.1.val)
  · rintro ⟨fs, x⟩ ⟨hx, h⟩
    unfold planning.check_shapes_loop.body
    simp only at hx h ⊢
    split_ifs with hc
    · have hx' : x.val < p.parameters.val.length := by simpa using hc
      have := check_given_spec p request x fs hx' hlen h
      step with this as ⟨fs', hfs⟩
      step as ⟨x', hx''⟩
      rw [hx'']
      exact ⟨by scalar_tac, hfs, by scalar_tac⟩
    · have hx' : ¬ x.val < p.parameters.val.length := by simpa using hc
      have : x.val = p.parameters.val.length := by omega
      simpa [this] using h
  · exact ⟨by scalar_tac, by simp, by simp, by simp⟩

theorem faulty_shape_index {p : Program} {request : Request} {x : Usize}
    (h : Faulty p request (.Shape x)) : x.val < p.parameters.val.length := by
  cases h with
  | shape _ h2 _ _ => exact (List.getElem?_eq_some_iff.mp h2).1

theorem accepted_iff {p : Program} {request : Request} :
    Accepted p request ↔ ∀ f, ¬ Faulty p request f := by
  constructor
  · intro h f hf
    cases hf with
    | parameters hn => exact hn h.length
    | shape _ h2 h3 h4 => exact h4 (h.shape _ _ _ h2 h3)
  · intro h
    have hlen : request.values.val.length = p.parameters.val.length := by
      by_contra hn
      exact h _ (.parameters hn)
    refine ⟨hlen, fun x d g hd hg => ?_⟩
    obtain ⟨u, rfl⟩ := exists_index p.parameters (List.getElem?_eq_some_iff.mp hd).1
    by_contra hn
    exact h _ (.shape hlen hd hg hn)

/-- `IntakeLaw` holds. -/
theorem intake_law : IntakeLaw := by
  intro plan request
  have hspec : planning.intake plan request ⦃ r =>
      (Accepted plan.program request ∧ r = .Accepted) ∨
      (¬ Accepted plan.program request ∧ ∃ fs, r = .Rejected fs ∧
        fs.val.Nodup ∧ ∀ f, f ∈ fs.val ↔ Faulty plan.program request f) ⦄ := by
    unfold planning.intake
    have hfaults : (if alloc.vec.Vec.len request.values =
          alloc.vec.Vec.len plan.program.parameters then
        planning.check_shapes (alloc.vec.Vec.deref plan.program.parameters) request
      else planning.with_fault (alloc.vec.Vec.new Fault) .Parameters) ⦃ fs =>
        fs.val.Nodup ∧ ∀ f, f ∈ fs.val ↔ Faulty plan.program request f ⦄ := by
      split_ifs with hc
      · have hlen : request.values.val.length = plan.program.parameters.val.length := by
          scalar_tac
        have := check_shapes_spec plan.program request hlen
        step with this as ⟨fs, hfs⟩
        refine ⟨hfs.nodup, fun f => ?_⟩
        rw [hfs.mem]
        constructor
        · rintro ⟨x, -, rfl, h⟩; exact h
        · intro h
          cases f with
          | Parameters => cases h with | parameters hn => exact absurd hlen hn
          | Shape x => exact ⟨x, faulty_shape_index h, rfl, h⟩
      · have hlen : request.values.val.length ≠ plan.program.parameters.val.length := by
          scalar_tac
        unfold planning.with_fault
        step as ⟨v, hv⟩
        refine ⟨by simp [hv], fun f => ?_⟩
        simp only [hv, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | rfl)
          · simp at h
          · exact .parameters hlen
        · intro h
          right
          cases h with
          | parameters _ => rfl
          | shape h _ _ _ => exact absurd h hlen
    step with hfaults as ⟨fs, hnd, hmem⟩
    step as ⟨b, hb⟩
    split_ifs with hc
    · simp only [spec_ok]
      left
      refine ⟨accepted_iff.mpr fun f hf => ?_, trivial⟩
      have := (hmem f).mpr hf
      simp_all
    · simp only [spec_ok]
      right
      refine ⟨fun ha => ?_, _, rfl, hnd, hmem⟩
      apply hc
      rw [hb]
      have : fs.val = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        exact fun f hf => accepted_iff.mp ha f ((hmem f).mp hf)
      simp [this]
  obtain ⟨r, hr, ⟨ha, rfl⟩ | ⟨ha, fs, rfl, h⟩⟩ := spec_imp_exists hspec
  · exact .inl ⟨ha, hr⟩
  · exact .inr ⟨ha, fs, hr, h⟩

end Lemma.Proofs
