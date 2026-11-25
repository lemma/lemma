import Proofs.Bounding
import Proofs.Checking
import Proofs.Frames

/-! The passes of the bound (`core/src/planning/passes.rs`, `CORE.md` 6.6): the functions give what the rules
of the passes say. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program evaluation.request planning planning.rejections planning.layout Specification

/-! ## Numbers of terms and scopes -/

/-- Numbers, each none when it is too large. -/
structure Numbers (n : Nat) (all : List (Option Usize)) (f : Nat → Nat) : Prop where
  length : all.length = n
  at' : ∀ (i : Nat) (a : Option Usize), all[i]? = some a → Saturates a (f i)

theorem Numbers.congr {n : Nat} {all : List (Option Usize)} {f g : Nat → Nat}
    (h : Numbers n all f) (hfg : ∀ i < n, f i = g i) : Numbers n all g :=
  ⟨h.length, fun i a hi => hfg i (h.length ▸ (List.getElem?_eq_some_iff.mp hi).1) ▸ h.at' i a hi⟩

theorem number_at {n : Nat} {all : Slice (Option Usize)} {f : Nat → Nat} (h : Numbers n all.val f)
    {i : Usize} (hi : i.val < n) : Slice.index_usize all i ⦃ r => Saturates r (f i.val) ⦄ := by
  have hl : i.val < all.length := by have := h.length; simp only [Slice.length]; omega
  step as ⟨r, hr⟩
  exact h.at' i.val r (by rw [hr]; exact List.getElem?_eq_getElem _)

theorem vec_number_at {n : Nat} {all : alloc.vec.Vec (Option Usize)} {f : Nat → Nat}
    (h : Numbers n all.val f) {i : Usize} (hi : i.val < n) :
    alloc.vec.Vec.index_usize all i ⦃ r => Saturates r (f i.val) ⦄ := by
  have hl : i.val < all.length := by have := h.length; simp only [alloc.vec.Vec.length]; omega
  step as ⟨r, hr⟩
  exact h.at' i.val r (by rw [hr]; exact List.getElem?_eq_getElem _)

theorem lesser_spec (a b : Option Usize) {m n : Nat} (ha : Saturates a m) (hb : Saturates b n) :
    planning.passes.least a b ⦃ r => Saturates r (min m n) ⦄ := by
  unfold planning.passes.least
  cases a with
  | none =>
    cases b with
    | none => simp only [spec_ok, Saturates] at *; omega
    | some b =>
      have := b.hBounds
      simp only [spec_ok, Saturates] at *
      scalar_tac
  | some a =>
    simp only [planning.passes.least_of]
    cases b with
    | none => simp only [spec_ok, Saturates] at *; scalar_tac
    | some b =>
      step as ⟨i, hi⟩
      simp only [Saturates] at *
      rw [hi, core.cmp.impls.OrdUsize.min_val]
      omega

theorem multiplied_spec (a b : Option Usize) {m n : Nat} (ha : Saturates a m) (hb : Saturates b n) :
    planning.passes.product a b ⦃ r => Saturates r (m * n) ⦄ := by
  unfold planning.passes.product
  cases b with
  | some b =>
    simp only [Saturates] at hb
    subst hb
    exact times_spec a b ha
  | none =>
    simp only [planning.passes.beyond]
    cases a with
    | none =>
      simp only [spec_ok, Saturates] at *
      have hn : 0 < n := by omega
      have := Nat.le_mul_of_pos_right m hn
      omega
    | some a =>
      simp only [planning.passes.zero, Saturates] at *
      split_ifs with h
      · have : m = 0 := by scalar_tac
        simp [this]
      · simp only [spec_ok]
        have hm : 0 < m := by scalar_tac
        have := Nat.le_mul_of_pos_left n hm
        omega

theorem with_number_spec {k : Nat} {all : alloc.vec.Vec (Option Usize)} {f : Nat → Nat}
    (h : Numbers k all.val f) (hk : k < Usize.max) {more : Option Usize}
    (hm : Saturates more (f k)) :
    math.vectors.pushed all more ⦃ r => Numbers (k + 1) r.val f ⦄ := by
  unfold math.vectors.pushed
  have hl : all.length < Usize.max := by have := h.length; simp only [alloc.vec.Vec.length]; omega
  step as ⟨r, hr⟩
  rw [hr]
  refine ⟨by simp [h.length], fun i a hi => ?_⟩
  rcases Nat.lt_or_ge i all.val.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    exact h.at' i a hi
  · have hb := (List.getElem?_eq_some_iff.mp hi).1
    have : i = k := by simp [h.length] at hb hge; omega
    subst this
    rw [List.getElem?_append_right hge, h.length] at hi
    obtain rfl : more = a := by simpa using hi
    exact hm

/-- A loop that has a number for every index. -/
theorem numbers_loop_spec (n : Usize) (f : Usize → Result (Option Usize)) {g : Nat → Nat}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ r => Saturates r (g i.val) ⦄)
    (body : alloc.vec.Vec (Option Usize) → Usize →
      Result (ControlFlow (alloc.vec.Vec (Option Usize) × Usize) (alloc.vec.Vec (Option Usize))))
    (hbody : ∀ all i, body all i =
      if i < n then do
        let o ← f i
        let all1 ← math.vectors.pushed all o
        let i1 ← i + 1#usize
        ok (cont (all1, i1))
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i)
      (alloc.vec.Vec.new (Option Usize), 0#usize) ⦃ r => Numbers n.val r.val g ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ Numbers q.2.val q.1.val g)
  · rintro ⟨all, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
    split_ifs with hc
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf i hi'
      step with hfi as ⟨o, ho⟩
      have hw := with_number_spec h (by scalar_tac) ho
      step with hw as ⟨all', hall'⟩
      step as ⟨i', hi''⟩
      exact ⟨by scalar_tac, by rw [hi'']; exact hall', by scalar_tac⟩
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simp, by simp⟩

/-- A loop that adds a number for every index. -/
theorem sum_loop_spec (n : Usize) (f : Usize → Result (Option Usize)) {g : Nat → Nat}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ r => Saturates r (g i.val) ⦄)
    (body : Option Usize → Usize → Result (ControlFlow (Option Usize × Usize) (Option Usize)))
    (hbody : ∀ all i, body all i =
      if i < n then do
        let o ← f i
        let all1 ← planning.passes.plus all o
        let i1 ← i + 1#usize
        ok (cont (all1, i1))
      else ok (done all)) {a : Option Usize} {m : Nat} (ha : Saturates a m) :
    loop (fun x => match x with | (all, i) => body all i) (a, 0#usize)
      ⦃ r => Saturates r (m + ((List.range n.val).map g).sum) ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ Saturates q.1 (m + ((List.range q.2.val).map g).sum))
  · rintro ⟨all, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
    split_ifs with hc
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf i hi'
      step with hfi as ⟨o, ho⟩
      step as ⟨all', hall'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.range_succ, List.map_append, List.sum_append, ← Nat.add_assoc]
      simpa using hall'
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simpa using ha⟩

theorem sum_range {α : Type} (l : List α) (f : α → Nat) (g : Nat → Nat)
    (h : ∀ (i : Nat) a, l[i]? = some a → g i = f a) :
    ((List.range l.length).map g).sum = (l.map f).sum := by
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  rcases Nat.lt_or_ge i l.length with hi | hi
  · simp only [List.getElem?_range hi, Option.map_some, List.getElem?_eq_getElem hi]
    rw [h i _ (List.getElem?_eq_getElem hi)]
  · simp [hi]

/-! ## Before the passes -/

variable {p : Program}

/-- The numbers of the terms of a program. -/
abbrev TermNumbers (p : Program) (all : List (Option Usize)) (f : Nat → Nat) : Prop :=
  Numbers p.terms.val.length all f

/-- The numbers of the scopes of a program. -/
abbrev ScopeNumbers (p : Program) (all : List (Option Usize)) (f : Nat → Nat) : Prop :=
  Numbers p.scopes.val.length all f

theorem ofTerm_eq {f : Node → Scope → Nat} {e : Nat} {node : Node} {scope : Scope}
    (hn : p.terms.val[e]? = some node) (hs : p.scopes.val[node.scope.val]? = some scope) :
    ofTerm p f e = f node scope := by
  simp [ofTerm, hn, hs]

theorem instance_count_spec (T : Ty) : ir.types.instance_count T ⦃ r => r.val = instanceCount T ⦄ := by
  unfold ir.types.instance_count ir.types.is_instance_base ir.types.element_count instanceCount
  cases hb : T.base <;> cases hl : T.list <;> simp

/-- A term of the program, with its scope. -/
theorem term_at (hc : Countable p) {e : Usize} (he : e.val < p.terms.val.length) :
    ∃ node scope, p.terms.val[e.val]? = some node ∧ p.terms.val[e.val] = node ∧
      p.scopes.val[node.scope.val]? = some scope ∧ node.scope.val < p.scopes.val.length := by
  have hs := hc.termScope _ (List.getElem_mem he)
  exact ⟨_, _, List.getElem?_eq_getElem he, rfl, List.getElem?_eq_getElem hs, hs⟩

theorem frames_at_spec (hc : Countable p) {frames : Slice (Option Usize)} {f : Nat → Nat}
    (h : ScopeNumbers p frames.val f) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) :
    planning.passes.frames_at p frames e ⦃ r => Saturates r (f node.scope.val) ⦄ := by
  unfold planning.passes.frames_at
  obtain ⟨he, hne⟩ := List.getElem?_eq_some_iff.mp hn
  step as ⟨n, hn'⟩
  rw [hne] at hn'
  subst hn'
  exact number_at h (hc.termScope n (List.mem_of_getElem? hn))

theorem length_limit_spec (hc : Countable p) {frames : Slice (Option Usize)} {f : Nat → Nat}
    (h : ScopeNumbers p frames.val f) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) : planning.passes.length_limit p frames e
      ⦃ r => Saturates r (f node.scope.val * lengthOf node.ty) ⦄ := by
  unfold planning.passes.length_limit
  obtain ⟨he, hne⟩ := List.getElem?_eq_some_iff.mp hn
  have hf := frames_at_spec hc h hn
  step with hf as ⟨o, ho⟩
  step as ⟨n, hn'⟩
  rw [hne] at hn'
  subst hn'
  have hl := length_spec n.ty
  step with hl as ⟨k, hk⟩
  rw [← hk]
  exact times_spec o k ho

theorem use_limit_spec (hc : Countable p) {frames : Slice (Option Usize)} {f : Nat → Nat}
    (h : ScopeNumbers p frames.val f) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) : planning.passes.use_limit p frames e
      ⦃ r => Saturates r (f node.scope.val * instanceCount node.ty) ⦄ := by
  unfold planning.passes.use_limit
  obtain ⟨he, hne⟩ := List.getElem?_eq_some_iff.mp hn
  have hf := frames_at_spec hc h hn
  step with hf as ⟨o, ho⟩
  step as ⟨n, hn'⟩
  rw [hne] at hn'
  subst hn'
  have hl := instance_count_spec n.ty
  step with hl as ⟨k, hk⟩
  rw [← hk]
  exact times_spec o k ho

/-- The counts in Rust. -/
structure CountsAre (p : Program) (c : planning.passes.Counts) (d : Specification.Counts) : Prop where
  frames : ScopeNumbers p c.frames.val d.frames
  lengths : TermNumbers p c.lengths.val d.lengths
  uses : TermNumbers p c.uses.val d.uses

theorem first_counts_spec (hc : Countable p) {frames : alloc.vec.Vec (Option Usize)} {f : Nat → Nat}
    (h : ScopeNumbers p frames.val f) :
    planning.passes.first_counts p frames ⦃ r => CountsAre p r (firstCounts p f) ⦄ := by
  unfold planning.passes.first_counts
  have hd : ScopeNumbers p (alloc.vec.Vec.deref frames).val f := by rw [deref_val]; exact h
  have h1 : planning.passes.length_limits p (alloc.vec.Vec.deref frames) ⦃ r =>
      TermNumbers p r.val (firstCounts p f).lengths ⦄ := by
    unfold planning.passes.length_limits planning.passes.length_limits_loop
    refine spec_mono (numbers_loop_spec (alloc.vec.Vec.len p.terms)
      (planning.passes.length_limit p (alloc.vec.Vec.deref frames))
      (g := (firstCounts p f).lengths) (fun e he => ?_) _ fun _ _ => rfl) fun r hr => by simpa using hr
    obtain ⟨node, scope, hn, -, hs, -⟩ := term_at hc (e := e) (by simpa using he)
    simp only [firstCounts, ofTerm_eq hn hs]
    exact length_limit_spec hc hd hn
  have h2 : planning.passes.use_limits p (alloc.vec.Vec.deref frames) ⦃ r =>
      TermNumbers p r.val (firstCounts p f).uses ⦄ := by
    unfold planning.passes.use_limits planning.passes.use_limits_loop
    refine spec_mono (numbers_loop_spec (alloc.vec.Vec.len p.terms)
      (planning.passes.use_limit p (alloc.vec.Vec.deref frames))
      (g := (firstCounts p f).uses) (fun e he => ?_) _ fun _ _ => rfl) fun r hr => by simpa using hr
    obtain ⟨node, scope, hn, -, hs, -⟩ := term_at hc (e := e) (by simpa using he)
    simp only [firstCounts, ofTerm_eq hn hs]
    exact use_limit_spec hc hd hn
  step with h1 as ⟨lengths, hl⟩
  step with h2 as ⟨uses, hu⟩
  exact ⟨h, hl, hu⟩

/-! ## The arguments -/

theorem no_numbers_numbers (count : Usize) :
    planning.passes.no_numbers count ⦃ r => Numbers count.val r.val fun _ => 0 ⦄ := by
  refine spec_mono (no_numbers_spec count) fun r hr => ?_
  refine ⟨by simp [hr], fun i a hi => ?_⟩
  rw [hr, List.getElem?_replicate] at hi
  split_ifs at hi
  obtain rfl := Option.some.inj hi
  simp [Saturates]

theorem with_more_spec {n : Nat} {all : alloc.vec.Vec (Option Usize)} {f : Nat → Nat}
    (h : Numbers n all.val f) {i : Usize} (hi : i.val < n) {more : Option Usize} {m : Nat}
    (hm : Saturates more m) : planning.passes.with_more all i more
      ⦃ r => Numbers n r.val fun j => f j + if i.val = j then m else 0 ⦄ := by
  unfold planning.passes.with_more
  have hlen := h.length
  have hl : i.val < all.length := by simp only [alloc.vec.Vec.length]; omega
  have hv := vec_number_at h hi
  step with hv as ⟨o, ho⟩
  step as ⟨sum, hsum⟩
  step as ⟨x, back, hx, hback⟩
  subst hback
  rw [alloc.vec.Vec.set_val_eq]
  refine ⟨by simp [hlen], fun j a hj => ?_⟩
  by_cases hij : i.val = j
  · subst hij
    rw [List.getElem?_set_self (by omega)] at hj
    obtain rfl : sum = a := by simpa using hj
    simpa using hsum
  · rw [List.getElem?_set_ne hij] at hj
    simpa [hij] using h.at' j a hj

/-- What the arguments of an application are of. -/
structure ArgumentsIn (p : Program) (application : Application) : Prop where
  callee : ∃ callee, p.definitions.val[application.definition.val]? = some callee ∧
    ∀ a ∈ application.arguments.val, ∃ x, callee.parameters.val[a.parameter.val]? = some x ∧
      x.term.val < p.terms.val.length
  terms : ∀ a ∈ application.arguments.val, a.term.val < p.terms.val.length

theorem hasScope_lt {e scope : Usize} (h : HasScope p e scope) : e.val < p.terms.val.length := by
  obtain ⟨node, hn, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hn).1

theorem parameter_lt (hp : Premises p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {x : Usize} {parameter : Parameter}
    (hx : definition.parameters.val[x.val]? = some parameter) :
    parameter.term.val < p.terms.val.length ∧ parameter.given.val < p.terms.val.length ∧
      ∀ t, parameter.default = some t → t.val < p.terms.val.length := by
  obtain ⟨⟨-, -, -, -, -, hps, -⟩, -⟩ := premises_definition hp hd
  obtain ⟨⟨n, hn, -⟩, ⟨m, hm, -⟩, hdef, -⟩ := hps x parameter hx
  exact ⟨(List.getElem?_eq_some_iff.mp hn).1, (List.getElem?_eq_some_iff.mp hm).1,
    fun t ht => hasScope_lt (hdef t ht)⟩

theorem arguments_in (hp : Premises p) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {application : Application}
    (ha : node.term = .Apply application) : ArgumentsIn p application := by
  obtain ⟨⟨scope, hs, -, hm⟩, -⟩ := premises_term hp hn
  rw [ha] at hm
  obtain ⟨-, -, callee, hc, hargs, -⟩ := hm
  refine ⟨⟨callee, hc, fun a hmem => ?_⟩, fun a hmem => hasScope_lt (hargs a hmem).1⟩
  have hl := (hargs a hmem).2.2
  exact ⟨_, List.getElem?_eq_getElem hl, (parameter_lt hp hc (List.getElem?_eq_getElem hl)).1⟩

/-- The numbers of some arguments that bind the parameter with an own term. -/
def boundSum (p : Program) (number : Nat → Nat) (application : Application) (l : List Argument)
    (t : Nat) : Nat :=
  ((l.filter fun a => decide ((boundTerm p application a).map (·.val) = some t)).map fun a =>
    number a.term.val).sum

theorem boundSum_usize (number : Nat → Nat) (application : Application) (l : List Argument)
    (t : Usize) : boundSum p number application l t.val =
      ((l.filter fun a => decide (boundTerm p application a = some t)).map fun a =>
        number a.term.val).sum := by
  unfold boundSum
  congr 3
  funext a
  cases boundTerm p application a with
  | none => simp
  | some u =>
    simp only [Option.map_some, Option.some.injEq, decide_eq_decide]
    exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

/-- The numbers of the arguments of a term that bind the parameter with an own term. -/
def nodeSum (p : Program) (number : Nat → Nat) (t : Nat) (node : Node) : Nat :=
  match node.term with
  | .Apply application => boundSum p number application application.arguments.val t
  | _ => 0

theorem nodeSum_usize (number : Nat → Nat) (t : Usize) (node : Node) :
    nodeSum p number t.val node = argumentsOf p number t node := by
  unfold nodeSum argumentsOf
  cases node.term <;> simp only [boundSum_usize]

theorem with_arguments_spec {numbers : Slice (Option Usize)} {f : Nat → Nat}
    (h : TermNumbers p numbers.val f) {application : Application} (ha : ArgumentsIn p application)
    {sums : alloc.vec.Vec (Option Usize)} {g : Nat → Nat} (hs : TermNumbers p sums.val g) :
    planning.passes.with_arguments p application numbers sums ⦃ r => TermNumbers p r.val fun t =>
      g t + boundSum p f application application.arguments.val t ⦄ := by
  unfold planning.passes.with_arguments planning.passes.with_arguments_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) =>
      application.arguments.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ application.arguments.val.length ∧ TermNumbers p q.1.val fun t =>
      g t + boundSum p f application (application.arguments.val.take q.2.val) t)
  · rintro ⟨all, i⟩ ⟨hi, hall⟩
    unfold planning.passes.with_arguments_loop.body planning.passes.with_argument planning.passes.bound_term
    simp only at hi hall ⊢
    split_ifs with hlt
    · have hi' : i.val < application.arguments.val.length := by scalar_tac
      obtain ⟨callee, hc, hx⟩ := ha.callee
      obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hc
      step as ⟨a, hae⟩
      obtain ⟨x, hx, hxt⟩ := hx a (hae ▸ List.getElem_mem hi')
      have hat := ha.terms a (hae ▸ List.getElem_mem hi')
      obtain ⟨hxl, hxe⟩ := List.getElem?_eq_some_iff.mp hx
      step as ⟨d, hd⟩
      rw [hde] at hd
      subst hd
      step as ⟨y, hy⟩
      rw [hxe] at hy
      subst hy
      step as ⟨a', ha'⟩
      obtain rfl : a' = a := ha'.trans hae.symm
      have hn := number_at h hat
      step with hn as ⟨o, ho⟩
      have hw := with_more_spec hall hxt ho
      step with hw as ⟨all', hall'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.take_succ_eq_append_getElem hi', ← hae]
      refine hall'.congr fun t _ => ?_
      have hbt : boundTerm p application a' = some y.term := by simp [boundTerm, hc, hx]
      unfold boundSum
      rw [List.filter_append, List.map_append, List.sum_append, ← Nat.add_assoc]
      congr 1
      by_cases ht : y.term.val = t <;> simp [hbt, ht]
    · simp only [spec_ok]
      have : i.val = application.arguments.val.length := by scalar_tac
      rw [this, List.take_length] at hall
      exact hall
  · refine ⟨by simp, hs.congr fun t _ => ?_⟩
    simp [boundSum]

theorem argument_sums_spec (hp : Premises p) {numbers : Slice (Option Usize)}
    {f : Nat → Nat} (h : TermNumbers p numbers.val f) :
    planning.passes.argument_sums p numbers ⦃ r => TermNumbers p r.val fun t =>
      (p.terms.val.map (nodeSum p f t)).sum ⦄ := by
  unfold planning.passes.argument_sums planning.passes.argument_sums_loop
  have h0 := no_numbers_numbers (alloc.vec.Vec.len p.terms)
  step with h0 as ⟨none', hnone⟩
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) => p.terms.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.terms.val.length ∧ TermNumbers p q.1.val fun t =>
      ((p.terms.val.take q.2.val).map (nodeSum p f t)).sum)
  · rintro ⟨all, e⟩ ⟨he, hall⟩
    unfold planning.passes.argument_sums_loop.body
    simp only at he hall ⊢
    split_ifs with hlt
    · have he' : e.val < p.terms.val.length := by scalar_tac
      have hw : planning.passes.with_arguments_of p numbers e all ⦃ r => TermNumbers p r.val fun t =>
          ((p.terms.val.take e.val).map (nodeSum p f t)).sum + nodeSum p f t p.terms.val[e.val] ⦄ := by
        unfold planning.passes.with_arguments_of
        step as ⟨n, hn⟩
        have hnode : p.terms.val[e.val]? = some n := by rw [hn]; exact List.getElem?_eq_getElem he'
        rw [← hn]
        have hsum : ∀ t, nodeSum p f t n = match n.term with
          | .Apply application => boundSum p f application application.arguments.val t
          | _ => 0 := fun t => rfl
        cases ht : n.term with
        | Apply application =>
          simp only [hsum, ht]
          exact with_arguments_spec h (arguments_in hp hnode ht) hall
        | _ =>
          simp only [hsum, ht, spec_ok, Nat.add_zero]
          exact hall
      step with hw as ⟨all', hall'⟩
      step as ⟨e', he''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [he'', List.take_succ_eq_append_getElem he']
      refine hall'.congr fun t _ => ?_
      rw [List.map_append, List.sum_append]
      simp
    · simp only [spec_ok]
      have : e.val = p.terms.val.length := by scalar_tac
      rw [this, List.take_length] at hall
      exact hall
  · refine ⟨by simp, ?_⟩
    have : (alloc.vec.Vec.len p.terms).val = p.terms.val.length := by simp
    rw [this] at hnone
    exact hnone.congr fun t _ => by simp

/-! ## The rules -/

/-- What the rules read, in Rust. -/
structure FlowIs (p : Program) (flow : planning.passes.Flow) (uses number : Nat → Nat) : Prop where
  program : flow.program = p
  uses : TermNumbers p flow.uses.val uses
  numbers : TermNumbers p flow.numbers.val number
  sums : TermNumbers p flow.sums.val fun t => (p.terms.val.map (nodeSum p number t)).sum

variable {flow : planning.passes.Flow} {u f : Nat → Nat}

theorem source_number_spec (hp : Premises p) (h : FlowIs p flow u f)
    {d x : Usize} {definition : Definition} (hd : p.definitions.val[d.val]? = some definition)
    {parameter : Parameter} (hx : definition.parameters.val[x.val]? = some parameter) :
    planning.passes.source_number flow d x ⦃ r => Saturates r (sourceNumber p f parameter) ⦄ := by
  unfold planning.passes.source_number
  rw [h.program]
  obtain ⟨h1, h2, h3⟩ := parameter_lt hp hd hx
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
  obtain ⟨hxl, hxe⟩ := List.getElem?_eq_some_iff.mp hx
  step as ⟨d1, hd1⟩
  rw [hde] at hd1
  subst hd1
  step as ⟨y, hy⟩
  rw [hxe] at hy
  subst hy
  have hg := number_at h.numbers h2
  step with hg as ⟨o, ho⟩
  have hdef : planning.passes.default_number flow.numbers y.default ⦃ r =>
      Saturates r (sumOf f y.default.toList) ⦄ := by
    unfold planning.passes.default_number sumOf
    cases ht : y.default with
    | none => simp [Saturates]
    | some t => simpa using number_at h.numbers (h3 t ht)
  step with hdef as ⟨o1, ho1⟩
  step as ⟨o2, ho2⟩
  have hs := number_at h.sums h1
  step with hs as ⟨o3, ho3⟩
  have he : (p.terms.val.map (nodeSum p f y.term.val)).sum =
      (p.terms.val.map (argumentsOf p f y.term)).sum := by
    congr 1
    exact List.map_congr_left fun node _ => nodeSum_usize f y.term node
  rw [he] at ho3
  exact plus_spec o2 o3 ho2 ho3

theorem parameterNumber_some {d x : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {parameter : Parameter}
    (hx : definition.parameters.val[x.val]? = some parameter) :
    parameterNumber p f d x = some (sourceNumber p f parameter) := by
  simp [parameterNumber, hd, hx]

theorem parameter_number_spec (hp : Premises p) (h : FlowIs p flow u f)
    {e : Usize} (he : e.val < p.terms.val.length) (d x : Usize) :
    planning.passes.parameter_number flow e d x ⦃ r =>
      Saturates r ((parameterNumber p f d x).getD (f e.val)) ⦄ := by
  unfold planning.passes.parameter_number
  rw [h.program]
  dsimp only
  split_ifs with hd
  · have hd' : d.val < p.definitions.val.length := by scalar_tac
    have hde := List.getElem?_eq_getElem hd'
    step as ⟨d1, hd1⟩
    rw [← hd1] at hde
    split_ifs with hx
    · have hx' : x.val < d1.parameters.val.length := by scalar_tac
      have hxe := List.getElem?_eq_getElem hx'
      rw [parameterNumber_some hde hxe]
      exact source_number_spec hp h hde hxe
    · have hn : d1.parameters.val[x.val]? = none := List.getElem?_eq_none (by scalar_tac)
      have : parameterNumber p f d x = none := by simp [parameterNumber, hde, hn]
      rw [this]
      exact number_at h.numbers he
  · have hn : p.definitions.val[d.val]? = none := List.getElem?_eq_none (by scalar_tac)
    have : parameterNumber p f d x = none := by simp [parameterNumber, hn]
    rw [this]
    exact number_at h.numbers he

/-- The term of a field is one of the program. -/
theorem field_lt (hp : Premises p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {l : Nat} {g : Usize × Ty × Usize}
    (hg : (fields definition)[l]? = some g) : g.2.2.val < p.terms.val.length := by
  have hmem := List.mem_of_getElem? hg
  simp only [fields, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨x, hx, rfl⟩ | ⟨o, ho, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨v, rfl⟩ := exists_index definition.parameters hi
    exact (parameter_lt hp hd (List.getElem?_eq_getElem hi)).1
  · obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -⟩ := premises_definition hp hd
    exact hasScope_lt (hos o ho)

theorem field_number_spec (hp : Premises p) (h : FlowIs p flow u f)
    {d l : Usize} {definition : Definition} (hd : p.definitions.val[d.val]? = some definition)
    {g : Usize × Ty × Usize} (hg : (fields definition)[l.val]? = some g) :
    planning.passes.field_number flow d l ⦃ r => Saturates r (f g.2.2.val) ⦄ := by
  unfold planning.passes.field_number
  rw [h.program]
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
  step as ⟨d1, hd1⟩
  rw [hde] at hd1
  subst hd1
  step with field_term_spec hg as ⟨t, ht⟩
  subst ht
  exact number_at h.numbers (field_lt hp hd hg)

theorem list_of_spec {node : Node} {each : Each} (h : node.term = .Each each) :
    planning.passes.list_of node ⦃ r => r = each.list ⦄ := by
  unfold planning.passes.list_of
  rw [h]
  simp

theorem labelled_numbers_spec (hsz : Sized p) (hp : Premises p)
    (h : FlowIs p flow u f) {ds : alloc.vec.Vec Usize} {label : Usize}
    (hds : ∀ d ∈ ds.val, ∃ definition, p.definitions.val[d.val]? = some definition ∧
      fieldOf definition label ≠ none) :
    planning.passes.labelled_numbers flow (alloc.vec.Vec.deref ds) label ⦃ r =>
      Saturates r ((ds.val.map (labelNumber p f label)).sum) ⦄ := by
  unfold planning.passes.labelled_numbers planning.passes.labelled_numbers_loop
  have hflow : (⟨flow.program, flow.uses, flow.numbers, flow.sums⟩ : planning.passes.Flow) = flow := rfl
  have key := sum_loop_spec (Slice.len (alloc.vec.Vec.deref ds))
    (planning.passes.labelled_number flow (alloc.vec.Vec.deref ds) label)
    (g := fun i => (ds.val[i]?.map (labelNumber p f label)).getD 0) (fun i hi => ?_)
    (planning.passes.labelled_numbers_loop.body flow.program flow.uses flow.numbers flow.sums
      (alloc.vec.Vec.deref ds) label) (fun _ _ => rfl) (a := some 0#usize) (m := 0)
    (by simp [Saturates])
  · refine spec_mono key fun r hr => ?_
    have hl : (Slice.len (alloc.vec.Vec.deref ds)).val = ds.val.length := by simp
    rw [hl, Nat.zero_add, sum_range ds.val (labelNumber p f label) _ fun i a ha => by simp [ha]] at hr
    exact hr
  · have hi' : i.val < ds.val.length := by simpa using hi
    unfold planning.passes.labelled_number
    rw [h.program]
    have hil : i.val < (alloc.vec.Vec.deref ds).length := by simpa using hi'
    step as ⟨d, hd⟩
    have hd' : ds.val[i.val]? = some d := by
      rw [hd, List.getElem?_eq_getElem hi']
      simp
    obtain ⟨definition, hdef, hfield⟩ := hds d (List.mem_of_getElem? hd')
    obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hdef
    step as ⟨d1, hd1⟩
    rw [hde] at hd1
    subst hd1
    step with find_field_spec (Sized.fields hsz hdef) as ⟨r, hr⟩
    cases r with
    | none => exact absurd (fieldIndex_none hr.symm) hfield
    | some l =>
      obtain ⟨g, hg, ho, -⟩ := fieldIndex_some hr.symm
      simp only
      step with field_term_spec hg as ⟨t, ht⟩
      subst ht
      have hlab : labelNumber p f label d = f g.2.2.val := by simp [labelNumber, hdef, ho]
      simp only [hd', Option.map_some, Option.getD_some, hlab]
      exact number_at h.numbers (field_lt hp hdef hg)

theorem branch_numbers_spec (h : FlowIs p flow u f) {default : Usize}
    (hdl : default.val < p.terms.val.length) {bs : alloc.vec.Vec Branch}
    (hbs : ∀ b ∈ bs.val, b.body.val < p.terms.val.length) :
    planning.passes.branch_numbers flow.numbers default (alloc.vec.Vec.deref bs) ⦃ r =>
      Saturates r (f default.val + sumOf f (bs.val.map (·.body))) ⦄ := by
  unfold planning.passes.branch_numbers planning.passes.branch_numbers_loop
  have hn := number_at h.numbers hdl
  step with hn as ⟨a, ha⟩
  have key := sum_loop_spec (Slice.len (alloc.vec.Vec.deref bs))
    (planning.passes.branch_number flow.numbers (alloc.vec.Vec.deref bs))
    (g := fun i => (bs.val[i]?.map fun b => f b.body.val).getD 0) (fun i hi => ?_)
    (planning.passes.branch_numbers_loop.body flow.numbers (alloc.vec.Vec.deref bs)) (fun _ _ => rfl) ha
  · refine spec_mono key fun r hr => ?_
    have hl : (Slice.len (alloc.vec.Vec.deref bs)).val = bs.val.length := by simp
    rw [hl, sum_range bs.val (fun b => f b.body.val) _ fun i a ha => by simp [ha]] at hr
    simpa [sumOf, Function.comp_def] using hr
  · have hi' : i.val < bs.val.length := by simpa using hi
    unfold planning.passes.branch_number
    have hil : i.val < (alloc.vec.Vec.deref bs).length := by simpa using hi'
    step as ⟨b, hb⟩
    have hb' : bs.val[i.val]? = some b := by
      rw [hb, List.getElem?_eq_getElem hi']
      simp
    simp only [hb', Option.map_some, Option.getD_some]
    exact number_at h.numbers (hbs b (List.mem_of_getElem? hb'))

theorem part_numbers_spec (h : FlowIs p flow u f) {es : alloc.vec.Vec Usize}
    (hes : ∀ e ∈ es.val, e.val < p.terms.val.length) :
    planning.passes.part_numbers flow.numbers (alloc.vec.Vec.deref es) ⦃ r =>
      Saturates r (sumOf f es.val) ⦄ := by
  unfold planning.passes.part_numbers planning.passes.part_numbers_loop
  have key := sum_loop_spec (Slice.len (alloc.vec.Vec.deref es))
    (planning.passes.part_number flow.numbers (alloc.vec.Vec.deref es))
    (g := fun i => (es.val[i]?.map fun e => f e.val).getD 0) (fun i hi => ?_)
    (planning.passes.part_numbers_loop.body flow.numbers (alloc.vec.Vec.deref es)) (fun _ _ => rfl)
    (a := some 0#usize) (m := 0) (by simp [Saturates])
  · refine spec_mono key fun r hr => ?_
    have hl : (Slice.len (alloc.vec.Vec.deref es)).val = es.val.length := by simp
    rw [hl, Nat.zero_add, sum_range es.val (fun e => f e.val) _ fun i a ha => by simp [ha]] at hr
    exact hr
  · have hi' : i.val < es.val.length := by simpa using hi
    unfold planning.passes.part_number
    have hil : i.val < (alloc.vec.Vec.deref es).length := by simpa using hi'
    step as ⟨e, he⟩
    have he' : es.val[i.val]? = some e := by
      rw [he, List.getElem?_eq_getElem hi']
      simp
    simp only [he', Option.map_some, Option.getD_some]
    exact number_at h.numbers (hes e (List.mem_of_getElem? he'))

/-- The parts of a term are terms of the program. -/
theorem part_lt (hp : Premises p) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {a : Usize} (ha : a ∈ parts node.term) :
    a.val < p.terms.val.length := by
  obtain ⟨⟨scope, -, hparts, -⟩, -⟩ := premises_term hp hn
  exact hasScope_lt (hparts a ha)

/-- The scope of a term, in Rust. -/
theorem scope_of_term (h : FlowIs p flow u f) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) {α : Type} {k : Scope → Result α} {P : α → Prop}
    (hk : k scope ⦃ P ⦄) : (do
      let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
        flow.program.terms e
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Scope)
        flow.program.scopes n.scope
      k s) ⦃ P ⦄ := by
  rw [h.program]
  obtain ⟨he, hne⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨hsl, hse⟩ := List.getElem?_eq_some_iff.mp hs
  step as ⟨n, hn'⟩
  rw [hne] at hn'
  subst hn'
  step as ⟨s, hs'⟩
  rw [hse] at hs'
  subst hs'
  exact hk

theorem own_number_spec (hp : Premises p) (h : FlowIs p flow u f) {e : Usize}
    {node : Node} (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) (x : Usize) :
    planning.passes.own_number flow e x ⦃ r =>
      Saturates r ((flowNumber p u f scope (.Parameter x)).getD (f e.val)) ⦄ := by
  have he := (List.getElem?_eq_some_iff.mp hn).1
  unfold planning.passes.own_number
  refine scope_of_term h hn hs ?_
  cases scope with
  | Definition d => exact parameter_number_spec hp h he d x
  | _ => exact number_at h.numbers he

theorem read_number_spec (hp : Premises p) (h : FlowIs p flow u f) {e : Usize}
    {node : Node} (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) {l : Usize}
    (hm : ∃ definition, scopeDefinition p node.scope = some definition ∧
      l.val < (fields definition).length) :
    planning.passes.read_number flow e l ⦃ r =>
      Saturates r ((flowNumber p u f scope (.Read l)).getD (f e.val)) ⦄ := by
  have he := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨definition, hdef, hl⟩ := hm
  have hg := List.getElem?_eq_getElem hl
  have field : ∀ d, definitionOf scope = some d → planning.passes.field_number flow d l ⦃ r =>
      Saturates r ((fieldNumber p f d l).getD (f e.val)) ⦄ := by
    intro d hd
    have hdd : p.definitions.val[d.val]? = some definition := by
      simpa [scopeDefinition, hs, hd] using hdef
    have : fieldNumber p f d l = some (f (fields definition)[l.val].2.2.val) := by
      simp [fieldNumber, hdd, hg]
    rw [this]
    exact field_number_spec hp h hdd hg
  unfold planning.passes.read_number
  refine scope_of_term h hn hs ?_
  cases scope with
  | Root => exact number_at h.numbers he
  | Definition d => exact field d rfl
  | Provider d => exact field d rfl
  | Predicate d x => exact field d rfl
  | Body e' d => exact number_at h.numbers he

theorem binder_number_spec (hc : Countable p) (hp : Premises p)
    (h : FlowIs p flow u f) {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node)
    {scope : Scope} (hs : p.scopes.val[node.scope.val]? = some scope) (k : Usize) :
    planning.passes.binder_number flow e k ⦃ r =>
      Saturates r ((flowNumber p u f scope (.Binder k)).getD (f e.val)) ⦄ := by
  have he := (List.getElem?_eq_some_iff.mp hn).1
  unfold planning.passes.binder_number
  refine scope_of_term h hn hs ?_
  cases scope with
  | Predicate d x => exact parameter_number_spec hp h he d x
  | Body e' d =>
    obtain ⟨node', each, list, h1, h2, -, h4⟩ := hc.bodies _ e' d hs
    simp only
    unfold planning.passes.element_number
    rw [h.program]
    obtain ⟨hl1, he1⟩ := List.getElem?_eq_some_iff.mp h1
    step as ⟨m, hm'⟩
    rw [he1] at hm'
    subst hm'
    step with variable_count_spec p m.scope as ⟨i, hi⟩
    simp only [flowNumber]
    split_ifs with hk
    · have hk' : k.val = (variablesOf p m.scope).length := by rw [hk, hi]
      have : binderNumber p f (.Body e' d) k = some (f each.list.val) := by
        simp [binderNumber, eachOfTerm, h1, h2, hk']
      rw [this]
      step with list_of_spec h2 as ⟨l, hl⟩
      subst hl
      exact number_at h.numbers (List.getElem?_eq_some_iff.mp h4).1
    · have hk' : ¬ k.val = (variablesOf p m.scope).length := by
        intro hk'
        exact hk (UScalar.eq_of_val_eq (hk'.trans hi.symm))
      have : binderNumber p f (.Body e' d) k = none := by
        simp [binderNumber, eachOfTerm, h1, h2, hk']
      rw [this]
      exact number_at h.numbers he
  | _ => exact number_at h.numbers he

theorem primitive_number_spec (h : FlowIs p flow u f) {e : Usize} (he : e.val < p.terms.val.length)
    (scope : Scope) (op : Operator) {es : alloc.vec.Vec Usize}
    (hes : ∀ a ∈ es.val, a.val < p.terms.val.length) :
    planning.passes.primitive_number flow e op (alloc.vec.Vec.deref es) ⦃ r =>
      Saturates r ((flowNumber p u f scope (.Primitive op es)).getD (f e.val)) ⦄ := by
  unfold planning.passes.primitive_number
  cases op with
  | Append => exact part_numbers_spec h hes
  | Top => exact part_numbers_spec h hes
  | _ => exact number_at h.numbers he

theorem kept_number_spec (h : FlowIs p flow u f) {e : Usize} (he : e.val < p.terms.val.length)
    (scope : Scope) (each : Each) (hl : each.list.val < p.terms.val.length)
    (hy : ∀ y, each.operator = .Find y → y.val < p.terms.val.length) :
    planning.passes.kept_number flow e each ⦃ r =>
      Saturates r ((flowNumber p u f scope (.Each each)).getD (f e.val)) ⦄ := by
  obtain ⟨op, list, body, sc⟩ := each
  unfold planning.passes.kept_number
  cases op with
  | Filter => exact number_at h.numbers hl
  | «Sort» b => exact number_at h.numbers hl
  | Find y => exact number_at h.numbers (hy y rfl)
  | _ => exact number_at h.numbers he

theorem each_lt (hp : Premises p) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {each : Each} (ht : node.term = .Each each) :
    each.list.val < p.terms.val.length ∧ each.body.val < p.terms.val.length ∧
      ∀ y, each.operator = .Find y → y.val < p.terms.val.length := by
  obtain ⟨⟨scope, -, hparts, hm⟩, -⟩ := premises_term hp hn
  rw [ht] at hm hparts
  refine ⟨hasScope_lt (hparts each.list (by simp [parts])), hasScope_lt hm.2.2.1, fun y hy => ?_⟩
  have := hm.2.2.2.2
  rw [hy] at this
  exact hasScope_lt this.1

theorem flow_number_spec (hc : Countable p) (hp : Premises p)
    (h : FlowIs p flow u f) {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node)
    {scope : Scope} (hs : p.scopes.val[node.scope.val]? = some scope) :
    planning.passes.flow_number flow e ⦃ r =>
      Saturates r ((flowNumber p u f scope node.term).getD (f e.val)) ⦄ := by
  obtain ⟨he, hne⟩ := List.getElem?_eq_some_iff.mp hn
  have keep := number_at h.numbers he
  have hm : Scoped p e node := (premises_term hp hn).1
  obtain ⟨scope', -, -, hm⟩ := hm
  have hpl : ∀ a ∈ parts node.term, a.val < p.terms.val.length := fun a ha => part_lt hp hn ha
  unfold planning.passes.flow_number
  rw [h.program]
  step as ⟨n, hn'⟩
  rw [hne] at hn'
  subst hn'
  have own := own_number_spec hp h hn hs
  have binder := binder_number_spec hc hp h hn hs
  cases ht : n.term with
  | Parameter x => exact own x
  | Read l => rw [ht] at hm; exact read_number_spec hp h hn hs hm
  | Binder k => exact binder k
  | Project a label ds =>
    rw [ht] at hm
    have hu := number_at h.uses (hpl a (by simp [ht, parts]))
    simp only
    step with hu as ⟨o, ho⟩
    have hl := labelled_numbers_spec hc.size hp h hm
    step with hl as ⟨o1, ho1⟩
    exact multiplied_spec o o1 ho ho1
  | Primitive op es =>
    exact primitive_number_spec h he scope op fun a ha => hpl a (by simpa [ht, parts] using ha)
  | Choose d bs =>
    refine branch_numbers_spec h (hpl d (by simp [ht, parts])) fun b hb => hpl b.body ?_
    simp only [ht, parts, List.mem_cons, List.mem_flatMap]
    exact .inr ⟨b, hb, by simp⟩
  | Veto m => simp [flowNumber, Saturates]
  | Each each =>
    obtain ⟨h1, -, h3⟩ := each_lt hp hn ht
    exact kept_number_spec h he scope each h1 h3
  | End last list => exact number_at h.numbers (hpl list (by simp [ht, parts]))
  | _ => exact keep

/-! ## The passes -/

variable {c : planning.passes.Counts} {d : Specification.Counts} {limit : Usize}

theorem lowered_spec (number bound rule : Option Usize) {a b : Nat} {r : Option Nat}
    (hn : Saturates number a) (hb : Saturates bound b) (hr : Saturates rule (r.getD a)) :
    planning.passes.lowered number bound rule ⦃ x => Saturates x (lowered a b r) ⦄ := by
  unfold planning.passes.lowered lowered
  have h1 := lesser_spec bound rule hb hr
  step with h1 as ⟨m, hm⟩
  exact lesser_spec number m hn hm

theorem length_rule_spec (hc : Countable p) (hp : Premises p)
    (h : FlowIs p flow d.uses d.lengths) {frames : Slice (Option Usize)}
    (hf : ScopeNumbers p frames.val d.frames) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) :
    planning.passes.length_rule flow limit frames e ⦃ r =>
      Saturates r ((lengthRule p limit.val d node scope).getD (d.lengths e.val)) ⦄ := by
  obtain ⟨he, hne⟩ := List.getElem?_eq_some_iff.mp hn
  have flows := flow_number_spec hc hp h hn hs
  unfold planning.passes.length_rule lengthRule
  rw [h.program]
  step as ⟨n, hn'⟩
  rw [hne] at hn'
  subst hn'
  cases ht : n.term with
  | Given x => simp [Saturates]
  | List es =>
    have hfa := frames_at_spec hc hf hn
    simp only
    step with hfa as ⟨o, ho⟩
    simpa using times_spec o (alloc.vec.Vec.len es) ho
  | Each each =>
    obtain ⟨h1, -, h3⟩ := each_lt hp hn ht
    have kept := kept_number_spec h he scope each h1 h3
    obtain ⟨op, list, body, sc⟩ := each
    simp only
    unfold planning.passes.each_length
    cases op with
    | Map => exact number_at h.numbers h1
    | _ => exact kept
  | _ => rw [ht] at flows; exact flows

theorem use_rule_spec (hc : Countable p) (hp : Premises p)
    (h : FlowIs p flow d.uses d.uses) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {scope : Scope}
    (hs : p.scopes.val[node.scope.val]? = some scope) :
    planning.passes.use_rule flow e ⦃ r =>
      Saturates r ((useRule p d node scope).getD (d.uses e.val)) ⦄ := by
  obtain ⟨he, hne⟩ := List.getElem?_eq_some_iff.mp hn
  have flows := flow_number_spec hc hp h hn hs
  have hpl : ∀ a ∈ parts node.term, a.val < p.terms.val.length := fun a ha => part_lt hp hn ha
  unfold planning.passes.use_rule useRule
  rw [h.program]
  step as ⟨n, hn'⟩
  rw [hne] at hn'
  subst hn'
  cases ht : n.term with
  | Given x => simp [Saturates]
  | Apply a => simp [Saturates]
  | List es => exact part_numbers_spec h fun a ha => hpl a (by simpa [ht, parts] using ha)
  | Each each =>
    obtain ⟨h1, h2, h3⟩ := each_lt hp hn ht
    have kept := kept_number_spec h he scope each h1 h3
    obtain ⟨op, list, body, sc⟩ := each
    simp only
    unfold planning.passes.each_use
    cases op with
    | Map => exact number_at h.numbers h2
    | _ => exact kept
  | _ => rw [ht] at flows; exact flows

theorem next_frames_spec (hc : Countable p)
    (h : CountsAre p c d) : planning.passes.next_frames p c ⦃ r =>
      ScopeNumbers p r.val (pass p limit.val d).frames ⦄ := by
  unfold planning.passes.next_frames planning.passes.next_frames_loop
  refine spec_mono (numbers_loop_spec (alloc.vec.Vec.len p.scopes) (planning.passes.next_frames_of p c)
    (g := (pass p limit.val d).frames) (fun s hs => ?_) _ fun _ _ => rfl) fun r hr => by simpa using hr
  have hs' : s.val < p.scopes.val.length := by simpa using hs
  have hse := List.getElem?_eq_getElem hs'
  have hk := vec_number_at h.frames hs'
  unfold planning.passes.next_frames_of
  step as ⟨scope, hscope⟩
  rw [← hscope] at hse
  simp only [Specification.pass, hse]
  cases scope with
  | Body e d' =>
    obtain ⟨node, each, list, h1, h2, -, h4⟩ := hc.bodies _ e d' hse
    simp only
    step with hk as ⟨o, ho⟩
    obtain ⟨hl1, he1⟩ := List.getElem?_eq_some_iff.mp h1
    step as ⟨n, hn⟩
    rw [he1] at hn
    subst hn
    step with list_of_spec h2 as ⟨l, hl⟩
    subst hl
    have h4l := (List.getElem?_eq_some_iff.mp h4).1
    have hl' : each.list.val < c.lengths.length := by
      have := h.lengths.length; simp only [alloc.vec.Vec.length]; omega
    step as ⟨o1, ho1⟩
    have ho1' := h.lengths.at' each.list.val o1 (by rw [ho1]; exact List.getElem?_eq_getElem _)
    have heo : eachOfTerm p e = some each := by simp [eachOfTerm, h1, h2]
    simp only [heo]
    exact lesser_spec o o1 ho ho1'
  | _ => exact hk

theorem next_lengths_spec (hc : Countable p) (hp : Premises p)
    (h : CountsAre p c d) : planning.passes.next_lengths p limit c ⦃ r =>
      TermNumbers p r.val (pass p limit.val d).lengths ⦄ := by
  unfold planning.passes.next_lengths
  have hl : TermNumbers p (alloc.vec.Vec.deref c.lengths).val d.lengths := by
    rw [deref_val]; exact h.lengths
  have hfr : ScopeNumbers p (alloc.vec.Vec.deref c.frames).val d.frames := by
    rw [deref_val]; exact h.frames
  have hsums := argument_sums_spec hp hl
  step with hsums as ⟨sums, hs⟩
  have hflow : FlowIs p ⟨p, alloc.vec.Vec.deref c.uses, alloc.vec.Vec.deref c.lengths,
      alloc.vec.Vec.deref sums⟩ d.uses d.lengths :=
    ⟨rfl, by rw [deref_val]; exact h.uses, hl, by rw [deref_val]; exact hs⟩
  unfold planning.passes.next_lengths_by planning.passes.next_lengths_by_loop
  refine spec_mono (numbers_loop_spec (alloc.vec.Vec.len p.terms)
    (planning.passes.next_length ⟨p, alloc.vec.Vec.deref c.uses, alloc.vec.Vec.deref c.lengths,
      alloc.vec.Vec.deref sums⟩ limit c)
    (g := (pass p limit.val d).lengths) (fun e he => ?_) _ fun _ _ => rfl) fun r hr => by simpa using hr
  obtain ⟨node, scope, hn, -, hsc, -⟩ := term_at hc (e := e) (by simpa using he)
  simp only [Specification.pass, ofTerm_eq hn hsc]
  unfold planning.passes.next_length
  have hv := vec_number_at h.lengths (List.getElem?_eq_some_iff.mp hn).1
  step with hv as ⟨o, ho⟩
  have h1 := length_limit_spec hc hfr hn
  step with h1 as ⟨o1, ho1⟩
  have h2 := length_rule_spec (limit := limit) hc hp hflow hfr hn hsc
  step with h2 as ⟨o2, ho2⟩
  exact lowered_spec o o1 o2 ho ho1 ho2

theorem next_uses_spec (hc : Countable p) (hp : Premises p)
    (h : CountsAre p c d) : planning.passes.next_uses p c ⦃ r =>
      TermNumbers p r.val (pass p limit.val d).uses ⦄ := by
  unfold planning.passes.next_uses
  have hl : TermNumbers p (alloc.vec.Vec.deref c.uses).val d.uses := by
    rw [deref_val]; exact h.uses
  have hfr : ScopeNumbers p (alloc.vec.Vec.deref c.frames).val d.frames := by
    rw [deref_val]; exact h.frames
  have hsums := argument_sums_spec hp hl
  step with hsums as ⟨sums, hs⟩
  have hflow : FlowIs p ⟨p, alloc.vec.Vec.deref c.uses, alloc.vec.Vec.deref c.uses,
      alloc.vec.Vec.deref sums⟩ d.uses d.uses :=
    ⟨rfl, hl, hl, by rw [deref_val]; exact hs⟩
  unfold planning.passes.next_uses_by planning.passes.next_uses_by_loop
  refine spec_mono (numbers_loop_spec (alloc.vec.Vec.len p.terms)
    (planning.passes.next_use ⟨p, alloc.vec.Vec.deref c.uses, alloc.vec.Vec.deref c.uses,
      alloc.vec.Vec.deref sums⟩ c)
    (g := (pass p limit.val d).uses) (fun e he => ?_) _ fun _ _ => rfl) fun r hr => by simpa using hr
  obtain ⟨node, scope, hn, -, hsc, -⟩ := term_at hc (e := e) (by simpa using he)
  simp only [Specification.pass, ofTerm_eq hn hsc]
  unfold planning.passes.next_use
  have hv := vec_number_at h.uses (List.getElem?_eq_some_iff.mp hn).1
  step with hv as ⟨o, ho⟩
  have h1 := use_limit_spec hc hfr hn
  step with h1 as ⟨o1, ho1⟩
  have h2 := use_rule_spec hc hp hflow hn hsc
  step with h2 as ⟨o2, ho2⟩
  exact lowered_spec o o1 o2 ho ho1 ho2

theorem pass_spec (hc : Countable p) (hp : Premises p) (h : CountsAre p c d) :
    planning.passes.pass p limit c ⦃ r => CountsAre p r (pass p limit.val d) ⦄ := by
  unfold planning.passes.pass
  have h1 := next_frames_spec (limit := limit) hc h
  step with h1 as ⟨a, ha⟩
  have h2 := next_lengths_spec (limit := limit) hc hp h
  step with h2 as ⟨b, hb⟩
  have h3 := next_uses_spec (limit := limit) hc hp h
  step with h3 as ⟨e, he⟩
  exact ⟨ha, hb, he⟩

theorem same_numbers_spec (a b : alloc.vec.Vec (Option Usize)) (hl : a.val.length = b.val.length) :
    planning.passes.same_numbers (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)
      ⦃ r => r = true → a.val = b.val ⦄ := by
  unfold planning.passes.same_numbers
  refine spec_mono (all_loop_spec (Slice.len (alloc.vec.Vec.deref a))
    (planning.passes.same_at (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b))
    (P := fun i => a.val[i]? = b.val[i]?) (fun i hi => ?_)) fun r hr hrt => ?_
  rotate_left
  · have hall := hr.mp hrt
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i a.val.length with hi | hi
    · exact hall i (by simpa using hi)
    · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (hl ▸ hi)]
  · have hi' : i.val < a.val.length := by simpa using hi
    unfold planning.passes.same_at
    have ha' : i.val < (alloc.vec.Vec.deref a).length := by simpa using hi'
    have hb' : i.val < (alloc.vec.Vec.deref b).length := by simpa using hl ▸ hi'
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have e1 : a.val[i.val]? = some x := by rw [hx, List.getElem?_eq_getElem hi']; simp
    have e2 : b.val[i.val]? = some y := by rw [hy, List.getElem?_eq_getElem (hl ▸ hi')]; simp
    rw [e1, e2]
    unfold planning.passes.same_number
    cases x with
    | none => cases y <;> simp
    | some x =>
      simp only [planning.passes.is_number]
      cases y <;> simp [eq_comm]

theorem same_counts_spec {c' : planning.passes.Counts} {d' : Specification.Counts} (h : CountsAre p c d)
    (h' : CountsAre p c' d') : planning.passes.same_counts c c' ⦃ r => r = true →
      c.frames.val = c'.frames.val ∧ c.lengths.val = c'.lengths.val ∧ c.uses.val = c'.uses.val ⦄ := by
  unfold planning.passes.same_counts
  have h1 := same_numbers_spec c.frames c'.frames (h.frames.length.trans h'.frames.length.symm)
  have h2 := same_numbers_spec c.lengths c'.lengths (h.lengths.length.trans h'.lengths.length.symm)
  have h3 := same_numbers_spec c.uses c'.uses (h.uses.length.trans h'.uses.length.symm)
  step with h1 as ⟨b1, hb1⟩
  split_ifs with hc1
  · step with h2 as ⟨b2, hb2⟩
    split_ifs with hc2
    · refine spec_mono h3 fun r hr hrt => ⟨hb1 hc1, hb2 hc2, hr hrt⟩
    · simp
  · simp

/-- Counts that a pass does not change are those after every pass. -/
theorem CountsAre.stays (hc : Countable p) (hp : Premises p) {c' : planning.passes.Counts}
    (h : CountsAre p c d) (hc' : planning.passes.pass p limit c = ok c')
    (hs : c.frames.val = c'.frames.val ∧ c.lengths.val = c'.lengths.val ∧ c.uses.val = c'.uses.val)
    (n : Nat) : CountsAre p c ((pass p limit.val)^[n] d) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hps := pass_spec (limit := limit) hc hp ih
    rw [hc', spec_ok] at hps
    exact ⟨hs.1 ▸ hps.frames, hs.2.1 ▸ hps.lengths, hs.2.2 ▸ hps.uses⟩

theorem passes_spec (hc : Countable p) (hp : Premises p)
    {frames : alloc.vec.Vec (Option Usize)} {f : Nat → Nat} (h : ScopeNumbers p frames.val f) :
    planning.passes.passed p limit frames ⦃ r => ScopeNumbers p r.val (passedFrames p limit.val f) ⦄ := by
  unfold planning.passes.passed
  have h0 := first_counts_spec hc h
  step with h0 as ⟨c0, hc0⟩
  have key : planning.passes.passed_loop p limit ⟨c0, true⟩ 0#usize ⦃ r =>
      CountsAre p r.counts ((pass p limit.val)^[passCount] (firstCounts p f)) ⦄ := by
    unfold planning.passes.passed_loop
    apply loop.spec_decr_nat (measure := fun (q : planning.passes.Passing × Usize) => 1024 - q.2.val)
      (inv := fun q => q.2.val ≤ 1024 ∧
        CountsAre p q.1.counts ((pass p limit.val)^[q.2.val] (firstCounts p f)) ∧
        (q.1.changed = false → ∀ n, q.2.val ≤ n →
          CountsAre p q.1.counts ((pass p limit.val)^[n] (firstCounts p f))))
    · rintro ⟨⟨c, changed⟩, i⟩ ⟨hi, h1, h2⟩
      unfold planning.passes.passed_loop.body planning.passes.PASSES
      simp only at hi h1 h2 ⊢
      split_ifs with hlt hch
      · unfold planning.passes.pass_next
        obtain ⟨c', hc', hca⟩ := spec_imp_exists (pass_spec (limit := limit) hc hp h1)
        rw [hc', bind_ok]
        have hsame := same_counts_spec h1 hca
        step with hsame as ⟨b, hb⟩
        step as ⟨i', hi'⟩
        have hit : pass p limit.val ((pass p limit.val)^[i.val] (firstCounts p f)) =
            (pass p limit.val)^[i'.val] (firstCounts p f) := by
          rw [hi', Function.iterate_succ_apply']
        refine ⟨by scalar_tac, hit ▸ hca, fun hbf n hn => ?_, by scalar_tac⟩
        have hbt : b = true := by simpa using hbf
        have hs := hb hbt
        have hstay := CountsAre.stays hc hp h1 hc' hs (n - i.val)
        rw [← Function.iterate_add_apply] at hstay
        have hni : n - i.val + i.val = n := by omega
        rw [hni] at hstay
        exact ⟨hs.1 ▸ hstay.frames, hs.2.1 ▸ hstay.lengths, hs.2.2 ▸ hstay.uses⟩
      · simp only [spec_ok]
        exact h2 (by simpa using hch) 1024 hi
      · simp only [spec_ok]
        have : i.val = 1024 := by scalar_tac
        rw [this] at h1
        exact h1
    · exact ⟨by simp, hc0, by simp⟩
  step with key as ⟨r, hr⟩
  exact hr.frames

end Lemma.Proofs
