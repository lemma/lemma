import Proofs.TreesWhole
import Proofs.WrittenTypes

/-! A tree that plans is of a program that is accepted (`CORE.md` 5.1, 6).

numbering writes every application of a tree once, and planning names those of a definition by their
places. So the names of the applications of a definition are distinct. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs

open ir.program Specification

namespace TreesAccepted

/-! ## Names in the meaning -/

/-- No application is in the term. -/
abbrev Flat (t : Meaning.Term) : Prop := WrittenTypes.Flat t

theorem part_smaller {t s : Meaning.Term} (h : s ∈ t.parts) : sizeOf s < sizeOf t := by
  have list : ∀ {ts : List Meaning.Term}, s ∈ ts → sizeOf s < sizeOf ts :=
    fun h => List.sizeOf_lt_of_mem h
  cases t with
  | primitive op es => have := list (ts := es) h; simp; omega
  | junction b es => have := list (ts := es) h; simp; omega
  | list es => have := list (ts := es) h; simp; omega
  | keep op es j => have := list (ts := es) h; simp; omega
  | choose d bs =>
    simp only [Meaning.Term.parts, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | ⟨⟨c, e⟩, hb, h⟩
    · simp
      omega
    · have := List.sizeOf_lt_of_mem hb
      simp only [Prod.mk.sizeOf_spec] at this
      rcases h with rfl | rfl
      · simp
        omega
      · simp
        omega
  | isVeto e => rw [List.mem_singleton.mp h]; simp
  | project e l => rw [List.mem_singleton.mp h]; simp; omega
  | «end» b e => rw [List.mem_singleton.mp h]; simp
  | magnitude e F u => rw [List.mem_singleton.mp h]; simp; omega
  | each op e b =>
    simp only [Meaning.Term.parts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simp
      omega
    · simp
  | quantity q F u ω =>
    cases ω with
    | none => simp [Meaning.Term.parts] at h
    | some ω =>
      simp only [Meaning.Term.parts, Option.toList, List.mem_singleton] at h
      subst h
      simp
      omega
  | fresh op es F ω =>
    rcases List.mem_append.mp h with h | h
    · cases ω with
      | none => simp at h
      | some ω =>
        simp only [Option.toList, List.mem_singleton] at h
        subst h
        simp
        omega
    · have := list h; simp; omega
  | total F ω e b =>
    rcases List.mem_append.mp h with h | h
    · cases ω with
      | none => simp at h
      | some ω =>
        simp only [Option.toList, List.mem_singleton] at h
        subst h
        simp
        omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · simp
        omega
      · simp
  | apply f n args providers =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨x, b, e⟩, ha, rfl⟩ := List.mem_map.mp h
      have := List.sizeOf_lt_of_mem ha
      simp only [Prod.mk.sizeOf_spec] at this
      simp
      omega
    · obtain ⟨⟨x, e⟩, ha, rfl⟩ := List.mem_map.mp h
      have := List.sizeOf_lt_of_mem ha
      simp only [Prod.mk.sizeOf_spec] at this
      simp
      omega
  | _ => simp [Meaning.Term.parts] at h

theorem flat_part {t s : Meaning.Term} (h : Flat t) (hs : s ∈ t.parts) : Flat s :=
  fun f n arguments providers ho => h f n arguments providers (.part hs ho)

theorem flat_occurs {t s : Meaning.Term} (ho : Meaning.Occurs t s) : Flat t → Flat s := by
  induction ho with
  | self => exact id
  | part hs _ ih => exact fun h => ih (flat_part h hs)

/-- The terms have these names, up to their order, and no more than these. -/
def Named (Ts : List Meaning.Term) (ns : List Nat) : Prop :=
  ∃ nss, List.Forall₂ Meaning.Names Ts nss ∧ nss.flatten.Subperm ns

/-- The terms have these names, up to their order. -/
def Exactly (Ts : List Meaning.Term) (ns : List Nat) : Prop :=
  ∃ nss, List.Forall₂ Meaning.Names Ts nss ∧ nss.flatten.Perm ns

/-- A term without applications has no names. -/
theorem flat_names : ∀ (n : Nat) (t : Meaning.Term), sizeOf t ≤ n → Flat t → Meaning.Names t []
  | 0, t, hn, _ => by cases t <;> simp at hn
  | n + 1, t, hn, h => by
    have hname : t.name = [] := by
      cases t with
      | apply f n args providers => exact absurd .self (h _ _ _ _)
      | _ => rfl
    have hall : ∀ ts : List Meaning.Term, (∀ s ∈ ts, Meaning.Names s []) →
        List.Forall₂ Meaning.Names ts (ts.map fun _ => []) := by
      intro ts hs
      induction ts with
      | nil => exact .nil
      | cons s ts ih => exact .cons (hs s (by simp)) (ih fun u hu => hs u (by simp [hu]))
    have hm := Meaning.Names.mk (hall t.parts fun s hs =>
      flat_names n s (by have := part_smaller hs; omega) (flat_part h hs))
    have he : t.name ++ (t.parts.map fun _ => ([] : List Nat)).flatten = [] := by
      rw [hname]
      simp
    rwa [he] at hm

theorem forall_append {α β : Type} {R : α → β → Prop} : ∀ {xs ys : List α} {zs : List β},
    List.Forall₂ R (xs ++ ys) zs → ∃ us vs, List.Forall₂ R xs us ∧ List.Forall₂ R ys vs ∧
      zs = us ++ vs
  | [], _, zs, h => ⟨[], zs, .nil, h, rfl⟩
  | _ :: xs, ys, _, .cons hr h => by
    obtain ⟨us, vs, h1, h2, rfl⟩ := forall_append (xs := xs) h
    exact ⟨_ :: us, vs, .cons hr h1, h2, rfl⟩

theorem Named.more {Ts : List Meaning.Term} {ns ms : List Nat} (h : Named Ts ns)
    (hs : ns.Subperm ms) : Named Ts ms := by
  obtain ⟨nss, h1, h2⟩ := h
  exact ⟨nss, h1, h2.trans hs⟩

theorem Exactly.named {Ts : List Meaning.Term} {ns : List Nat} (h : Exactly Ts ns) :
    Named Ts ns := by
  obtain ⟨nss, h1, h2⟩ := h
  exact ⟨nss, h1, h2.subperm⟩

theorem Named.append {Ts Us : List Meaning.Term} {ns ms : List Nat} (h : Named Ts ns)
    (h' : Named Us ms) : Named (Ts ++ Us) (ns ++ ms) := by
  obtain ⟨nss, h1, h2⟩ := h
  obtain ⟨mss, h3, h4⟩ := h'
  exact ⟨nss ++ mss, List.rel_append h1 h3, by rw [List.flatten_append]; exact h2.append h4⟩

theorem named_nil {ns : List Nat} : Named [] ns := ⟨[], .nil, (List.nil_sublist ns).subperm⟩

theorem named_flat_map {α β : Type} {R : α → β → Prop} {g : β → List Meaning.Term}
    {h : α → List Nat} {xs : List α} {ys : List β} (hl : List.Forall₂ R xs ys)
    (hn : ∀ x ∈ xs, ∀ y ∈ ys, R x y → Named (g y) (h x)) : Named (ys.flatMap g) (xs.flatMap h) := by
  induction hl with
  | nil => exact named_nil
  | cons hr _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hn _ (by simp) _ (by simp) hr).append
      (ih fun x hx y hy => hn x (by simp [hx]) y (by simp [hy]))

theorem named_indexed {β : Type} {g : β → List Meaning.Term} {h : Nat → List Nat} :
    ∀ (bs : List β), (∀ (i : Nat) b, bs[i]? = some b → Named (g b) (h i)) →
      Named (bs.flatMap g) ((List.range bs.length).flatMap h) := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil => exact fun _ => named_nil
  | append_singleton bs b ih =>
    intro hb
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
      List.flatMap_append]
    refine (ih fun i c hc => hb i c ?_).append ?_
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
      exact hc
    · simpa using hb bs.length b (by simp)

/-! ## Names of a tree -/

/-- The name of a term of a tree that is an application. -/
def formName : ir.tree.Form → Option Nat
  | .Apply a => some a.name.val
  | _ => none

/-- The names of the applications of a tree. -/
def own (ts : List ir.tree.Term) : List Nat := ts.filterMap fun t => formName t.form

/-- The body of a list operator. -/
def bodyOf : Meaning.Term → Option Meaning.Term
  | .each _ _ b => some b
  | .total _ _ _ b => some b
  | _ => none

/-- No body in the term has an application, and no literal argument. -/
def Good (T : Meaning.Term) : Prop := ∀ s, Meaning.Occurs T s →
  (∀ b, bodyOf s = some b → Flat b) ∧
    ∀ f n arguments providers, s = .apply f n arguments providers →
      ∀ a ∈ arguments, a.2.1 = true → Flat a.2.2

theorem good_part {T s : Meaning.Term} (h : Good T) (hs : s ∈ T.parts) : Good s :=
  fun u hu => h u (.part hs hu)

variable {S : TreeSite}

/-- The parts that a tree has of a term are parts of it. -/
theorem composes_parts {f : ir.tree.Form} {parts : List Meaning.Term} {T : Meaning.Term}
    (h : Composes S f parts T) : ∀ s ∈ parts, s ∈ T.parts := by
  intro s hs
  cases h with
  | each => simp only [List.mem_singleton] at hs; simp [Meaning.Term.parts, hs]
  | total => simp only [List.mem_singleton] at hs; simp [Meaning.Term.parts, hs]
  | totalOwned =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [Meaning.Term.parts]
  | quantity => simp at hs
  | owned => simpa [Meaning.Term.parts] using hs
  | fresh => simpa [Meaning.Term.parts] using hs
  | freshOwned => simpa [Meaning.Term.parts] using hs
  | apply =>
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_mem_filter ha))
    · exact List.mem_append_right _ hs
  | _ => exact hs

theorem arguments_named : ∀ (args : List (Nat × Bool × Meaning.Term)) (nss : List (List Nat)),
    (∀ a ∈ args, a.2.1 = true → Flat a.2.2) →
    List.Forall₂ Meaning.Names ((args.filter fun a => !a.2.1).map (·.2.2)) nss →
    ∃ mss, List.Forall₂ Meaning.Names (args.map (·.2.2)) mss ∧ mss.flatten = nss.flatten
  | [], nss, _, h => ⟨nss, by simpa using h, rfl⟩
  | (x, true, t) :: args, nss, hf, h => by
    obtain ⟨mss, h1, h2⟩ := arguments_named args nss (fun a ha => hf a (by simp [ha]))
      (by simpa using h)
    exact ⟨[] :: mss, .cons (flat_names _ t (Nat.le_refl _) (hf (x, true, t) (by simp) rfl)) h1,
      by simp [h2]⟩
  | (x, false, t) :: args, nss, hf, h => by
    simp only [List.filter_cons, Bool.not_false, ite_true, List.map_cons] at h
    cases h with
    | cons hn h =>
      obtain ⟨mss, h1, h2⟩ := arguments_named args _ (fun a ha => hf a (by simp [ha])) h
      exact ⟨_ :: mss, .cons hn h1, by simp [h2]⟩

theorem one_names {T : Meaning.Term} {nss : List (List Nat)}
    (h : List.Forall₂ Meaning.Names T.parts nss) (hname : T.name = []) :
    Meaning.Names T nss.flatten := by
  have := Meaning.Names.mk h
  rwa [hname, List.nil_append] at this

/-- A term has the names of its parts and its own. -/
theorem composes_names {f : ir.tree.Form} {parts : List Meaning.Term} {T : Meaning.Term}
    {nss : List (List Nat)} (h : Composes S f parts T) (hg : Good T)
    (hn : List.Forall₂ Meaning.Names parts nss) :
    ∃ ns, Meaning.Names T ns ∧ ns.Perm (nss.flatten ++ (formName f).toList) := by
  have body : ∀ {b}, bodyOf T = some b → Meaning.Names b [] := fun hb =>
    flat_names _ _ (Nat.le_refl _) ((hg T .self).1 _ hb)
  have same : T.parts = parts → T.name = [] → formName f = none →
      ∃ ns, Meaning.Names T ns ∧ ns.Perm (nss.flatten ++ (formName f).toList) := by
    intro h1 h2 h3
    exact ⟨_, one_names (h1 ▸ hn) h2, by simp [h3]⟩
  cases h with
  | each =>
    cases hn with
    | cons h1 h2 =>
      cases h2
      exact ⟨_, one_names (.cons h1 (.cons (body rfl) .nil)) rfl, by simp [formName]⟩
  | total =>
    cases hn with
    | cons h1 h2 =>
      cases h2
      exact ⟨_, one_names (.cons h1 (.cons (body rfl) .nil)) rfl, by simp [formName]⟩
  | totalOwned =>
    cases hn with
    | cons h1 h2 =>
      cases h2 with
      | cons h2 h3 =>
        cases h3
        refine ⟨_, one_names (.cons h2 (.cons h1 (.cons (body rfl) .nil))) rfl, ?_⟩
        simpa [formName] using List.perm_append_comm
  | @apply _ f n xs gs args providers =>
    obtain ⟨ass, pss, h1, h2, rfl⟩ := forall_append hn
    obtain ⟨mss, h3, h4⟩ := arguments_named args ass
      ((hg _ .self).2 _ _ _ _ rfl) h1
    refine ⟨_, .mk (List.rel_append h3 h2), ?_⟩
    rw [List.flatten_append, h4, ← List.flatten_append]
    exact List.perm_append_comm (l₁ := [n.val])
  | _ => exact same rfl rfl rfl

/-- The terms of trees have the names of the trees. -/
theorem trees_names {ts : List ir.tree.Term} {Ts : List Meaning.Term} (h : TreeTerms S ts Ts) :
    (∀ T ∈ Ts, Good T) → Exactly Ts (own ts) := by
  induction h using TreeTerms.rec (motive_1 := fun _ _ _ _ _ => True) with
  | nil => exact fun _ => ⟨[], .nil, .refl _⟩
  | @term S ts t others parts T _ hc ih _ =>
    intro hg
    have hT := hg T (by simp)
    obtain ⟨nss, h1, h2⟩ := ih fun U hU => by
      rcases List.mem_append.mp hU with hU | hU
      · exact hg U (by simp [hU])
      · exact good_part hT (composes_parts hc U hU)
    obtain ⟨oss, pss, h3, h4, rfl⟩ := forall_append h1
    obtain ⟨ns, h5, h6⟩ := composes_names hc hT h4
    refine ⟨oss ++ [ns], List.rel_append h3 (.cons h5 .nil), ?_⟩
    have e : own (ts ++ [t]) = own ts ++ (formName t.form).toList := by
      unfold own
      rw [List.filterMap_append]
      cases hf : formName t.form <;> simp [hf]
    rw [e, List.flatten_append, List.flatten_singleton]
    refine (h6.append_left _).trans ?_
    rw [← List.append_assoc, ← List.flatten_append]
    exact h2.append_right _
  | _ => trivial

/-- A name of a tree is of an application in its term. -/
theorem trees_occurs {ts : List ir.tree.Term} {Ts : List Meaning.Term} (h : TreeTerms S ts Ts)
    {n : Nat} : n ∈ own ts → ∃ T ∈ Ts, ∃ f arguments providers,
      Meaning.Occurs T (.apply f n arguments providers) := by
  induction h using TreeTerms.rec (motive_1 := fun _ _ _ _ _ => True) with
  | nil => exact fun h => by simp [own] at h
  | @term S ts t others parts T _ hc ih _ =>
    intro hn
    unfold own at hn
    rw [List.filterMap_append, List.mem_append] at hn
    rcases hn with hn | hn
    · obtain ⟨U, hU, f, arguments, providers, ho⟩ := ih hn
      rcases List.mem_append.mp hU with hU | hU
      · exact ⟨U, by simp [hU], f, arguments, providers, ho⟩
      · exact ⟨T, by simp, f, arguments, providers, .part (composes_parts hc U hU) ho⟩
    · obtain ⟨t', ht', hf⟩ := List.mem_filterMap.mp hn
      rw [List.mem_singleton.mp ht'] at hf
      generalize t.form = form at hc hf
      cases hc with
      | apply =>
        obtain rfl := Option.some.inj hf
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), _, _, _, .self⟩
      | _ => cases hf
  | _ => trivial

/-! ## Names that numbering writes -/

theorem bind_iff {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    Std.bind x f = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

theorem ok_inj {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- What holds of a loop that ends. -/
theorem loop_partial {α β : Type} {body : α → Result (ControlFlow α β)} (inv : α → Prop)
    (post : β → Prop) (measure : α → Nat)
    (hcont : ∀ x y, inv x → body x = ok (cont y) → inv y ∧ measure y < measure x)
    (hdone : ∀ x z, inv x → body x = ok (done z) → post z) :
    ∀ (n : Nat) x z, measure x ≤ n → inv x → loop body x = ok z → post z := by
  have step : ∀ x z, loop body x = ok z → body x = ok (done z) ∨
      ∃ y, body x = ok (cont y) ∧ loop body y = ok z := by
    intro x z h
    rw [loop.eq_def, bind_iff] at h
    obtain ⟨r, hr, h⟩ := h
    cases r with
    | cont y => exact .inr ⟨y, hr, h⟩
    | done y => exact .inl (ok_inj h ▸ hr)
  intro n
  induction n with
  | zero =>
    intro x z hm hx h
    rcases step x z h with h | ⟨y, hy, -⟩
    · exact hdone x z hx h
    · have := (hcont x y hx hy).2
      omega
  | succ n ih =>
    intro x z hm hx h
    rcases step x z h with h | ⟨y, hy, h⟩
    · exact hdone x z hx h
    · obtain ⟨h1, h2⟩ := hcont x y hx hy
      exact ih y z (by omega) h1 h

theorem index_partial {α : Type} {s : Slice α} {i : Usize} {a : α}
    (h : Slice.index_usize s i = ok a) : s.val[i.val]? = some a := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · simp_all

theorem next_partial {i j : Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := UScalar.add_equiv i 1#usize
  rw [h] at this
  simpa using this.2.1

/-- What holds of a loop over a slice, where nothing stays nothing. -/
theorem each_partial {α ω : Type} (tree : Slice α) (step : Option ω → α → Result (Option ω))
    (inv : Nat → ω → Prop) (hnone : ∀ a, step none a = ok none)
    (hstep : ∀ i a w w', tree.val[i]? = some a → inv i w → step (some w) a = ok (some w') →
      inv (i + 1) w') {w : Option ω} {r : ω} (h0 : ∀ v, w = some v → inv 0 v)
    (h : loop (fun (w, i) => if i < Slice.len tree then do
        let a ← Slice.index_usize tree i
        let w1 ← step w a
        let i1 ← i + 1#usize
        ok (cont (w1, i1)) else ok (done w)) (w, 0#usize) = ok (some r)) :
    inv tree.val.length r := by
  refine loop_partial (body := fun (w, i) => if i < Slice.len tree then do
        let a ← Slice.index_usize tree i
        let w1 ← step w a
        let i1 ← i + 1#usize
        ok (cont (w1, i1)) else ok (done w))
    (fun q => q.2.val ≤ tree.val.length ∧ ∀ v, q.1 = some v → inv q.2.val v)
    (fun z => ∀ v, z = some v → inv tree.val.length v) (fun q => tree.val.length - q.2.val)
    ?_ ?_ _ _ _ (Nat.le_refl _) ⟨by simp, by simpa using h0⟩ h r rfl
  · rintro ⟨x, i⟩ ⟨y, j⟩ ⟨hi, hx⟩ hb
    simp only at hi hx hb
    split at hb
    · simp only [bind_iff, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨a, ha, w1, hw, i1, hi1, rfl, rfl⟩ := hb
      have ha := index_partial ha
      have hi1 := next_partial hi1
      have hlt := (List.getElem?_eq_some_iff.mp ha).1
      refine ⟨⟨by simp only; omega, fun v hv => ?_⟩, by simp only; omega⟩
      simp only at hv ⊢
      rw [hi1]
      cases x with
      | none => rw [hnone] at hw; simp_all
      | some w => exact hstep _ _ _ _ ha (hx w rfl) (hv ▸ hw)
    · simp at hb
  · rintro ⟨x, i⟩ z ⟨hi, hx⟩ hb
    simp only at hi hx hb
    split at hb
    · simp [bind_iff] at hb
    · next hlt =>
      have e : i.val = tree.val.length := by
        have : ¬ i.val < tree.val.length := by simpa using hlt
        omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← e, ← hb]
      exact hx

/-- The name of a term that is an application. -/
def termName : Term → Option Nat
  | .Apply a => some a.name.val
  | _ => none

/-- The names of the applications of terms. -/
def names (ns : List Node) : List Nat := ns.filterMap fun n => termName n.term

/-- The terms are more, with these names. -/
def Adds (a b : alloc.vec.Vec Node) (ns : List Nat) : Prop :=
  a.val <+: b.val ∧ (Small b → names b.val = names a.val ++ ns)

theorem Adds.same (a : alloc.vec.Vec Node) : Adds a a [] :=
  ⟨List.prefix_refl _, fun _ => by simp⟩

theorem Adds.trans {a b c : alloc.vec.Vec Node} {ns ms : List Nat} (h : Adds a b ns)
    (h' : Adds b c ms) : Adds a c (ns ++ ms) :=
  ⟨h.1.trans h'.1, fun hs => by
    rw [h'.2 hs, h.2 (small_before h'.1 hs), List.append_assoc]⟩

theorem pushed_partial {α : Type} {v r : alloc.vec.Vec α} {a : α}
    (h : math.vectors.pushed v a = ok r) (hv : v.val.length < Usize.max) : r.val = v.val ++ [a] := by
  obtain ⟨r', hr, h'⟩ := spec_imp_exists (pushed_spec v a hv)
  rw [h] at hr
  obtain rfl := ok_inj hr
  exact h'

theorem added_partial {α : Type} {v r : alloc.vec.Vec α} {a : α}
    (h : ir.numbering.added v a = ok r) : v.val <+: r.val ∧
      (r.val.length ≤ planning.sizes.SIZE.val → r.val = v.val ++ [a]) := by
  by_cases hv : v.val.length ≤ ir.numbering.ROOM.val
  · obtain ⟨r', hr, h1, -, h2, -⟩ := spec_imp_exists (added_spec v a hv)
    rw [h] at hr
    obtain rfl := ok_inj hr
    exact ⟨h1, h2⟩
  · unfold ir.numbering.added at h
    simp only [ir.numbering.ROOM, planning.sizes.SIZE] at *
    split at h
    · scalar_tac
    · obtain rfl := ok_inj h
      exact ⟨List.prefix_refl _, fun hs => by scalar_tac⟩

theorem push_adds {terms : alloc.vec.Vec Node} {scope : Usize} {ty : Ty} {term : Term}
    {w : ir.numbering.Written} (h : ir.numbering.push terms scope ty term = ok w) :
    Adds terms w.terms (termName term).toList := by
  unfold ir.numbering.push at h
  simp only [ty_clone, bind_iff, bind_ok, Result.ok.injEq] at h
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨h1, h2⟩ := added_partial hv
  refine ⟨h1, fun hs => ?_⟩
  simp only at hs ⊢
  rw [h2 hs]
  unfold names
  rw [List.filterMap_append]
  cases ht : termName term <;> simp [ht]

theorem put_term_adds {w w' : ir.numbering.Pending} {height : Usize} {ty : Ty} {term : Term}
    (h : ir.numbering.put_term w height ty term = ok (some w')) :
    Adds w.terms w'.terms (termName term).toList := by
  unfold ir.numbering.put_term at h
  simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at h
  obtain ⟨n, hn, _, _, _, _, rfl⟩ := h
  exact push_adds hn

theorem write_found_adds {terms : alloc.vec.Vec Node} {operator : ir.tree.ListOperator} {ty : Ty}
    {body : ir.numbering.Placed} {w : ir.numbering.Written}
    (h : ir.numbering.write_found terms operator ty body = ok w) : Adds terms w.terms [] := by
  unfold ir.numbering.write_found at h
  cases operator with
  | Find => exact push_adds h
  | _ =>
    obtain rfl := ok_inj h
    exact .same _

theorem quantity_partial {q : ir.tree.Quantity} {o : Option Usize} {t : Term}
    (h : ir.numbering.quantity q o = ok t) : termName t = none := by
  rw [quantity_eq] at h
  obtain rfl := ok_inj h
  rfl

theorem put_next_adds {w w' : ir.numbering.Pending} {known : ir.numbering.Known} {t : ir.tree.Term}
    (h : ir.numbering.put_next w known t = ok (some w')) :
    Adds w.terms w'.terms (formName t.form).toList := by
  obtain ⟨ty, form⟩ := t
  unfold ir.numbering.put_next at h
  cases form with
  | Boolean b => exact put_term_adds h
  | Number q =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_adds h
  | Ratio q =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_adds h
  | Read l => exact put_term_adds h
  | Binder k => exact put_term_adds h
  | Primitive op n =>
    simp only [ir.numbering.put_primitive] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | Junction b n =>
    simp only [ir.numbering.put_junction] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | Choose n =>
    simp only [ir.numbering.put_choose] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
        exact put_term_adds h
      · simp at h
    · simp at h
  | Veto m => exact put_term_adds h
  | Probe =>
    simp only [ir.numbering.put_probe] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | Own => exact put_term_adds h
  | Implicit g => exact put_term_adds h
  | Project label ds =>
    simp only [ir.numbering.put_project] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | List n =>
    simp only [ir.numbering.put_list] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | End last =>
    simp only [ir.numbering.put_end] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | Each op b =>
    simp only [ir.numbering.put_each, ir.numbering.put_operator] at h
    split at h
    · split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, found, hf, _, -, h⟩ := h
        exact (write_found_adds hf).trans (put_term_adds h)
      · simp at h
    · simp at h
  | Quantity q =>
    simp only [ir.numbering.put_quantity] at h
    split at h
    · split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, t, ht, h⟩ := h
        have := put_term_adds h
        rwa [quantity_partial ht] at this
      · simp at h
    · simp only [bind_iff] at h
      obtain ⟨t, ht, h⟩ := h
      have := put_term_adds h
      rwa [quantity_partial ht] at this
  | Magnitude F u =>
    simp only [ir.numbering.put_magnitude] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | Keep op n j =>
    simp only [ir.numbering.put_keep] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_adds h
    · simp at h
  | Fresh f =>
    simp only [ir.numbering.put_fresh, ir.numbering.put_made] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      split at h
      · split at h
        · simp only [bind_iff] at h
          obtain ⟨_, -, _, -, h⟩ := h
          exact put_term_adds h
        · simp at h
      · exact put_term_adds h
    · simp at h
  | Sum s =>
    simp only [ir.numbering.put_sum, ir.numbering.put_placed_sum, ir.numbering.put_total] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      split at h
      · split at h
        · simp only [bind_iff] at h
          obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
          exact put_term_adds h
        · simp at h
      · split at h
        · simp only [bind_iff] at h
          obtain ⟨_, -, _, -, h⟩ := h
          exact put_term_adds h
        · simp at h
    · simp at h
  | Apply a =>
    simp only [ir.numbering.put_apply, bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    cases o with
    | none => simp at h
    | some height =>
      simp only [bind_iff] at h
      obtain ⟨bound, -, h⟩ := h
      unfold ir.numbering.put_bound at h
      cases bound with
      | none => simp at h
      | some bound =>
        simp only [bind_iff] at h
        obtain ⟨_, -, h⟩ := h
        exact put_term_adds h
  | Text t =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_adds h
  | Date d => exact put_term_adds h
  | Time d => exact put_term_adds h
  | Instant => exact put_term_adds h

/-- A loop over a slice that adds names for every element. -/
theorem each_adds {α ω : Type} (tree : Slice α) (step : Option ω → α → Result (Option ω))
    (terms : ω → alloc.vec.Vec Node) (ns : α → List Nat) (hnone : ∀ a, step none a = ok none)
    (hstep : ∀ a w w', step (some w) a = ok (some w') → Adds (terms w) (terms w') (ns a))
    {w r : ω}
    (h : loop (fun (w, i) => if i < Slice.len tree then do
        let a ← Slice.index_usize tree i
        let w1 ← step w a
        let i1 ← i + 1#usize
        ok (cont (w1, i1)) else ok (done w)) (some w, 0#usize) = ok (some r)) :
    Adds (terms w) (terms r) (tree.val.flatMap ns) := by
  have := each_partial tree step
    (fun i v => Adds (terms w) (terms v) ((tree.val.take i).flatMap ns)) hnone
    (fun i a v v' ha hi hv => by
      rw [List.take_add_one, ha, List.flatMap_append]
      simpa using hi.trans (hstep a v v' hv))
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      simpa using Adds.same (terms w)) h
  rwa [List.take_length] at this

theorem put_all_adds {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {tree : Slice ir.tree.Term} {w : ir.numbering.Pending}
    (h : ir.numbering.put_all terms scope known tree = ok (some w)) :
    Adds terms w.terms (own tree.val) := by
  have := each_adds tree
    (fun w t => ir.numbering.then_put w { bodies := known.bodies, literals := known.literals } t)
    (·.terms) (fun t => (formName t.form).toList) (fun _ => rfl)
    (fun t v v' hv => put_next_adds hv) h
  have e : own tree.val = tree.val.flatMap fun t => (formName t.form).toList := by
    unfold own
    generalize tree.val = ts
    induction ts with
    | nil => rfl
    | cons t ts ih => cases hf : formName t.form <;> simp [hf, ih]
  rw [e]
  exact this

theorem write_adds {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {tree : Slice ir.tree.Term} {w : ir.numbering.Written}
    (h : ir.numbering.write terms scope known tree = ok (some w)) :
    Adds terms w.terms (own tree.val) := by
  unfold ir.numbering.write at h
  rw [bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some v =>
    have := put_all_adds ho
    simp only [ir.numbering.only] at h
    split at h
    · simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      exact this
    · simp at h

/-- The names of a tree, if there is one. -/
def ownOf (x : Option (alloc.vec.Vec ir.tree.Term)) : List Nat :=
  match x with
  | none => []
  | some e => own e.val

theorem write_default_adds {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {x : Option (alloc.vec.Vec ir.tree.Term)} {w : ir.numbering.WrittenDefault}
    (h : ir.numbering.write_default terms scope known x = ok (some w)) :
    Adds terms w.terms (ownOf x) := by
  unfold ir.numbering.write_default at h
  cases x with
  | none =>
    simp only [Result.ok.injEq, Option.some.injEq] at h
    subst h
    exact .same _
  | some e =>
    simp only [bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => simp at h
    | some v =>
      simp only [Result.ok.injEq, Option.some.injEq] at h
      subst h
      have := write_adds ho
      rwa [deref_val] at this

theorem write_predicates_adds {terms : alloc.vec.Vec Node} {scope : Usize}
    {known : ir.numbering.Known} {list : Slice ir.tree.Predicate} {w : ir.numbering.WrittenPredicates}
    (h : ir.numbering.write_predicates terms scope known list = ok (some w)) :
    Adds terms w.terms (list.val.flatMap fun c => own c.condition.val) := by
  refine each_adds list (fun w c => ir.numbering.then_predicate w scope
    { bodies := known.bodies, literals := known.literals } c) (·.terms)
    (fun c => own c.condition.val) (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_predicate, ir.numbering.write_predicate, bind_iff] at hv
  obtain ⟨o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, rfl⟩ := hv
    have := write_adds ho
    rwa [deref_val] at this

theorem write_providers_adds {terms : alloc.vec.Vec Node} {scope : Usize}
    {known : ir.numbering.Known} {list : Slice ir.tree.Provider} {w : ir.numbering.WrittenProviders}
    (h : ir.numbering.write_providers terms scope known list = ok (some w)) :
    Adds terms w.terms (list.val.flatMap fun b => own b.term.val) := by
  refine each_adds list (fun w c => ir.numbering.then_provider w scope
    { bodies := known.bodies, literals := known.literals } c) (·.terms)
    (fun b => own b.term.val) (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_provider, ir.numbering.write_provider, bind_iff] at hv
  obtain ⟨o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, rfl⟩ := hv
    have := write_adds ho
    rwa [deref_val] at this

theorem write_implicits_adds {terms : alloc.vec.Vec Node}
    {literals : Slice (alloc.vec.Vec Usize)} {list : Slice ir.tree.Implicit}
    {w : ir.numbering.WrittenImplicits}
    (h : ir.numbering.write_implicits terms literals list = ok (some w)) :
    Adds terms w.terms (list.val.flatMap fun i => own i.root.val) := by
  unfold ir.numbering.write_implicits at h
  rw [bind_iff] at h
  obtain ⟨s, -, h⟩ := h
  refine each_adds list (fun w c => ir.numbering.then_implicit w
    { bodies := s, literals } c) (·.terms)
    (fun i => own i.root.val) (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_implicit, ir.numbering.write_implicit, bind_iff] at hv
  obtain ⟨o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, _, -, rfl⟩ := hv
    have := write_adds ho
    rwa [deref_val] at this

theorem write_scales_adds {w w' : ir.numbering.WrittenScales} {site : ir.numbering.Site}
    {list : Slice ir.tree.DefinedScale} (h : ir.numbering.write_scales w site list = ok (some w')) :
    Adds w.terms w'.terms (list.val.flatMap fun s => own s.term.val) := by
  refine each_adds list (fun w c => ir.numbering.then_scale w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    (fun s => own s.term.val) (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_scale, ir.numbering.write_scale, bind_iff] at hv
  obtain ⟨o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, rfl⟩ := hv
    have := write_adds ho
    rwa [deref_val] at this

theorem write_literals_adds {terms : alloc.vec.Vec Node} {site : ir.numbering.Site}
    {list : Slice ir.tree.Literal} {w : ir.numbering.WrittenLiterals}
    (h : ir.numbering.write_literals terms site list = ok (some w)) :
    Adds terms w.terms (list.val.flatMap fun l => own l.terms.val) := by
  refine each_adds list (fun w c => ir.numbering.then_literal w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    (fun l => own l.terms.val) (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_literal, ir.numbering.write_literal, bind_iff] at hv
  obtain ⟨o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, rfl⟩ := hv
    have := write_adds ho
    rwa [deref_val] at this

theorem write_bodies_adds {terms : alloc.vec.Vec Node} {literals : Slice (alloc.vec.Vec Usize)}
    {first : Usize} {list : Slice ir.tree.Body} {w : ir.numbering.WrittenBodies}
    (h : ir.numbering.write_bodies terms literals first list = ok (some w)) :
    Adds terms w.terms (list.val.flatMap fun b => own b.terms.val) := by
  refine each_adds list (fun w c => ir.numbering.then_body w literals first (Slice.len list) c)
    (·.terms) (fun b => own b.terms.val) (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_body, ir.numbering.write_body, bind_iff] at hv
  obtain ⟨_, -, _, -, _, -, o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, _, -, rfl⟩ := hv
    have := write_adds ho
    rwa [deref_val] at this

/-- The names of the trees of a parameter. -/
def parameterNames (x : ir.tree.Parameter) : List Nat :=
  ownOf x.default ++ (ownOf x.owner ++ x.predicates.val.flatMap fun c => own c.condition.val)

theorem write_rules_adds {terms : alloc.vec.Vec Node} {site : ir.numbering.Site} {scope : Usize}
    {x : ir.tree.Parameter} {w : ir.numbering.WrittenRules}
    (h : ir.numbering.write_rules terms site scope x = ok (some w)) :
    Adds terms w.terms (parameterNames x) := by
  simp only [ir.numbering.write_rules, bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some d =>
    refine (write_default_adds ho).trans ?_
    simp only [ir.numbering.write_owner, bind_iff] at h
    obtain ⟨o', ho', h⟩ := h
    cases o' with
    | none => simp at h
    | some d' =>
      refine (write_default_adds ho').trans ?_
      simp only [bind_iff] at h
      obtain ⟨o2, ho2, h⟩ := h
      cases o2 with
      | none => simp at h
      | some d2 =>
        simp only [Result.ok.injEq, Option.some.injEq] at h
        subst h
        have := write_predicates_adds ho2
        rwa [deref_val] at this

theorem write_parameters_adds {w w' : ir.numbering.Writing} {site : ir.numbering.Site}
    {list : Slice ir.tree.Parameter}
    (h : ir.numbering.write_parameters w site list = ok (some w')) :
    Adds w.terms w'.terms (list.val.flatMap parameterNames) := by
  refine each_adds list (fun w c => ir.numbering.then_parameter w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    parameterNames (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_parameter, ir.numbering.write_parameter, bind_iff] at hv
  obtain ⟨n, hn, g, hg, o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := hv
    have := ((push_adds hn).trans (push_adds hg)).trans (write_rules_adds ho)
    simpa [termName] using this

theorem write_outlets_adds {w : Option ir.numbering.Writing} {w' : ir.numbering.Writing}
    {site : ir.numbering.Site} {list : Slice ir.tree.Outlet}
    (h : ir.numbering.write_outlets w site list = ok (some w')) :
    ∃ v, w = some v ∧ Adds v.terms w'.terms (list.val.flatMap fun o => own o.body.val) := by
  cases w with
  | none =>
    have := each_partial list (fun w c => ir.numbering.then_outlet w
      { definition := site.definition, scope := site.scope,
        known := { bodies := site.known.bodies, literals := site.known.literals } } c)
      (fun _ _ => False) (fun _ => rfl) (fun _ _ _ _ _ hf _ => hf) (fun v hv => by cases hv) h
    exact this.elim
  | some v =>
    refine ⟨v, rfl, each_adds list (fun w c => ir.numbering.then_outlet w
      { definition := site.definition, scope := site.scope,
        known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
      (fun o => own o.body.val) (fun _ => rfl) (fun c v v' hv => ?_) h⟩
    simp only [ir.numbering.then_outlet, ir.numbering.write_outlet, bind_iff] at hv
    obtain ⟨o, ho, hv⟩ := hv
    cases o with
    | none => simp at hv
    | some x =>
      simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
      obtain ⟨_, -, _, -, rfl⟩ := hv
      have := write_adds ho
      rwa [deref_val] at this

/-! ## The applications that numbering lists -/

/-- The name of the application at a place. -/
def nameAt (ns : List Node) (e : Usize) : Option Nat := (ns[e.val]?).bind fun n => termName n.term

theorem name_before {a b : List Node} (h : a <+: b) {e : Usize} {n : Nat}
    (hn : nameAt a e = some n) : nameAt b e = some n := by
  unfold nameAt at *
  obtain ⟨node, hnode, ht⟩ := Option.bind_eq_some_iff.mp hn
  rw [at_prefix h hnode]
  exact ht

theorem names_before {a b : List Node} (h : a <+: b) {es : List Usize} {ns : List Nat}
    (hn : es.map (nameAt a) = ns.map some) : es.map (nameAt b) = ns.map some := by
  rw [← hn]
  refine List.map_congr_left fun e he => ?_
  have : nameAt a e ∈ ns.map some := hn ▸ List.mem_map_of_mem he
  obtain ⟨n, -, hn'⟩ := List.mem_map.mp this
  rw [← hn', name_before h hn'.symm]

theorem is_apply_eq (n : Node) : ir.numbering.is_apply n = ok (termName n.term).isSome := by
  unfold ir.numbering.is_apply
  cases n.term <;> rfl

theorem applications_names {terms : Slice Node} {first : Usize} {v : alloc.vec.Vec Usize}
    (hf : first.val ≤ terms.val.length)
    (h : ir.numbering.applications_from terms first = ok v) :
    v.val.map (nameAt terms.val) = (names (terms.val.drop first.val)).map some := by
  unfold ir.numbering.applications_from ir.numbering.applications_from_loop at h
  refine loop_partial (body := fun (applications, e) =>
      ir.numbering.applications_from_loop.body terms applications e)
    (fun q => first.val ≤ q.2.val ∧ q.2.val ≤ terms.val.length ∧
      q.1.val.length ≤ q.2.val ∧
      q.1.val.map (nameAt terms.val) =
        (names ((terms.val.take q.2.val).drop first.val)).map some)
    (fun z => z.val.map (nameAt terms.val) = (names (terms.val.drop first.val)).map some)
    (fun q => terms.val.length - q.2.val) ?_ ?_ _
    (alloc.vec.Vec.new Usize, first) v (Nat.le_refl _)
    ⟨Nat.le_refl _, hf, by simp, by simp [names]⟩ h
  · rintro ⟨x, e⟩ ⟨y, e'⟩ ⟨h1, h2, h3, h4⟩ hb
    simp only at h1 h2 h3 h4
    simp only [ir.numbering.applications_from_loop.body] at hb
    split at hb
    · simp only [is_apply_eq, bind_iff, Result.ok.injEq, ControlFlow.cont.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨node, hn, b, rfl, y', hy, i, hi, rfl, rfl⟩ := hb
      have hn := index_partial hn
      have hi := next_partial hi
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      have hmax := terms.property
      have hd : names ((terms.val.take (e.val + 1)).drop first.val) =
          names ((terms.val.take e.val).drop first.val) ++ (termName node.term).toList := by
        rw [List.take_add_one, hn,
          List.drop_append_of_le_length (by rw [List.length_take]; omega)]
        unfold names
        rw [List.filterMap_append]
        cases ht : termName node.term <;> simp [ht]
      refine ⟨⟨by simp only; omega, by simp only; omega, ?_, ?_⟩, by simp only; omega⟩
      · cases ht : termName node.term with
        | none =>
          simp only [ht, Option.isSome_none, Bool.false_eq_true, ite_false, Result.ok.injEq] at hy
          subst hy
          simp only
          omega
        | some n =>
          simp only [ht, Option.isSome_some, ite_true] at hy
          have := pushed_partial hy (by omega)
          simp only [this, List.length_append, List.length_singleton]
          omega
      · simp only
        rw [hi, hd]
        cases ht : termName node.term with
        | none =>
          simp only [ht, Option.isSome_none, Bool.false_eq_true, ite_false, Result.ok.injEq] at hy
          subst hy
          simpa using h4
        | some n =>
          simp only [ht, Option.isSome_some, ite_true] at hy
          rw [pushed_partial hy (by omega)]
          simp [h4, nameAt, hn, ht]
    · simp at hb
  · rintro ⟨x, e⟩ z ⟨h1, h2, h3, h4⟩ hb
    simp only at h1 h2 h3 h4
    simp only [ir.numbering.applications_from_loop.body] at hb
    split at hb
    · simp [bind_iff] at hb
    · next hlt =>
      have e' : e.val = terms.val.length := by
        have : ¬ e.val < terms.val.length := by simpa using hlt
        omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← hb, h4, e', List.take_length]

/-- The applications from terms on are those of the names that are added. -/
theorem applications_added {a b : alloc.vec.Vec Node} {ns : List Nat} {v : alloc.vec.Vec Usize}
    (h : Adds a b ns) (hs : Small b)
    (hv : ir.numbering.applications_from (alloc.vec.Vec.deref b) (alloc.vec.Vec.len a) = ok v) :
    v.val.map (nameAt b.val) = ns.map some := by
  have hl := h.1.length_le
  have hv := applications_names (by simpa using hl) hv
  rw [deref_val] at hv
  obtain ⟨more, hm⟩ := h.1
  have hn := h.2 hs
  rw [hv]
  unfold names at hn ⊢
  rw [← hm, List.filterMap_append, List.append_cancel_left_eq] at hn
  rw [← hm]
  simp [hn]

/-! ## Definitions -/

/-- The names of the trees of a definition. -/
def definitionNames (d : ir.tree.Definition) : List Nat :=
  (d.bodies.val.flatMap fun b => own b.terms.val) ++ ((d.parameters.val.flatMap parameterNames) ++
    ((d.outlets.val.flatMap fun o => own o.body.val) ++
      ((d.providers.val.flatMap fun b => own b.term.val) ++
        ((d.scales.val.flatMap fun s => own s.term.val) ++
          d.literals.val.flatMap fun l => own l.terms.val))))

/-- The definition is written last, with the applications of these names. -/
def Finished (start : alloc.vec.Vec Node) (first : Usize) (before : alloc.vec.Vec Definition)
    (ns : List Nat) (terms : alloc.vec.Vec Node) (definitions : alloc.vec.Vec Definition) : Prop :=
  Adds start terms ns ∧ ∃ D v, definitions.val = before.val ++ [D] ∧ D.applications = v ∧
    ir.numbering.applications_from (alloc.vec.Vec.deref terms) first = ok v

theorem Finished.earlier {a b terms : alloc.vec.Vec Node} {first : Usize}
    {before definitions : alloc.vec.Vec Definition} {ns ms : List Nat} (h : Adds a b ns)
    (h' : Finished b first before ms terms definitions) :
    Finished a first before (ns ++ ms) terms definitions :=
  ⟨h.trans h'.1, h'.2⟩

theorem finish_literals_adds {before : ir.numbering.Before} {site : ir.numbering.Site} {first : Usize}
    {rest : ir.numbering.Rest} {terms : alloc.vec.Vec Node} {d : ir.tree.Definition}
    {w : ir.numbering.Finished} (hb : before.definitions.val.length < Usize.max)
    (h : ir.numbering.finish_literals before site first rest terms d = ok (some w)) :
    Finished terms first before.definitions (d.literals.val.flatMap fun l => own l.terms.val)
      w.terms w.definitions := by
  simp only [ir.numbering.finish_literals, bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some x =>
    have ha := write_literals_adds ho
    rw [deref_val] at ha
    simp only [ir.numbering.with_definition, bind_iff, Result.ok.injEq, Option.some.injEq] at h
    obtain ⟨_, -, _, -, _, -, v, hv, ds, hds, rfl⟩ := h
    exact ⟨ha, _, v, pushed_partial hds hb, rfl, hv⟩

theorem finish_definition_adds {before : ir.numbering.Before} {site : ir.numbering.Site} {first : Usize}
    {rest : ir.numbering.Rest} {terms : alloc.vec.Vec Node} {d : ir.tree.Definition}
    {w : ir.numbering.Finished} (hb : before.definitions.val.length < Usize.max)
    (h : ir.numbering.finish_definition before site first rest terms d = ok (some w)) :
    Finished terms first before.definitions ((d.scales.val.flatMap fun s => own s.term.val) ++
      d.literals.val.flatMap fun l => own l.terms.val) w.terms w.definitions := by
  simp only [ir.numbering.finish_definition, bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some x =>
    have ha := write_scales_adds ho
    rw [deref_val] at ha
    exact Finished.earlier ha
      (finish_literals_adds (before := { before with scales := x.scales }) hb h)

theorem write_bindings_adds {before : ir.numbering.Before} {site : ir.numbering.Site} {first : Usize}
    {writing : ir.numbering.Writing} {d : ir.tree.Definition}
    {w : ir.numbering.Finished} (hb : before.definitions.val.length < Usize.max)
    (h : ir.numbering.write_bindings before site first writing d = ok (some w)) :
    Finished writing.terms first before.definitions
      ((d.providers.val.flatMap fun b => own b.term.val) ++
        ((d.scales.val.flatMap fun s => own s.term.val) ++
          d.literals.val.flatMap fun l => own l.terms.val)) w.terms w.definitions := by
  simp only [ir.numbering.write_bindings, bind_iff] at h
  obtain ⟨_, -, o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some x =>
    have ha := write_providers_adds ho
    rw [deref_val] at ha
    exact Finished.earlier ha (finish_definition_adds hb h)

theorem write_rest_adds {before : ir.numbering.Before} {scopes : ir.numbering.Scopes}
    {written : ir.numbering.WrittenBodies} {literals : Slice (alloc.vec.Vec Usize)} {first : Usize}
    {d : ir.tree.Definition} {w : ir.numbering.Finished}
    (hb : before.definitions.val.length < Usize.max)
    (h : ir.numbering.write_rest before scopes written literals first d = ok (some w)) :
    Finished written.terms first before.definitions ((d.parameters.val.flatMap parameterNames) ++
      ((d.outlets.val.flatMap fun o => own o.body.val) ++
        ((d.providers.val.flatMap fun b => own b.term.val) ++
          ((d.scales.val.flatMap fun s => own s.term.val) ++
            d.literals.val.flatMap fun l => own l.terms.val)))) w.terms w.definitions := by
  simp only [ir.numbering.write_rest, bind_iff] at h
  obtain ⟨_, -, x, hx, o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some y =>
    obtain ⟨v, rfl, h2⟩ := write_outlets_adds ho
    have h1 := write_parameters_adds hx
    rw [deref_val] at h1 h2
    exact Finished.earlier h1 (Finished.earlier h2 (write_bindings_adds hb h))

theorem write_definition_adds {w w' : ir.numbering.Numbering} {d : ir.tree.Definition}
    (hb : w.definitions.val.length < Usize.max)
    (h : ir.numbering.write_definition w d = ok (some w')) :
    Finished w.terms (alloc.vec.Vec.len w.terms) w.definitions (definitionNames d) w'.terms
      w'.definitions := by
  simp only [ir.numbering.write_definition, bind_iff] at h
  obtain ⟨_, -, _, -, o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some x =>
    obtain ⟨f, hf, h⟩ := bind_iff.mp h
    cases f with
    | none => simp [ir.numbering.with_literals] at h
    | some f =>
      simp only [ir.numbering.with_literals, bind_iff, Result.ok.injEq, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      have h1 := write_bodies_adds ho
      rw [deref_val] at h1
      exact Finished.earlier h1 (write_rest_adds hb hf)

/-- The definitions have the applications of the names of their trees. -/
def Listing (list : List ir.tree.Definition) (terms : List Node) (definitions : List Definition) :
    Prop := ∀ (j : Nat) D d, definitions[j]? = some D → list[j]? = some d →
  D.applications.val.map (nameAt terms) = (definitionNames d).map some

theorem write_definitions_adds {w w' : ir.numbering.Numbering} {list : Slice ir.tree.Definition}
    (hw : w.definitions.val = [])
    (h : ir.numbering.write_definitions w list = ok (some w')) (hs : Small w'.terms) :
    Listing list.val w'.terms.val w'.definitions.val := by
  have := each_partial list (fun w c => ir.numbering.then_definition w c)
    (fun i v => v.definitions.val.length = i ∧
      (Small v.terms → Listing list.val v.terms.val v.definitions.val))
    (fun _ => rfl) (fun i a v v' ha hi hv => by
      obtain ⟨hi, hl⟩ := hi
      have hlt := (List.getElem?_eq_some_iff.mp ha).1
      have hmax := list.property
      obtain ⟨hadd, D, x, hD, hx, happ⟩ := write_definition_adds (by omega) hv
      refine ⟨by simp [hD, hi], fun hsm j E d hE hd => ?_⟩
      rw [hD] at hE
      rcases snoc_cases hi hE with ⟨-, hE⟩ | ⟨rfl, rfl⟩
      · exact names_before hadd.1 (hl (small_before hadd.1 hsm) j E d hE hd)
      · rw [ha] at hd
        obtain rfl := Option.some.inj hd
        rw [hx]
        exact applications_added hadd hsm happ)
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      rw [hw]
      exact ⟨rfl, fun _ j D d hD => by simp at hD⟩) h
  exact this.2 hs

/-- The applications that a program lists have the names of the tree. -/
theorem number_names {t : ir.tree.Program} {p : Program} (h : ir.numbering.number t = ok (some p))
    (hs : Small p.terms) : Listing t.definitions.val p.terms.val p.definitions.val ∧
      p.applications.val.map (nameAt p.terms.val) =
        (t.implicits.val.flatMap fun i => own i.root.val).map some := by
  simp only [ir.numbering.number, bind_iff] at h
  obtain ⟨b, -, h⟩ := h
  cases b with
  | false => simp at h
  | true =>
  simp only [ite_true, ir.numbering.write_program, bind_iff] at h
  obtain ⟨_, -, _, -, o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some w =>
    simp only [ir.numbering.number_after, bind_iff] at h
    obtain ⟨r, hr, h⟩ := h
    cases r with
    | none => simp at h
    | some r =>
      simp only [ir.numbering.written, bind_iff, Result.ok.injEq, Option.some.injEq] at h
      obtain ⟨v, hv, _, -, rfl⟩ := h
      have ha := write_implicits_adds hr
      rw [deref_val] at ha
      simp only at hs ⊢
      have hl := write_definitions_adds rfl ho (small_before ha.1 hs)
      rw [deref_val] at hl
      exact ⟨fun j D d hD hd => names_before ha.1 (hl j D d hD hd), applications_added ha hs hv⟩

/-- The names of listed applications are their places. -/
theorem listed_names {p : Program} {es : List Usize} {d : Option Usize} {ns : List Nat}
    (h : ApplicationsListed p es d) (hn : es.map (nameAt p.terms.val) = ns.map some) :
    ns = List.range es.length := by
  have hlen : es.length = ns.length := by simpa using congrArg List.length hn
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < es.length := by omega
  obtain ⟨node, _, a, hnode, -, -, ht, ha⟩ := h i _ (List.getElem?_eq_getElem hi)
  have := congrArg (fun l => l[i]?) hn
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1,
    Option.map_some, Option.some.injEq] at this
  simp only [nameAt, hnode, Option.bind_some, ht, termName, Option.some.injEq] at this
  simp [← this, ha]

/-! ## Terms of an accepted program -/

open WrittenTypes

variable {p : Program} {P : Meaning.Program}

/-- The term is written for a term of the scope of a body. -/
def Bodied (p : Program) (t : Meaning.Term) : Prop :=
  ∃ count e node x d, WrittenTerm p count e t ∧ p.terms.val[e.val]? = some node ∧
    p.scopes.val[node.scope.val]? = some (Scope.Body x d)

theorem bodied_scope {count : Nat} {e s x d : Usize} {t : Meaning.Term}
    (hs : p.scopes.val[s.val]? = some (Scope.Body x d)) (he : HasScope p e s)
    (hw : WrittenTerm p count e t) : Bodied p t := by
  obtain ⟨node, hn, rfl, -⟩ := he
  exact ⟨count, e, node, x, d, hw, hn, hs⟩

/-- A part of a term of a body is one. -/
theorem bodied_part (hp : Premises p) {t u : Meaning.Term} (h : Bodied p t) (hu : u ∈ t.parts) :
    Bodied p u := by
  obtain ⟨count, e, node, x, d, hw, hn, hs⟩ := h
  have hf := form_at hw hn
  obtain ⟨⟨scope', hs', hparts, hsc⟩, -⟩ := premises_term hp hn
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  have part : ∀ {a u}, a ∈ parts node.term → WrittenTerm p count a u → Bodied p u :=
    fun ha hw => bodied_scope hs (hparts _ ha) hw
  have list : ∀ {es : List Usize} {ts : List Meaning.Term}, (∀ a ∈ es, a ∈ parts node.term) →
      List.Forall₂ (WrittenTerm p count) es ts → u ∈ ts → Bodied p u := by
    intro es ts hes hts hu
    obtain ⟨a, ha, hw⟩ := forall_mem hts hu
    exact part (hes a ha) hw
  have body : ∀ {a : Each} {u}, node.term = .Each a → WrittenTerm p count a.body u →
      Bodied p u := by
    intro a u ht hw
    rw [ht] at hsc
    obtain ⟨⟨d', hd', hsd⟩, -, hb, -⟩ := hsc
    exact bodied_scope hsd hb hw
  generalize hterm : node.term = term at *
  cases hf with
  | primitive _ hts => exact list (fun a ha => ha) hts hu
  | junction hts => exact list (fun a ha => ha) hts hu
  | list hts => exact list (fun a ha => ha) hts hu
  | choose hd' hbs =>
    simp only [Meaning.Term.parts, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | ⟨x, hx, hu⟩
    · exact part (by simp [parts]) hd'
    · obtain ⟨b, hb, h1, h2⟩ := forall_mem hbs hx
      rcases hu with rfl | rfl
      · refine part ?_ h1
        simp only [parts, List.mem_cons, List.mem_flatMap]
        exact .inr ⟨b, hb, by simp⟩
      · refine part ?_ h2
        simp only [parts, List.mem_cons, List.mem_flatMap]
        exact .inr ⟨b, hb, by simp⟩
  | isVeto ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | project ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | end' ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | magnitude ha =>
    obtain rfl := List.mem_singleton.mp hu
    exact part (by simp [parts]) ha
  | quantity hω => exact list (fun a ha => ha) hω hu
  | keep _ hts => exact list (fun a ha => by simp [parts, ha]) hts hu
  | fresh _ hts hω =>
    rcases List.mem_append.mp hu with hu | hu
    · exact list (fun a ha => by simp only [parts, List.mem_append]; exact .inr ha) hω hu
    · exact list (fun a ha => by simp only [parts, List.mem_append]; exact .inl ha) hts hu
  | each _ hl hb =>
    simp only [Meaning.Term.parts, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact part (by simp [parts]) hl
    · exact body rfl hb
  | loose _ hl hb =>
    simp only [Meaning.Term.parts, Option.toList, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact part (by simp [parts]) hl
    · exact body rfl hb
  | @total a F o ω t b hop hω hl hb =>
    simp only [Meaning.Term.parts, Option.toList, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · simp only at hsc
      obtain ⟨-, -, -, -, hsc⟩ := hsc
      rw [hop] at hsc
      exact bodied_scope hs hsc.2 hω
    · exact part (by simp [parts]) hl
    · exact body rfl hb
  | apply => exact absurd rfl (hsc.1.1 x d)
  | _ => simp [Meaning.Term.parts] at hu

/-- No application is in a body. -/
theorem bodied_flat (hp : Premises p) {t : Meaning.Term} (h : Bodied p t) : Flat t := by
  intro f n arguments providers ho
  generalize hu : Meaning.Term.apply f n arguments providers = u at ho
  induction ho with
  | self =>
    subst hu
    obtain ⟨count, e, node, x, d, hw, hn, hs⟩ := h
    obtain ⟨node', a, hn', ht, -⟩ := written_apply hw
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    obtain ⟨⟨scope, hs', -, hsc⟩, -⟩ := premises_term hp hn
    rw [hs] at hs'
    obtain rfl := Option.some.inj hs'
    rw [ht] at hsc
    exact absurd rfl (hsc.1.1 x d)
  | part hs _ ih => exact ih (bodied_part hp h hs) hu

theorem occurs_inside (hp : Premises p) {d : Option Nat} {t u : Meaning.Term}
    (ho : Meaning.Occurs t u) : Inside p d t → Inside p d u ∨ Flat u := by
  induction ho with
  | self => exact .inl
  | part hs ho ih =>
    intro h
    rcases inside_part hp h hs with h | h
    · exact ih h
    · exact .inr (flat_occurs ho h)

theorem inside_good (hp : Premises p) {d : Option Nat} {t : Meaning.Term} (h : Inside p d t) :
    Good t := by
  intro s ho
  rcases occurs_inside hp ho h with hi | hf
  · obtain ⟨e, node, scope, hw, hn, hs, hd⟩ := hi
    have hf := form_at hw hn
    obtain ⟨⟨scope', hs', -, hsc⟩, -⟩ := premises_term hp hn
    have body : ∀ {a : Each} {u}, node.term = .Each a →
        WrittenTerm p (countAtD p d) a.body u → Flat u := by
      intro a u ht hw
      rw [ht] at hsc
      obtain ⟨⟨d', hd', hsd⟩, -, hb, -⟩ := hsc
      exact bodied_flat hp (bodied_scope hsd hb hw)
    constructor
    · intro b hb
      generalize hterm : node.term = term at hf
      cases hf with
      | each _ _ h => obtain rfl := Option.some.inj hb; exact body hterm h
      | loose _ _ h => obtain rfl := Option.some.inj hb; exact body hterm h
      | total _ _ _ h => obtain rfl := Option.some.inj hb; exact body hterm h
      | _ => cases hb
    · rintro f n arguments providers rfl x hx hxl
      obtain ⟨node', a, hn', ht, ha, -, hargs, -⟩ := written_apply hw
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [ht] at hsc
      obtain ⟨-, -, callee, hc, hasc, -⟩ := hsc
      obtain ⟨b, hb, hlit, -, -, h2⟩ := forall_mem hargs hx
      obtain ⟨-, h4, -⟩ := hasc b hb
      exact literal_flat hp (h4 (hlit.trans hxl)) (h2 hxl callee (ha ▸ hc))
  · constructor
    · intro b hb
      refine flat_part hf ?_
      cases s with
      | each => obtain rfl := Option.some.inj hb; simp [Meaning.Term.parts]
      | total => obtain rfl := Option.some.inj hb; simp [Meaning.Term.parts]
      | _ => cases hb
    · rintro f n arguments providers rfl
      exact absurd .self (hf _ _ _ _)

/-! ## Names are distinct -/

/-- What has keys in a list of distinct ones is no more than what there is. -/
theorem keyed_subperm {α κ : Type} [DecidableEq κ] (key : α → κ) (g : α → List Nat) :
    ∀ (ks : List κ) (xs : List α), ks.Nodup →
      (ks.flatMap fun k => (xs.filter fun x => key x = k).flatMap g).Subperm (xs.flatMap g)
  | [], xs, _ => (List.nil_sublist _).subperm
  | k :: ks, xs, hk => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hk
    have ih := keyed_subperm key g ks (xs.filter fun x => !decide (key x = k)) hks
    have e : (ks.flatMap fun j => (xs.filter fun x => key x = j).flatMap g) =
        ks.flatMap fun j => ((xs.filter fun x => !decide (key x = k)).filter
          fun x => key x = j).flatMap g := by
      refine List.flatMap_congr fun j hj => ?_
      rw [List.filter_filter]
      congr 1
      refine List.filter_congr fun x _ => ?_
      by_cases hx : key x = j
      · have : key x ≠ k := fun h => hk (h ▸ hx ▸ hj)
        simp [hx ▸ this, hx]
      · simp [hx]
    rw [List.flatMap_cons, e]
    refine (((List.Subperm.refl _).append ih)).trans ?_
    rw [← List.flatMap_append]
    exact ((List.filter_append_perm (fun x => decide (key x = k)) xs).flatMap_right g).subperm

theorem flat_map_subperm {α : Type} {g h : α → List Nat} : ∀ (xs : List α),
    (∀ x ∈ xs, (g x).Subperm (h x)) → (xs.flatMap g).Subperm (xs.flatMap h)
  | [], _ => .refl _
  | x :: xs, hx => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hx x (by simp)).append (flat_map_subperm xs fun y hy => hx y (by simp [hy]))

/-- The scales that a definition gives, among all. -/
theorem scales_of {ds : List ir.tree.Definition} {f : Nat} {d : ir.tree.Definition}
    (hd : ds[f]? = some d) : ((scalesOf ds).filter fun a => a.1 = f) =
      d.scales.val.map fun s => (f, d, s) := by
  have key : ∀ (l : List ir.tree.Definition) (k : Nat), ((l.zipIdx k).flatMap fun x =>
      x.1.scales.val.map fun s => (x.2, x.1, s)).filter (fun a => a.1 = f) =
      if k ≤ f then match l[f - k]? with
        | some d => d.scales.val.map fun s => (f, d, s)
        | none => []
      else [] := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons x l ih =>
      intro k
      rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append, ih (k + 1)]
      rcases Nat.lt_trichotomy k f with h | rfl | h
      · have e : f - k = (f - (k + 1)) + 1 := by omega
        have h0 : ((x.scales.val.map fun s => (k, x, s)).filter fun a => a.1 = f) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
          simp
          omega
        rw [h0, List.nil_append, ite_eq_left (show k + 1 ≤ f by omega),
          ite_eq_left (show k ≤ f by omega), e, List.getElem?_cons_succ]
      · have h1 : ((x.scales.val.map fun s => (k, x, s)).filter fun a => a.1 = k) =
            x.scales.val.map fun s => (k, x, s) := by
          rw [List.filter_eq_self]
          intro a ha
          obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
          simp
        rw [h1, ite_eq_right (show ¬ k + 1 ≤ k by omega), ite_eq_left (Nat.le_refl k)]
        simp
      · have h0 : ((x.scales.val.map fun s => (k, x, s)).filter fun a => a.1 = f) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
          simp
          omega
        rw [h0, ite_eq_right (show ¬ k + 1 ≤ f by omega), ite_eq_right (show ¬ k ≤ f by omega)]
        rfl
  have := key ds 0
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, hd] at this
  exact this

theorem scales_none {ds : List ir.tree.Definition} {f : Nat} (hd : ds[f]? = none) :
    ((scalesOf ds).filter fun a => a.1 = f) = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha haf
  have := scalesOf_mem (ds := ds) (a := a) ha
  simp only [decide_eq_true_eq] at haf
  rw [haf, hd] at this
  cases this

/-- The scale terms of a definition in a scale. -/
def scaleTerms (f : Nat) : Meaning.Scale → List Meaning.Term
  | .literal _ => []
  | .dynamic ds => (ds.filter (·.1 = f)).map (·.2)

/-- The scale terms of a definition are the trees that it gives the unit. -/
theorem scale_trees {t : ir.tree.Program} (hP : TreeProgram t P) {f F u : Nat}
    {scales : List Meaning.Scale} {s : Meaning.Scale} (hF : P.families[F]? = some scales)
    (hu : scales[u]? = some s) (hne : scaleTerms f s ≠ []) : ∃ d, t.definitions.val[f]? = some d ∧
      List.Forall₂ (fun a T => TreeTerm (siteOf t.definitions.val f d) a.term.val T)
        (d.scales.val.filter fun a => a.family.val = F ∧ a.unit.val = u) (scaleTerms f s) := by
  obtain ⟨hlen, hall⟩ := hP.families
  have hlt := (List.getElem?_eq_some_iff.mp hF).1
  rw [← hlen] at hlt
  obtain ⟨hl, hs⟩ := hall F _ _ (List.getElem?_eq_getElem hlt) hF
  have hlu := (List.getElem?_eq_some_iff.mp hu).1
  rw [← hl] at hlu
  have hts := hs u _ _ (List.getElem?_eq_getElem hlu) hu
  generalize t.families.val[F].units.val[u] = s0 at hts
  cases hts with
  | literal => exact absurd rfl hne
  | @dynamic xs hx =>
    have hfil := forall_filter
      (f := fun a : Nat × ir.tree.Definition × ir.tree.DefinedScale => decide (a.1 = f))
      (g := fun x : Nat × Meaning.Term => decide (x.1 = f))
      (fun a x hax => by simp [hax.1]) hx
    rw [List.filter_filter] at hfil
    have hswap : ((scalesOf t.definitions.val).filter fun a => decide (a.1 = f) &&
        decide (a.2.2.family.val = F ∧ a.2.2.unit.val = u)) =
        ((scalesOf t.definitions.val).filter fun a => a.1 = f).filter
          fun a => a.2.2.family.val = F ∧ a.2.2.unit.val = u := by
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => Bool.and_comm _ _
    rw [hswap] at hfil
    cases hd : t.definitions.val[f]? with
    | none =>
      rw [scales_none hd] at hfil
      have : xs.filter (fun x => decide (x.1 = f)) = [] := by
        simpa using hfil
      exact absurd (by simp [scaleTerms, this]) hne
    | some d =>
      refine ⟨d, rfl, ?_⟩
      rw [scales_of hd, List.filter_map] at hfil
      refine List.forall₂_map_right_iff.mpr ?_
      refine (List.forall₂_map_left_iff.mp hfil).imp fun a x hax => hax.2

/-- The names of terms that trees are of, are those of the trees. -/
theorem named_tree {T : Meaning.Term} {ts : List ir.tree.Term} (h : TreeTerm S ts T)
    (hg : Good T) : Named [T] (own ts) :=
  (trees_names h fun U hU => by rw [List.mem_singleton.mp hU]; exact hg).named

theorem named_map {α β : Type} {R : α → β → Prop} {g : β → Meaning.Term}
    {h : α → List ir.tree.Term} {xs : List α} {ys : List β} (hl : List.Forall₂ R xs ys)
    (hn : ∀ x y, R x y → TreeTerm S (h x) (g y)) (hg : ∀ y ∈ ys, Good (g y)) :
    Named (ys.map g) (xs.flatMap fun x => own (h x)) := by
  have := named_flat_map (g := fun y => [g y]) (h := fun x => own (h x)) hl
    fun x _ y hy hr => named_tree (hn x y hr) (hg y hy)
  rwa [← List.map_eq_flatMap] at this

theorem named_once {t : ir.tree.Program} (hp : Premises p) (hP : TreeProgram t P)
    (hw : WrittenProgram p P) (hl : Listing t.definitions.val p.terms.val p.definitions.val)
    (hr : p.applications.val.map (nameAt p.terms.val) =
      (t.implicits.val.flatMap fun i => own i.root.val).map some) : NamedOnce P := by
  have good : ∀ {d T}, T ∈ P.terms d → Good T := fun h => inside_good hp (inside_terms hp hw h)
  have done : ∀ {d ns k}, Named (P.terms d) ns → ns = List.range k →
      ∃ nss, List.Forall₂ Meaning.Names (P.terms d) nss ∧ nss.flatten.Nodup := by
    rintro d ns k ⟨nss, h1, h2⟩ rfl
    refine ⟨nss, h1, ?_⟩
    obtain ⟨l, hl, hs⟩ := h2
    exact hl.nodup_iff.mp (List.nodup_range.sublist hs)
  intro d
  cases d with
  | none =>
    refine done ?_ (listed_names (premises_root hp).1.2.2.2.2.1 hr)
    have := named_map (g := id) hP.implicits (fun x y h => h) fun y hy => good (d := none) hy
    show Named P.implicits _
    simpa using this
  | some f =>
    have hscale : ∀ {F u : Nat} {scales : List Meaning.Scale} {s : Meaning.Scale},
        P.families[F]? = some scales → scales[u]? = some s →
        ∀ T ∈ scaleTerms f s, T ∈ P.terms (some f) := by
      intro F u scales s hF hu T hT
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨scales, List.mem_of_getElem? hF,
        List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? hu, ?_⟩⟩)
      cases s with
      | literal => simp [scaleTerms] at hT
      | dynamic => exact hT
    have hfam : (P.families.flatMap fun units => units.flatMap (scaleTerms f)) =
        P.families.flatMap fun units => units.flatMap fun
          | .literal _ => []
          | .dynamic ds => (ds.filter (·.1 = f)).map (·.2) := rfl
    cases hd : t.definitions.val[f]? with
    | none =>
      have hD : P.definitions[f]? = none := by
        rw [List.getElem?_eq_none_iff] at hd ⊢
        rw [← hP.definitions.1]
        exact hd
      refine ⟨[], ?_, by simp⟩
      have e : P.terms (some f) = [] := by
        unfold Meaning.Program.terms
        simp only [hD, Option.toList, List.flatMap_nil, List.nil_append]
        refine Eq.trans hfam.symm ?_
        rw [List.flatMap_eq_nil_iff]
        intro units hunits
        rw [List.flatMap_eq_nil_iff]
        intro s hs
        by_contra hne
        obtain ⟨F, hF⟩ := List.mem_iff_getElem?.mp hunits
        obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp hs
        obtain ⟨d, hd', -⟩ := scale_trees hP hF hu hne
        rw [hd] at hd'
        cases hd'
      rw [e]
      exact .nil
    | some d =>
      have hlt := (List.getElem?_eq_some_iff.mp hd).1
      have hlt' : f < P.definitions.length := by rw [← hP.definitions.1]; exact hlt
      have hD := List.getElem?_eq_getElem hlt'
      generalize P.definitions[f] = D at hD
      have htd := hP.definitions.2 f d D hd hD
      have hlp : f < p.definitions.val.length := by rw [← definitions_length hw]; exact hlt'
      obtain ⟨g, rfl⟩ := exists_index p.definitions hlp
      have hpd := List.getElem?_eq_getElem hlp
      obtain ⟨⟨-, -, -, -, -, -, -, -, happ⟩, -⟩ := premises_definition hp hpd
      refine done ?_ (listed_names happ (hl g.val _ d hpd hd))
      have hterms : P.terms (some g.val) = (D.parameters.flatMap (fun q =>
          q.default.toList ++ q.predicates.map (·.condition)) ++
          D.results.map (·.body) ++ D.providers.map (·.2)) ++
          P.families.flatMap fun units => units.flatMap (scaleTerms g.val) := by
        unfold Meaning.Program.terms
        simp only [hD, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rfl
      have mem : ∀ {T}, T ∈ (D.parameters.flatMap (fun q =>
          q.default.toList ++ q.predicates.map (·.condition)) ++
          D.results.map (·.body) ++ D.providers.map (·.2)) → Good T := fun h =>
        good (d := some g.val) (by rw [hterms]; exact List.mem_append_left _ h)
      have h1 : Named (D.parameters.flatMap fun q =>
          q.default.toList ++ q.predicates.map (·.condition))
          (d.parameters.val.flatMap parameterNames) := by
        refine named_flat_map htd.parameters fun x hx q hq hxq => ?_
        have hgood : ∀ T ∈ q.default.toList ++ q.predicates.map (·.condition), Good T :=
          fun T hT => mem (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨q, hq, hT⟩)))
        unfold parameterNames
        refine Named.append ?_ (Named.more (ns := x.predicates.val.flatMap fun c =>
          own c.condition.val) ?_ (List.sublist_append_right _ _).subperm)
        · have hdef := hxq.default
          cases hqd : q.default with
          | none => exact named_nil
          | some T =>
            rw [hqd] at hdef
            cases hxd : x.default with
            | none => rw [hxd] at hdef; exact hdef.elim
            | some e =>
              rw [hxd] at hdef
              exact named_tree hdef (hgood T (by simp [hqd]))
        · exact named_map hxq.predicates (fun c r h => h.2) fun r hr => hgood _
            (List.mem_append_right _ (List.mem_map_of_mem hr))
      have h2 : Named (D.results.map (·.body)) (d.outlets.val.flatMap fun o => own o.body.val) :=
        named_map htd.results (fun o r h => h.2) fun r hr => mem
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
      have h3 : Named (D.providers.map (·.2)) (d.providers.val.flatMap fun b => own b.term.val) :=
        named_map htd.providers (fun o r h => h.2) fun r hr => mem
          (List.mem_append_right _ (List.mem_map_of_mem hr))
      have h4 : Named (P.families.flatMap fun units => units.flatMap (scaleTerms g.val))
          (d.scales.val.flatMap fun s => own s.term.val) := by
        refine (named_indexed (h := fun F => (List.range ((P.families[F]?).getD []).length).flatMap
          fun u => ((d.scales.val.filter fun a => a.family.val = F).filter
            fun a => a.unit.val = u).flatMap fun a => own a.term.val) P.families
          fun F scales hF => ?_).more ?_
        · simp only [hF, Option.getD_some]
          refine named_indexed scales fun u s hu => ?_
          by_cases hne : scaleTerms g.val s = []
          · rw [hne]
            exact named_nil
          · obtain ⟨d', hd', hall⟩ := scale_trees hP hF hu hne
            rw [hd] at hd'
            obtain rfl := Option.some.inj hd'
            have e : ((d.scales.val.filter fun a => a.family.val = F).filter
                fun a => a.unit.val = u) =
                d.scales.val.filter fun a => a.family.val = F ∧ a.unit.val = u := by
              rw [List.filter_filter]
              refine List.filter_congr fun a _ => ?_
              simp [Bool.and_comm]
            rw [e]
            have := named_map (g := id) hall (fun a T h => h) fun T hT =>
              good (hscale hF hu T hT)
            simpa using this
        · refine (flat_map_subperm _ fun F _ => keyed_subperm (fun a : ir.tree.DefinedScale =>
            a.unit.val) (fun a => own a.term.val) _ _ List.nodup_range).trans ?_
          exact keyed_subperm (fun a : ir.tree.DefinedScale => a.family.val)
            (fun a => own a.term.val) _ _ List.nodup_range
      rw [hterms]
      refine (((h1.append h2).append h3).append h4).more ?_
      unfold definitionNames
      refine List.Sublist.subperm ?_
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      rw [List.append_assoc, List.append_assoc]
      exact (List.Sublist.refl _).append ((List.Sublist.refl _).append
        ((List.Sublist.refl _).append (List.sublist_append_left _ _)))

/-! ## Applications are used -/

/-- The tree has no application. -/
def Plain (ts : List ir.tree.Term) : Prop := ∀ t ∈ ts, ∀ a, t.form ≠ .Apply a

theorem plain_own {ts : List ir.tree.Term} (h : Plain ts) : own ts = [] := by
  unfold own
  rw [List.filterMap_eq_nil_iff]
  intro t ht
  have := h t ht
  cases hf : t.form with
  | Apply a => exact absurd hf (this a)
  | _ => rfl

theorem forall_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨y, hy, hr⟩ := ih hx
      exact ⟨y, by simp [hy], hr⟩

/-- The terms are a tree of a term with no application in a body, and none in a literal argument. -/
def Fine (S : TreeSite) (ts : List ir.tree.Term) : Prop := ∃ T, TreeTerm S ts T ∧ Good T

/-- The terms are a tree of a term without applications. -/
def Bare (S : TreeSite) (ts : List ir.tree.Term) : Prop := ∃ T, TreeTerm S ts T ∧ Flat T

theorem Bare.fine {ts : List ir.tree.Term} (h : Bare S ts) : Fine S ts := by
  obtain ⟨T, hT, hf⟩ := h
  refine ⟨T, hT, fun s ho => ⟨fun b hb => ?_, ?_⟩⟩
  · refine flat_part (flat_occurs ho hf) ?_
    cases s with
    | each => obtain rfl := Option.some.inj hb; simp [Meaning.Term.parts]
    | total => obtain rfl := Option.some.inj hb; simp [Meaning.Term.parts]
    | _ => cases hb
  · rintro f n arguments providers rfl
    exact absurd ho (hf _ _ _ _)

theorem Bare.plain {ts : List ir.tree.Term} (h : Bare S ts) : Plain ts := by
  obtain ⟨T, hT, hf⟩ := h
  intro t ht a ha
  have hn : a.name.val ∈ own ts := List.mem_filterMap.mpr ⟨t, ht, by rw [ha]; rfl⟩
  obtain ⟨U, hU, f, arguments, providers, ho⟩ := trees_occurs hT hn
  rw [List.mem_singleton.mp hU] at ho
  exact hf _ _ _ _ ho

/-- The body of an operator in the terms, and the literal arguments of applications in them, are trees
of terms without applications. -/
theorem trees_bare {ts : List ir.tree.Term} {Ts : List Meaning.Term} (h : TreeTerms S ts Ts) :
    (∀ T ∈ Ts, Good T) → ∀ t ∈ ts,
      (∀ b, Specification.bodyOf t.form = some b → ∃ body, S.bodies[b]? = some body ∧
        Bare S body.terms.val) ∧
      ∀ a, t.form = .Apply a → ∀ x ∈ a.arguments.val, ∀ k, x.literal = some k → ∃ d l,
        S.definitions[a.definition.val]? = some d ∧ d.literals.val[k.val]? = some l ∧
        Bare (siteOf S.definitions a.definition.val d) l.terms.val := by
  induction h using TreeTerms.rec (motive_1 := fun _ _ _ _ _ => True) with
  | nil => exact fun _ t ht => by simp at ht
  | @term S ts u others parts T _ hc ih _ =>
    intro hg t ht
    have hT := hg T (by simp)
    rcases List.mem_append.mp ht with ht | ht
    · refine ih (fun U hU => ?_) t ht
      rcases List.mem_append.mp hU with hU | hU
      · exact hg U (by simp [hU])
      · exact good_part hT (composes_parts hc U hU)
    · rw [List.mem_singleton.mp ht]
      generalize u.form = form at hc
      refine ⟨fun b hb => ?_, fun a ha => ?_⟩
      · have flat := (hT T .self).1
        cases hc with
        | each hbody _ hU =>
          obtain rfl := Option.some.inj hb
          exact ⟨_, hbody, _, hU, flat _ rfl⟩
        | total _ hbody hU =>
          obtain rfl := Option.some.inj hb
          exact ⟨_, hbody, _, hU, flat _ rfl⟩
        | totalOwned _ hbody hU =>
          obtain rfl := Option.some.inj hb
          exact ⟨_, hbody, _, hU, flat _ rfl⟩
        | _ => cases hb
      · have flat := (hT T .self).2
        cases hc with
        | @apply _ f n xs gs args providers hargs _ hr hl =>
          obtain rfl := ir.tree.Form.Apply.inj ha
          intro x hx k hk
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
          have hi' : args[i]?.map (fun a => (a.1, a.2.1)) =
              some (x.parameter.val, x.literal.isSome) := by
            rw [← List.getElem?_map, ← hargs, List.getElem?_map, hi]
            rfl
          obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp hi'
          obtain ⟨-, d, hd, hkd⟩ := hr x hx k hk
          have hl' := List.getElem?_eq_getElem hkd
          refine ⟨d, _, hd, hl', _, hl i x y k d _ hi hy hk hd hl', ?_⟩
          refine flat _ _ _ _ rfl y (List.mem_of_getElem? hy) ?_
          have := congrArg (·.2) hxy
          simpa [hk] using this
        | _ => cases ha
  | _ => trivial

theorem Fine.body {ts : List ir.tree.Term} (h : Fine S ts) {t : ir.tree.Term} (ht : t ∈ ts) {b : Nat}
    (hb : Specification.bodyOf t.form = some b) : ∃ body, S.bodies[b]? = some body ∧
      Bare S body.terms.val := by
  obtain ⟨T, hT, hg⟩ := h
  exact (trees_bare hT (fun U hU => by rw [List.mem_singleton.mp hU]; exact hg) t ht).1 b hb

theorem Fine.literal {ts : List ir.tree.Term} (h : Fine S ts) {f k : Nat} (hb : Binds ts f k) :
    ∃ d l, S.definitions[f]? = some d ∧ d.literals.val[k]? = some l ∧
      Bare (siteOf S.definitions f d) l.terms.val := by
  obtain ⟨T, hT, hg⟩ := h
  obtain ⟨t, ht, a, ha, rfl, x, hx, n, hn, rfl⟩ := hb
  exact (trees_bare hT (fun U hU => by rw [List.mem_singleton.mp hU]; exact hg) t ht).2 a ha x hx n hn

/-- Terms that are trees refer to what is before them. -/
theorem trees_refer {ds : List ir.tree.Definition} {before n j : Nat} {ts : List ir.tree.Term}
    (h : Trees ds before n ts j) : ∀ t ∈ ts, Refers ds before n t.form := by
  induction h with
  | nil => exact fun t ht => by simp at ht
  | term hr _ ih =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih t ht
    · rw [List.mem_singleton.mp ht]
      exact hr

theorem refers_body {ds : List ir.tree.Definition} {before n b : Nat} {f : ir.tree.Form}
    (h : Refers ds before n f) (hb : Specification.bodyOf f = some b) : b < n := by
  cases f with
  | Each op c => obtain rfl := Option.some.inj hb; exact h
  | Sum s => obtain rfl := Option.some.inj hb; exact h
  | _ => cases hb

theorem refers_literal {ds : List ir.tree.Definition} {before n j f k : Nat}
    {ts : List ir.tree.Term} (h : Trees ds before n ts j) (hb : Binds ts f k) : f < before := by
  obtain ⟨t, ht, a, ha, rfl, x, hx, m, hm, -⟩ := hb
  have := trees_refer h t ht
  rw [ha] at this
  exact (this x hx m hm).1

theorem binds_flat_map {α : Type} {l : List α} {g : α → List ir.tree.Term} {f k : Nat}
    (h : Binds (l.flatMap g) f k) : ∃ x ∈ l, Binds (g x) f k := by
  obtain ⟨t, ht, hb⟩ := h
  obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht
  exact ⟨x, hx, t, ht, hb⟩

/-- The trees of a definition that are of terms of its scopes. -/
def Outer (d : ir.tree.Definition) (ts : List ir.tree.Term) : Prop :=
  (∃ x ∈ d.parameters.val, (∃ e, (x.default = some e ∨ x.owner = some e) ∧ ts = e.val) ∨
    ∃ c ∈ x.predicates.val, ts = c.condition.val) ∨
  (∃ o ∈ d.outlets.val, ts = o.body.val) ∨ (∃ b ∈ d.providers.val, ts = b.term.val) ∨
  ∃ s ∈ d.scales.val, ts = s.term.val

/-- The terms of a definition are those of its trees. -/
theorem definition_terms {d : ir.tree.Definition} {t : ir.tree.Term} (h : t ∈ definitionTerms d) :
    (∃ b ∈ d.bodies.val, t ∈ b.terms.val) ∨ (∃ ts, Outer d ts ∧ t ∈ ts) ∨
      ∃ l ∈ d.literals.val, t ∈ l.terms.val := by
  simp only [definitionTerms, parameterTerms, List.mem_append, List.mem_flatMap,
    Option.mem_toList] at h
  rcases h with ((((h | ⟨x, hx, ⟨e, he, h⟩ | ⟨c, hc, h⟩⟩) | ⟨o, ho, h⟩) | ⟨b, hb, h⟩) |
    ⟨s, hs, h⟩) | h
  · exact .inl h
  · exact .inr (.inl ⟨_, .inl ⟨x, hx, .inl ⟨e, he, rfl⟩⟩, h⟩)
  · exact .inr (.inl ⟨_, .inl ⟨x, hx, .inr ⟨c, hc, rfl⟩⟩, h⟩)
  · exact .inr (.inl ⟨_, .inr (.inl ⟨o, ho, rfl⟩), h⟩)
  · exact .inr (.inl ⟨_, .inr (.inr (.inl ⟨b, hb, rfl⟩)), h⟩)
  · exact .inr (.inl ⟨_, .inr (.inr (.inr ⟨s, hs, rfl⟩)), h⟩)
  · exact .inr (.inr h)

/-- The owner of a parameter is a path. -/
theorem owner_bare {t : ir.tree.Program} (hp : Premises p) (hw : WrittenProgram p P)
    (hP : TreeProgram t P) {f : Nat} {d : ir.tree.Definition} (hd : t.definitions.val[f]? = some d)
    {x : ir.tree.Parameter} (hx : x ∈ d.parameters.val) {e : alloc.vec.Vec ir.tree.Term}
    (he : x.owner = some e) : Bare (siteOf t.definitions.val f d) e.val := by
  have hlt := (List.getElem?_eq_some_iff.mp hd).1
  rw [hP.definitions.1] at hlt
  have hlp : f < p.definitions.val.length := by rw [← definitions_length hw]; exact hlt
  obtain ⟨g, rfl⟩ := exists_index p.definitions hlp
  have hpd := List.getElem?_eq_getElem hlp
  obtain ⟨D, hD, hwd⟩ := written_definition hw hpd
  have htd := hP.definitions.2 g.val d D hd hD
  obtain ⟨-, -, hty⟩ := premises_definition hp hpd
  obtain ⟨q, hq, hxq⟩ := forall_left htd.parameters hx
  obtain ⟨y, hy, hyq⟩ := forall_mem hwd.parameters hq
  have h1 := hxq.measure
  have h2 := hyq.measure
  cases hm : measureOf x.declared with
  | none =>
    have := hP.used.owners d (List.mem_of_getElem? hd) x hx hm
    rw [he] at this
    cases this
  | some m =>
    rw [hm, he] at h1
    cases hqm : q.measure with
    | none => rw [hqm] at h1; exact h1.elim
    | some Fω =>
      obtain ⟨F, ω⟩ := Fω
      rw [hqm] at h1 h2
      cases ω with
      | none => exact h1.2.elim
      | some T =>
        cases hm' : measureOf y.declared with
        | none => rw [hm'] at h2; exact h2.elim
        | some m' =>
          rw [hm'] at h2
          cases hyo : y.owner with
          | none => rw [hyo] at h2; exact h2.2.elim
          | some e' =>
            rw [hyo] at h2
            obtain ⟨hby, hnot⟩ := (hty.1 y hy).2.2.1 m' hm'
            by_cases hb : IsBy m'.owned
            · obtain ⟨path, hpath⟩ := hb
              obtain ⟨o, ho, -, -, hs⟩ := hby path hpath
              rw [hyo] at ho
              obtain rfl := Option.some.inj ho
              exact ⟨T, h1.2, path_flat _ _ (spelled hs h2.2)⟩
            · have := hnot hb
              rw [hyo] at this
              cases this

/-- A tree of a definition that is of a term of its scopes, is of a term that the meaning has, or of
one without applications. -/
theorem outer_term {t : ir.tree.Program} (hp : Premises p) (hw : WrittenProgram p P)
    (hP : TreeProgram t P) {f : Nat} {d : ir.tree.Definition} (hd : t.definitions.val[f]? = some d)
    {ts : List ir.tree.Term} (h : Outer d ts) : Bare (siteOf t.definitions.val f d) ts ∨
      ∃ T ∈ P.terms (some f), TreeTerm (siteOf t.definitions.val f d) ts T := by
  have hlt := (List.getElem?_eq_some_iff.mp hd).1
  rw [hP.definitions.1] at hlt
  have hD := List.getElem?_eq_getElem hlt
  generalize P.definitions[f] = D at hD
  have htd := hP.definitions.2 f d D hd hD
  have mem : ∀ {T}, T ∈ (D.parameters.flatMap (fun q =>
      q.default.toList ++ q.predicates.map (·.condition)) ++
      D.results.map (·.body) ++ D.providers.map (·.2)) → T ∈ P.terms (some f) := by
    intro T hT
    unfold Meaning.Program.terms
    refine List.mem_append_left _ ?_
    simpa only [hD, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hT
  rcases h with ⟨x, hx, h⟩ | ⟨o, ho, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨q, hq, hxq⟩ := forall_left htd.parameters hx
    have hm : ∀ T ∈ q.default.toList ++ q.predicates.map (·.condition),
        T ∈ P.terms (some f) := fun T hT => mem (List.mem_append_left _
          (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, hT⟩)))
    rcases h with ⟨e, he | he, rfl⟩ | ⟨c, hc, rfl⟩
    · have hdef := hxq.default
      rw [he] at hdef
      cases hqd : q.default with
      | none => rw [hqd] at hdef; exact hdef.elim
      | some T =>
        rw [hqd] at hdef
        exact .inr ⟨T, hm T (by simp [hqd]), hdef⟩
    · exact .inl (owner_bare hp hw hP hd hx he)
    · obtain ⟨r, hr, hcr⟩ := forall_left hxq.predicates hc
      exact .inr ⟨_, hm _ (List.mem_append_right _ (List.mem_map_of_mem hr)), hcr.2⟩
  · obtain ⟨r, hr, hor⟩ := forall_left htd.results ho
    exact .inr ⟨_, mem (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem hr))), hor.2⟩
  · obtain ⟨r, hr, hbr⟩ := forall_left htd.providers hb
    exact .inr ⟨_, mem (List.mem_append_right _ (List.mem_map_of_mem hr)), hbr.2⟩
  · obtain ⟨F, hF, hu⟩ := hP.used.scales d (List.mem_of_getElem? hd) s hs
    obtain ⟨hlen, hall⟩ := hP.families
    have hlF := (List.getElem?_eq_some_iff.mp hF).1
    rw [hlen] at hlF
    have hF' := List.getElem?_eq_getElem hlF
    obtain ⟨hul, hua⟩ := hall _ _ _ hF hF'
    have hlu := (List.getElem?_eq_some_iff.mp hu).1
    rw [hul] at hlu
    have hu' := List.getElem?_eq_getElem hlu
    have hts := hua _ _ _ hu hu'
    generalize hsc : P.families[s.family.val][s.unit.val] = s' at hts hu'
    cases hts with
    | @dynamic xs hx =>
      have hmem : (f, d, s) ∈ (scalesOf t.definitions.val).filter fun a =>
          a.2.2.family.val = s.family.val ∧ a.2.2.unit.val = s.unit.val := by
        refine List.mem_filter.mpr ⟨?_, by simp⟩
        have : (f, d, s) ∈ d.scales.val.map fun s => (f, d, s) := List.mem_map_of_mem hs
        rw [← scales_of hd] at this
        exact List.mem_of_mem_filter this
      obtain ⟨x, hxm, hax, hT⟩ := forall_left hx hmem
      refine .inr ⟨x.2, List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, List.mem_of_getElem? hF', List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hu', ?_⟩⟩), hT⟩
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hxm, by simp [← hax]⟩, rfl⟩

theorem outer_fine {t : ir.tree.Program} (hp : Premises p) (hw : WrittenProgram p P)
    (hP : TreeProgram t P) {f : Nat} {d : ir.tree.Definition} (hd : t.definitions.val[f]? = some d)
    {ts : List ir.tree.Term} (h : Outer d ts) : Fine (siteOf t.definitions.val f d) ts := by
  rcases outer_term hp hw hP hd h with h | ⟨T, hT, hts⟩
  · exact h.fine
  · exact ⟨T, hts, inside_good hp (inside_terms hp hw hT)⟩

/-- No application is in a body or a literal argument of a definition. -/
structure Applied (ds : List ir.tree.Definition) (f : Nat) (d : ir.tree.Definition) : Prop where
  bodies : ∀ b ∈ d.bodies.val, Bare (siteOf ds f d) b.terms.val
  literals : ∀ l ∈ d.literals.val, Bare (siteOf ds f d) l.terms.val

/-- All bodies and literal arguments are used, and those that are used have no applications. -/
theorem applied {t : ir.tree.Program} (hp : Premises p) (hw : WrittenProgram p P)
    (hP : TreeProgram t P) (n : Nat) : ∀ f d, t.definitions.val.length ≤ f + n →
      t.definitions.val[f]? = some d → Applied t.definitions.val f d := by
  have hwhole := meaning_whole t P hP
  induction n with
  | zero =>
    intro f d hn hd
    have := (List.getElem?_eq_some_iff.mp hd).1
    omega
  | succ n ih =>
    intro f d hn hd
    have hdw := hwhole.definitions f d hd
    have literals : ∀ l ∈ d.literals.val, Bare (siteOf t.definitions.val f d) l.terms.val := by
      intro l hl
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
      have found : ∀ {S ts}, S.definitions = t.definitions.val → Fine S ts → Binds ts f k →
          Bare (siteOf t.definitions.val f d) l.terms.val := by
        intro S ts hS hf hb
        obtain ⟨d', l', hd', hl', h⟩ := hf.literal hb
        rw [hS] at hd' h
        rw [hd] at hd'
        obtain rfl := Option.some.inj hd'
        rw [hk] at hl'
        obtain rfl := Option.some.inj hl'
        exact h
      have hb : Binds (t.definitions.val.flatMap definitionTerms ++ rootTerms t) f k :=
        hP.used.literals f d k hd (List.getElem?_eq_some_iff.mp hk).1
      rcases binds_append.mp hb with hb | hb
      · obtain ⟨d', hd', x, hx, hb⟩ := binds_flat_map hb
        obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hd'
        have hgw := hwhole.definitions g d' hg
        have later : ∀ {ts m j}, Trees t.definitions.val g m ts j → x ∈ ts → f < g :=
          fun ht hx => refers_literal ht ⟨x, hx, hb⟩
        rcases definition_terms hx with ⟨b, hbm, hx⟩ | ⟨ts, ho, hx⟩ | ⟨c, hc, hx⟩
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hbm
          have hfg := later (hgw.operators i b hi) hx
          exact found rfl ((ih g d' (by omega) hg).bodies b hbm).fine ⟨x, hx, hb⟩
        · exact found rfl (outer_fine hp hw hP hg ho) ⟨x, hx, hb⟩
        · have hfg := later (hgw.literals c hc) hx
          exact found rfl ((ih g d' (by omega) hg).literals c hc).fine ⟨x, hx, hb⟩
      · obtain ⟨i, hi, hb⟩ := binds_flat_map hb
        obtain ⟨T, hT, hiT⟩ := forall_left hP.implicits hi
        exact found rfl ⟨T, hiT, inside_good hp (inside_terms (d := none) hp hw hT)⟩ hb
    refine ⟨?_, literals⟩
    have bodies : ∀ m b body, d.bodies.val.length ≤ b + m → d.bodies.val[b]? = some body →
        Bare (siteOf t.definitions.val f d) body.terms.val := by
      intro m
      induction m with
      | zero =>
        intro b body hm hb
        have := (List.getElem?_eq_some_iff.mp hb).1
        omega
      | succ m ihm =>
        intro b body hm hb
        have hlt := (List.getElem?_eq_some_iff.mp hb).1
        have hmem : b ∈ (definitionTerms d).filterMap fun x => Specification.bodyOf x.form := by
          rw [hP.used.operators d (List.mem_of_getElem? hd)]
          exact List.mem_range.mpr hlt
        obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.mp hmem
        have found : ∀ {ts}, Fine (siteOf t.definitions.val f d) ts → x ∈ ts →
            Bare (siteOf t.definitions.val f d) body.terms.val := by
          intro ts hf hx
          obtain ⟨body', hb', h⟩ := hf.body hx hxb
          have hb' : d.bodies.val[b]? = some body' := hb'
          rw [hb] at hb'
          obtain rfl := Option.some.inj hb'
          exact h
        rcases definition_terms hx with ⟨c, hcm, hx⟩ | ⟨ts, ho, hx⟩ | ⟨l, hl, hx⟩
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcm
          have hbi := refers_body (trees_refer (hdw.operators i c hi) x hx) hxb
          exact found (ihm i c (by omega) hi).fine hx
        · exact found (outer_fine hp hw hP hd ho) hx
        · exact found (literals l hl).fine hx
    intro b hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
    exact bodies d.bodies.val.length i b (by omega) hi

/-- The names of a definition are those of its terms. -/
theorem definition_names (d : ir.tree.Definition) : definitionNames d = own (definitionTerms d) := by
  have flat : ∀ {α : Type} (l : List α) (g : α → List ir.tree.Term),
      own (l.flatMap g) = l.flatMap fun x => own (g x) := fun l g => by
    unfold own
    rw [List.filterMap_flatMap]
  have append : ∀ xs ys : List ir.tree.Term, own (xs ++ ys) = own xs ++ own ys := fun xs ys => by
    unfold own
    rw [List.filterMap_append]
  have optional : ∀ x : Option (alloc.vec.Vec ir.tree.Term),
      own (x.toList.flatMap (·.val)) = ownOf x := fun x => by
    cases x <;> simp [ownOf, own]
  have parameter : ∀ x, own (parameterTerms x) = parameterNames x := fun x => by
    unfold parameterTerms parameterNames
    rw [append, List.flatMap_append, append, optional, optional, flat, List.append_assoc]
  unfold definitionNames definitionTerms
  simp only [append, flat, parameter, List.append_assoc]

theorem applications_used {t : ir.tree.Program} (hp : Premises p) (hw : WrittenProgram p P)
    (hP : TreeProgram t P) (hl : Listing t.definitions.val p.terms.val p.definitions.val)
    (hr : p.applications.val.map (nameAt p.terms.val) =
      (t.implicits.val.flatMap fun i => own i.root.val).map some) : ApplicationsUsed p P := by
  have found : ∀ {d : Option Nat} {n : Nat} {S : TreeSite} {ts : List ir.tree.Term}
      {T : Meaning.Term}, TreeTerm S ts T → n ∈ own ts → T ∈ P.terms d →
      ∃ f arguments providers, Meaning.Applies P d f n arguments providers := by
    intro d n S ts T hT hn hm
    obtain ⟨U, hU, f, arguments, providers, ho⟩ := trees_occurs hT hn
    rw [List.mem_singleton.mp hU] at ho
    exact ⟨f, arguments, providers, T, hm, ho⟩
  constructor
  · intro n e he
    have hnames := listed_names (premises_root hp).1.2.2.2.2.1 hr
    have hn : n ∈ t.implicits.val.flatMap fun i => own i.root.val := by
      rw [hnames, List.mem_range]
      exact (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨i, hi, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨T, hT, hiT⟩ := forall_left hP.implicits hi
    exact found hiT hn hT
  · intro f n definition e hd he
    have hlp := (List.getElem?_eq_some_iff.mp hd).1
    obtain ⟨g, rfl⟩ := exists_index p.definitions hlp
    obtain ⟨⟨-, -, -, -, -, -, -, -, happ⟩, -⟩ := premises_definition hp hd
    obtain ⟨d, htd⟩ : ∃ d, t.definitions.val[g.val]? = some d :=
      ⟨_, List.getElem?_eq_getElem (by rw [hP.definitions.1, definitions_length hw]; exact hlp)⟩
    have hnames := listed_names happ (hl g.val _ d hd htd)
    have hn : n ∈ definitionNames d := by
      rw [hnames, List.mem_range]
      exact (List.getElem?_eq_some_iff.mp he).1
    rw [definition_names] at hn
    obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hn
    have called : ∀ {ts}, x ∈ ts → n ∈ own ts := fun hx => List.mem_filterMap.mpr ⟨x, hx, hxn⟩
    have bare : ∀ {S ts}, Bare S ts → x ∉ ts := fun h hx => by
      have := called hx
      rw [plain_own h.plain] at this
      simp at this
    have ha := applied hp hw hP _ g.val d (Nat.le_add_left _ _) htd
    rcases definition_terms hx with ⟨b, hb, hx⟩ | ⟨ts, ho, hx⟩ | ⟨l, hl, hx⟩
    · exact absurd hx (bare (ha.bodies b hb))
    · rcases outer_term hp hw hP htd ho with h | ⟨T, hT, hts⟩
      · exact absurd hx (bare h)
      · exact found hts (called hx) hT
    · exact absurd hx (bare (ha.literals l hl))

/-! ## Trees that plan -/

theorem planned {t : ir.tree.Program} {rk : planning.ranking.Ranking} {limits : planning.Limits}
    {plan : planning.Plan} (hn : ir.numbering.number t = ok (some p))
    (hplan : planning.plan p rk limits = ok (.Accepted plan)) (hP : TreeProgram t P) :
    Small p.terms ∧ Premises p ∧ WrittenProgram p P := by
  obtain ⟨-, -, ha, -, -⟩ := plan_accepts hplan
  have hsized : p.terms.val.length ≤ planning.sizes.SIZE.val := by
    simpa [planning.sizes.SIZE] using ha.size.terms
  exact ⟨hsized, premises_of ha.premises, number_writes t p P hn hP hsized⟩

end TreesAccepted

open TreesAccepted

/-- A program that numbering writes names every application once. -/
theorem trees_named {t : ir.tree.Program} {p : Program} {rk : planning.ranking.Ranking}
    {limits : planning.Limits} {plan : planning.Plan} {P : Meaning.Program}
    (hn : ir.numbering.number t = ok (some p))
    (hplan : planning.plan p rk limits = ok (.Accepted plan)) (hP : TreeProgram t P) :
    NamedOnce P := by
  obtain ⟨hs, hp, hw⟩ := planned hn hplan hP
  obtain ⟨hl, hr⟩ := number_names hn hs
  exact named_once hp hP hw hl hr

/-- A tree that plans is of a program that is accepted with the types it is written with. -/
theorem trees_accepted : TreesAccepted := by
  intro t p rk limits plan P S hn hplan hP hS
  exact accepted_means p rk limits plan P S hplan (planned hn hplan hP).2.2
    (trees_named hn hplan hP) hS

/-- An accepted request, of a tree that plans, has a meaning that is well formed. -/
theorem trees_requested : TreesRequested := by
  intro t p rk limits plan sent request P S hn hplan hintake hP hS
  obtain ⟨hs, hp, hw⟩ := planned hn hplan hP
  obtain ⟨hl, hr⟩ := number_names hn hs
  have hused : ApplicationsUsed p P := applications_used hp hw hP hl hr
  obtain ⟨rfl, -, owners, hset⟩ := accepted_setting hplan hintake
  have hσ := WrittenRequests.meant_written hset.premises hset.owners
  exact ⟨_, hσ,
    request_types _ rk limits plan sent request P S _ hplan hintake hw hσ hS hused meant_given⟩

end Lemma.Proofs
