import Proofs.ValidNumbers
import Proofs.TreesAccepted

/-! Trees that are the same but for their annotations: lists of terms, sites and spots. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidSame

open Specification Arranging ir.program Valid TreesAccepted

/-! ## Relations of lists -/

theorem rel_at {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (i : Nat) : Option.Rel R xs[i]? ys[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons hr _ ih =>
    cases i with
    | zero => exact .some hr
    | succ i => simpa using ih i

theorem rel_some {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} {a : α}
    (h : Option.Rel R x y) (hx : x = some a) : ∃ b, y = some b ∧ R a b := by
  subst hx
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem rel_some' {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} {b : β}
    (h : Option.Rel R x y) (hy : y = some b) : ∃ a, x = some a ∧ R a b := by
  subst hy
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem at_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} {a : α} (hx : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ R a b := rel_some (rel_at h i) hx

theorem at_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} {b : β} (hy : ys[i]? = some b) :
    ∃ a, xs[i]? = some a ∧ R a b := rel_some' (rel_at h i) hy

theorem mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {b : β} (hy : b ∈ ys) : ∃ a ∈ xs, R a b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨a, ha, hr⟩ := at_left h hi
  exact ⟨a, List.mem_of_getElem? ha, hr⟩

theorem rel_bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {x : Option α}
    {y : Option β} {f : α → Option γ} {g : β → Option δ} (h : Option.Rel R x y)
    (hf : ∀ a b, R a b → Option.Rel Q (f a) (g b)) : Option.Rel Q (x >>= f) (y >>= g) := by
  cases h with
  | none => exact .none
  | some h => exact hf _ _ h

theorem same_filter_map {α β γ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    (hf : ∀ a b, R a b → f a = g b) {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    xs.filterMap f = ys.filterMap g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => rw [List.filterMap_cons, List.filterMap_cons, hf _ _ hr, ih]

theorem same_map {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hf : ∀ a b, R a b → f a = g b) {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => rw [List.map_cons, List.map_cons, hf _ _ hr, ih]

theorem same_flat_map {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ}
    (hf : ∀ a b, R a b → f a = g b) {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    xs.flatMap f = ys.flatMap g := by
  induction h with
  | nil => rfl
  | cons hr _ ih => rw [List.flatMap_cons, List.flatMap_cons, hf _ _ hr, ih]

theorem forall_flat_map {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {f : α → List γ}
    {g : β → List δ} (hf : ∀ a b, R a b → List.Forall₂ Q (f a) (g b)) {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ Q (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact List.rel_append (hf _ _ hr) ih

theorem forall_imp {α β : Type} {R Q : α → β → Prop} (hf : ∀ a b, R a b → Q a b) {xs : List α}
    {ys : List β} (h : List.Forall₂ R xs ys) : List.Forall₂ Q xs ys := h.imp hf

/-- What is related to the left of what is related. -/
theorem forall_left' {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop} {T : β → γ → Prop}
    (hf : ∀ a b c, R a b → Q a c → T b c) : ∀ {xs : List α} {ys : List β} {zs : List γ},
    List.Forall₂ R xs ys → List.Forall₂ Q xs zs → List.Forall₂ T ys zs
  | [], [], [], _, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 h2, .cons h3 h4 =>
    .cons (hf _ _ _ h1 h3) (forall_left' hf h2 h4)

/-! ## Terms -/

/-- The terms are the same, but for their annotations. -/
abbrev Alike (a b : List ir.tree.Term) : Prop :=
  List.Forall₂ (fun x y => SameForm x.form y.form) a b

theorem same_part_count {f g : ir.tree.Form} (h : SameForm f g) : partCount f = partCount g := by
  cases h <;> rfl

theorem same_body {f g : ir.tree.Form} (h : SameForm f g) :
    Specification.bodyOf f = Specification.bodyOf g := by
  cases h <;> rfl

theorem same_found {f g : ir.tree.Form} (h : SameForm f g) : findBody f = findBody g := by
  cases h <;> rfl

theorem same_name {f g : ir.tree.Form} (h : SameForm f g) : nameOf f = nameOf g := by
  cases h <;> rfl

theorem same_arranged_form {f g : ir.tree.Form} (h : SameForm f g) (ha : FormArranged f) :
    FormArranged g := by
  cases h with
  | same => exact ha
  | project => trivial

theorem same_refers {ds ds' : List ir.tree.Definition} {before n : Nat} {f g : ir.tree.Form}
    (hd : List.Forall₂ SameDefinition ds ds') (h : SameForm f g) (hr : Refers ds before n f) :
    Refers ds' before n g := by
  cases h with
  | project => trivial
  | same =>
    cases f with
    | Apply a =>
      intro x hx k hk
      obtain ⟨h1, d, h2, h3⟩ := hr x hx k hk
      obtain ⟨d', hd', hs⟩ := at_right hd h2
      exact ⟨h1, d', hd', hs.literals.length_eq ▸ h3⟩
    | _ => exact hr

theorem alike_snoc {ts us : List ir.tree.Term} {t : ir.tree.Term} (h : Alike (ts ++ [t]) us) :
    ∃ vs u, us = vs ++ [u] ∧ Alike ts vs ∧ SameForm t.form u.form := by
  obtain ⟨vs, ws, h1, h2, rfl⟩ := forall_append h
  cases h2 with
  | cons h2 h3 =>
    cases h3
    exact ⟨vs, _, rfl, h1, h2⟩

theorem same_trees {ds ds' : List ir.tree.Definition} {before n k : Nat} {ts us : List ir.tree.Term}
    (hd : List.Forall₂ SameDefinition ds ds') (hs : Alike ts us) (h : Trees ds before n ts k) :
    Trees ds' before n us k := by
  induction h generalizing us with
  | nil => cases hs; exact .nil
  | term hr _ ih =>
    obtain ⟨vs, u, rfl, h1, h2⟩ := alike_snoc hs
    refine .term (same_refers hd h2 hr) ?_
    rw [← same_part_count h2]
    exact ih h1

/-! ## Sites -/

/-- Sites of trees that are the same. -/
structure SameSite (S S' : TreeSite) : Prop where
  definitions : List.Forall₂ SameDefinition S.definitions S'.definitions
  before : S.before = S'.before
  bodies : List.Forall₂ (fun x y => SameTerms x.terms y.terms) S.bodies S'.bodies
  count : S.count = S'.count

theorem same_site_of {ds ds' : List ir.tree.Definition} (hd : List.Forall₂ SameDefinition ds ds')
    (before : Nat) {d d' : ir.tree.Definition} (h : SameDefinition d d') :
    SameSite (siteOf ds before d) (siteOf ds' before d') :=
  ⟨hd, rfl, h.bodies, h.parameters.length_eq⟩

/-- What holds of a form of a site, of the same form of a site that is the same. -/
def Carried (S : TreeSite) (f : ir.tree.Form) (parts : List Meaning.Term) (T : Meaning.Term) : Prop :=
  ∀ (S' : TreeSite) g, SameSite S S' → SameForm f g → Composes S' g parts T

theorem tree_terms_same {S : TreeSite} {ts : List ir.tree.Term} {Ts : List Meaning.Term}
    (h : TreeTerms S ts Ts) : ∀ (S' : TreeSite) us, SameSite S S' → Alike ts us →
    TreeTerms S' us Ts := by
  induction h using TreeTerms.rec (motive_1 := fun S f parts T _ => Carried S f parts T) with
  | nil => intro S' us _ hu; cases hu; exact .nil
  | term _ _ ih ihc =>
    intro S' us hS hu
    obtain ⟨vs, u, rfl, h1, h2⟩ := alike_snoc hu
    exact .term (ih S' vs hS h1) (ihc S' _ hS h2)
  | parameter hl => intro S' g hS hg; cases hg; exact .parameter (hS.count ▸ hl)
  | result hl => intro S' g hS hg; cases hg; exact .result (hS.count ▸ hl)
  | project => intro S' g hS hg; cases hg <;> exact .project
  | each hb ho _ ih =>
    intro S' g hS hg
    cases hg
    obtain ⟨body', hb', hs⟩ := at_right hS.bodies hb
    exact .each hb' ho (ih S' _ hS hs)
  | total hw hb _ ih =>
    intro S' g hS hg
    cases hg
    obtain ⟨body', hb', hs⟩ := at_right hS.bodies hb
    exact .total hw hb' (ih S' _ hS hs)
  | totalOwned hw hb _ ih =>
    intro S' g hS hg
    cases hg
    obtain ⟨body', hb', hs⟩ := at_right hS.bodies hb
    exact .totalOwned hw hb' (ih S' _ hS hs)
  | apply h1 h2 h3 _ ih =>
    intro S' g hS hg
    cases hg
    refine .apply h1 h2 ?_ ?_
    · rw [← hS.before, ← hS.bodies.length_eq]
      exact same_refers hS.definitions .same h3
    · intro i x a k d l hx ha hk hd hl
      obtain ⟨d', hd', hs⟩ := at_left hS.definitions hd
      obtain ⟨l', hl', hsl⟩ := at_left hs.literals hl
      exact ih i x a k d' l' hx ha hk hd' hl' _ _ (same_site_of hS.definitions _ hs) hsl
  | primitive h => intro S' g hS hg; cases hg; exact .primitive h
  | junction h => intro S' g hS hg; cases hg; exact .junction h
  | choose h => intro S' g hS hg; cases hg; exact .choose h
  | list h => intro S' g hS hg; cases hg; exact .list h
  | quantity h => intro S' g hS hg; cases hg; exact .quantity h
  | owned h => intro S' g hS hg; cases hg; exact .owned h
  | keep h => intro S' g hS hg; cases hg; exact .keep h
  | fresh h h' h'' => intro S' g hS hg; cases hg; exact .fresh h h' h''
  | freshOwned h h' h'' => intro S' g hS hg; cases hg; exact .freshOwned h h' h''
  | _ => intro S' g hS hg; cases hg; constructor

theorem composes_same {S S' : TreeSite} {f g : ir.tree.Form} {parts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes S f parts T) (hS : SameSite S S') (hf : SameForm f g) :
    Composes S' g parts T := by
  cases h with
  | parameter hl => cases hf; exact .parameter (hS.count ▸ hl)
  | result hl => cases hf; exact .result (hS.count ▸ hl)
  | project => cases hf <;> exact .project
  | each hb ho ht =>
    cases hf
    obtain ⟨body', hb', hs⟩ := at_right hS.bodies hb
    exact .each hb' ho (tree_terms_same ht S' _ hS hs)
  | total hw hb ht =>
    cases hf
    obtain ⟨body', hb', hs⟩ := at_right hS.bodies hb
    exact .total hw hb' (tree_terms_same ht S' _ hS hs)
  | totalOwned hw hb ht =>
    cases hf
    obtain ⟨body', hb', hs⟩ := at_right hS.bodies hb
    exact .totalOwned hw hb' (tree_terms_same ht S' _ hS hs)
  | apply h1 h2 h3 ht =>
    cases hf
    refine .apply h1 h2 ?_ ?_
    · rw [← hS.before, ← hS.bodies.length_eq]
      exact same_refers hS.definitions .same h3
    · intro i x a k d l hx ha hk hd hl
      obtain ⟨d', hd', hs⟩ := at_left hS.definitions hd
      obtain ⟨l', hl', hsl⟩ := at_left hs.literals hl
      exact tree_terms_same (ht i x a k d' l' hx ha hk hd' hl') _ _
        (same_site_of hS.definitions _ hs) hsl
  | primitive h => cases hf; exact .primitive h
  | junction h => cases hf; exact .junction h
  | choose h => cases hf; exact .choose h
  | list h => cases hf; exact .list h
  | quantity h => cases hf; exact .quantity h
  | owned h => cases hf; exact .owned h
  | keep h => cases hf; exact .keep h
  | fresh h h' h'' => cases hf; exact .fresh h h' h''
  | freshOwned h h' h'' => cases hf; exact .freshOwned h h' h''
  | _ => cases hf; constructor

/-! ## Spots -/

variable {t t' : ir.tree.Program}

theorem same_site (h : SameTree t t') (s : Spot) : SameSite (s.site t) (s.site t') := by
  unfold Spot.site
  cases s.definition with
  | none => exact ⟨h.definitions, h.definitions.length_eq, .nil, rfl⟩
  | some f =>
    simp only
    have hr := rel_at h.definitions f
    cases hd : t.definitions.val[f]? with
    | none =>
      cases hd' : t'.definitions.val[f]? with
      | none => exact ⟨h.definitions, rfl, .nil, rfl⟩
      | some d' =>
        rw [hd, hd'] at hr
        cases hr
    | some d =>
      obtain ⟨d', hd', hs⟩ := rel_some hr hd
      rw [hd']
      exact same_site_of h.definitions f hs

theorem same_parameter (h : SameTree t t') (f x : Nat) :
    Option.Rel SameParameter (Spot.parameterAt t f x) (Spot.parameterAt t' f x) :=
  rel_bind (rel_at h.definitions f) fun _ _ hd => rel_at hd.parameters x

theorem same_terms_at (h : SameTree t t') (s : Spot) :
    Option.Rel Alike (s.terms t) (s.terms t') := by
  cases s with
  | body f b =>
    exact rel_bind (rel_at h.definitions f) fun _ _ hd =>
      rel_bind (rel_at hd.bodies b) fun _ _ hx => .some hx
  | default f x =>
    exact rel_bind (same_parameter h f x) fun _ _ hq =>
      rel_bind hq.default fun _ _ hx => .some hx
  | owner f x =>
    exact rel_bind (same_parameter h f x) fun _ _ hq =>
      rel_bind hq.owner fun _ _ hx => .some hx
  | predicate f x c =>
    exact rel_bind (same_parameter h f x) fun _ _ hq =>
      rel_bind (rel_at hq.predicates c) fun _ _ hx => .some hx.2
  | result f r =>
    exact rel_bind (rel_at h.definitions f) fun _ _ hd =>
      rel_bind (rel_at hd.outlets r) fun _ _ hx => .some hx.2.2
  | provider f i =>
    exact rel_bind (rel_at h.definitions f) fun _ _ hd =>
      rel_bind (rel_at hd.providers i) fun _ _ hx => .some hx.2
  | scale f i =>
    exact rel_bind (rel_at h.definitions f) fun _ _ hd =>
      rel_bind (rel_at hd.scales i) fun _ _ hx => .some hx.2.2
  | literal f k =>
    exact rel_bind (rel_at h.definitions f) fun _ _ hd =>
      rel_bind (rel_at hd.literals k) fun _ _ hx => .some hx
  | root g => exact rel_bind (rel_at h.implicits g) fun _ _ hx => .some hx.2.2

/-! ## Terms of definitions -/

theorem same_optional {x y : Option (alloc.vec.Vec ir.tree.Term)} (h : Option.Rel SameTerms x y) :
    Alike (x.toList.flatMap (·.val)) (y.toList.flatMap (·.val)) := by
  cases h with
  | none => exact .nil
  | some h => exact List.rel_append h .nil

theorem same_parameter_terms {x y : ir.tree.Parameter} (h : SameParameter x y) :
    Alike (parameterTerms x) (parameterTerms y) := by
  unfold parameterTerms
  rw [List.flatMap_append, List.flatMap_append]
  exact List.rel_append (List.rel_append (same_optional h.default) (same_optional h.owner))
    (forall_flat_map (fun _ _ hc => hc.2) h.predicates)

theorem same_definition_terms {d d' : ir.tree.Definition} (h : SameDefinition d d') :
    Alike (definitionTerms d) (definitionTerms d') := by
  unfold definitionTerms
  exact List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append
    (forall_flat_map (fun _ _ hc => hc) h.bodies)
    (forall_flat_map (fun _ _ hc => same_parameter_terms hc) h.parameters))
    (forall_flat_map (fun _ _ hc => hc.2.2) h.outlets))
    (forall_flat_map (fun _ _ hc => hc.2) h.providers))
    (forall_flat_map (fun _ _ hc => hc.2.2) h.scales))
    (forall_flat_map (fun _ _ hc => hc) h.literals)

theorem same_root_terms (h : SameTree t t') : Alike (rootTerms t) (rootTerms t') :=
  forall_flat_map (fun _ _ hc => hc.2.2) h.implicits

theorem same_program_terms (h : SameTree t t') : Alike (programTerms t) (programTerms t') :=
  List.rel_append (forall_flat_map (fun _ _ hc => same_definition_terms hc) h.definitions)
    (same_root_terms h)

/-! ## Programs -/

theorem same_used (h : SameTree t t') (hu : Used t) : Used t' := by
  refine ⟨fun d' hd' => ?_, fun d' hd' x' hx' hm => ?_, fun d' hd' s' hs' => ?_,
    fun f d' k hd' hk => ?_⟩
  · obtain ⟨d, hd, hs⟩ := mem_right h.definitions hd'
    rw [← hs.bodies.length_eq, ← hu.operators d hd]
    exact (same_filter_map (fun _ _ hf => same_body hf) (same_definition_terms hs)).symm
  · obtain ⟨d, hd, hs⟩ := mem_right h.definitions hd'
    obtain ⟨x, hx, hp⟩ := mem_right hs.parameters hx'
    have hn := hu.owners d hd x hx (by rw [hp.declared]; exact hm)
    have ho := hp.owner
    rw [hn] at ho
    cases hy : x'.owner with
    | none => rfl
    | some e => rw [hy] at ho; cases ho
  · obtain ⟨d, hd, hs⟩ := mem_right h.definitions hd'
    obtain ⟨s, hsc, h1, h2, -⟩ := mem_right hs.scales hs'
    have := hu.scales d hd s hsc
    rw [h1, h2] at this
    unfold Specification.IsDynamicUnit at this ⊢
    rw [← h.families]
    exact this
  · obtain ⟨d, hd, hs⟩ := at_left h.definitions hd'
    obtain ⟨x, hx, a, ha, hf, hb⟩ := hu.literals f d k hd (by rw [hs.literals.length_eq]; exact hk)
    obtain ⟨y, hy, hxy⟩ := forall_left (same_program_terms h) hx
    rw [ha] at hxy
    generalize hg : y.form = g at hxy
    cases hxy
    exact ⟨y, hy, a, hg, hf, hb⟩

theorem same_definition_tree {ds ds' : List ir.tree.Definition} {before : Nat}
    {d d' : ir.tree.Definition} {D : Meaning.Definition} (hd : List.Forall₂ SameDefinition ds ds')
    (hs : SameDefinition d d') (h : TreeDefinition ds before d D) :
    TreeDefinition ds' before d' D := by
  have hsite := same_site_of hd before hs
  refine ⟨fun i body' hb' => ?_, ?_, ?_, ?_⟩
  · obtain ⟨body, hb, hsb⟩ := at_left hs.bodies hb'
    exact same_trees hd hsb (h.operators i body hb)
  · refine forall_left' (fun a b c hab hac => ?_) hs.parameters h.parameters
    refine ⟨hab.label ▸ hac.label, ?_, hab.declared ▸ hac.list, hab.declared ▸ hac.rows, ?_, ?_⟩
    · have := hac.measure
      rw [hab.declared] at this
      revert this
      cases measureOf b.declared with
      | none => cases c.measure with
        | none => exact fun h => h
        | some q => exact fun h => h
      | some m =>
        cases c.measure with
        | none => exact fun h => h
        | some q =>
          obtain ⟨F, ω⟩ := q
          simp only
          rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have ho := hab.owner
          cases ha : a.owner with
          | none =>
            rw [ha] at ho h2
            cases hb : b.owner with
            | none => cases ω with
              | none => trivial
              | some w => exact h2
            | some e => rw [hb] at ho; cases ho
          | some e =>
            rw [ha] at ho h2
            obtain ⟨e', he', hs'⟩ := rel_some ho rfl
            rw [he']
            cases ω with
            | none => exact h2
            | some w => exact tree_terms_same h2 _ _ hsite hs'
    · have h2 := hac.default
      have ho := hab.default
      cases ha : a.default with
      | none =>
        rw [ha] at ho h2
        cases hb : b.default with
        | none =>
          revert h2
          cases c.default with
          | none => exact fun h => h
          | some w => exact fun h => h
        | some e => rw [hb] at ho; cases ho
      | some e =>
        rw [ha] at ho h2
        obtain ⟨e', he', hs'⟩ := rel_some ho rfl
        rw [he']
        revert h2
        cases c.default with
        | none => exact fun h => h
        | some w => exact fun h2 => tree_terms_same h2 _ _ hsite hs'
    · exact forall_left' (fun x y z hxy hxz =>
        ⟨hxy.1 ▸ hxz.1, tree_terms_same hxz.2 _ _ hsite hxy.2⟩) hab.predicates hac.predicates
  · exact forall_left' (fun x y z hxy hxz =>
      ⟨hxy.1 ▸ hxz.1, tree_terms_same hxz.2 _ _ hsite hxy.2.2⟩) hs.outlets h.results
  · exact forall_left' (fun x y z hxy hxz =>
      ⟨hxy.1 ▸ hxz.1, tree_terms_same hxz.2 _ _ hsite hxy.2⟩) hs.providers h.providers

theorem same_sizes {ds ds' : List ir.tree.Definition} {before : Nat} {d d' : ir.tree.Definition}
    (hd : List.Forall₂ SameDefinition ds ds') (hs : SameDefinition d d')
    (h : SizesWhole ds before d) : SizesWhole ds' before d' := by
  refine ⟨fun x' hx' e' he' => ?_, fun s' hs' => ?_, fun l' hl' => ?_⟩ <;>
    rw [← hs.bodies.length_eq]
  · obtain ⟨x, hx, hp⟩ := mem_right hs.parameters hx'
    obtain ⟨e, he, hse⟩ := rel_some' hp.owner he'
    exact same_trees hd hse (h.owners x hx e he)
  · obtain ⟨s, hsc, -, -, hst⟩ := mem_right hs.scales hs'
    exact same_trees hd hst (h.scales s hsc)
  · obtain ⟨l, hl, hst⟩ := mem_right hs.literals hl'
    exact same_trees hd hst (h.literals l hl)

theorem same_indexed {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (n : Nat) :
    List.Forall₂ (fun a b => R a.1 b.1 ∧ a.2 = b.2) (xs.zipIdx n) (ys.zipIdx n) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons hr _ ih => exact .cons ⟨hr, rfl⟩ (ih (n + 1))

theorem same_scales {ds ds' : List ir.tree.Definition} (hd : List.Forall₂ SameDefinition ds ds') :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ SameDefinition a.2.1 b.2.1 ∧
      a.2.2.family = b.2.2.family ∧ a.2.2.unit = b.2.2.unit ∧
      SameTerms a.2.2.term b.2.2.term) (scalesOf ds) (scalesOf ds') := by
  unfold scalesOf
  refine forall_flat_map (fun a b hab => ?_) (same_indexed hd 0)
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (hab.1.scales.imp fun x y hxy => ⟨hab.2, hab.1, hxy⟩))

theorem same_scale {ds ds' : List ir.tree.Definition} (hd : List.Forall₂ SameDefinition ds ds')
    {F u : Nat} {s : ir.tree.Scale} {s' : Meaning.Scale} (h : TreeScale ds F u s s') :
    TreeScale ds' F u s s' := by
  cases h with
  | literal => exact .literal
  | dynamic h =>
    refine .dynamic (forall_left' (fun a b c hab hac => ?_)
      (forall_filter (fun a b hab => ?_) (same_scales hd)) h)
    · obtain ⟨h1, h2, -, -, h3⟩ := hab
      obtain ⟨h4, h5⟩ := hac
      rw [h1] at h5 h4
      exact ⟨h4, tree_terms_same h5 _ _ (same_site_of hd _ h2) h3⟩
    · rw [hab.2.2.1, hab.2.2.2.1]

end Lemma.Proofs.ValidSame
