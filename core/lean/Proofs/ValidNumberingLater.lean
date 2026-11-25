import Proofs.ValidNumberingCounts

/-! What is written of a definition stays so when more is written, for part 1c of `TreesValid`. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs.ValidNumbering

open Specification Arranging ir.program Valid TreesAccepted

/-! ## Literal arguments -/

/-- A form has only its own literal arguments. -/
theorem put_literal {bodies : Nat → Option ir.numbering.Placed} {literal literal' : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {T : Term} (h : Put bodies literal found f ps T)
    (hl : ∀ a, f = .Apply a → ∀ x ∈ a.arguments.val, ∀ k, x.literal = some k → ∀ e,
      literal a.definition.val k.val = some e → literal' a.definition.val k.val = some e) :
    Put bodies literal' found f ps T := by
  cases h with
  | apply h1 h2 h3 h4 h5 =>
    refine .apply h1 h2 ?_ h4 h5
    have hl := hl _ rfl
    revert h3 hl
    generalize alloc.vec.Vec.val _ = xs, alloc.vec.Vec.val _ = ys
    intro h3 hl
    induction h3 with
    | nil => exact .nil
    | part hx _ ih => exact .part hx (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    | literal hx he _ ih =>
      exact .literal hx (hl _ List.mem_cons_self _ hx _ he)
        (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
  | project h => exact .project h
  | each h h' => exact .each h h'
  | quantity h => exact .quantity h
  | owned h => exact .owned h
  | fresh h => exact .fresh h
  | freshOwned h => exact .freshOwned h
  | sum h h' => exact .sum h h'
  | sumOwned h h' => exact .sumOwned h h'
  | _ => constructor

theorem tree_literal {nodes : List Node} {scope : Usize} {bodies : Nat → Option ir.numbering.Placed}
    {literal literal' : Nat → Nat → Option Usize} {ts : List ir.tree.Term} {first last : Nat}
    {place found : Nat → Usize}
    (h : TreeAt nodes scope bodies literal ts first last place found)
    (hl : ∀ x ∈ ts, ∀ a, x.form = .Apply a → ∀ b ∈ a.arguments.val, ∀ k, b.literal = some k → ∀ e,
      literal a.definition.val k.val = some e → literal' a.definition.val k.val = some e) :
    TreeAt nodes scope bodies literal' ts first last place found :=
  { h with
    node := fun i x hx => by
      obtain ⟨term, hn, hp⟩ := h.node i x hx
      exact ⟨term, hn, put_literal hp fun a ha => hl x (List.mem_of_getElem? hx) a ha⟩ }

/-! ## Spots of definitions -/

/-- A spot of a definition is of one that is there. -/
theorem spot_definition {t : ir.tree.Program} {s : Spot} {ts : List ir.tree.Term} {f : Nat}
    (hs : s.terms t = some ts) (hf : s.definition = some f) :
    ∃ z, t.definitions.val[f]? = some z := by
  cases hz : t.definitions.val[f]? with
  | some z => exact ⟨z, rfl⟩
  | none => cases s <;> simp_all [Spot.terms, Spot.parameterAt, Spot.definition]

/-- A spot that is of no definition is that of a root binding term. -/
theorem spot_root {t : ir.tree.Program} {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hf : s.definition = none) :
    ∃ g i, s = .root g ∧ t.implicits.val[g]? = some i ∧ ts = i.root.val := by
  cases s with
  | root g =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact ⟨g, i, rfl, hi, rfl⟩
  | _ => simp [Spot.definition] at hf

/-- A spot of a definition is one tree. -/
theorem spot_trees {t : ir.tree.Program} {s : Spot} {ts : List ir.tree.Term} {f : Nat}
    {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    (hw : DefinitionWhole t.definitions.val f z) (hs : s.terms t = some ts)
    (hf : s.definition = some f) : ∃ n, Trees t.definitions.val f n ts 1 := by
  cases s <;> simp only [Spot.definition, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    simp only [Spot.terms, Spot.parameterAt, hz, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.some.injEq] at hs
  · obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨_, hw.operators _ x hx⟩
  · obtain ⟨x, hx, e, he, rfl⟩ := hs
    exact ⟨_, hw.defaults x (List.mem_of_getElem? hx) e he⟩
  · obtain ⟨x, hx, e, he, rfl⟩ := hs
    exact ⟨_, hw.owners x (List.mem_of_getElem? hx) e he⟩
  · obtain ⟨x, hx, c, hc, rfl⟩ := hs
    exact ⟨_, hw.predicates x (List.mem_of_getElem? hx) c (List.mem_of_getElem? hc)⟩
  · obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨_, hw.bodies x (List.mem_of_getElem? hx)⟩
  · obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨_, hw.providers x (List.mem_of_getElem? hx)⟩
  · obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨_, hw.scales x (List.mem_of_getElem? hx)⟩
  · obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨_, hw.literals x (List.mem_of_getElem? hx)⟩

/-! ## Places that agree -/

variable {t : ir.tree.Program} {N N' : Places}

theorem agree_root {s : Spot} (h : Places.Agree N' N s) : N'.root t s = N.root t s := by
  unfold Places.root
  rw [h.term]

theorem agree_root_of {s : Spot} (h : Places.Agree N' N s) : N'.rootOf t s = N.rootOf t s := by
  unfold Places.rootOf
  rw [agree_root h]

theorem agree_body {f : Nat} (h : ∀ s : Spot, s.definition = some f → Places.Agree N' N s) :
    N'.body t (some f) = N.body t (some f) := by
  funext b
  have hb := h (.body f b) rfl
  simp only [Places.body, Option.bind_eq_bind, Option.bind_some, agree_root_of hb, hb.scope, hb.element]

theorem Agree.refl (s : Spot) : Places.Agree N N s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Agree.trans {N'' : Places} {s : Spot} (h : Places.Agree N'' N' s)
    (h' : Places.Agree N' N s) : Places.Agree N'' N s :=
  ⟨h.scope.trans h'.scope, h.term.trans h'.term, h.found.trans h'.found, h.first.trans h'.first,
    h.last.trans h'.last, h.element.trans h'.element⟩

/-! ## Definitions -/

theorem parameter_later {X X' : Stock} {f : Usize} {x : Nat} {scope : Usize}
    {z : ir.tree.Parameter} {y : Parameter} (h : ParameterAt t X N f x scope z y)
    (h1 : X.terms <+: X'.terms) (h2 : X.scopes <+: X'.scopes) (h3 : X.binders <+: X'.binders)
    (hN : ∀ s : Spot, s.definition = some f.val → Places.Agree N' N s) :
    ParameterAt t X' N' f x scope z y where
  label := h.label
  declared := h.declared
  own := by
    obtain ⟨k, hk, hn⟩ := h.own
    exact ⟨k, hk, at_prefix h1 hn⟩
  given := by
    obtain ⟨k, hk, hn⟩ := h.given
    exact ⟨k, hk, at_prefix h1 hn⟩
  default := by rw [agree_root_of (hN _ rfl)]; exact h.default
  owner := by rw [agree_root_of (hN _ rfl)]; exact h.owner
  predicates := ⟨h.predicates.1, fun c a b ha hb => by
    rw [agree_root (hN _ rfl)]
    exact h.predicates.2 c a b ha hb⟩
  scope := by
    obtain ⟨k, hk, hn⟩ := h.scope
    exact ⟨k, hk, at_prefix h2 hn⟩
  binders := by
    obtain ⟨vs, hk, hn⟩ := h.binders
    exact ⟨vs, at_prefix h3 hk, hn⟩
  predicateScopes c := by rw [(hN (.predicate f.val x c) rfl).scope]; exact h.predicateScopes c

/-- What is written of a definition is so of a longer stock, when its trees are. -/
theorem definition_later {X X' : Stock} {f : Usize} {z : ir.tree.Definition} {y : Definition}
    {first last before after : Nat}
    (h : DefinitionAt t X N f z y first last before after) (h1 : X.terms <+: X'.terms)
    (h2 : X.scopes <+: X'.scopes) (h3 : X.binders <+: X'.binders) (h4 : X.literals <+: X'.literals)
    (hs : after ≤ X.scopes.length) (hN : ∀ s : Spot, s.definition = some f.val → Places.Agree N' N s)
    (hT : ∀ (s : Spot) ts, s.definition = some f.val → s.terms t = some ts →
      TreeAt X'.terms (N.scope s) (N.body t s.definition) (N.literal t) ts (N.first s) (N.last s)
        (N.term s) (N.found s) →
      TreeAt X'.terms (N.scope s) (N.body t s.definition) (N'.literal t) ts (N.first s) (N.last s)
        (N.term s) (N.found s)) :
    DefinitionAt t X' N' f z y first last before after where
  scope := at_prefix h2 h.scope
  providerScope := at_prefix h2 h.providerScope
  binders := by
    obtain ⟨vs, hk, hn⟩ := h.binders
    exact ⟨vs, at_prefix h3 hk, hn⟩
  providerBinders := by
    obtain ⟨vs, hk, hn⟩ := h.providerBinders
    exact ⟨vs, at_prefix h3 hk, hn⟩
  scopes s hf hb hp := by rw [(hN s hf).scope]; exact h.scopes s hf hb hp
  parameters := ⟨h.parameters.1, fun x a b ha hb =>
    parameter_later (h.parameters.2 x a b ha hb) h1 h2 h3 hN⟩
  outlets := ⟨h.outlets.1, fun r a b ha hb => by
    rw [agree_root (hN _ rfl)]
    exact h.outlets.2 r a b ha hb⟩
  providers := ⟨h.providers.1, fun i a b ha hb => by
    rw [agree_root (hN _ rfl)]
    exact h.providers.2 i a b ha hb⟩
  literals := by
    obtain ⟨ls, hl, hv⟩ := h.literals
    refine ⟨ls, at_prefix h4 hl, hv.trans (List.map_congr_left fun k _ => ?_)⟩
    exact (agree_root (hN _ rfl)).symm
  trees s ts hf hts := by
    obtain ⟨ht, hl⟩ := h.trees s ts hf hts
    have hb : N'.body t s.definition = N.body t s.definition := by
      rw [hf]
      exact agree_body hN
    have ha := hN s hf
    rw [ha.scope, ha.term, ha.found, ha.first, ha.last, hb]
    exact ⟨hT s ts hf hts (ht.later h1), hl⟩
  apart s s' ts ts' hf hf' hs hs' hne := by
    rw [(hN s hf).first, (hN s hf).last, (hN s' hf').first, (hN s' hf').last]
    exact h.apart s s' ts ts' hf hf' hs hs' hne
  all e he he' := by
    rcases h.all e he he' with ⟨s, ts, hf, hs, hb, hl⟩ | h
    · exact .inl ⟨s, ts, hf, hs, by rw [(hN s hf).first]; exact hb, by rw [(hN s hf).last]; exact hl⟩
    · exact .inr h
  bodies s ts i x b hf hts hx hb := by
    obtain ⟨hscope, hlt⟩ := h.bodies s ts i x b hf hts hx hb
    rw [(hN s hf).scope, (hN s hf).term, (hN (.body f.val b) rfl).scope]
    exact ⟨at_prefix h2 hscope, hlt⟩
  bodyBinders b body hb := by
    obtain ⟨vs, hk, hv⟩ := h.bodyBinders b body hb
    rw [(hN (.body f.val b) rfl).scope, (hN (.body f.val b) rfl).element]
    exact ⟨vs, at_prefix h3 hk, hv⟩
  bodyScopes σ e d hb ha hσ := by
    have hlt : σ < X.scopes.length := by omega
    have : X.scopes[σ]? = some (.Body e d) := by
      rw [← hσ, List.getElem?_eq_getElem hlt, at_prefix h2 (List.getElem?_eq_getElem hlt)]
    obtain ⟨b, body, hbody, rfl⟩ := h.bodyScopes σ e d hb ha this
    exact ⟨b, body, hbody, by rw [(hN (.body f.val b) rfl).scope]⟩
  applications s ts i x a hf hts hx ha := by
    rw [(hN s hf).term]
    exact h.applications s ts i x a hf hts hx ha
  listed n e he := by
    obtain ⟨s, ts, i, x, a, hf, hts, hx, ha, hn, rfl⟩ := h.listed n e he
    exact ⟨s, ts, i, x, a, hf, hts, hx, ha, hn, by rw [(hN s hf).term]⟩

end Lemma.Proofs.ValidNumbering
