module
public import Proofs.Encode.IntakeDfs

/-! `application` and `application_in_table` (`core/src/eval/context.rs`): the first member (or
unit size) of a definition whose expression reaches an application with a name. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The search from a root is within the sizes the Rust needs. -/
def RootOk (nodes : List ir.program.Node) (root : Nat) : Prop :=
  root < nodes.length ∧
    (∀ (k : Nat) (n : ir.program.Node), NodeReach nodes root k → nodes[k]? = some n →
      (partsOut n).length < Usize.max) ∧
    (∑ k ∈ reachSet nodes root, nodeWeight nodes k) + 1 ≤ Usize.max

/-- The parts of every node are earlier nodes. -/
def PartsEarlier (nodes : List ir.program.Node) : Prop :=
  ∀ (i : Nat) (n : ir.program.Node), nodes[i]? = some n → ∀ j ∈ partsOut n, j < i

/-- No node reachable from the root is an application with the name. -/
def NoneIn (nodes : List ir.program.Node) (nm root : Nat) : Prop :=
  ∀ (k : Nat) (n : ir.program.Node), NodeReach nodes root k → nodes[k]? = some n →
    ¬ NamedNode nm n

/-- The node is reachable from the root and is an application with the name. -/
def FoundIn (nodes : List ir.program.Node) (nm root : Nat) (e : Nat) : Prop :=
  NodeReach nodes root e ∧ ∃ n, nodes[e]? = some n ∧ NamedNode nm n

theorem application_in_spec' (self : eval.context.Ctx) (root nm : Usize)
    (hp : PartsEarlier self.program.exprs.nodes.val)
    (hr : RootOk self.program.exprs.nodes.val root.val) :
    eval.context.Ctx.application_in self root nm ⦃ r =>
      (r = none → NoneIn self.program.exprs.nodes.val nm.val root.val) ∧
      (∀ f, r = some f → FoundIn self.program.exprs.nodes.val nm.val root.val f.val) ⦄ := by
  classical
  exact application_in_spec self root nm hr.1 hp hr.2.1 hr.2.2

theorem application_in_table_spec (self : eval.context.Ctx) (definition : ir.program.Definition)
    (t nm : Usize) (ht : t.val < definition.tables.val.length)
    (hp : PartsEarlier self.program.exprs.nodes.val)
    (hr : ∀ row ∈ definition.tables.val[t.val].rows.val,
      RootOk self.program.exprs.nodes.val row.size.val) :
    eval.context.Ctx.application_in_table self definition t nm ⦃ r =>
      (r = none → ∀ row ∈ definition.tables.val[t.val].rows.val,
        NoneIn self.program.exprs.nodes.val nm.val row.size.val) ∧
      (∀ o e, r = some (o, e) → o = none ∧ ∃ row ∈ definition.tables.val[t.val].rows.val,
        FoundIn self.program.exprs.nodes.val nm.val row.size.val e.val) ⦄ := by
  unfold eval.context.Ctx.application_in_table eval.context.Ctx.application_in_table_loop
  set rows := definition.tables.val[t.val].rows.val with hrows
  apply loop.spec_decr_nat
    (measure := fun (q : Option (Option Usize × Usize) × Usize) => rows.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.length ∧
      (q.1 = none → ∀ row ∈ rows.take q.2.val,
        NoneIn self.program.exprs.nodes.val nm.val row.size.val) ∧
      (∀ o e, q.1 = some (o, e) → o = none ∧ ∃ row ∈ rows,
        FoundIn self.program.exprs.nodes.val nm.val row.size.val e.val))
  · rintro ⟨fd, j⟩ ⟨hj, hnone, hsome⟩
    simp only at hj hnone hsome ⊢
    unfold eval.context.Ctx.application_in_table_loop.body
    cases hfd : fd with
    | some f =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨fun h => by simp at h, fun o e h => hsome o e (by rw [hfd]; exact h)⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hrl : (definition.tables.val[t.val]).rows.val.length = rows.length := rfl
      have hti : t.val < definition.tables.val.length := ht
      step as ⟨t1, ht1⟩
      by_cases hc : j < alloc.vec.Vec.len t1.rows
      · have hc' : j.val < rows.length := by
          have : t1 = definition.tables.val[t.val] := ht1
          subst this
          simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨ur, hur⟩
        have hurm : ur ∈ rows := by
          have : t1 = definition.tables.val[t.val] := ht1
          subst this
          rw [hur]; exact List.getElem_mem _
        have hok := application_in_spec' self ur.size nm hp (hr ur hurm)
        refine spec_bind hok ?_
        intro o ⟨ho1, ho2⟩
        have hj1 : (j + 1#usize : Result Usize) ⦃ j1 => j1.val = j.val + 1 ⦄ := by
          step as ⟨j1, hj1⟩; exact hj1
        cases o with
        | none =>
          simp only [Std.bind_ok]
          refine spec_bind hj1 ?_
          intro j1 hj1'
          simp only [spec_ok]
          have hurj : ur = rows[j.val] := by
            have : t1 = definition.tables.val[t.val] := ht1
            subst this; rw [hur]
          refine ⟨by omega, ?_, fun o e h => hsome o e (by rw [hfd]; exact h), by omega⟩
          intro _ row hrow
          rw [hj1'] at hrow
          have htk : rows.take (j.val + 1) = rows.take j.val ++ [rows[j.val]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hc']; rfl
          rw [htk, List.mem_append] at hrow
          rcases hrow with hrow | hrow
          · exact hnone hfd row hrow
          · have : row = ur := by rw [hurj]; simpa using hrow
            subst this; exact ho1 rfl
        | some e =>
          simp only [Std.bind_ok]
          refine spec_bind hj1 ?_
          intro j1 hj1'
          simp only [spec_ok]
          refine ⟨by omega, fun h => by simp at h, ?_, by omega⟩
          intro o' e' h
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, ur, hurm, ho2 e rfl⟩
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : rows.length ≤ j.val := by
          have : t1 = definition.tables.val[t.val] := ht1
          subst this
          simpa [alloc.vec.Vec.len] using hc
        refine ⟨fun _ => ?_, fun o e h => hsome o e (by rw [hfd]; exact h)⟩
        have := hnone hfd
        rwa [List.take_of_length_le hc'] at this
  · exact ⟨by simp, by simp, fun o e h => by simp at h⟩

/-- What `application` finds in a definition: a member whose expression, or a unit size, reaches an
application with the name. -/
def AppFound (nodes : List ir.program.Node) (nm : Nat) (D : ir.program.Definition)
    (o : Option Usize) (e : Usize) : Prop :=
  (∃ m ∈ D.members.val, o = some m.label ∧ FoundIn nodes nm m.expr.val e.val) ∨
    (o = none ∧ ∃ t ∈ D.tables.val, ∃ row ∈ t.rows.val, FoundIn nodes nm row.size.val e.val)

theorem application_loop0_spec (self : eval.context.Ctx) (nm : Usize)
    (definition : ir.program.Definition)
    (hp : PartsEarlier self.program.exprs.nodes.val)
    (hr : ∀ m ∈ definition.members.val, RootOk self.program.exprs.nodes.val m.expr.val) :
    eval.context.Ctx.application_loop0 self nm definition none 0#usize ⦃ r =>
      r.1 = definition ∧
      (r.2 = none → ∀ m ∈ definition.members.val,
        NoneIn self.program.exprs.nodes.val nm.val m.expr.val) ∧
      (∀ o e, r.2 = some (o, e) → ∃ m ∈ definition.members.val, o = some m.label ∧
        FoundIn self.program.exprs.nodes.val nm.val m.expr.val e.val) ⦄ := by
  unfold eval.context.Ctx.application_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Option (Option Usize × Usize) × Usize) =>
      definition.members.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ definition.members.val.length ∧
      (q.1 = none → ∀ m ∈ definition.members.val.take q.2.val,
        NoneIn self.program.exprs.nodes.val nm.val m.expr.val) ∧
      (∀ o e, q.1 = some (o, e) → ∃ m ∈ definition.members.val, o = some m.label ∧
        FoundIn self.program.exprs.nodes.val nm.val m.expr.val e.val))
  · rintro ⟨fd, j⟩ ⟨hj, hnone, hsome⟩
    simp only at hj hnone hsome ⊢
    unfold eval.context.Ctx.application_loop0.body
    cases hfd : fd with
    | some f =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨trivial, fun h => by simp at h, fun o e h => hsome o e (by rw [hfd]; exact h)⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hc : j < alloc.vec.Vec.len definition.members
      · have hc' : j.val < definition.members.val.length := by
          simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨m, hm⟩
        have hmm : m ∈ definition.members.val := by rw [hm]; exact List.getElem_mem _
        have hok := application_in_spec' self m.expr nm hp (hr m hmm)
        refine spec_bind hok ?_
        intro o ⟨ho1, ho2⟩
        have hj1 : (j + 1#usize : Result Usize) ⦃ j1 => j1.val = j.val + 1 ⦄ := by
          step as ⟨j1, hj1⟩; exact hj1
        cases o with
        | none =>
          simp only [Std.bind_ok]
          refine spec_bind hj1 ?_
          intro j1 hj1'
          simp only [spec_ok]
          refine ⟨by omega, ?_, fun o e h => hsome o e (by rw [hfd]; exact h), by omega⟩
          intro _ x hx
          rw [hj1'] at hx
          have htk : definition.members.val.take (j.val + 1) =
              definition.members.val.take j.val ++ [definition.members.val[j.val]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hc']; rfl
          rw [htk, List.mem_append] at hx
          rcases hx with hx | hx
          · exact hnone hfd x hx
          · have : x = m := by rw [hm]; simpa using hx
            subst this; exact ho1 rfl
        | some e =>
          simp only [Std.bind_ok]
          refine spec_bind hj1 ?_
          intro j1 hj1'
          simp only [spec_ok]
          refine ⟨by omega, fun h => by simp at h, ?_, by omega⟩
          intro o' e' h
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨m, hmm, rfl, ho2 e rfl⟩
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : definition.members.val.length ≤ j.val := by
          simpa [alloc.vec.Vec.len] using hc
        refine ⟨trivial, fun _ => ?_, fun o e h => hsome o e (by rw [hfd]; exact h)⟩
        have := hnone hfd
        rwa [List.take_of_length_le hc'] at this
  · exact ⟨by simp, by simp, fun o e h => by simp at h⟩

theorem application_loop1_spec (self : eval.context.Ctx) (nm : Usize)
    (definition : ir.program.Definition) (f0 : Option (Option Usize × Usize))
    (hp : PartsEarlier self.program.exprs.nodes.val)
    (hr : ∀ t ∈ definition.tables.val, ∀ row ∈ t.rows.val,
      RootOk self.program.exprs.nodes.val row.size.val)
    (hmem : f0 = none → ∀ m ∈ definition.members.val,
      NoneIn self.program.exprs.nodes.val nm.val m.expr.val)
    (hf0 : ∀ o e, f0 = some (o, e) → ∃ m ∈ definition.members.val, o = some m.label ∧
      FoundIn self.program.exprs.nodes.val nm.val m.expr.val e.val) :
    eval.context.Ctx.application_loop1 self nm definition f0 0#usize ⦃ r =>
      (r = none → (∀ m ∈ definition.members.val,
          NoneIn self.program.exprs.nodes.val nm.val m.expr.val) ∧
        ∀ t ∈ definition.tables.val, ∀ row ∈ t.rows.val,
          NoneIn self.program.exprs.nodes.val nm.val row.size.val) ∧
      (∀ o e, r = some (o, e) → AppFound self.program.exprs.nodes.val nm.val definition o e) ⦄ := by
  unfold eval.context.Ctx.application_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : Option (Option Usize × Usize) × Usize) =>
      definition.tables.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ definition.tables.val.length ∧
      (q.1 = none → (∀ m ∈ definition.members.val,
          NoneIn self.program.exprs.nodes.val nm.val m.expr.val) ∧
        ∀ t ∈ definition.tables.val.take q.2.val, ∀ row ∈ t.rows.val,
          NoneIn self.program.exprs.nodes.val nm.val row.size.val) ∧
      (∀ o e, q.1 = some (o, e) →
        AppFound self.program.exprs.nodes.val nm.val definition o e))
  · rintro ⟨fd, j⟩ ⟨hj, hnone, hsome⟩
    simp only at hj hnone hsome ⊢
    unfold eval.context.Ctx.application_loop1.body
    cases hfd : fd with
    | some f =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨fun h => by simp at h, fun o e h => hsome o e (by rw [hfd]; exact h)⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hc : j < alloc.vec.Vec.len definition.tables
      · have hc' : j.val < definition.tables.val.length := by
          simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        have hok := application_in_table_spec self definition j nm hc' hp (fun row hrow =>
          hr _ (List.getElem_mem _) row hrow)
        refine spec_bind hok ?_
        intro o ⟨ho1, ho2⟩
        have hj1 : (j + 1#usize : Result Usize) ⦃ j1 => j1.val = j.val + 1 ⦄ := by
          step as ⟨j1, hj1⟩; exact hj1
        refine spec_bind hj1 ?_
        intro j1 hj1'
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro hn
          refine ⟨(hnone hfd).1, ?_⟩
          intro t ht row hrow
          rw [hj1'] at ht
          have htk : definition.tables.val.take (j.val + 1) =
              definition.tables.val.take j.val ++ [definition.tables.val[j.val]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hc']; rfl
          rw [htk, List.mem_append] at ht
          rcases ht with ht | ht
          · exact (hnone hfd).2 t ht row hrow
          · have : t = definition.tables.val[j.val] := by simpa using ht
            subst this
            exact ho1 hn row hrow
        · intro o' e' h
          have := ho2 o' e' h
          obtain ⟨rfl, row, hrow, hf⟩ := this
          exact Or.inr ⟨rfl, definition.tables.val[j.val], List.getElem_mem _, row, hrow, hf⟩
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : definition.tables.val.length ≤ j.val := by
          simpa [alloc.vec.Vec.len] using hc
        refine ⟨fun _ => ?_, fun o e h => hsome o e (by rw [hfd]; exact h)⟩
        have := (hnone hfd)
        rw [List.take_of_length_le hc'] at this
        exact this
  · refine ⟨by simp, ?_, ?_⟩
    · intro h; exact ⟨hmem h, by simp⟩
    · intro o e h
      exact Or.inl (hf0 o e h)

/-- Every root that a definition has is within the sizes the Rust needs. -/
def RootsOk (nodes : List ir.program.Node) (defs : List ir.program.Definition) : Prop :=
  ∀ D ∈ defs, (∀ m ∈ D.members.val, RootOk nodes m.expr.val) ∧
    ∀ t ∈ D.tables.val, ∀ row ∈ t.rows.val, RootOk nodes row.size.val

theorem application_spec (self : eval.context.Ctx) (d nm : Usize)
    (hp : PartsEarlier self.program.exprs.nodes.val)
    (hr : RootsOk self.program.exprs.nodes.val self.program.definitions.val) :
    eval.context.Ctx.application self d nm ⦃ r =>
      match self.program.definitions.val[d.val]? with
      | none => r = none
      | some D =>
        (r = none → (∀ m ∈ D.members.val, NoneIn self.program.exprs.nodes.val nm.val m.expr.val) ∧
          ∀ t ∈ D.tables.val, ∀ row ∈ t.rows.val,
            NoneIn self.program.exprs.nodes.val nm.val row.size.val) ∧
        (∀ o e, r = some (o, e) → AppFound self.program.exprs.nodes.val nm.val D o e) ⦄ := by
  unfold eval.context.Ctx.application eval.context.Ctx.definition
  by_cases hc : d < alloc.vec.Vec.len self.program.definitions
  · have hc' : d.val < self.program.definitions.val.length := by
      simpa [alloc.vec.Vec.len] using hc
    simp only [hc, ↓reduceIte]
    step as ⟨D, hD⟩
    have hDm : D ∈ self.program.definitions.val := by rw [hD]; exact List.getElem_mem _
    have hDs : self.program.definitions.val[d.val]? = some D := by
      rw [List.getElem?_eq_getElem hc', hD]
    rw [hDs]
    obtain ⟨hrM, hrT⟩ := hr D hDm
    refine spec_bind (application_loop0_spec self nm D hp hrM) ?_
    rintro ⟨D1, f0⟩ ⟨hD1, hn0, hs0⟩
    simp only at hD1 hn0 hs0 ⊢
    subst hD1
    exact application_loop1_spec self nm D1 f0 hp hrT hn0 hs0
  · simp only [hc, ↓reduceIte]
    have hc' : self.program.definitions.val.length ≤ d.val := by
      simpa [alloc.vec.Vec.len] using hc
    simp [List.getElem?_eq_none hc']

end Lemma.Link.Encode
