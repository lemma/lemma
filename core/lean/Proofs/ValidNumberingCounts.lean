import Proofs.ValidDefinitions

/-! The numbers of what numbering writes, for part 1c of `TreesValid`. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs.ValidNumbering

open Specification Arranging ir.program Valid TreesAccepted

/-! ## The terms of a tree -/

/-- So many terms more, as far as there is room. -/
def Grows (a b : alloc.vec.Vec Node) (n : Nat) : Prop := Roomy a →
  b.val.length = min ir.numbering.ROOM.val (a.val.length + n)

theorem Grows.roomy {a b : alloc.vec.Vec Node} {n : Nat} (h : Grows a b n) (ha : Roomy a) :
    Roomy b := by
  unfold Roomy
  rw [h ha]
  exact Nat.min_le_left _ _

theorem Grows.same (a : alloc.vec.Vec Node) : Grows a a 0 := fun h => by
  unfold Roomy at h
  omega

theorem Grows.trans {a b c : alloc.vec.Vec Node} {n m : Nat} (h : Grows a b n) (h' : Grows b c m) :
    Grows a c (n + m) := fun ha => by
  rw [h' (h.roomy ha), h ha]
  omega

theorem added_length {α : Type} {v r : alloc.vec.Vec α} {a : α}
    (h : ir.numbering.added v a = ok r) (hv : v.val.length ≤ ir.numbering.ROOM.val) :
    r.val.length = min ir.numbering.ROOM.val (v.val.length + 1) := by
  unfold ir.numbering.added at h
  simp only [ir.numbering.ROOM] at *
  split at h
  · rw [pushed_partial h (by scalar_tac), List.length_append, List.length_singleton]
    scalar_tac
  · obtain rfl := ok_inj h
    scalar_tac

theorem push_grows {terms : alloc.vec.Vec Node} {scope : Usize} {ty : Ty} {term : Term}
    {w : ir.numbering.Written} (h : ir.numbering.push terms scope ty term = ok w) :
    Grows terms w.terms 1 := by
  unfold ir.numbering.push at h
  simp only [ty_clone, bind_iff, bind_ok, Result.ok.injEq] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact added_length hv

theorem put_term_grows {w w' : ir.numbering.Pending} {height : Usize} {ty : Ty} {term : Term}
    (h : ir.numbering.put_term w height ty term = ok (some w')) : Grows w.terms w'.terms 1 := by
  unfold ir.numbering.put_term at h
  simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at h
  obtain ⟨n, hn, _, _, _, _, rfl⟩ := h
  exact push_grows hn

theorem write_found_grows {terms : alloc.vec.Vec Node} {operator : ir.tree.ListOperator} {ty : Ty}
    {body : ir.numbering.Placed} {w : ir.numbering.Written} {b : Usize}
    (h : ir.numbering.write_found terms operator ty body = ok w) :
    Grows terms w.terms (findBody (.Each operator b)).toList.length := by
  unfold ir.numbering.write_found at h
  cases operator with
  | Find => exact push_grows h
  | _ =>
    obtain rfl := ok_inj h
    exact .same _

theorem put_next_grows {w w' : ir.numbering.Pending} {known : ir.numbering.Known} {t : ir.tree.Term}
    (h : ir.numbering.put_next w known t = ok (some w')) :
    Grows w.terms w'.terms ((findBody t.form).toList.length + 1) := by
  obtain ⟨ty, form⟩ := t
  unfold ir.numbering.put_next at h
  cases form with
  | Boolean b => exact put_term_grows h
  | Number q =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_grows h
  | Ratio q =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_grows h
  | Read l => exact put_term_grows h
  | Binder k => exact put_term_grows h
  | Primitive op n =>
    simp only [ir.numbering.put_primitive] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Junction b n =>
    simp only [ir.numbering.put_junction] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Choose n =>
    simp only [ir.numbering.put_choose] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
        exact put_term_grows h
      · simp at h
    · simp at h
  | Veto k m => exact put_term_grows h
  | Probe =>
    simp only [ir.numbering.put_probe] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Own => exact put_term_grows h
  | Implicit g => exact put_term_grows h
  | Project label ds =>
    simp only [ir.numbering.put_project] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | List n =>
    simp only [ir.numbering.put_list] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | End last =>
    simp only [ir.numbering.put_end] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Each op b =>
    simp only [ir.numbering.put_each, ir.numbering.put_operator] at h
    split at h
    · split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, found, hf, _, -, h⟩ := h
        exact (write_found_grows hf (b := b)).trans (put_term_grows h)
      · simp at h
    · simp at h
  | Quantity q =>
    simp only [ir.numbering.put_quantity] at h
    split at h
    · split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, h⟩ := h
        exact put_term_grows h
      · simp at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      exact put_term_grows h
  | Magnitude F u =>
    simp only [ir.numbering.put_magnitude] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Keep op n j =>
    simp only [ir.numbering.put_keep] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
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
          exact put_term_grows h
        · simp at h
      · exact put_term_grows h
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
          exact put_term_grows h
        · simp at h
      · split at h
        · simp only [bind_iff] at h
          obtain ⟨_, -, _, -, h⟩ := h
          exact put_term_grows h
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
        exact put_term_grows h
  | Text t =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_grows h
  | Date d => exact put_term_grows h
  | Time d => exact put_term_grows h
  | Instant => exact put_term_grows h

/-- A loop over a slice that adds terms for every element. -/
theorem each_grows {α ω : Type} (tree : Slice α) (step : Option ω → α → Result (Option ω))
    (terms : ω → alloc.vec.Vec Node) (n : α → Nat) (hnone : ∀ a, step none a = ok none)
    (hstep : ∀ a w w', step (some w) a = ok (some w') → Grows (terms w) (terms w') (n a))
    {w r : ω}
    (h : loop (fun (w, i) => if i < Slice.len tree then do
        let a ← Slice.index_usize tree i
        let w1 ← step w a
        let i1 ← i + 1#usize
        ok (cont (w1, i1)) else ok (done w)) (some w, 0#usize) = ok (some r)) :
    Grows (terms w) (terms r) (tree.val.map n).sum := by
  have := each_partial tree step
    (fun i v => Grows (terms w) (terms v) ((tree.val.take i).map n).sum) hnone
    (fun i a v v' ha hi hv => by
      rw [take_next ha, List.map_append, List.sum_append]
      simpa using hi.trans (hstep a v v' hv))
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      simpa using Grows.same (terms w)) h
  rwa [List.take_length] at this

/-- The nodes of terms. -/
def nodesOf (ts : List ir.tree.Term) : Nat :=
  ts.length + (ts.filterMap fun x => findBody x.form).length

theorem nodes_append (ts us : List ir.tree.Term) : nodesOf (ts ++ us) = nodesOf ts + nodesOf us := by
  simp only [nodesOf, List.length_append, List.filterMap_append]
  omega

theorem nodes_flat {α : Type} (g : α → List ir.tree.Term) (xs : List α) :
    nodesOf (xs.flatMap g) = (xs.map fun x => nodesOf (g x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, nodes_append, ih, List.map_cons, List.sum_cons]

theorem nodes_one (ts : List ir.tree.Term) :
    (ts.map fun x => (findBody x.form).toList.length + 1).sum = nodesOf ts := by
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    rw [List.map_cons, List.sum_cons, ih, ← List.singleton_append, nodes_append]
    congr 1
    cases hf : findBody x.form <;> simp [nodesOf, hf]

theorem write_grows {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {tree : Slice ir.tree.Term} {w : ir.numbering.Written}
    (h : ir.numbering.write terms scope known tree = ok (some w)) :
    Grows terms w.terms (nodesOf tree.val) := by
  unfold ir.numbering.write at h
  rw [bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some v =>
    have := each_grows tree
      (fun w t => ir.numbering.then_put w { bodies := known.bodies, literals := known.literals } t)
      (·.terms) (fun t => (findBody t.form).toList.length + 1) (fun _ => rfl)
      (fun t v v' hv => put_next_grows hv) ho
    rw [nodes_one] at this
    simp only [ir.numbering.only] at h
    split at h
    · simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      exact this
    · simp at h

theorem write_implicits_grows {terms : alloc.vec.Vec Node}
    {literals : Slice (alloc.vec.Vec Usize)} {list : Slice ir.tree.Implicit}
    {w : ir.numbering.WrittenImplicits}
    (h : ir.numbering.write_implicits terms literals list = ok (some w)) :
    Grows terms w.terms (list.val.map fun i => nodesOf i.root.val).sum := by
  unfold ir.numbering.write_implicits at h
  rw [bind_iff] at h
  obtain ⟨s, -, h⟩ := h
  refine each_grows list (fun w c => ir.numbering.then_implicit w
    { bodies := s, literals } c) (·.terms)
    (fun i => nodesOf i.root.val) (fun _ => rfl) (fun c v v' hv => ?_) h
  simp only [ir.numbering.then_implicit, ir.numbering.write_implicit, bind_iff] at hv
  obtain ⟨o, ho, hv⟩ := hv
  cases o with
  | none => simp at hv
  | some x =>
    simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
    obtain ⟨_, -, _, -, rfl⟩ := hv
    have := write_grows ho
    rwa [deref_val] at this

/-! ## The parts of numbering -/

/-- What numbering does, one thing after another. -/
structure Parts (t : ir.tree.Program) (p : Program) (start w : ir.numbering.Numbering)
    (rest : ir.numbering.WrittenImplicits) : Prop where
  scopes : start.scopes.val = [.Root]
  binders : ∃ vs, start.«variables».val = [vs] ∧ vs.val = []
  terms : start.terms.val = []
  none : start.definitions.val = []
  noScales : start.scales.val = []
  noLiterals : start.literals.val = []
  definitions : ir.numbering.write_definitions start (alloc.vec.Vec.deref t.definitions) = ok (some w)
  implicits : ir.numbering.write_implicits w.terms (alloc.vec.Vec.deref w.literals)
    (alloc.vec.Vec.deref t.implicits) = ok (some rest)
  applications : ir.numbering.applications_from (alloc.vec.Vec.deref rest.terms)
    (alloc.vec.Vec.len w.terms) = ok p.applications
  families : ir.numbering.families_of (alloc.vec.Vec.deref w.scales)
    (alloc.vec.Vec.deref t.families) = ok p.families
  program : p.definitions = w.definitions ∧ p.implicits = rest.implicits ∧ p.scopes = w.scopes ∧
    p.«variables» = w.«variables» ∧ p.terms = rest.terms ∧ p.root = t.root

theorem parts {t : ir.tree.Program} {p : Program} (h : ir.numbering.number t = ok (some p)) :
    ∃ start w rest, Parts t p start w rest := by
  simp only [ir.numbering.number, bind_iff] at h
  obtain ⟨b, -, h⟩ := h
  cases b with
  | false => simp at h
  | true =>
  simp only [ite_true, ir.numbering.write_program, bind_iff] at h
  obtain ⟨v, hv, v1, hv1, o, ho, h⟩ := h
  have hv := pushed_partial hv (by simp; scalar_tac)
  have hv1 := pushed_partial hv1 (by simp; scalar_tac)
  cases o with
  | none => simp at h
  | some w =>
    simp only [ir.numbering.number_after, bind_iff] at h
    obtain ⟨r, hr, h⟩ := h
    cases r with
    | none => simp at h
    | some r =>
      simp only [ir.numbering.written, bind_iff, Result.ok.injEq, Option.some.injEq] at h
      obtain ⟨_, ha, _, hf, rfl⟩ := h
      exact ⟨_, w, r, by simp [hv], ⟨alloc.vec.Vec.new Variable, by simp [hv1], by simp⟩, by simp, by simp, by simp, by simp,
        ho, hr, ha, hf, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Parts.start {t : ir.tree.Program} {p : Program} {start w : ir.numbering.Numbering}
    {rest : ir.numbering.WrittenImplicits} (h : Parts t p start w rest) :
    Definitions t.definitions.val 0 start := by
  obtain ⟨vs, hvs, -⟩ := h.binders
  exact
    { terms := by simp [Roomy, h.terms]
      scopes := by simp [ir.numbering.ROOM, h.scopes]
      binders := by simp [ir.numbering.ROOM, hvs]
      length := by simp [h.none]
      counts := by simp [h.none]
      scales := ⟨by simp [h.noScales], fun _ => by simp [h.noScales],
        fun _ _ _ => by simp [scalesOf, h.noScales]⟩
      literals := ⟨by simp [h.noLiterals], by simp [h.noLiterals], by simp [h.noLiterals]⟩
      whole := by simp
      written := by simp [h.none] }

/-- What holds of the definitions one after another. -/
theorem definitions_loop {list : Slice ir.tree.Definition} (inv : Nat → ir.numbering.Numbering → Prop)
    (hstep : ∀ i a w w', list.val[i]? = some a → Definitions list.val i w →
      Definitions list.val (i + 1) w' → inv i w →
      ir.numbering.write_definition w a = ok (some w') → inv (i + 1) w')
    {w r : ir.numbering.Numbering} (hd : Definitions list.val 0 w) (h0 : inv 0 w)
    (h : ir.numbering.write_definitions w list = ok (some r)) :
    Definitions list.val list.val.length r ∧ inv list.val.length r := by
  refine each_partial list (fun w c => ir.numbering.then_definition w c)
    (fun i v => Definitions list.val i v ∧ inv i v) (fun _ => rfl) ?_ ?_ h
  · rintro i a v v' ha ⟨hv, hi⟩ hw
    obtain ⟨o, ho, hs⟩ := spec_imp_exists (write_definition_spec list.val i v a hv ha list.property)
    have hw : ir.numbering.write_definition v a = ok (some v') := hw
    rw [hw] at ho
    obtain rfl := ok_inj ho
    exact ⟨hs, hstep i a v v' ha hv hs hi hw⟩
  · intro v hv
    obtain rfl := Option.some.inj hv
    exact ⟨hd, h0⟩

/-! ## Counts -/

/-- The nodes of a definition. -/
def definitionNodes (d : ir.tree.Definition) : Nat :=
  nodesOf (definitionTerms d) + 2 * d.parameters.val.length

/-- The scopes of a definition. -/
def definitionScopes (d : ir.tree.Definition) : Nat :=
  2 + d.parameters.val.length + d.bodies.val.length

theorem definition_nodes (ds : List ir.tree.Definition) : (ds.map definitionNodes).sum =
    nodesOf (ds.flatMap definitionTerms) + 2 * (ds.map (·.parameters.val.length)).sum := by
  rw [nodes_flat]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, definitionNodes]
    omega

theorem term_count (t : ir.tree.Program) : termCount t =
    (t.definitions.val.map definitionNodes).sum +
      (t.implicits.val.map fun i => nodesOf i.root.val).sum := by
  rw [definition_nodes, ← nodes_flat (fun i : ir.tree.Implicit => i.root.val)]
  have := nodes_append (t.definitions.val.flatMap definitionTerms) (rootTerms t)
  have hp : programTerms t = t.definitions.val.flatMap definitionTerms ++ rootTerms t := rfl
  rw [← hp] at this
  change nodesOf (programTerms t) + _ = _
  rw [this]
  unfold rootTerms
  omega

/-- The numbers of what is written of the first definitions. -/
structure Counts (list : List ir.tree.Definition) (i : Nat) (w : ir.numbering.Numbering) : Prop where
  terms : w.terms.val.length =
    min ir.numbering.ROOM.val ((list.take i).map definitionNodes).sum
  scopes : Small w.terms → w.scopes.val.length =
    min ir.numbering.ROOM.val (1 + ((list.take i).map definitionScopes).sum)

theorem definitions_counts {t : ir.tree.Program} {p : Program} {start w : ir.numbering.Numbering}
    {rest : ir.numbering.WrittenImplicits} (hu : Used t) (h : Parts t p start w rest) :
    Definitions t.definitions.val t.definitions.val.length w ∧
      Counts t.definitions.val t.definitions.val.length w := by
  have := definitions_loop (list := alloc.vec.Vec.deref t.definitions)
    (fun i v => Counts t.definitions.val i v) ?_ (by rw [deref_val]; exact h.start) ?_ h.definitions
  · rwa [deref_val] at this
  · intro i a v v' ha hv _ hi hw
    rw [deref_val] at ha
    obtain ⟨h1, h2, -⟩ := write_definition_counts hw hv.terms hv.scopes
    have hn : v'.terms.val.length =
        min ir.numbering.ROOM.val (v.terms.val.length + definitionNodes a) := by
      rw [h1]
      unfold definitionNodes nodesOf
      omega
    refine ⟨?_, fun hs => ?_⟩
    · rw [hn, hi.terms, take_next ha]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega
    · have hsm : Small v.terms := by
        have := hv.terms
        unfold Roomy at this
        unfold Small at hs ⊢
        omega
      rw [h2 hs (hu.operators a (List.mem_of_getElem? ha)), hi.scopes hsm, take_next ha]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, definitionScopes]
      omega
  · refine ⟨by simp [h.terms], fun _ => ?_⟩
    simp [h.scopes, ir.numbering.ROOM]

theorem implicits_length {t : ir.tree.Program} {p : Program} {start w : ir.numbering.Numbering}
    {rest : ir.numbering.WrittenImplicits} (h : Parts t p start w rest)
    (hd : Definitions t.definitions.val t.definitions.val.length w) :
    rest.implicits.val.length = t.implicits.val.length := by
  have hi := write_implicits_spec
    ⟨⟨t.definitions.val, t.definitions.val.length, [], 0⟩, [], w.literals.val⟩ w.terms
    (alloc.vec.Vec.deref w.literals) rfl (deref_val _) (alloc.vec.Vec.deref t.implicits) hd.terms
    ⟨by simp, fun _ b pl body hb => by simp at hb, hd.literals⟩
  obtain ⟨o, ho, hi⟩ := spec_imp_exists hi
  rw [h.implicits] at ho
  obtain rfl := ok_inj ho
  have := hi.length
  rwa [deref_val] at this

theorem families_length {t : ir.tree.Program} {p : Program} {start w : ir.numbering.Numbering}
    {rest : ir.numbering.WrittenImplicits} (h : Parts t p start w rest) :
    p.families.val.length = t.families.val.length := by
  obtain ⟨o, ho, hi, -⟩ := spec_imp_exists
    (families_of_spec (alloc.vec.Vec.deref w.scales) (alloc.vec.Vec.deref t.families))
  rw [h.families] at ho
  obtain rfl := ok_inj ho
  rwa [deref_val] at hi

theorem counts {t : ir.tree.Program} {p : Program} (hu : Used t)
    (h : ir.numbering.number t = ok (some p)) :
    p.terms.val.length = min ir.numbering.ROOM.val (termCount t) ∧
    (p.terms.val.length ≤ planning.sizes.SIZE.val →
      p.scopes.val.length = min ir.numbering.ROOM.val (scopeCount t)) ∧
    p.definitions.val.length = t.definitions.val.length ∧
    p.implicits.val.length = t.implicits.val.length ∧
    p.families.val.length = t.families.val.length := by
  obtain ⟨start, w, rest, hp⟩ := parts h
  obtain ⟨hd, hc⟩ := definitions_counts hu hp
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp.program
  have hg := write_implicits_grows hp.implicits hd.terms
  rw [deref_val] at hg
  have ht := hc.terms
  rw [List.take_length] at ht
  refine ⟨?_, fun hs => ?_, p1 ▸ hd.length, p2 ▸ implicits_length hp hd, families_length hp⟩
  · rw [p5, hg, ht, term_count]
    omega
  · rw [p3, hc.scopes (by rw [p5, hg] at hs; unfold Small; omega), List.take_length]
    rfl

end Lemma.Proofs.ValidNumbering
