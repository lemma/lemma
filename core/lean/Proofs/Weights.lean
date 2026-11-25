import Proofs.Counting
import Proofs.Frames
import Proofs.Values

/-! What is counted of the values of places (`CORE.md` 6.6): the lengths of lists, and how often an
instance is a value or an element of one. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

/-! ## Sums -/

/-- A sum is at most another when its terms go to different terms that are not less. -/
theorem sum_le_of_once {ι κ : Type} {s : Finset ι} {t : Finset κ} {f : ι → Nat} {g : κ → Nat}
    {R : ι → κ → Prop} (total : ∀ i ∈ s, f i ≠ 0 → ∃ j ∈ t, R i j ∧ f i ≤ g j)
    (once : ∀ i ∈ s, ∀ i' ∈ s, ∀ j, R i j → R i' j → i = i') : ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  classical
  have h0 : ∑ i ∈ s, f i = ∑ i ∈ s.filter (f · ≠ 0), f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · simpa using h
  rw [h0]
  rcases (s.filter (f · ≠ 0)).eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
  · simp [he]
  have hall : ∀ i ∈ s.filter (f · ≠ 0), ∃ j ∈ t, R i j ∧ f i ≤ g j := fun i hi =>
    total i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have : Nonempty κ := ⟨(hall i₀ hi₀).choose⟩
  choose! j hj using hall
  calc ∑ i ∈ s.filter (f · ≠ 0), f i ≤ ∑ i ∈ s.filter (f · ≠ 0), g (j i) :=
        Finset.sum_le_sum fun i hi => (hj i hi).2.2
    _ = ∑ k ∈ (s.filter (f · ≠ 0)).image j, g k := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        exact once a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 (j a)
          (hj a ha).2.1 (hab ▸ (hj b hb).2.1)
    _ ≤ ∑ k ∈ t, g k := Finset.sum_le_sum_of_subset fun k hk => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        exact (hj i hi).1

/-- The same, when at most a number of terms go to one. -/
theorem sum_le_of_most {ι κ : Type} {s : Finset ι} {t : Finset κ} {f : ι → Nat} {g : κ → Nat}
    {j : ι → κ} {m : Nat} (total : ∀ i ∈ s, f i ≠ 0 → j i ∈ t ∧ f i ≤ g (j i))
    (most : ∀ k ∈ t, ∀ u ⊆ s, (∀ i ∈ u, f i ≠ 0 ∧ j i = k) → u.card ≤ m) :
    ∑ i ∈ s, f i ≤ m * ∑ k ∈ t, g k := by
  classical
  have h0 : ∑ i ∈ s, f i = ∑ i ∈ s.filter (f · ≠ 0), f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · simpa using h
  rw [h0, ← Finset.sum_fiberwise_of_maps_to (t := t) (g := j) fun i hi =>
    (total i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  refine (Finset.sum_le_card_nsmul _ _ (g k) fun i hi => ?_).trans ?_
  · obtain ⟨hi, hij⟩ := Finset.mem_filter.mp hi
    exact hij ▸ (total i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).2
  · rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (most k hk _ ?_ ?_)
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · intro i hi
      obtain ⟨hi, hij⟩ := Finset.mem_filter.mp hi
      exact ⟨(Finset.mem_filter.mp hi).2, hij⟩

/-! ## Weights -/

/-- What a value that is no list counts for, and an element of a list: not less than the value it
is. -/
structure Weight (α : Analyses) where
  item : Val → Nat
  elem : Thunk → Nat
  forced : ∀ t v, (force α t).1 = .value v → (∀ es, v ≠ .list es) → item v ≤ elem t

variable {α : Analyses}

/-- What a value counts for. -/
def Weight.of (m : Weight α) : Val → Nat
  | .list es => (es.map m.elem).sum
  | v => m.item v

theorem Weight.of_item (m : Weight α) {v : Val} (h : ∀ es, v ≠ .list es) : m.of v = m.item v := by
  cases v <;> first | rfl | exact absurd rfl (h _)

/-- What an outcome counts for. -/
def Weight.out (m : Weight α) : Out → Nat
  | .value v => m.of v
  | _ => 0

theorem Weight.out_value (m : Weight α) {o : Out} (h : m.out o ≠ 0) : ∃ v, o = .value v := by
  cases o with
  | value v => exact ⟨v, rfl⟩
  | veto r => exact absurd rfl h
  | waits N => exact absurd rfl h

/-- The lengths of lists. -/
def lengthWeight (α : Analyses) : Weight α where
  item _ := 0
  elem _ := 1
  forced _ _ _ _ := Nat.zero_le 1

theorem lengthWeight_list (es : List Thunk) : (lengthWeight α).of (.list es) = es.length := by
  simp only [Weight.of, lengthWeight, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]

open Classical in
/-- How often an instance is a value or an element. -/
noncomputable def useWeight (α : Analyses) (w : Usize) : Weight α where
  item v := if v = .instance w then 1 else 0
  elem t := if (force α t).1 = .value (.instance w) then 1 else 0
  forced t v h _ := by rw [h]; simp

/-- What an element of a list counts for, or the first of a value that is no list. -/
def Weight.slot (m : Weight α) : Out → Nat → Nat
  | .value (.list es), j => (es[j]?.map m.elem).getD 0
  | .value v, j => if j = 0 then m.item v else 0
  | _, _ => 0

theorem Weight.slot_item (m : Weight α) {v : Val} (h : ∀ es, v ≠ .list es) (j : Nat) :
    m.slot (.value v) j = if j = 0 then m.item v else 0 := by
  cases v <;> first | rfl | exact absurd rfl (h _)

/-- A value counts for as much as its elements, up to as many as a list can have. -/
theorem Weight.out_slots (m : Weight α) {o : Out}
    (h : ∀ es, o = .value (.list es) → es.length ≤ Usize.max) :
    m.out o = ∑ j ∈ Finset.range (Usize.max + 1), m.slot o j := by
  cases o with
  | veto r => simp [Weight.out, Weight.slot]
  | waits N => simp [Weight.out, Weight.slot]
  | value v =>
    by_cases hv : ∃ es, v = .list es
    · obtain ⟨es, rfl⟩ := hv
      have hl := h es rfl
      have key : ∀ (l : List Thunk) (N : Nat), l.length ≤ N →
          (l.map m.elem).sum = ∑ j ∈ Finset.range N, (l[j]?.map m.elem).getD 0 := by
        intro l
        induction l with
        | nil => intro N _; simp
        | cons t l ih =>
          intro N hN
          obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
          rw [Finset.sum_range_succ', List.map_cons, List.sum_cons,
            ih N (by simpa using hN)]
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
            Option.getD_some]
          omega
      exact key es _ (by omega)
    · have hv' : ∀ es, v ≠ .list es := fun es he => hv ⟨es, he⟩
      simp only [Weight.out, m.of_item hv', m.slot_item hv']
      rw [Finset.sum_ite_eq' (Finset.range (Usize.max + 1)) 0 fun _ => m.item v]
      simp

/-- An element that is a place counts for no more than its value. -/
def Weight.Placed (m : Weight α) : Prop := ∀ pl, m.elem (.place pl) ≤ m.out (α pl)

theorem useWeight_placed (w : Usize) : (useWeight α w).Placed := by
  intro pl
  by_cases h : α pl = .value (.instance w)
  · simp [useWeight, force, h, Weight.out, Weight.of]
  · simp [useWeight, force, h]

/-- What the values of a term count for, in the first frames. -/
noncomputable def total (m : Weight α) (F : Nat) (e : Usize) : Nat :=
  ∑ φ ∈ Finset.range F, m.out (α ⟨index φ, e⟩)

/-! ## What is known of the entries -/

/-- The frames, the entries of their places, and what holds of them. -/
structure Filled (p : Program) (request : Request) (frames : List Frame) (entries : List Entry) :
    Prop where
  tree : FrameTree p request frames
  each : ∀ (i : Nat) frame, frames[i]? = some frame → ∃ scope, FrameOk p frames i frame scope
  formed : ∀ k : Usize, k.val < frames.length → Formed p frames k
  root : frames ≠ [] → IsRoot p frames
  small : frames.length ≤ Usize.max
  ruled : ∀ pl v, analysisAt entries pl = .value v → ∃ node frame,
    p.terms.val[pl.term.val]? = some node ∧ frames[pl.frame.val]? = some frame ∧
    frame.scope = node.scope ∧ ∃ reads,
      Rule p request frames (analysisAt entries) pl (analysisAt entries pl) reads node.term
  typed : ∀ pl v node, analysisAt entries pl = .value v →
    p.terms.val[pl.term.val]? = some node → ∃ w, val w = v ∧
      ValueIs p frames (keyAt p frames pl) w node.ty
  born : Born p request frames entries
  agree : Agree entries (analysisAt entries)

theorem TableOk.filled {p : Program} {layout : planning.layout.Layout} {request : Request} {pending : List Place}
    {frames : List Frame} {bases : List Usize} {entries : List Entry} {slots : List (Option Usize)}
    (h : TableOk p layout request pending frames bases entries slots)
    (hα : Agree entries (analysisAt entries)) (hs : frames.length ≤ Usize.max) :
    Filled p request frames entries where
  tree := h.made.tree
  each := h.made.each
  formed := h.made.formed
  root _ := h.made.root
  small := hs
  ruled pl v hv := by
    obtain ⟨e, he, rfl, -⟩ := analysisAt_value hv
    obtain ⟨node, hn, reads, -, hr⟩ := h.ruled e he
    obtain ⟨f, node', hf, hn', hsc⟩ := h.valid e he
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    exact ⟨node, f, hn, hf, hsc, reads, by rw [hα e he]; exact hr _ hα⟩
  typed pl v node hv hn := by
    obtain ⟨e, he, rfl, hve⟩ := analysisAt_value hv
    have ht := h.typed e he node hn
    cases ho : e.outcome with
    | Veto r => rw [ho] at hve; simp [Specification.out] at hve
    | Waits ns => rw [ho] at hve; simp [Specification.out] at hve
    | Value w =>
      rw [ho] at hve
      simp only [Specification.out, Out.value.injEq] at hve
      exact ⟨w, hve, ht w ho⟩
  born := h.born
  agree := hα

section

variable {p : Program} {request : Request} {frames : List Frame} {entries : List Entry}

theorem value_no_list {frames : List Frame} {key : Key} {w : Value} {T : Ty}
    (h : ValueIs p frames key w T) (hl : T.list = none) : ∀ es, val w ≠ .list es := by
  cases h with
  | item => exact fun es => item_not_list _ es
  | list h => exact absurd hl h

/-- An element of a list is no list. -/
theorem Filled.element (h : Filled p request frames entries) {pl : Place} {es : List Thunk}
    (hes : analysisAt entries pl = .value (.list es)) {t : Thunk} (ht : t ∈ es) {v : Val}
    (hv : (force (analysisAt entries) t).1 = .value v) : ∀ es, v ≠ .list es := by
  obtain ⟨node, frame, hn, -⟩ := h.ruled pl _ hes
  obtain ⟨w, hw, hty⟩ := h.typed pl _ node hes hn
  cases hty with
  | item hl hi => exact absurd hw (item_not_list _ es)
  | list hl hlen hall =>
    simp only [val, Val.list.injEq] at hw
    subst hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    cases hall x hx with
    | ready hi =>
      simp only [Specification.element, force, Out.value.injEq] at hv
      subst hv
      exact item_not_list _
    | place hp =>
      simp only [Specification.element, force] at hv
      obtain ⟨n, hn, hl, -⟩ := hp.typed
      obtain ⟨u, rfl, hu⟩ := h.typed _ _ n hv hn
      exact value_no_list hu hl

/-- What an element counts for is not less than the value it is. -/
theorem Filled.forced (h : Filled p request frames entries) (m : Weight (analysisAt entries))
    {pl : Place} {es : List Thunk} (hes : analysisAt entries pl = .value (.list es))
    {t : Thunk} (ht : t ∈ es) :
    m.out (force (analysisAt entries) t).1 ≤ m.elem t := by
  cases hv : (force (analysisAt entries) t).1 with
  | veto r => exact Nat.zero_le _
  | waits N => exact Nat.zero_le _
  | value v =>
    have hl := h.element hes ht hv
    simp only [Weight.out, m.of_item hl]
    exact m.forced t v hv hl

/-! ## Frames of one scope -/

theorem index_lt {F n : Nat} (hF : F ≤ Usize.max) (h : n < F) : (index n).val = n :=
  index_val ⟨Usize.ofNatCore n (by scalar_tac), by simp⟩

/-- Frames of a scope that is not of a body, with the same instance, are one frame. -/
theorem Filled.instance_frame (h : Filled p request frames entries)
    (hp : Premises p) {i j : Usize} {f g : Frame}
    (hi : frames[i.val]? = some f) (hj : frames[j.val]? = some g) (hs : f.scope = g.scope)
    {scope : Scope} (hsc : scopeAt p f = some scope) (hb : NotBody scope)
    (hr : scope ≠ .Root) (hin : f.instance = g.instance) : i = j := by
  have hsg : scopeAt p g = some scope := by rw [← hsc, scopeAt, scopeAt, hs]
  have hti := (List.getElem?_eq_some_iff.mp hi).1
  have htj := (List.getElem?_eq_some_iff.mp hj).1
  have scopeOf : ∀ {d : Usize} {D : Definition}, p.definitions.val[d.val]? = some D →
      p.scopes.val[D.scope.val]? = some (.Definition d) ∧
      p.scopes.val[D.provider_scope.val]? = some (.Provider d) := by
    intro d D hD
    obtain ⟨⟨h1, h2, -⟩, -⟩ := premises_definition hp hD
    exact ⟨h1, h2⟩
  have root0 : ∀ {k : Usize} {f : Frame}, frames[k.val]? = some f → scopeAt p f = some scope →
      k ≠ 0#usize := by
    rintro k f hk hsk rfl
    obtain ⟨f0, hf0, hs0, -⟩ := (h.root (by rintro rfl; simp at hk)).root
    obtain rfl := Option.some.inj (hk.symm.trans hf0)
    have := (premises_root hp).1.1
    rw [scopeAt, hs0] at hsk
    exact hr (Option.some.inj (hsk.symm.trans this))
  cases scope with
  | Root => exact absurd rfl hr
  | Body e d => exact absurd rfl (hb e d)
  | Definition d =>
    obtain ⟨s1, h1⟩ := h.each i.val f hi
    obtain ⟨s2, h2⟩ := h.each j.val g hj
    obtain rfl : s1 = .Definition d := Option.some.inj (h1.atScope.symm.trans hsc)
    obtain rfl : s2 = .Definition d := Option.some.inj (h2.atScope.symm.trans hsg)
    have e1 := h1.own d rfl
    have e2 := h2.own d rfl
    rw [hin] at e1
    exact UScalar.eq_of_val_eq (e1.symm.trans e2)
  | Provider d =>
    have key : ∀ {k : Usize} {f : Frame}, frames[k.val]? = some f →
        scopeAt p f = some (.Provider d) → f.instance.val = k.val + 1 := by
      intro k f hk hsk
      have hmade := (h.tree.atProvider hk hsk).1
      cases h.formed k (List.getElem?_eq_some_iff.mp hk).1 with
      | root => exact absurd rfl (root0 hk hsk)
      | providers hin hik =>
        obtain ⟨D, q, a, b, -, hq, ha, -, -, -, hai, -⟩ := hin.exists'
        have : q.val = k.val := by omega
        rw [this] at ha
        obtain rfl := Option.some.inj (ha.symm.trans hk)
        rw [hai, hik]
      | instance' hin =>
        obtain ⟨D, q, a, b, hD, hq, -, hb, -, hbs, -⟩ := hin.exists'
        obtain rfl := Option.some.inj (hb.symm.trans hk)
        rw [scopeAt, hbs, (scopeOf hD).1] at hsk
        cases hsk
      | predicate hpr =>
        obtain ⟨a, c, ha, -, -, -, ho, -⟩ := hpr
        obtain rfl := Option.some.inj (ha.symm.trans hk)
        rw [ho] at hmade
        exact hmade.elim
      | element he =>
        obtain ⟨a, c, ha, -, -, -, ho, -⟩ := he
        obtain rfl := Option.some.inj (ha.symm.trans hk)
        rw [ho] at hmade
        exact hmade.elim
    have e1 := key hi hsc
    have e2 := key hj hsg
    rw [hin] at e1
    exact UScalar.eq_of_val_eq (by omega)
  | Predicate d x =>
    have key : ∀ {k : Usize} {f : Frame}, frames[k.val]? = some f →
        scopeAt p f = some (.Predicate d x) → ∃ pl, f.origin = .Predicate pl ∧
          f.instance = pl.frame ∧ ∃ D P, p.definitions.val[d.val]? = some D ∧
            D.parameters.val[x.val]? = some P ∧ pl.term = P.term := by
      intro k f hk hsk
      obtain ⟨pl, c, D, P, ho, -, -, -, hD, hP, ht, -⟩ := h.tree.atPredicate hk hsk
      refine ⟨pl, ho, ?_, D, P, hD, hP, ht⟩
      cases h.formed k (List.getElem?_eq_some_iff.mp hk).1 with
      | root => exact absurd rfl (root0 hk hsk)
      | providers hin hik =>
        obtain ⟨D, q, a, b, hD, hq, ha, -, has, -⟩ := hin.exists'
        have : q.val = k.val := by omega
        rw [this] at ha
        obtain rfl := Option.some.inj (ha.symm.trans hk)
        rw [scopeAt, has, (scopeOf hD).2] at hsk
        cases hsk
      | instance' hin =>
        obtain ⟨D, q, a, b, hD, hq, -, hb, -, hbs, -⟩ := hin.exists'
        obtain rfl := Option.some.inj (hb.symm.trans hk)
        rw [scopeAt, hbs, (scopeOf hD).1] at hsk
        cases hsk
      | predicate hpr =>
        obtain ⟨a, c, ha, -, -, hai, ho', -⟩ := hpr
        obtain rfl := Option.some.inj (ha.symm.trans hk)
        rw [ho] at ho'
        cases ho'
        exact hai
      | element he =>
        obtain ⟨a, c, ha, -, -, -, ho', -⟩ := he
        obtain rfl := Option.some.inj (ha.symm.trans hk)
        rw [ho] at ho'
        cases ho'
    obtain ⟨pl, ho, hf, D, P, hD, hP, ht⟩ := key hi hsc
    obtain ⟨pl', ho', hg, D', P', hD', hP', ht'⟩ := key hj hsg
    obtain rfl := Option.some.inj (hD.symm.trans hD')
    obtain rfl := Option.some.inj (hP.symm.trans hP')
    have : pl = pl' := by
      obtain ⟨a, b⟩ := pl
      obtain ⟨a', b'⟩ := pl'
      simp only at hf hg ht ht'
      rw [← hf, ← hg, hin, ht, ht']
    exact UScalar.eq_of_val_eq (h.tree.once _ _ _ _ hi hj hs (by rw [ho, ho', this]))

end

end Lemma.Proofs
