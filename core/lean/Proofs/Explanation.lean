import Specification.Core

/-! Theorem 7: the explanation is what evaluation demanded. The outcome of a place, and the list of
its demanded reads, are determined by the outcomes of the demanded reads alone. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Explanation

open answers programs planning Specification

/-- A scope and an origin have at most one frame. -/
def Once (frames : List Frame) : Prop := ∀ (i j : Nat) f g, frames[i]? = some f →
  frames[j]? = some g → f.scope = g.scope → f.origin = g.origin → i = j

/-- The lists of analyses have no more elements than a list of a program can have. -/
def ListsWithin (α : Analyses) : Prop :=
  ∀ pl es, (α pl).outcome = .value (.list es) → es.length ≤ Usize.max

/-- The outcomes of the demanded reads are the same. -/
def Agree (α β : Analyses) (reads : List (Place × Bool)) : Prop :=
  ∀ pl, (pl, true) ∈ reads → (α pl).outcome = (β pl).outcome

/-- The reads that are demanded. -/
def demandedReads (reads : List (Place × Bool)) : List (Place × Bool) := reads.filter (·.2)

/-- Outcomes and demanded reads are the same. -/
def Same (r r' : Reading × List (Place × Bool)) : Prop :=
  r.1.outcome = r'.1.outcome ∧ demandedReads r.2 = demandedReads r'.2

theorem Same.refl (r : Reading × List (Place × Bool)) : Same r r := ⟨rfl, rfl⟩

/-! ## What depends on outcomes only -/

@[simp] theorem analysis_outcome (o : Out) (K A : Set Place) : (analysis o K A).outcome = o := by
  cases o <;> rfl

@[simp] theorem dependent_outcome (a b : Reading) : (dependent a b).outcome = b.outcome := by
  simp [dependent]

theorem hard_congr {a b : Reading} (h : a.outcome = b.outcome) : a.hard = b.hard := by
  simp [Reading.hard, h]

theorem value_congr {a b : Reading} (h : a.outcome = b.outcome) : a.value? = b.value? := by
  simp [Reading.value?, h]

theorem why_congr {a b : Reading} (h : a.outcome = b.outcome) : a.why? = b.why? := by
  simp [Reading.why?, h]

theorem missing_congr {a b : Reading} (h : a.outcome = b.outcome) : a.missing = b.missing := by
  simp [Reading.missing, h]

theorem isMissing_congr {a b : Reading} (h : a.outcome = b.outcome) :
    a.isMissing ↔ b.isMissing := by
  simp [Reading.isMissing, h]

theorem hard_iff {a b : Reading} (h : a.outcome = b.outcome) : a.Hard ↔ b.Hard := by
  simp [Reading.Hard, hard_congr h]

theorem absorbs_iff {v : Bool} {a b : Reading} (h : a.outcome = b.outcome) :
    a.Absorbs v ↔ b.Absorbs v := by
  simp [Reading.Absorbs, h]

theorem instanceOf_congr {a b : Reading} (h : a.outcome = b.outcome) :
    instanceOf a = instanceOf b := by
  simp [instanceOf, h]

theorem check_outcome (r : Why) {a b : Reading} (h : a.outcome = b.outcome) :
    (check r a).outcome = (check r b).outcome := by
  by_cases hf : b.outcome = .value (.boolean false) <;> simp [Specification.check, h, hf]

/-! ## Walks -/

open Classical in
/-- The elements up to and including the first with a property. -/
noncomputable def upTo {ι : Type} (P : ι → Prop) : List ι → List ι
  | [] => []
  | x :: xs => if P x then [x] else x :: upTo P xs

theorem upTo_congr {ι : Type} {P Q : ι → Prop} {l : List ι}
    (h : ∀ x ∈ upTo P l, (P x ↔ Q x)) : upTo P l = upTo Q l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : P x ↔ Q x := h x (by simp only [upTo]; split_ifs <;> simp)
    by_cases hp : P x
    · simp [upTo, hp, hx.mp hp]
    · have hq : ¬ Q x := fun hq => hp (hx.mpr hq)
      simp only [upTo, hp, hq, ite_false]
      rw [ih fun y hy => h y (by simp [upTo, hp, hy])]

/-- The demanded reads of a walk are those up to the first that ends the demand, when what stops
the walk ends the demand. -/
theorem walk_demanded {ι : Type} {stops ends : Reading → Prop} (hs : ∀ a, stops a → ends a)
    (f : ι → Reading) (place : ι → Place) (l : List ι) :
    demandedReads ((l.map place).zip (demandUntil ends (readUntil stops (l.map f)))) =
      (upTo (fun x => ends (f x)) l).map fun x => (place x, true) := by
  have hfalse : ∀ (xs : List Place) (ops : List Reading),
      demandedReads (xs.zip (ops.map fun _ => false)) = [] := by
    intro xs ops
    simp only [demandedReads, List.filter_eq_nil_iff]
    rintro ⟨p, b⟩ h
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.of_mem_zip h).2
    simp
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : ends (f x)
    · by_cases hstop : stops (f x)
      · simp [upTo, readUntil, demandUntil, demandedReads, he, hstop]
      · simp only [upTo, List.map_cons, readUntil, demandUntil, he, hstop, ite_true, ite_false,
          List.zip_cons_cons]
        have := hfalse (xs.map place) (readUntil stops (xs.map f))
        simp only [demandedReads] at this ⊢
        simp only [List.filter_cons, ite_true, this, List.map_nil]
    · have hstop : ¬ stops (f x) := fun h => he (hs _ h)
      simp only [upTo, List.map_cons, readUntil, demandUntil, he, hstop, ite_false,
        List.zip_cons_cons]
      simp only [demandedReads] at ih ⊢
      simp [ih]

theorem agree_walk {ι : Type} {α β : Analyses} {stops ends : Reading → Prop}
    (hs : ∀ a, stops a → ends a) (f : ι → Reading) (place : ι → Place) (l : List ι)
    (h : Agree α β ((l.map place).zip (demandUntil ends (readUntil stops (l.map f))))) :
    ∀ x ∈ upTo (fun x => ends (f x)) l, (α (place x)).outcome = (β (place x)).outcome := by
  intro x hx
  refine h _ ?_
  have : (place x, true) ∈ (upTo (fun x => ends (f x)) l).map fun x => (place x, true) :=
    List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [← walk_demanded hs f place l] at this
  exact List.mem_of_mem_filter this

theorem definitive_hard (a : Reading) (h : a.Definitive) : a.Hard := h.2

theorem decides_absorbs (v : Bool) (a : Reading) (h : a.Decides v) : a.Absorbs v := h.2

theorem exists_mem_map {ι : Type} {f : ι → Reading} {l : List ι} {P : Reading → Prop} :
    (∃ a ∈ l.map f, P a) ↔ ∃ x ∈ l, P (f x) := by
  simp

/-! ### Strict operators -/

/-- What is read after the first hard veto does not matter. -/
theorem strictOut_upTo {ι : Type} (f : ι → Reading) (l : List ι) (F : List Val → Out) :
    strictOut (readUntil Reading.Definitive (l.map f)) F =
      strictOut ((upTo (fun x => (f x).Hard) l).map f) F := by
  have h : ((readUntil Reading.Definitive (l.map f)).filterMap Reading.hard).head? =
        (((upTo (fun x => (f x).Hard) l).map f).filterMap Reading.hard).head? ∧
      ((((upTo (fun x => (f x).Hard) l).map f).filterMap Reading.hard).head? = none →
        readUntil Reading.Definitive (l.map f) = (upTo (fun x => (f x).Hard) l).map f) := by
    induction l with
    | nil => exact ⟨rfl, fun _ => rfl⟩
    | cons x xs ih =>
      cases hx : (f x).hard with
      | some r =>
        have hh : (f x).Hard := by simp [Reading.Hard, hx]
        by_cases hd : (f x).Definitive <;> simp [upTo, readUntil, hh, hd, hx]
      | none =>
        have hh : ¬ (f x).Hard := by simp [Reading.Hard, hx]
        have hd : ¬ (f x).Definitive := fun hd => hh hd.2
        simp only [upTo, List.map_cons, readUntil, hh, hd, ite_false,
          List.filterMap_cons_none hx]
        exact ⟨ih.1, fun hn => by rw [ih.2 hn]⟩
  cases hr : (((upTo (fun x => (f x).Hard) l).map f).filterMap Reading.hard).head? with
  | none => rw [h.2 hr]
  | some r => simp only [strictOut, h.1, hr]

theorem strictOut_congr {ι : Type} {f g : ι → Reading} {l : List ι} (F : List Val → Out)
    (h : ∀ x ∈ l, (f x).outcome = (g x).outcome) :
    strictOut (l.map f) F = strictOut (l.map g) F := by
  have hhard : (l.map f).filterMap Reading.hard = (l.map g).filterMap Reading.hard := by
    simp only [List.filterMap_map]
    exact List.filterMap_congr fun x hx => hard_congr (h x hx)
  have hvalue : (l.map f).filterMap Reading.value? = (l.map g).filterMap Reading.value? := by
    simp only [List.filterMap_map]
    exact List.filterMap_congr fun x hx => value_congr (h x hx)
  have hmissing : (l.map f).map Reading.missing = (l.map g).map Reading.missing := by
    simp only [List.map_map]
    exact List.map_congr_left fun x hx => missing_congr (h x hx)
  have his : (∃ a ∈ l.map f, a.isMissing) ↔ ∃ a ∈ l.map g, a.isMissing := by
    rw [exists_mem_map, exists_mem_map]
    exact exists_congr fun x => and_congr_right fun hx => isMissing_congr (h x hx)
  by_cases hm : ∃ a ∈ l.map g, a.isMissing
  · simp only [strictOut, hhard, hvalue, hmissing, ite_eq_left (his.mpr hm), ite_eq_left hm]
  · have hm' := fun hc => hm (his.mp hc)
    simp only [strictOut, hhard, hvalue, hmissing, ite_eq_right hm', ite_eq_right hm]

/-- A strict walk, of analyses that have the outcomes of places. -/
theorem same_walk {ι : Type} {α β : Analyses} {f g : ι → Reading} {place : ι → Place}
    (hfg : ∀ x, (α (place x)).outcome = (β (place x)).outcome → (f x).outcome = (g x).outcome)
    {l : List ι} (F : List Val → Out)
    (h : Agree α β ((l.map place).zip
      (demandUntil Reading.Hard (readUntil Reading.Definitive (l.map f))))) :
    Same (strict (l.map f) F, (l.map place).zip
        (demandUntil Reading.Hard (readUntil Reading.Definitive (l.map f))))
      (strict (l.map g) F, (l.map place).zip
        (demandUntil Reading.Hard (readUntil Reading.Definitive (l.map g)))) := by
  have ho : ∀ x ∈ upTo (fun x => (f x).Hard) l, (f x).outcome = (g x).outcome := fun x hx =>
    hfg x (agree_walk definitive_hard f place l h x hx)
  have hu := upTo_congr fun x hx => hard_iff (ho x hx)
  refine ⟨?_, ?_⟩
  · simp only [strict, analysis_outcome, strictOut_upTo]
    rw [← hu, strictOut_congr F ho]
  · simp only [walk_demanded definitive_hard, hu]

theorem same_strict {α β : Analyses} {ps : List Place} (F : List Val → Out)
    (h : Agree α β (primitiveReads α ps)) :
    Same (strict (ps.map α) F, primitiveReads α ps) (strict (ps.map β) F, primitiveReads β ps) := by
  have := same_walk (α := α) (β := β) (f := α) (g := β) (place := id) (fun _ h => h) (l := ps) F
  simp only [List.map_id] at this
  exact this h

/-! ### Junctions -/

theorem junction_outcome (v : Bool) (ops : List Reading) :
    (junction v ops).outcome = junctionOut v (readUntil (Reading.Decides v) ops) := by
  simp only [junction]
  split_ifs with h
  · obtain ⟨a, ha, hd⟩ := h
    simp only [junctionOut]
    rw [ite_eq_left ⟨a, ha, hd.2⟩]
  · simp

theorem junctionOut_upTo {ι : Type} (v : Bool) (f : ι → Reading) (l : List ι) :
    junctionOut v (readUntil (Reading.Decides v) (l.map f)) =
      junctionOut v ((upTo (fun x => (f x).Absorbs v) l).map f) := by
  have h : ((∃ a ∈ readUntil (Reading.Decides v) (l.map f), a.Absorbs v) ↔
        ∃ a ∈ (upTo (fun x => (f x).Absorbs v) l).map f, a.Absorbs v) ∧
      ((¬ ∃ a ∈ (upTo (fun x => (f x).Absorbs v) l).map f, a.Absorbs v) →
        readUntil (Reading.Decides v) (l.map f) =
          (upTo (fun x => (f x).Absorbs v) l).map f) := by
    induction l with
    | nil => exact ⟨Iff.rfl, fun _ => rfl⟩
    | cons x xs ih =>
      by_cases ha : (f x).Absorbs v
      · by_cases hd : (f x).Decides v <;> simp [upTo, readUntil, ha, hd]
      · have hd : ¬ (f x).Decides v := fun hd => ha hd.2
        simp only [upTo, List.map_cons, readUntil, ha, hd, ite_false, List.exists_mem_cons_iff,
          false_or]
        exact ⟨ih.1, fun hn => by rw [ih.2 hn]⟩
  by_cases hr : ∃ a ∈ (upTo (fun x => (f x).Absorbs v) l).map f, a.Absorbs v
  · simp only [junctionOut]
    rw [ite_eq_left hr, ite_eq_left (h.1.mpr hr)]
  · rw [h.2 hr]

theorem junctionOut_congr {ι : Type} (v : Bool) {f g : ι → Reading} {l : List ι}
    (h : ∀ x ∈ l, (f x).outcome = (g x).outcome) :
    junctionOut v (l.map f) = junctionOut v (l.map g) := by
  have hwhy : (l.map f).filterMap Reading.why? = (l.map g).filterMap Reading.why? := by
    simp only [List.filterMap_map]
    exact List.filterMap_congr fun x hx => why_congr (h x hx)
  have his : (∃ a ∈ l.map f, a.Absorbs v) ↔ ∃ a ∈ l.map g, a.Absorbs v := by
    rw [exists_mem_map, exists_mem_map]
    exact exists_congr fun x => and_congr_right fun hx => absorbs_iff (h x hx)
  by_cases hm : ∃ a ∈ l.map g, a.Absorbs v
  · simp only [junctionOut, ite_eq_left (his.mpr hm), ite_eq_left hm]
  · simp only [junctionOut, hwhy, ite_eq_right fun hc => hm (his.mp hc), ite_eq_right hm]

theorem same_junction {α β : Analyses} {v : Bool} {ps : List Place}
    (h : Agree α β (junctionReads α v ps)) :
    Same (junctionOf α v ps, junctionReads α v ps) (junctionOf β v ps, junctionReads β v ps) := by
  have ha : ∀ x ∈ upTo (fun x => (α x).Absorbs v) ps, (α x).outcome = (β x).outcome :=
    agree_walk (decides_absorbs v) α id ps (by rw [List.map_id]; exact h)
  have hu := upTo_congr (Q := fun x => (β x).Absorbs v) fun x hx =>
    absorbs_iff (v := v) (ha x hx)
  refine ⟨?_, ?_⟩
  · simp only [junctionOf, junction_outcome, junctionOut_upTo]
    rw [← hu]
    exact junctionOut_congr v ha
  · have hα := walk_demanded (decides_absorbs v) α id ps
    have hβ := walk_demanded (decides_absorbs v) β id ps
    simp only [List.map_id] at hα hβ
    simp only [junctionReads, walkReads, hα, hβ, hu]

/-! ### Choices -/

/-- 7.6: the outcome of a branch. -/
theorem branch_outcome (c b d : Reading) : (branch c b d).outcome = match c.outcome with
    | .value (.boolean true) => b.outcome
    | .value _ => d.outcome
    | .veto r => .veto r := by
  simp only [branch]
  by_cases hs : c.Settled
  · rw [ite_eq_left hs]
    split <;> simp_all [fixed]
  · rw [ite_eq_right hs, analysis_outcome]
    split <;> simp_all

theorem ending_demanded {α β : Analyses} (d : Option Place) (h : Agree α β (endingReads d true)) :
    (ending α d).outcome = (ending β d).outcome := by
  cases d with
  | none => rfl
  | some d => exact h d (by simp [endingReads])

/-- Nothing is demanded where evaluation does not get. -/
theorem choose_undemanded (α : Analyses) (cs : List (Place × Place)) (d : Option Place) :
    demandedReads (chooseReads α cs d false) = [] := by
  induction cs with
  | nil => cases d <;> simp [chooseReads, endingReads, demandedReads]
  | cons x xs ih =>
    obtain ⟨c, b⟩ := x
    simp only [demandedReads] at ih ⊢
    simp only [chooseReads, Bool.false_and]
    split_ifs <;> simp [ih]

theorem same_choose {α β : Analyses} {cs : List (Place × Place)} {d : Option Place}
    (h : Agree α β (chooseReads α cs d true)) :
    Same (choose α cs d, chooseReads α cs d true) (choose β cs d, chooseReads β cs d true) := by
  -- The demanded reads of a choice, from the outcome of its first condition.
  have hreads : ∀ (γ : Analyses) c b rest, demandedReads (chooseReads γ ((c, b) :: rest) d true) =
      (c, true) :: match (γ c).outcome with
        | .value (.boolean true) => [(b, true)]
        | .value _ => demandedReads (chooseReads γ rest d true)
        | .veto _ => [] := by
    intro γ c b rest
    have hun := choose_undemanded γ rest d
    simp only [demandedReads] at hun ⊢
    simp only [chooseReads]
    cases ho : (γ c).outcome with
    | veto r => by_cases hs : (γ c).Settled <;> simp [hs, hun]
    | value v =>
      by_cases hv : v = .boolean true
      · by_cases hs : (γ c).Settled <;> simp [hs, hv, hun]
      · have hm : (match (Out.value v) with
            | .value (.boolean true) => [(b, true)]
            | .value _ => (chooseReads γ rest d true).filter (·.2)
            | .veto _ => []) = (chooseReads γ rest d true).filter (·.2) := by
          split <;> simp_all
        by_cases hs : (γ c).Settled <;> simp [hs, hv]
  induction cs with
  | nil => exact ⟨ending_demanded d h, rfl⟩
  | cons x rest ih =>
    obtain ⟨c, b⟩ := x
    have hc : (α c).outcome = (β c).outcome := h c (by simp [chooseReads])
    have hmem : ∀ pl, (pl, true) ∈ demandedReads (chooseReads α ((c, b) :: rest) d true) →
        (α pl).outcome = (β pl).outcome := fun pl hp => h pl (List.mem_of_mem_filter hp)
    simp only [Same, choose, branch_outcome, hreads, ← hc] at hmem ⊢
    split at hmem <;> rename_i ho
    · exact ⟨hmem b (by simp), rfl⟩
    · obtain ⟨h1, h2⟩ := ih fun pl hp => hmem pl (by simp [demandedReads, hp])
      exact ⟨h1, by rw [h2]⟩
    · exact ⟨rfl, rfl⟩

/-! ### What depends on a value -/

theorem same_headed {α β : Analyses} {head : Place} {r r' : Reading × List (Place × Bool)}
    (hr : Agree α β r.2 → Same r r') (h : Agree α β (headed α head r).2) :
    Same (headed α head r) (headed β head r') := by
  obtain ⟨h1, h2⟩ := hr fun pl hp => h pl (by simp [headed, hp])
  simp only [demandedReads] at h2
  simp [Same, headed, demandedReads, h1, h2]

theorem same_scaled {p : Program} {α β : Analyses} {d family : Usize} {units : List Usize}
    {owner : Usize} {f : (Usize → ℚ) → Out}
    (h : Agree α β (scaled p α d family units owner f).2) :
    Same (scaled p α d family units owner f) (scaled p β d family units owner f) :=
  same_strict _ h

theorem same_place {α β : Analyses} {pl : Place} (h : (α pl).outcome = (β pl).outcome) :
    Same (α pl, [(pl, true)]) (β pl, [(pl, true)]) := ⟨h, rfl⟩

theorem ownedBy_unique {p : Program} {frames : List Frame} {w d d' : Usize}
    (h : OwnedBy p frames w d) (h' : OwnedBy p frames w d') : d = d' := by
  obtain ⟨f, s, h1, h2, h3⟩ := h
  obtain ⟨f', s', h1', h2', h3'⟩ := h'
  simp_all

/-! ## Frames -/

/-- Equal natural numbers of a machine type are one. -/
theorem usize_eq {a b : Usize} (h : a.val = b.val) : a = b := by scalar_tac

theorem isInstance_unique {p : Program} {frames : List Frame} (honce : Once frames)
    {i i' d : Usize} {origin : Origin} {outer : List Binding} {part : Option Usize}
    (h : IsInstance p frames i d origin outer part)
    (h' : IsInstance p frames i' d origin outer part) : i = i' := by
  obtain ⟨D, k, f, g, hD, -, -, hg, -, hs, -, -, -, ho, -⟩ := h
  obtain ⟨D', k', f', g', hD', -, -, hg', -, hs', -, -, -, ho', -⟩ := h'
  obtain rfl : D = D' := by simp_all
  exact usize_eq (honce _ _ _ _ hg hg' (by rw [hs, hs']) (by rw [ho, ho']))

theorem isPredicate_unique {frames : List Frame} (honce : Once frames) {k k' : Usize}
    {place : Place} {scope : Usize} {v v' : Val} (h : IsPredicate frames k place scope v)
    (h' : IsPredicate frames k' place scope v') : k = k' := by
  obtain ⟨f, g, hf, -, hs, -, ho, -⟩ := h
  obtain ⟨f', g', hf', -, hs', -, ho', -⟩ := h'
  exact usize_eq (honce _ _ _ _ hf hf' (by rw [hs, hs']) (by rw [ho, ho']))

theorem isElement_unique {frames : List Frame} (honce : Once frames) {k k' : Usize}
    {place : Place} {j scope : Usize} {e : Thunk} (h : IsElement frames k place j scope e)
    (h' : IsElement frames k' place j scope e) : k = k' := by
  obtain ⟨f, g, hf, -, hs, -, ho, -⟩ := h
  obtain ⟨f', g', hf', -, hs', -, ho', -⟩ := h'
  exact usize_eq (honce _ _ _ _ hf hf' (by rw [hs, hs']) (by rw [ho, ho']))

/-- Lists with one element at every index of the machine are equal. -/
theorem list_unique {ks ks' : List Usize} {n : Nat} (hn : n ≤ Usize.max) (h : ks.length = n)
    (h' : ks'.length = n) (hk : ∀ (j k k' : Usize), ks[j.val]? = some k → ks'[j.val]? = some k' →
      j.val < n → k = k') : ks = ks' := by
  refine List.ext_getElem (by omega) fun j hj hj' => ?_
  have hu : (UScalar.ofNatCore j (by scalar_tac) : Usize).val = j := by simp
  refine hk (UScalar.ofNatCore j (by scalar_tac)) _ _ ?_ ?_ ?_
  · rw [hu]; exact List.getElem?_eq_getElem hj
  · rw [hu]; exact List.getElem?_eq_getElem hj'
  · omega

theorem areElements_unique {frames : List Frame} (honce : Once frames) {ks ks' : List Usize}
    {place : Place} {scope : Usize} {es : List Thunk} (hn : es.length ≤ Usize.max)
    (h : AreElements frames ks place scope es) (h' : AreElements frames ks' place scope es) :
    ks = ks' :=
  list_unique hn h.1 h'.1 fun j k k' hk hk' hj =>
    isElement_unique honce (h.2 j k _ hk (List.getElem?_eq_getElem hj))
      (h'.2 j k' _ hk' (List.getElem?_eq_getElem hj))

theorem areRows_unique {p : Program} {frames : List Frame} (honce : Once frames)
    {is is' : List Usize} {d : Usize} {place : Place} {outer : List Binding} {rows : List Usize}
    (hn : rows.length ≤ Usize.max) (h : AreRows p frames is d place outer rows)
    (h' : AreRows p frames is' d place outer rows) : is = is' :=
  list_unique hn h.1 h'.1 fun j i i' hi hi' hj =>
    isInstance_unique honce (h.2 j i _ hi (List.getElem?_eq_getElem hj))
      (h'.2 j i' _ hi' (List.getElem?_eq_getElem hj))

/-! ## The rules -/

section

variable {p : Program} {request : Request} {frames : List Frame} {α β : Analyses} {place : Place}
  {a a' : Reading} {reads reads' : List (Place × Bool)}

/-- The outcome, and the demanded reads, are the same. -/
abbrev Determined (a a' : Reading) (reads reads' : List (Place × Bool)) : Prop :=
  Same (a, reads) (a', reads')

theorem snd_eq {r : Reading × List (Place × Bool)} (h : (a, reads) = r) : reads = r.2 := by
  rw [← h]

/-- A measure of the owner that a place is. -/
theorem owned_demand {head : Place} {family : Usize} {units : List Usize}
    (f : Usize → (Usize → ℚ) → Out)
    (h : match instanceOf (α head) with
      | none => a = α head ∧ reads = [(head, true)]
      | some w => ∃ d, OwnedBy p frames w d ∧
          (a, reads) = headed α head (scaled p α d family units w (f w)))
    (h' : match instanceOf (β head) with
      | none => a' = β head ∧ reads' = [(head, true)]
      | some w => ∃ d, OwnedBy p frames w d ∧
          (a', reads') = headed β head (scaled p β d family units w (f w)))
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  have hmem : (α head).outcome = (β head).outcome := by
    refine hd _ ?_
    split at h
    · simp [h.2]
    · obtain ⟨d, -, h⟩ := h
      rw [snd_eq h]
      simp [headed]
  rw [← instanceOf_congr hmem] at h'
  cases hi : instanceOf (α head) with
  | none =>
    simp only [hi] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    exact same_place hmem
  | some w =>
    simp only [hi] at h h'
    obtain ⟨d, hw, h⟩ := h
    obtain ⟨d', hw', h'⟩ := h'
    obtain rfl := ownedBy_unique hw hw'
    rw [snd_eq h] at hd
    rw [Determined, h, h']
    exact same_headed same_scaled hd

theorem quantity_demand {q : Quantity} (h : QuantityRule p frames α place q a reads)
    (h' : QuantityRule p frames β place q a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  simp only [QuantityRule] at h h'
  cases ho : q.owner with
  | none =>
    simp only [ho] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    exact Same.refl _
  | some e =>
    simp only [ho] at h h'
    exact owned_demand (fun w scale => inUnit q.family (some w) (rational q.number)
      (scale q.unit)) h h' hd

theorem givenMeasure_demand {offset : I64} {family : Usize} {owner : Option Usize} {g : Given}
    (h : GivenMeasure p frames α place offset family owner g a reads)
    (h' : GivenMeasure p frames β place offset family owner g a' reads')
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  cases owner with
  | none =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    exact Same.refl _
  | some e =>
    exact owned_demand (fun w scale => givenOut ⟨family, some w, scale, offset⟩ g) h h' hd

theorem magnitude_demand {m : Magnitude} (h : MagnitudeRule p frames α place m a reads)
    (h' : MagnitudeRule p frames β place m a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  simp only [MagnitudeRule] at h h'
  have hmem : (α ⟨place.frame, m.measure⟩).outcome = (β ⟨place.frame, m.measure⟩).outcome := by
    refine hd _ ?_
    split at h
    · obtain ⟨d, -, h⟩ := h
      rw [snd_eq h]
      simp [headed]
    · rw [snd_eq h]
      simp [headed]
    · simp [h.2]
  rw [← hmem] at h'
  split at h
  · rename_i ho
    simp only [ho] at h'
    obtain ⟨d, hw, h⟩ := h
    obtain ⟨d', hw', h'⟩ := h'
    obtain rfl := ownedBy_unique hw hw'
    rw [snd_eq h] at hd
    rw [Determined, h, h']
    exact same_headed same_scaled hd
  · rename_i ho
    simp only [ho] at h'
    rw [Determined, h, h']
    simp [Same, headed]
  · rename_i h1 h2
    split at h'
    · rename_i ho
      exact absurd ho (h1 _ _ _)
    · rename_i ho
      exact absurd ho (h2 _ _)
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact same_place hmem

theorem sized_demand {op : Operator} {es : List Usize} {sizing : Sizing}
    (h : SizedRule α place op es sizing a reads) (h' : SizedRule β place op es sizing a' reads')
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  simp only [SizedRule] at h h'
  split at h
  · rename_i family e
    simp only at h'
    have hmem : (α ⟨place.frame, e⟩).outcome = (β ⟨place.frame, e⟩).outcome := by
      refine hd _ ?_
      split at h
      · simp [h.2]
      · rw [snd_eq h]
        simp [headed]
    rw [← instanceOf_congr hmem] at h'
    cases hi : instanceOf (α ⟨place.frame, e⟩) with
    | none =>
      simp only [hi] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact same_place hmem
    | some w =>
      simp only [hi] at h h'
      rw [snd_eq h] at hd
      rw [Determined, h, h']
      exact same_headed (same_strict _) hd
  · rename_i hne
    split at h'
    · exact absurd rfl (hne _ _)
    · rw [snd_eq h] at hd
      rw [Determined, h, h']
      exact same_strict _ hd

theorem given_demand (honce : Once frames) {x : Usize}
    (h : GivenRule p request frames α place x a reads)
    (h' : GivenRule p request frames β place x a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  obtain ⟨f, D, P, hf, hD, hP, h⟩ := h
  obtain ⟨f', D', P', hf', hD', hP', h'⟩ := h'
  obtain rfl : f = f' := by simp_all
  obtain rfl : D = D' := by simp_all
  obtain rfl : P = P' := by simp_all
  have hmeasure : ∀ g, (match measureOf P.declared with
        | some m => GivenMeasure p frames α place (offsetOf request.instant) m.family P.owner g a
            reads
        | none => a = constant (givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g) ∧
            reads = []) →
      (match measureOf P.declared with
        | some m => GivenMeasure p frames β place (offsetOf request.instant) m.family P.owner g a'
            reads'
        | none => a' = constant (givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g) ∧
            reads' = []) → Determined a a' reads reads' := by
    intro g h h'
    cases hm : measureOf P.declared with
    | some m =>
      simp only [hm] at h h'
      exact givenMeasure_demand h h' hd
    | none =>
      simp only [hm] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact Same.refl _
  cases hv : provided request f x with
  | none =>
    simp only [hv] at h h'
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    obtain rfl : a = a' := by
      split_ifs at h h' <;> rw [h, h']
    exact Same.refl _
  | some g =>
    cases g with
    | Rows rows =>
      simp only [hv] at h h'
      obtain ⟨rfl, d, is, hd1, hr, rfl⟩ := h
      obtain ⟨rfl, d', is', hd1', hr', rfl⟩ := h'
      obtain rfl : d = d' := by simp_all
      obtain rfl := areRows_unique honce rows.property hr hr'
      exact Same.refl _
    | Item g =>
      simp only [hv] at h h'
      exact hmeasure _ h h'
    | List gs =>
      simp only [hv] at h h'
      exact hmeasure _ h h'

/-- The reads of a parameter before its predicates do not depend on analyses, and its outcome is
that of a read that is demanded. -/
theorem raw_demand (α β : Analyses) (frame : Frame) (parameter : Parameter) (place : Place)
    (x : Usize) :
    (raw p request α frame parameter place x).reads =
      (raw p request β frame parameter place x).reads ∧
    (raw p request α frame parameter place x).provided =
      (raw p request β frame parameter place x).provided ∧
    (Agree α β (raw p request α frame parameter place x).reads →
      (raw p request α frame parameter place x).reading.outcome =
        (raw p request β frame parameter place x).reading.outcome) := by
  simp only [raw]
  split
  · exact ⟨rfl, rfl, fun h => h _ (by simp)⟩
  · split
    · exact ⟨rfl, rfl, fun h => h _ (by simp)⟩
    · split
      · exact ⟨rfl, rfl, fun h => h _ (by simp)⟩
      · exact ⟨rfl, rfl, fun h => h _ (by simp)⟩

theorem parameter_demand (honce : Once frames) {x : Usize}
    (h : ParameterRule p request frames α place x a reads)
    (h' : ParameterRule p request frames β place x a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  obtain ⟨f, D, P, hf, hD, hP, h⟩ := h
  obtain ⟨f', D', P', hf', hD', hP', h'⟩ := h'
  obtain rfl : f = f' := by simp_all
  obtain rfl : D = D' := by simp_all
  obtain rfl : P = P' := by simp_all
  obtain ⟨hreads, hprov, hout⟩ := raw_demand (p := p) (request := request) α β f P place x
  have hraw : Agree α β (raw p request α f P place x).reads := by
    intro pl hp
    refine hd pl ?_
    rcases h with ⟨-, -, rfl⟩ | ⟨v, k, -, -, -, -, rfl⟩
    · exact hp
    · exact List.mem_append_left _ hp
  have hout := hout hraw
  rcases h with ⟨hc, rfl, rfl⟩ | ⟨v, k, hv, hne, hk, rfl, rfl⟩
  · rcases h' with ⟨-, rfl, rfl⟩ | ⟨v', k', hv', hne', -⟩
    · exact ⟨hout, by rw [hreads]⟩
    · rcases hc with hc | hc
      · exact absurd (hout.trans hv') (hc v')
      · exact absurd hc hne'
  · rcases h' with ⟨hc, -⟩ | ⟨v', k', hv', hne', hk', rfl, rfl⟩
    · rcases hc with hc | hc
      · exact absurd (hout.symm.trans hv) (hc v)
      · exact absurd hc hne
    · obtain rfl := isPredicate_unique honce hk hk'
      obtain rfl : v = v' := by
        have := hv.symm.trans (hout.trans hv')
        simpa using this
      have hw := same_walk (α := α) (β := β)
        (f := fun c => check (refusal place (raw p request α f P place x).provided c.message)
          (α ⟨k, c.condition⟩))
        (g := fun c => check (refusal place (raw p request α f P place x).provided c.message)
          (β ⟨k, c.condition⟩))
        (place := fun c : programs.Predicate => ⟨k, c.condition⟩) (fun c hc => check_outcome _ hc)
        (l := P.predicates.val) (fun _ => .value v)
        (fun pl hp => hd pl (List.mem_append_right _ hp))
      obtain ⟨h1, h2⟩ := hw
      refine ⟨by simpa [← hprov] using h1, ?_⟩
      simp only [demandedReads, List.filter_append] at h2 ⊢
      rw [h2, hreads, ← hprov]

theorem project_demand {operand : Place} {label : Usize}
    (h : ProjectRule p frames α operand label a reads)
    (h' : ProjectRule p frames β operand label a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  simp only [ProjectRule] at h h'
  have hmem : (α operand).outcome = (β operand).outcome := by
    refine hd _ ?_
    split at h
    · simp [h.2]
    · obtain ⟨D, f, -, -, -, rfl⟩ := h
      simp
  rw [← instanceOf_congr hmem] at h'
  cases hi : instanceOf (α operand) with
  | none =>
    simp only [hi] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    exact same_place hmem
  | some i =>
    simp only [hi] at h h'
    obtain ⟨D, f, hD, hf, rfl, rfl⟩ := h
    obtain ⟨D', f', hD', hf', rfl, rfl⟩ := h'
    obtain rfl : D = D' := by simp_all
    obtain rfl : f = f' := by simp_all
    exact ⟨by simpa using hd ⟨i, f.2.2⟩ (by simp), rfl⟩

theorem apply_demand (honce : Once frames) {application : Application}
    (h : ApplyRule p request frames place application a reads)
    (h' : ApplyRule p request frames place application a' reads') :
    Determined a a' reads reads' := by
  obtain ⟨f, i, hf, rfl, rfl, hi⟩ := h
  obtain ⟨f', i', hf', rfl, rfl, hi'⟩ := h'
  obtain rfl : f = f' := by simp_all
  obtain rfl := isInstance_unique honce hi hi'
  exact Same.refl _

theorem same_sum {frame : Usize} {total : Total} {ps : List Place}
    (h : Agree α β (sumRule α frame total ps).2) :
    Same (sumRule α frame total ps) (sumRule β frame total ps) := by
  simp only [sumRule] at h ⊢
  split at h
  · rename_i family e
    have hmem : (α ⟨frame, e⟩).outcome = (β ⟨frame, e⟩).outcome := by
      refine h _ ?_
      split <;> simp [headed]
    rw [← instanceOf_congr hmem]
    cases hi : instanceOf (α ⟨frame, e⟩) with
    | none => exact same_place hmem
    | some w =>
      simp only [hi] at h
      exact same_headed (same_strict _) h
  · exact same_strict _ h

theorem same_each {frame : Usize} {op : ListOperator} {es : List Thunk} {ks : List Usize}
    {body : Usize} (h : Agree α β (eachOf α frame op es ks body).2) :
    Same (eachOf α frame op es ks body) (eachOf β frame op es ks body) := by
  cases op with
  | Map => exact Same.refl _
  | Filter => exact same_strict _ h
  | «Sort» descending => exact same_strict _ h
  | Find y => exact same_choose h
  | Junction v => exact same_junction h
  | Sum total => exact same_sum h
  | Product kind => exact same_strict _ h

theorem each_demand (honce : Once frames) (hlists : ListsWithin α) {each : Each}
    (h : EachRule frames α place each a reads) (h' : EachRule frames β place each a' reads')
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  simp only [EachRule] at h h'
  have hmem : (α ⟨place.frame, each.list⟩).outcome = (β ⟨place.frame, each.list⟩).outcome := by
    refine hd _ ?_
    split at h
    · obtain ⟨ks, -, -, rfl⟩ := h
      simp
    · simp [h.2]
  rw [← hmem] at h'
  split at h
  · rename_i es ho
    simp only [ho] at h'
    obtain ⟨ks, hks, rfl, rfl⟩ := h
    obtain ⟨ks', hks', rfl, rfl⟩ := h'
    obtain rfl := areElements_unique honce (hlists _ _ ho) hks hks'
    obtain ⟨h1, h2⟩ := same_each (es := es) fun pl hp => hd pl (List.mem_cons_of_mem _ hp)
    simp only [demandedReads] at h2
    simp [Determined, Same, demandedReads, h1, h2]
  · rename_i hne
    split at h'
    · rename_i es ho
      exact absurd ho (hne es)
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact same_place hmem

theorem same_force {e : Thunk} (h : Agree α β (force α e).2) :
    Same (force α e) (force β e) := by
  cases e with
  | ready v => exact Same.refl _
  | place pl => exact same_place (h pl (by simp [force]))

theorem end_demand {list : Place} {last : Bool} (h : EndRule α list last a reads)
    (h' : EndRule β list last a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  simp only [EndRule] at h h'
  have hmem : (α list).outcome = (β list).outcome := by
    refine hd _ ?_
    split at h
    · simp [h.2]
    · simp [h.2]
  rw [← hmem] at h'
  split at h
  · rename_i es ho
    simp only [ho] at h'
    cases hl : (if last then es.getLast? else es.head?) with
    | none =>
      simp only [hl] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨by simp, rfl⟩
    | some e =>
      simp only [hl] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      obtain ⟨h1, h2⟩ := same_force (e := e) fun pl hp => hd pl (List.mem_cons_of_mem _ hp)
      simp only [demandedReads] at h2
      simp [Determined, Same, demandedReads, h1, h2]
  · rename_i hne
    split at h'
    · rename_i es ho
      exact absurd ho (hne es)
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact same_place hmem

theorem follows_demand {pl : Place} (h : Follows α pl a reads) (h' : Follows β pl a' reads')
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact same_place (hd pl (by simp))

theorem pair_demand {x x' : Reading} {l l' : List (Place × Bool)} (h : a = x ∧ reads = l)
    (h' : a' = x' ∧ reads' = l') (hd : Agree α β reads)
    (hs : Agree α β l → Same (x, l) (x', l')) : Determined a a' reads reads' := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact hs hd

/-- Theorem 7, for one place: its outcome, and the list of its demanded reads, are determined by the
outcomes of those reads. Open keys, asked keys, and places that are not demanded do not matter. -/
theorem rule_demand (honce : Once frames) (hlists : ListsWithin α) {term : Term}
    (h : Rule p request frames α place a reads term)
    (h' : Rule p request frames β place a' reads' term)
    (hd : ∀ pl, (pl, true) ∈ reads → (α pl).outcome = (β pl).outcome) :
    a.outcome = a'.outcome ∧ reads.filter (·.2) = reads'.filter (·.2) := by
  change Determined a a' reads reads'
  cases term with
  | Boolean b => exact pair_demand h h' hd fun _ => Same.refl _
  | Number r => exact pair_demand h h' hd fun _ => Same.refl _
  | Ratio r => exact pair_demand h h' hd fun _ => Same.refl _
  | Parameter x => exact parameter_demand honce h h' hd
  | Read l =>
    obtain ⟨f, D, x, hf, hD, hx, h⟩ := h
    obtain ⟨f', D', x', hf', hD', hx', h'⟩ := h'
    obtain rfl : f = f' := by simp_all
    obtain rfl : D = D' := by simp_all
    obtain rfl : x = x' := by simp_all
    exact follows_demand h h' hd
  | Given x => exact given_demand honce h h' hd
  | Binder k =>
    obtain ⟨f, b, hf, hb, h⟩ := h
    obtain ⟨f', b', hf', hb', h'⟩ := h'
    obtain rfl : f = f' := by simp_all
    obtain rfl : b = b' := by simp_all
    exact pair_demand (Prod.ext_iff.mp h) (Prod.ext_iff.mp h') hd same_force
  | Implicit g =>
    obtain ⟨f, b, hf, hb, h⟩ := h
    obtain ⟨f', b', hf', hb', h'⟩ := h'
    obtain rfl : f = f' := by simp_all
    obtain rfl : b = b' := by simp_all
    cases b with
    | Place pl => exact follows_demand h h' hd
    | Root =>
      obtain ⟨i, hi, h⟩ := h
      obtain ⟨i', hi', h'⟩ := h'
      obtain rfl : i = i' := by simp_all
      exact follows_demand h h' hd
  | Project e label ds => exact project_demand h h' hd
  | Apply application => exact apply_demand honce h h'
  | Primitive op es => exact pair_demand h h' hd (same_strict _)
  | Junction v es => exact pair_demand h h' hd same_junction
  | Choose d bs => exact pair_demand h h' hd same_choose
  | Veto k m => exact pair_demand h h' hd fun _ => Same.refl _
  | Probe e =>
    refine pair_demand h h' hd fun hp => ⟨?_, rfl⟩
    simp only [probe, hp ⟨place.frame, e⟩ (by simp)]
  | List es => exact pair_demand h h' hd fun _ => Same.refl _
  | Each each => exact each_demand honce hlists h h' hd
  | End last list => exact end_demand h h' hd
  | Own =>
    obtain ⟨f, hf, h⟩ := h
    obtain ⟨f', hf', h'⟩ := h'
    obtain rfl : f = f' := by simp_all
    exact pair_demand h h' hd fun _ => Same.refl _
  | Quantity q => exact quantity_demand h h' hd
  | Magnitude m => exact magnitude_demand h h' hd
  | Sized op es sizing => exact sized_demand h h' hd
  | Text t => exact pair_demand h h' hd fun _ => Same.refl _
  | Date d => exact pair_demand h h' hd fun _ => Same.refl _
  | Time t => exact pair_demand h h' hd fun _ => Same.refl _
  | Instant => exact pair_demand h h' hd fun _ => Same.refl _

end

/-! ## Answers -/

/-- An entry that another demands. -/
def Demands (answer : Answer) (i j : Nat) : Prop :=
  ∃ e, answer.entries.val[i]? = some e ∧ ∃ r ∈ e.reads.val, r.demanded = true ∧ r.entry.val = j

/-- The explanation of an entry: what is demanded by it, and by what it demands. -/
inductive Demanded (answer : Answer) (i : Nat) : Nat → Prop
  | self : Demanded answer i i
  | step {j k} : Demanded answer i j → Demands answer j k → Demanded answer i k

theorem Demanded.head {answer : Answer} {i j k : Nat} (h : Demands answer i j)
    (hk : Demanded answer j k) : Demanded answer i k := by
  induction hk with
  | self => exact .step .self h
  | step _ hs ih => exact .step ih hs

/-- The analysis of the place of an entry. -/
theorem analysisAt_entry {entries : List Entry} (honce : (entries.map (·.place)).Nodup) {e : Entry}
    (he : e ∈ entries) : analysisAt entries e.place = reading e.analysis := by
  have hf : entries.find? (fun x => x.place = e.place) = some e := by
    induction entries with
    | nil => cases he
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at honce
      rcases List.mem_cons.mp he with rfl | hx
      · simp
      · have hne : x.place ≠ e.place := fun hc =>
          honce.1 (hc ▸ List.mem_map.mpr ⟨e, hx, rfl⟩)
        rw [List.find?_cons_of_neg (by simpa using hne)]
        exact ih honce.2 hx
  simp [analysisAt, hf]

/-- The lists of an answer are lists of the machine. -/
theorem listsWithin_entries (entries : List Entry) : ListsWithin (analysisAt entries) := by
  intro pl es h
  simp only [analysisAt] at h
  split at h
  · rename_i e _
    simp only [reading] at h
    cases ho : e.analysis.outcome with
    | Veto r => simp [ho, out] at h
    | Value v =>
      cases v with
      | Item i => cases i <;> simp [ho, out, val, item, measureVal] at h
      | List l =>
        simp only [ho, out, val, Out.value.injEq, Val.list.injEq] at h
        rw [← h, List.length_map]
        exact l.property
  · simp [fixed] at h

/-- What the rules give for the explanation of an entry, from any analyses. -/
def Explains (p : Program) (request : Request) (answer : Answer) (β : Analyses) (i : Nat) : Prop :=
  ∀ j e node, Demanded answer i j → answer.entries.val[j]? = some e →
    p.terms.val[e.place.term.val]? = some node →
    ∃ reads, Rule p request answer.frames.val β e.place (β e.place) reads node.term

/-- Theorem 7: the outcome of an entry, and what it demands, are determined by its explanation.
Analyses that are by the rules at the places of the explanation give the outcome of the entry,
and demand what it demands, whatever they are elsewhere. -/
theorem explanation_faithful {p : Program} {request : Request} {answer : Answer}
    (h : IsAnswer p request answer) (honce : Once answer.frames.val) {β : Analyses} {i : Nat}
    {e : Entry} (he : answer.entries.val[i]? = some e) (hβ : Explains p request answer β i) :
    (β e.place).outcome = out e.analysis.outcome ∧
    ∀ node reads, p.terms.val[e.place.term.val]? = some node →
      Rule p request answer.frames.val β e.place (β e.place) reads node.term →
      (readPlaces answer.entries.val e.reads.val).filter (·.2) =
        (reads.filter (·.2)).map fun r => (some r.1, r.2) := by
  induction i using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    have hmem : e ∈ answer.entries.val := List.mem_of_getElem? he
    obtain ⟨node, f, hnode, -, -, reads, hreads, hrule⟩ := h.ruled e hmem
    have hagree : ∀ pl, (pl, true) ∈ reads →
        (analysisAt answer.entries.val pl).outcome = (β pl).outcome := by
      intro pl hpl
      have hr : (some pl, true) ∈ readPlaces answer.entries.val e.reads.val := by
        rw [hreads]
        exact List.mem_map.mpr ⟨_, hpl, rfl⟩
      obtain ⟨r, hread, heq⟩ := List.mem_map.mp hr
      simp only [Prod.mk.injEq, Option.map_eq_some_iff] at heq
      obtain ⟨⟨e', he', rfl⟩, hdem⟩ := heq
      have hlt : r.entry.val < i := by
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
        exact h.before i hi r hread
      have hstep : Demands answer i r.entry.val := ⟨e, he, r, hread, hdem, rfl⟩
      have := (ih _ hlt he' fun j e'' node' hj => hβ j e'' node' (hj.head hstep)).1
      rw [analysisAt_entry h.once (List.mem_of_getElem? he'), this]
      rfl
    have key : ∀ node' reads', p.terms.val[e.place.term.val]? = some node' →
        Rule p request answer.frames.val β e.place (β e.place) reads' node'.term →
        out e.analysis.outcome = (β e.place).outcome ∧
          reads.filter (·.2) = reads'.filter (·.2) := by
      intro node' reads' hnode' hrule'
      obtain rfl : node = node' := by simp_all
      exact rule_demand honce (listsWithin_entries _) hrule hrule' hagree
    refine ⟨?_, fun node' reads' hnode' hrule' => ?_⟩
    · obtain ⟨reads', hrule'⟩ := hβ i e node .self he hnode
      exact (key node reads' hnode hrule').1.symm
    · rw [hreads, ← (key node' reads' hnode' hrule').2, List.filter_map]
      rfl

end Lemma.Proofs.Explanation
