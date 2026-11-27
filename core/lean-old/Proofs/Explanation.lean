import Proofs.Combinators
import Specification.Explanation

/-! Theorem 5: the explanation is what evaluation read. The outcome of a place, and what it reads, are
determined by the outcomes of what it reads. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Explanation

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Specification.Explanation

/-- The outcomes of the reads are the same. -/
def Agree (α β : Analyses) (reads : List Place) : Prop := ∀ pl ∈ reads, α pl = β pl

/-! ## Walks -/

theorem readUntil_congr {ι : Type} {P Q : ι → Prop} {l : List ι}
    (h : ∀ x ∈ readUntil P l, (P x ↔ Q x)) : readUntil P l = readUntil Q l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : P x ↔ Q x := h x (by simp only [readUntil]; split_ifs <;> simp)
    by_cases hp : P x
    · simp [readUntil, hp, hx.mp hp]
    · have hq : ¬ Q x := fun hq => hp (hx.mpr hq)
      simp only [readUntil, hp, hq, ite_false]
      rw [ih fun y hy => h y (by simp [readUntil, hp, hy])]

/-- A strict walk, of outcomes that are determined by those of places. -/
theorem same_walk {ι : Type} {α β : Analyses} {f g : ι → Out} {place : ι → Place}
    (hfg : ∀ x, α (place x) = β (place x) → f x = g x) {l : List ι} (F : List Val → Out)
    (h : Agree α β ((readUntil (fun x => (f x).IsVeto) l).map place)) :
    strict (l.map f) F = strict (l.map g) F ∧
      readUntil (fun x => (f x).IsVeto) l = readUntil (fun x => (g x).IsVeto) l := by
  have ho : ∀ x ∈ readUntil (fun x => (f x).IsVeto) l, f x = g x := fun x hx =>
    hfg x (h _ (List.mem_map_of_mem hx))
  have hu := readUntil_congr (P := fun x => (f x).IsVeto) (Q := fun x => (g x).IsVeto)
    fun x hx => by rw [ho x hx]
  refine ⟨?_, hu⟩
  rw [← strict_readUntil, ← strict_readUntil (l.map g), readUntil_map, readUntil_map, ← hu,
    List.map_congr_left ho]

theorem same_strict {α β : Analyses} {ps : List Place} (F : List Val → Out)
    (h : Agree α β (strictReads α ps)) :
    (strict (ps.map α) F, strictReads α ps) = (strict (ps.map β) F, strictReads β ps) := by
  have := same_walk (α := α) (β := β) (f := α) (g := β) (place := id) (fun _ h => h) (l := ps) F
    (by simpa [strictReads, walkReads] using h)
  exact Prod.ext this.1 this.2

theorem same_junction {α β : Analyses} {v : Bool} {ps : List Place}
    (h : Agree α β (junctionReads α v ps)) :
    (junctionOf α v ps, junctionReads α v ps) = (junctionOf β v ps, junctionReads β v ps) := by
  have hu := readUntil_congr (P := fun p => (α p).Absorbs v) (Q := fun p => (β p).Absorbs v)
    fun p hp => by rw [h p hp]
  refine Prod.ext ?_ hu
  unfold junctionOf
  dsimp only
  rw [← junction_readUntil, ← junction_readUntil v (ps.map β), readUntil_map, readUntil_map, ← hu]
  congr 1
  exact List.map_congr_left (f := α) (g := β) h

/-! ### Choices -/

theorem same_choose {α β : Analyses} {cs : List (Place × Place)} {d : Option Place}
    (h : Agree α β (chooseReads α cs d)) :
    (choose α cs d, chooseReads α cs d) = (choose β cs d, chooseReads β cs d) := by
  induction cs with
  | nil =>
    cases d with
    | none => rfl
    | some d => exact Prod.ext (h d (by simp [chooseReads])) rfl
  | cons x rest ih =>
    obtain ⟨c, b⟩ := x
    have hc : α c = β c := h c (by simp [chooseReads])
    cases ho : α c with
    | veto m => simp only [choose, chooseReads, ← hc, ho, branch]
    | waits N => simp only [choose, chooseReads, ← hc, ho, branch]
    | value v =>
      by_cases hv : v = .boolean true
      · subst hv
        have hb : α b = β b := h b (by simp [chooseReads, ho])
        simp only [choose, chooseReads, ← hc, ho, branch, hb]
      · have hr : ∀ γ : Analyses, γ c = .value v →
            chooseReads γ ((c, b) :: rest) d = c :: chooseReads γ rest d := by
          intro γ hγ
          conv_lhs => unfold chooseReads
          simp only [hγ]
        have hβ : β c = .value v := hc ▸ ho
        rw [hr α ho] at h
        rw [hr α ho, hr β hβ]
        simp only [choose, ho, hβ, branch_false hv]
        have := ih fun pl hp => h pl (List.mem_cons_of_mem _ hp)
        exact Prod.ext (Prod.ext_iff.mp this).1 (congrArg (c :: ·) (Prod.ext_iff.mp this).2)

/-! ### What depends on a value -/

theorem same_headed {α β : Analyses} {head : Place} {r r' : Out × List Place}
    (hr : Agree α β r.2 → r = r') (h : Agree α β (headed head r).2) :
    headed head r = headed head r' := by
  rw [hr fun pl hp => h pl (by simp [headed, hp])]

theorem same_scaled {p : Program} {α β : Analyses} {d family : Usize} {units : List Usize}
    {owner : Usize} {f : (Usize → ℚ) → Out}
    (h : Agree α β (scaled p α d family units owner f).2) :
    scaled p α d family units owner f = scaled p β d family units owner f :=
  same_strict _ h

theorem same_place {α β : Analyses} {pl : Place} (h : α pl = β pl) :
    (α pl, [pl]) = (β pl, [pl]) := by rw [h]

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
  {a a' : Out} {reads reads' : List Place}

/-- The outcome, and the reads, are the same. -/
abbrev Determined (a a' : Out) (reads reads' : List Place) : Prop := (a, reads) = (a', reads')

theorem snd_eq {r : Out × List Place} (h : (a, reads) = r) : reads = r.2 := by
  rw [← h]

/-- A measure of the owner that a place is. -/
theorem owned_demand {head : Place} {family : Usize} {units : List Usize}
    (f : Usize → (Usize → ℚ) → Out)
    (h : match instanceOf (α head) with
      | none => a = α head ∧ reads = [head]
      | some w => ∃ d, OwnedBy p frames w d ∧
          (a, reads) = headed head (scaled p α d family units w (f w)))
    (h' : match instanceOf (β head) with
      | none => a' = β head ∧ reads' = [head]
      | some w => ∃ d, OwnedBy p frames w d ∧
          (a', reads') = headed head (scaled p β d family units w (f w)))
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  have hmem : α head = β head := by
    refine hd _ ?_
    split at h
    · simp [h.2]
    · obtain ⟨d, -, h⟩ := h
      rw [snd_eq h]
      simp [headed]
  rw [← hmem] at h'
  cases hi : instanceOf (α head) with
  | none =>
    simp only [hi] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    rfl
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
    exact rfl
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
    exact rfl
  | some e =>
    exact owned_demand (fun w scale => givenOut ⟨family, some w, scale, offset⟩ g) h h' hd

theorem magnitude_demand {m : Magnitude} (h : MagnitudeRule p frames α place m a reads)
    (h' : MagnitudeRule p frames β place m a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  simp only [MagnitudeRule] at h h'
  have hmem : α ⟨place.frame, m.measure⟩ = β ⟨place.frame, m.measure⟩ := by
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
  · rename_i h1 h2
    split at h'
    · rename_i ho
      exact absurd ho (h1 _ _ _)
    · rename_i ho
      exact absurd ho (h2 _ _)
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      rfl

theorem sized_demand {op : Operator} {es : List Usize} {sizing : Sizing}
    (h : SizedRule α place op es sizing a reads) (h' : SizedRule β place op es sizing a' reads')
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  simp only [SizedRule] at h h'
  split at h
  · rename_i family e
    simp only at h'
    have hmem : α ⟨place.frame, e⟩ = β ⟨place.frame, e⟩ := by
      refine hd _ ?_
      split at h
      · simp [h.2]
      · rw [snd_eq h]
        simp [headed]
    rw [← hmem] at h'
    cases hi : instanceOf (α ⟨place.frame, e⟩) with
    | none =>
      simp only [hi] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      rfl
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
        | none => a = givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g ∧
            reads = []) →
      (match measureOf P.declared with
        | some m => GivenMeasure p frames β place (offsetOf request.instant) m.family P.owner g a'
            reads'
        | none => a' = givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g ∧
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
      exact rfl
  cases hv : provided request f x with
  | none =>
    simp only [hv] at h h'
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    obtain rfl : a = a' := by
      split_ifs at h h' <;> rw [h, h']
    exact rfl
  | some g =>
    cases g with
    | Rows rows =>
      simp only [hv] at h h'
      obtain ⟨rfl, d, is, hd1, hr, rfl⟩ := h
      obtain ⟨rfl, d', is', hd1', hr', rfl⟩ := h'
      obtain rfl : d = d' := by simp_all
      obtain rfl := areRows_unique honce rows.property hr hr'
      exact rfl
    | Item g =>
      simp only [hv] at h h'
      exact hmeasure _ h h'
    | List gs =>
      simp only [hv] at h h'
      exact hmeasure _ h h'
    | Invalid n =>
      simp only [hv] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      rfl

/-- The reads of a parameter before its predicates do not depend on analyses, and its outcome is
that of a read. -/
theorem raw_demand (α β : Analyses) (frame : Frame) (parameter : Parameter) (place : Place)
    (x : Usize) :
    (raw p request α frame parameter place x).reads =
      (raw p request β frame parameter place x).reads ∧
    (raw p request α frame parameter place x).provided =
      (raw p request β frame parameter place x).provided ∧
    (Agree α β (raw p request α frame parameter place x).reads →
      (raw p request α frame parameter place x).outcome =
        (raw p request β frame parameter place x).outcome) := by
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
    · exact Prod.ext hout hreads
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
        (place := fun c : ir.program.Predicate => ⟨k, c.condition⟩) (fun c hc => by rw [hc])
        (l := P.predicates.val) (fun _ => .value v)
        (fun pl hp => hd pl (List.mem_append_right _ hp))
      obtain ⟨h1, h2⟩ := hw
      refine Prod.ext ?_ ?_
      · simpa only [← hprov] using h1
      · dsimp only
        rw [hreads, h2, ← hprov]

theorem project_demand {operand : Place} {label : Usize}
    (h : ProjectRule p frames α operand label a reads)
    (h' : ProjectRule p frames β operand label a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  simp only [ProjectRule] at h h'
  have hmem : α operand = β operand := by
    refine hd _ ?_
    split at h
    · simp [h.2]
    · obtain ⟨D, f, -, -, -, rfl⟩ := h
      simp
  rw [← hmem] at h'
  cases hi : instanceOf (α operand) with
  | none =>
    simp only [hi] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  | some i =>
    simp only [hi] at h h'
    obtain ⟨D, f, hD, hf, rfl, rfl⟩ := h
    obtain ⟨D', f', hD', hf', rfl, rfl⟩ := h'
    obtain rfl : D = D' := by simp_all
    obtain rfl : f = f' := by simp_all
    exact Prod.ext (hd ⟨i, f.2.2⟩ (by simp)) rfl

theorem apply_demand (honce : Once frames) {application : Application}
    (h : ApplyRule p request frames place application a reads)
    (h' : ApplyRule p request frames place application a' reads') :
    Determined a a' reads reads' := by
  obtain ⟨f, i, hf, rfl, rfl, hi⟩ := h
  obtain ⟨f', i', hf', rfl, rfl, hi'⟩ := h'
  obtain rfl : f = f' := by simp_all
  obtain rfl := isInstance_unique honce hi hi'
  exact rfl

theorem same_sum {frame : Usize} {total : Total} {ps : List Place}
    (h : Agree α β (sumRule α frame total ps).2) :
    sumRule α frame total ps = sumRule β frame total ps := by
  simp only [sumRule] at h ⊢
  split at h
  · rename_i family e
    have hmem : α ⟨frame, e⟩ = β ⟨frame, e⟩ := by
      refine h _ ?_
      split <;> simp [headed]
    rw [← hmem]
    cases hi : instanceOf (α ⟨frame, e⟩) with
    | none => rfl
    | some w =>
      simp only [hi] at h
      exact same_headed (same_strict _) h
  · exact same_strict _ h

theorem same_each {frame : Usize} {op : ListOperator} {es : List Thunk} {ks : List Usize}
    {body : Usize} (h : Agree α β (eachOf α frame op es ks body).2) :
    eachOf α frame op es ks body = eachOf β frame op es ks body := by
  cases op with
  | Map => exact rfl
  | Filter => exact same_strict _ h
  | «Sort» descending => exact same_strict _ h
  | Find y => exact same_choose h
  | Junction v => exact same_junction h
  | Sum total => exact same_sum h
  | Product kind => exact same_strict _ h
  | Unique => exact same_strict _ h
  | Index => exact same_strict _ h

theorem each_demand (honce : Once frames) (hlists : ListsWithin α) {each : Each}
    (h : EachRule frames α place each a reads) (h' : EachRule frames β place each a' reads')
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  simp only [EachRule] at h h'
  have hmem : α ⟨place.frame, each.list⟩ = β ⟨place.frame, each.list⟩ := by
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
    have := same_each (es := es) fun pl hp => hd pl (List.mem_cons_of_mem _ hp)
    rw [Determined, this]
  · rename_i hne
    split at h'
    · rename_i es ho
      exact absurd ho (hne es)
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      rfl

theorem same_force {e : Thunk} (h : Agree α β (force α e).2) :
    force α e = force β e := by
  cases e with
  | ready v => exact rfl
  | place pl => exact same_place (h pl (by simp [force]))

theorem end_demand {list : Place} {last : Bool} (h : EndRule α list last a reads)
    (h' : EndRule β list last a' reads') (hd : Agree α β reads) :
    Determined a a' reads reads' := by
  simp only [EndRule] at h h'
  have hmem : α list = β list := by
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
      rfl
    | some e =>
      simp only [hl] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      have := same_force (e := e) fun pl hp => hd pl (List.mem_cons_of_mem _ hp)
      rw [Determined, this]
  · rename_i hne
    split at h'
    · rename_i es ho
      exact absurd ho (hne es)
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      rfl

theorem follows_demand {pl : Place} (h : Follows α pl a reads) (h' : Follows β pl a' reads')
    (hd : Agree α β reads) : Determined a a' reads reads' := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact same_place (hd pl (by simp))

theorem pair_demand {x x' : Out} {l l' : List Place} (h : a = x ∧ reads = l)
    (h' : a' = x' ∧ reads' = l') (hd : Agree α β reads)
    (hs : Agree α β l → (x, l) = (x', l')) : Determined a a' reads reads' := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact hs hd

/-- Theorem 5, for one place: its outcome, and what it reads, are determined by the outcomes of what it
reads. -/
theorem rule_reads (honce : Once frames) (hlists : ListsWithin α) {term : Term}
    (h : Rule p request frames α place a reads term)
    (h' : Rule p request frames β place a' reads' term)
    (hd : ∀ pl ∈ reads, α pl = β pl) : a = a' ∧ reads = reads' := by
  rw [← Prod.mk.injEq]
  change Determined a a' reads reads'
  cases term with
  | Boolean b => exact pair_demand h h' hd fun _ => rfl
  | Number r => exact pair_demand h h' hd fun _ => rfl
  | Ratio r => exact pair_demand h h' hd fun _ => rfl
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
  | Veto m => exact pair_demand h h' hd fun _ => rfl
  | Probe e =>
    exact pair_demand h h' hd fun hp => by rw [hp ⟨place.frame, e⟩ (by simp)]
  | List es => exact pair_demand h h' hd fun _ => rfl
  | Each each => exact each_demand honce hlists h h' hd
  | End last list => exact end_demand h h' hd
  | Own =>
    obtain ⟨f, hf, h⟩ := h
    obtain ⟨f', hf', h'⟩ := h'
    obtain rfl : f = f' := by simp_all
    exact pair_demand h h' hd fun _ => rfl
  | Quantity q => exact quantity_demand h h' hd
  | Magnitude m => exact magnitude_demand h h' hd
  | Sized op es sizing => exact sized_demand h h' hd
  | Text t => exact pair_demand h h' hd fun _ => rfl
  | Date d => exact pair_demand h h' hd fun _ => rfl
  | Time t => exact pair_demand h h' hd fun _ => rfl
  | Instant => exact pair_demand h h' hd fun _ => rfl

end

/-! ## Answers -/

/-- What an entry reaches, an entry that reads it reaches. -/
theorem readFrom_head {answer : Answer} {i j k : Nat} {e : Entry} {r : Usize}
    (he : answer.entries.val[i]? = some e) (hr : r ∈ e.reads.val) (hj : r.val = j)
    (hk : ReadFrom answer j k) : ReadFrom answer i k := .read he hr hj hk

/-- The analysis of the place of an entry. -/
theorem analysisAt_entry {entries : List Entry} (honce : (entries.map (·.place)).Nodup) {e : Entry}
    (he : e ∈ entries) : analysisAt entries e.place = out e.outcome := by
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

/-- A place that a rule reads is of an entry. -/
theorem read_at {entries : List Entry} {rs : List Usize} {reads : List Place}
    (h : readPlaces entries rs = reads.map some) {k : Nat}
    {x : Place} (hx : reads[k]? = some x) :
    ∃ r e, rs[k]? = some r ∧ entries[r.val]? = some e ∧ e.place = x := by
  have hk := congrArg (·[k]?) h
  simp only [readPlaces, List.getElem?_map, hx, Option.map_some] at hk
  cases hr : rs[k]? with
  | none => simp [hr] at hk
  | some r =>
    cases he : entries[r.val]? with
    | none => simp [hr, he] at hk
    | some e =>
      simp [hr, he] at hk
      exact ⟨r, e, rfl, he, hk⟩

/-- The lists of an answer are lists of the machine. -/
theorem listsWithin_entries (entries : List Entry) : ListsWithin (analysisAt entries) := by
  intro pl es h
  simp only [analysisAt] at h
  split at h
  · rename_i e _
    cases ho : e.outcome with
    | Veto m => simp [ho, out] at h
    | Waits ns => simp [ho, out] at h
    | Value v =>
      cases v with
      | Item i => cases i <;> simp [ho, out, val, item, measureVal] at h
      | List l =>
        simp only [ho, out, val, Out.value.injEq, Val.list.injEq] at h
        rw [← h, List.length_map]
        exact l.property
  · simp at h

/-- Theorem 5: the outcome of an entry, and what it reads, are determined by its explanation.
Analyses that are by the rules at the places of the explanation give the outcome of the entry, and read
what it reads, whatever they are elsewhere. -/
theorem explanation_faithful {p : Program} {request : Request} {answer : Answer}
    (h : IsAnswer p request answer) (honce : Once answer.frames.val) {β : Analyses} {i : Nat}
    {e : Entry} (he : answer.entries.val[i]? = some e) (hβ : Explains p request answer β i) :
    β e.place = out e.outcome ∧
    ∀ node reads, p.terms.val[e.place.term.val]? = some node →
      Rule p request answer.frames.val β e.place (β e.place) reads node.term →
      readPlaces answer.entries.val e.reads.val = reads.map some := by
  induction i using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    have hmem : e ∈ answer.entries.val := List.mem_of_getElem? he
    obtain ⟨node, f, hnode, -, -, reads, hreads, hrule⟩ := h.ruled e hmem
    have hagree : ∀ pl ∈ reads, analysisAt answer.entries.val pl = β pl := by
      intro pl hpl
      have hr : some pl ∈ readPlaces answer.entries.val e.reads.val := by
        rw [hreads]
        exact List.mem_map.mpr ⟨_, hpl, rfl⟩
      obtain ⟨r, hread, heq⟩ := List.mem_map.mp hr
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp heq
      have hlt : r.val < i := by
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
        exact h.before i hi r hread
      have := (ih _ hlt he' fun j e'' node' hj =>
        hβ j e'' node' (readFrom_head he hread rfl hj)).1
      rw [analysisAt_entry h.once (List.mem_of_getElem? he'), this]
    have key : ∀ node' reads', p.terms.val[e.place.term.val]? = some node' →
        Rule p request answer.frames.val β e.place (β e.place) reads' node'.term →
        out e.outcome = β e.place ∧ reads = reads' := by
      intro node' reads' hnode' hrule'
      obtain rfl : node = node' := by simp_all
      exact rule_reads honce (listsWithin_entries _) hrule hrule' hagree
    refine ⟨?_, fun node' reads' hnode' hrule' => ?_⟩
    · obtain ⟨reads', hrule'⟩ := hβ i e node .self he hnode
      exact (key node reads' hnode hrule').1.symm
    · rw [hreads, ← (key node' reads' hnode' hrule').2]

end Lemma.Proofs.Explanation
