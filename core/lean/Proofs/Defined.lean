module
public import Proofs.Raised

/-! Theorem 4, provenance (`CORE.md` 12), the sources of a rule: a source of the outcome that a rule
gives is a source of a place it reads, or is raised by the rule, at its place, of a requirement that
its expression can raise; and a `present` source is raised only by the `given` without a fallback
that nothing supplies and no argument binds. -/

@[expose] public section

namespace Lemma.Ir

/-- A source that a rule raises at a place (3.2, 7.3): the subject of the place, a requirement that
its expression can raise and that fails on the values the rule read, and for `present`, a `given`
without a fallback that nothing supplies and no argument binds. -/
def Fresh (c : Ctx) (M : Memo) (π : Place) (rs : List Place) (s : Source) : Prop :=
  s.subject = c.subject π.frame ∧ π.expr.CanRaise s.requirement ∧
    s.requirement.FailsOn c M π rs ∧
    (s.requirement = .present → ∃ l, π.expr = .given l none ∧
      π.frame.instance.argument l = none ∧ c.req (π.frame.instance.path ++ [.label l]) = none)

theorem Fresh.mk {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {s : Source}
    (h1 : s.subject = c.subject π.frame) (h2 : π.expr.CanRaise s.requirement)
    (hf : s.requirement.FailsOn c M π rs) (h3 : s.requirement ≠ .present) : Fresh c M π rs s :=
  ⟨h1, h2, hf, fun h => (h3 h).elim⟩

theorem Memo.Reads.at {M : Memo} {rs : List Place} {π : Place} {o : Outcome} {s : Source}
    (h : M π = some o) (hs : s ∈ o.sources) (hπ : π ∈ rs) : M.Reads rs s :=
  ⟨π, hπ, o, h, hs⟩

theorem scalePositive_ne_present (m u : Nat) (q : ℚ) : Requirement.scalePositive m u q ≠ .present :=
  by simp

theorem SuppliedFails.givenReq {c : Ctx} {M : Memo} {Φ : Frame} {d l : Nat} {Tm T : Ty}
    {rv : ReqVal} {r : Requirement} (h : SuppliedFails c M Φ d l Tm T rv r) : GivenReq r := by
  induction h with
  | wrong _ => exact Or.inr ⟨_, rfl⟩
  | path _ _ => exact Or.inr ⟨_, rfl⟩
  | amount _ _ _ _ _ _ _ _ => exact Or.inl ⟨_, _, _, rfl⟩
  | ratio _ _ => exact Or.inl ⟨_, _, _, rfl⟩
  | rangeLo _ _ ih => exact ih
  | rangeHi _ _ ih => exact ih
  | list _ _ _ ih => exact ih

theorem FoldFails.isPrimitive {δ : Precision} {op : Op} {a : Value} {vs : List Value}
    {r : Requirement} (h : FoldFails δ op a vs r) : r.IsPrimitive := by
  induction h with
  | stop _ => exact Cause.requirement_isPrimitive _ _ _
  | next _ _ ih => exact ih

/-- A source of `find` is read, or is the source that an exhausted search raises, every condition
being read false. -/
theorem Finds.reads_of' {c : Ctx} {op : Expr} {M : Memo} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} {s : Source}
    (h : Finds c M op Φ cond k ts rs o) (hs : s ∈ o.sources) :
    M.Reads rs s ∨ (s = ⟨c.subject Φ, .match_ []⟩ ∧ NoneTrue M op Φ cond k ts rs) := by
  induction h with
  | nil =>
    right
    exact ⟨raise_sources hs, NoneTrue.nil⟩
  | isTrue hc hf => exact Or.inl (Memo.Reads.cons.mpr (Or.inr (hf.reads_of hs)))
  | isFalse hc _ ih =>
    rcases ih hs with h1 | ⟨h1, h2⟩
    · exact Or.inl (Memo.Reads.cons.mpr (Or.inr h1))
    · exact Or.inr ⟨h1, NoneTrue.cons hc h2⟩
  | other hc hn => exact Or.inl ((Memo.Reads.single hc).mpr hs)

theorem Gets.cons_inv {M : Memo} {π : Place} {ps : List Place} {os : List Outcome} {o : Outcome}
    (h : Gets M (π :: ps) (o :: os)) : M π = some o ∧ Gets M ps os := by
  cases h with
  | cons hm hr => exact ⟨hm, hr⟩

/-- A source of the outcome of a rule is read, or is raised by the rule. -/
theorem Step.sources {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    {s : Source} (h : Step c M π rs o) (hs : s ∈ o.sources) :
    M.Reads rs s ∨ Fresh c M π rs s := by
  obtain ⟨Φ, e⟩ := π
  cases h with
  | boolean => simp [Outcome.sources] at hs
  | number => simp [Outcome.sources] at hs
  | text => simp [Outcome.sources] at hs
  | self => simp [Outcome.sources] at hs
  | apply => simp [Outcome.sources] at hs
  | list => simp [Outcome.sources] at hs
  | member hD hm hh => exact Or.inl (Memo.Reads.at hh hs (by simp))
  | binder ht hf' => exact Or.inl (hf'.reads_of hs)
  | project he hD hm hh => exact Or.inl (Memo.Reads.at hh hs (by simp))
  | projectNone he hn => exact Or.inl (Memo.Reads.at he hs (by simp))
  | givenBound hb hf' => exact Or.inl (hf'.reads_of hs)
  | givenSupplied hb hD hm hq hrs =>
    rcases ReadsSup.sources hrs hs with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · have hg := h2.givenReq
      refine Or.inr (Fresh.mk h1 ?_ ?_ hg.ne_present)
      · rcases hg with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
      · exact Or.inr ⟨hb, _, _, _, hq, hD, hm, h2⟩
  | givenFallback hb hq hh => exact Or.inl (Memo.Reads.at hh hs (by simp))
  | givenPresent hb hq =>
    right
    have hsd := raise_sources hs
    subst hsd
    exact ⟨rfl, Or.inr (Or.inr rfl), Or.inl ⟨rfl, rfl, hb, hq⟩, fun _ => ⟨_, rfl, hb, hq⟩⟩
  | unit hg hsz ho =>
    rename_i fs os osS
    rcases strict_sub' (P := fun vs => ∃ qs e, (vs.drop fs.length).mapM numOf = some qs ∧
        qs.length = fs.length ∧ (∀ q ∈ qs, 0 < q) ∧
        unitProduct 1 (qs.zip (fs.map fun f => f.2.2.2)) = .error e ∧
        s = ⟨c.subject Φ, e.2.requirement e.1 (vs.drop fs.length)⟩) ho hs
      (fun vs o' h1 h2 => by
        obtain ⟨qs, e, hq, hl, hp, he, hse⟩ := unitOut_fails h1 h2
        simp only [List.length_map] at hl
        exact ⟨qs, e, hq, hl, hp, he, hse⟩) with ⟨x, hx, hxs⟩ | ⟨vs, hv, qs, e, hq, hl, hp, he, hse⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl ((hg.reads_of ⟨x, hx, hxs⟩).mono fun y hy => List.mem_append_left _ hy)
      · exact Or.inl ((hsz.reads_of ⟨x, hx, hxs⟩).mono fun y hy => List.mem_append_right _ hy)
    · refine Or.inr (Fresh.mk (by rw [hse]) ?_ ?_ (by rw [hse]; exact (Cause.requirement_isPrimitive _ _ _).ne_present))
      · rw [hse]; exact Cause.requirement_isPrimitive _ _ _
      · rw [hse]
        exact ⟨os, osS, vs, qs, e, hg, hsz, rfl, hv, hq, hl, hp, he, rfl⟩
  | @sizeOf _ m u _ e' oe _ hΦ hD he hh ho =>
    rcases sizeOut_fails ho hs with h1 | ⟨v, q, hoe, hq, hle, hse⟩
    · exact Or.inl (Memo.Reads.at hh h1 (by simp))
    · rw [hse]
      refine Or.inr (Fresh.mk rfl ⟨m, u, q, rfl⟩ ?_ (scalePositive_ne_present m u q))
      subst hoe
      exact ⟨e', v, q, rfl, hh, hq, hle, rfl⟩
  | prim hg ho =>
    rename_i op es os
    rcases strict_sub' (P := fun vs => ∃ cause, op.apply c.δ vs = some (.error cause) ∧
        s = ⟨c.subject Φ, cause.requirement op vs⟩) ho hs
      (fun vs o' h1 h2 => primOut_fails h1 h2) with h1 | ⟨vs, hv, cause, hap, hse⟩
    · exact Or.inl (hg.reads_of h1)
    · rw [hse]
      refine Or.inr (Fresh.mk rfl (Cause.requirement_isPrimitive _ _ _) ?_
        (Cause.requirement_isPrimitive _ _ _).ne_present)
      exact ⟨vs, cause, rfl, hv ▸ hg, hap, rfl⟩
  | range hg ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => rangeOut_sources h1 h2) with h1 | h1
    · exact Or.inl (hg.reads_of h1)
    · exact h1.elim
  | lower hg ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => endOut_sources h1 h2) with h1 | h1
    · exact Or.inl (hg.reads_of h1)
    · exact h1.elim
  | upper hg ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => endOut_sources h1 h2) with h1 | h1
    · exact Or.inl (hg.reads_of h1)
    · exact h1.elim
  | within hg ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => withinOut_sources h1 h2) with h1 | h1
    · exact Or.inl (hg.reads_of h1)
    · exact h1.elim
  | and hg ho => exact Or.inl (hg.reads_of (junction_sub ho hs))
  | or hg ho => exact Or.inl (hg.reads_of (junction_sub ho hs))
  | choose hc => exact Or.inl (hc.reads_of hs)
  | @violate _ g es _ os _ hg ho =>
    rcases strict_sub' (P := fun vs => s = ⟨c.subject Φ, .stated g vs⟩) ho hs
      (fun vs o'' h1 h2 => by
        simp only [Option.some.injEq] at h1
        subst h1
        exact raise_sources h2) with h1 | ⟨vs, hv, hse⟩
    · exact Or.inl (hg.reads_of h1)
    · rw [hse]
      exact Or.inr (Fresh.mk rfl ⟨vs, rfl⟩ ⟨vs, rfl, hv ▸ hg, rfl⟩ (by simp))
  | append hg ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => appendOut_sources h1 h2) with h1 | h1
    · exact Or.inl (hg.reads_of h1)
    · exact h1.elim
  | map hl _ => simp [Outcome.sources] at hs
  | mapNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | filter hl _ hg ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => by
      simp only [Option.some.injEq] at h1
      subst h1
      simp [Outcome.sources] at h2) with h1 | h1
    · exact Or.inl ((hg.reads_of h1).mono fun y hy => List.mem_cons_of_mem _ hy)
    · exact h1.elim
  | filterNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | sort hl _ hg ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => by
      simp only [Option.some.injEq] at h1
      subst h1
      simp [Outcome.sources] at h2) with h1 | h1
    · exact Or.inl ((hg.reads_of h1).mono fun y hy => List.mem_cons_of_mem _ hy)
    · exact h1.elim
  | sortNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | find hl hva hfd =>
    rcases hfd.reads_of' hs with h1 | ⟨h1, h2⟩
    · exact Or.inl (h1.mono fun y hy => List.mem_cons_of_mem _ hy)
    · subst h1
      exact Or.inr (Fresh.mk rfl ⟨[], rfl⟩ ⟨_, _, _, rfl, hl, hva, h2, rfl⟩ (by simp))
  | findNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | any hl _ hg ho =>
    exact Or.inl ((hg.reads_of (junction_sub ho hs)).mono fun y hy => List.mem_cons_of_mem _ hy)
  | anyNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | all hl _ hg ho =>
    exact Or.inl ((hg.reads_of (junction_sub ho hs)).mono fun y hy => List.mem_cons_of_mem _ hy)
  | allNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | sum hl hva hg ho =>
    rename_i l body ty ts os v
    rcases strict_sub' (P := fun vs => ∃ z r, zeroOf ty = some z ∧ FoldFails c.δ .add z vs r ∧
        s = ⟨c.subject Φ, r⟩) ho hs
      (fun vs o' h1 h2 => sumOut_fails h1 h2) with h1 | ⟨vs, hv, z, r, hz, hff, hse⟩
    · exact Or.inl ((hg.reads_of h1).mono fun y hy => List.mem_cons_of_mem _ hy)
    · rw [hse]
      exact Or.inr (Fresh.mk rfl hff.isPrimitive ⟨_, ts, vs, z, rfl, hl, hva, hv ▸ hg, hz, hff⟩
        hff.isPrimitive.ne_present)
  | sumNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | product hl hva hg ho =>
    rename_i l body ts os v
    rcases strict_sub' (P := fun vs => (vs = [] ∧ s = ⟨c.subject Φ, .listNotEmpty⟩) ∨
        ∃ v vs' r, vs = v :: vs' ∧ FoldFails c.δ .mul v vs' r ∧ s = ⟨c.subject Φ, r⟩) ho hs
      (fun vs o' h1 h2 => productOut_fails h1 h2) with h1 | ⟨vs, hv, ⟨hnil, hse⟩ | ⟨v, vs', r, hvs, hff, hse⟩⟩
    · exact Or.inl ((hg.reads_of h1).mono fun y hy => List.mem_cons_of_mem _ hy)
    · rw [hse]
      exact Or.inr (Fresh.mk rfl (Or.inr rfl) ⟨_, ts, vs, rfl, hl, hva, hv ▸ hg, Or.inl ⟨hnil, rfl⟩⟩
        (by simp))
    · rw [hse]
      exact Or.inr (Fresh.mk rfl (Or.inl hff.isPrimitive)
        ⟨_, ts, vs, rfl, hl, hva, hv ▸ hg, Or.inr ⟨v, vs', hvs, hff⟩⟩ hff.isPrimitive.ne_present)
  | productNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | top hg ho =>
    rename_i l n os
    rcases strict_sub' (P := fun vs => ∃ l ts q, vs = [l, .num q] ∧ l.asList? = some ts ∧ ¬ (∃ k : ℕ, (k : ℚ) = q) ∧
        s = ⟨c.subject Φ, .countWhole (.num q)⟩) ho hs
      (fun vs o' h1 h2 => topOut_fails h1 h2) with h1 | ⟨vs, hv, l, ts, q, hvs, hts, hq, hse⟩
    · exact Or.inl (hg.reads_of h1)
    · subst hvs
      rw [hse]
      simp only [List.map_cons, List.map_nil] at hv
      subst hv
      obtain ⟨h1, h2⟩ := hg.cons_inv
      obtain ⟨h3, _⟩ := h2.cons_inv
      exact Or.inr (Fresh.mk rfl ⟨_, rfl⟩ ⟨_, ts, q, rfl, h1, hts ▸ rfl, h3, hq, rfl⟩ (by simp))
  | first hl hva hfd => exact Or.inl (Memo.Reads.cons.mpr (Or.inr (hfd.reads_of hs)))
  | firstEmpty hl hva =>
    rw [raise_sources hs]
    exact Or.inr (Fresh.mk rfl rfl ⟨_, rfl, hl, hva, rfl⟩ (by simp))
  | firstNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | last hl hva ht hfd => exact Or.inl (Memo.Reads.cons.mpr (Or.inr (hfd.reads_of hs)))
  | lastEmpty hl hva =>
    rw [raise_sources hs]
    exact Or.inr (Fresh.mk rfl rfl ⟨_, rfl, hl, hva, rfl⟩ (by simp))
  | lastNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | unique hl hva hk ho =>
    rename_i l ts rs' os v
    rcases strict_sub' (P := fun vs => s.subject = c.subject Φ ∧ KeyedFails c false vs s.requirement) ho hs
      (fun vs o' h1 h2 => keyedOut_fails h1 h2) with h1 | ⟨vs, hv, hsub, hkf⟩
    · exact Or.inl ((hk.reads_of h1).mono fun y hy => List.mem_cons_of_mem _ hy)
    · refine Or.inr (Fresh.mk hsub ?_ ⟨_, ts, rs', vs, rfl, hl, hva, hv ▸ hk, hkf⟩ ?_)
      · obtain ⟨rows, _, ⟨v, hv', _⟩ | ⟨hf, _⟩⟩ := hkf
        · exact ⟨v, hv'⟩
        · exact absurd hf (by simp)
      · obtain ⟨rows, _, ⟨v, hv', _⟩ | ⟨hf, _⟩⟩ := hkf
        · rw [hv']; simp
        · exact absurd hf (by simp)
  | uniqueNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | index hl hva hk ho =>
    rename_i l ts rs' os v
    rcases strict_sub' (P := fun vs => s.subject = c.subject Φ ∧ KeyedFails c true vs s.requirement) ho hs
      (fun vs o' h1 h2 => keyedOut_fails h1 h2) with h1 | ⟨vs, hv, hsub, hkf⟩
    · exact Or.inl ((hk.reads_of h1).mono fun y hy => List.mem_cons_of_mem _ hy)
    · refine Or.inr (Fresh.mk hsub ?_ ⟨_, ts, rs', vs, rfl, hl, hva, hv ▸ hk, hkf⟩ ?_)
      · obtain ⟨rows, _, ⟨v, hv', _⟩ | ⟨_, k, k', hv', _⟩⟩ := hkf
        · exact Or.inl ⟨v, hv'⟩
        · exact Or.inr ⟨k, k', hv'⟩
      · obtain ⟨rows, _, ⟨v, hv', _⟩ | ⟨_, k, k', hv', _⟩⟩ := hkf
        · rw [hv']; simp
        · rw [hv']; simp
  | indexNone hl hn => exact Or.inl (Memo.Reads.at hl hs (by simp))
  | lookup hg ho =>
    rename_i t ks os
    rcases strict_sub' (P := fun vs => ∃ rows vs' sc, vs = .keyed rows :: vs' ∧
        vs'.mapM scOf = some sc ∧
        ¬ (∃ r0 key, (r0, key) ∈ rows ∧ List.Forall₂ partMatches key sc) ∧
        s = ⟨c.subject Φ, .match_ vs'⟩) ho hs
      (fun vs o' h1 h2 => lookupOut_fails h1 h2) with h1 | ⟨vs, hv, rows, vs', sc, hvs, hsc, hn, hse⟩
    · exact Or.inl (hg.reads_of h1)
    · subst hvs
      rw [hse]
      exact Or.inr (Fresh.mk rfl ⟨vs', rfl⟩ ⟨rows, vs', sc, rfl, by rw [hv] at hg; exact hg, hsc, hn, rfl⟩ (by simp))

/-! ## The places a rule reads have an outcome

The memo of the earlier entries of an answer holds an outcome for every place that the rule of an
entry reads (7.1). -/

/-- Every place in the list has an outcome in the memo. -/
def Memo.Defd (M : Memo) (rs : List Place) : Prop := ∀ r ∈ rs, ∃ x, M r = some x

theorem Memo.Defd.nil {M : Memo} : M.Defd [] := by
  intro r hr; simp at hr

theorem Memo.Defd.cons {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : M π = some o)
    (hr : M.Defd rs) : M.Defd (π :: rs) := by
  intro r hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨o, h⟩
  · exact hr r hm

theorem Memo.Defd.single {M : Memo} {π : Place} {o : Outcome} (h : M π = some o) :
    M.Defd [π] := Memo.Defd.cons h Memo.Defd.nil

theorem Memo.Defd.append {M : Memo} {a b : List Place} (ha : M.Defd a) (hb : M.Defd b) :
    M.Defd (a ++ b) := by
  intro r hm
  rcases List.mem_append.mp hm with h | h
  · exact ha r h
  · exact hb r h

theorem Forces.defd {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) : M.Defd rs := by
  cases h with
  | ready => exact Memo.Defd.nil
  | pending hm => exact Memo.Defd.single hm

theorem Gets.defd {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    M.Defd ps := by
  induction h with
  | nil => exact Memo.Defd.nil
  | cons hm _ ih => exact Memo.Defd.cons hm ih

theorem GetJunction.defd {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : M.Defd rs := by
  induction h with
  | nil => exact Memo.Defd.nil
  | hit hm hd => exact Memo.Defd.single hm
  | next hm hd hr ih => exact Memo.Defd.cons hm ih

theorem Chooses.defd {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) : M.Defd rs := by
  induction h with
  | default hm => exact Memo.Defd.single hm
  | isTrue hc hb => exact Memo.Defd.cons hc (Memo.Defd.single hb)
  | isFalse hc hr ih => exact Memo.Defd.cons hc ih
  | other hc hn => exact Memo.Defd.single hc

theorem Finds.defd {c : Ctx} {op : Expr} {M : Memo} {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk}
    {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o) : M.Defd rs := by
  induction h with
  | nil => exact Memo.Defd.nil
  | isTrue hc hf => exact Memo.Defd.cons hc hf.defd
  | isFalse hc hr ih => exact Memo.Defd.cons hc ih
  | other hc hn => exact Memo.Defd.single hc

theorem Keys.defd {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : M.Defd rs := by
  induction h with
  | nil => exact Memo.Defd.nil
  | cons hf hp hk hr ih => exact (hf.defd.append hk.defd).append ih
  | none hf hn hr ih => exact hf.defd.append ih

theorem InstanceAt.defd {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : M.Defd rs := by
  induction h with
  | root hq => exact Memo.Defd.nil
  | app hi he hm hp hq ih => exact ih.append (Memo.Defd.single hm)
  | row hi hD hmm hm ht hf hp hq ih => exact (ih.append (Memo.Defd.single hm)).append hf.defd

theorem PathRead.defd {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : M.Defd rs := by
  cases h with
  | inst hi _ => exact hi.defd
  | missing hi _ _ _ _ _ _ _ hM => exact hi.defd.append (Memo.Defd.single hM)

theorem PathsRead.defd {c : Ctx} {M : Memo} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsRead c M ks os rs) : M.Defd rs := by
  induction h with
  | nil => exact Memo.Defd.nil
  | cons hp _ ih => exact hp.defd.append ih

theorem PathsReadW.defd {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c M w ks os rs) : M.Defd rs := by
  induction h with
  | nil => exact Memo.Defd.nil
  | read hok hp _ ih => exact hp.defd.append ih
  | wrong hw _ ih => exact ih

theorem InstancesAt.defd {c : Ctx} {M : Memo} {ks : List Key} {js : List Instance}
    {rs : List Place} (h : InstancesAt c M ks js rs) : M.Defd rs := by
  induction h with
  | nil => exact Memo.Defd.nil
  | cons hi _ ih => exact hi.defd.append ih

mutual

theorem ReadsSup.defd {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) : M.Defd rs := by
  cases h with
  | wrong hn => exact Memo.Defd.nil
  | bool => exact Memo.Defd.nil
  | num hf' => exact Memo.Defd.nil
  | text hs => exact Memo.Defd.nil
  | amount hs hj hg ho => exact hj.defd.append hg.defd
  | ratio hs ho => exact Memo.Defd.nil
  | range hs ha hb ho => exact (ReadsSup.defd ha).append (ReadsSup.defd hb)
  | list hs hi ho => exact ReadsItems.defd hi
  | rowsInst hS => exact Memo.Defd.nil
  | rowsRow => exact Memo.Defd.nil

theorem ReadsItems.defd {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) : M.Defd rs := by
  cases h with
  | nil => exact Memo.Defd.nil
  | cons hx hrest => exact (ReadsSup.defd hx).append (ReadsItems.defd hrest)

end

theorem Step.defd {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) : M.Defd rs := by
  cases h with
  | boolean => exact Memo.Defd.nil
  | number => exact Memo.Defd.nil
  | text => exact Memo.Defd.nil
  | self => exact Memo.Defd.nil
  | apply => exact Memo.Defd.nil
  | list => exact Memo.Defd.nil
  | member hD hm hh => exact Memo.Defd.single hh
  | binder ht hf' => exact hf'.defd
  | project he hD hm hh => exact Memo.Defd.cons he (Memo.Defd.single hh)
  | projectNone he hn => exact Memo.Defd.single he
  | givenBound hb hf' => exact hf'.defd
  | givenSupplied hb hD hm hq hrs => exact hrs.defd
  | givenFallback hb hq hh => exact Memo.Defd.single hh
  | givenPresent hb hq => exact Memo.Defd.nil
  | unit hg hsz ho => exact hg.defd.append hsz.defd
  | sizeOf hΦ hD he hh ho => exact Memo.Defd.single hh
  | prim hg ho => exact hg.defd
  | range hg ho => exact hg.defd
  | lower hg ho => exact hg.defd
  | upper hg ho => exact hg.defd
  | within hg ho => exact hg.defd
  | and hg ho => exact hg.defd
  | or hg ho => exact hg.defd
  | choose hc => exact hc.defd
  | violate hg ho => exact hg.defd
  | append hg ho => exact hg.defd
  | map hl _ => exact Memo.Defd.single hl
  | mapNone hl hn => exact Memo.Defd.single hl
  | filter hl _ hg ho => exact Memo.Defd.cons hl hg.defd
  | filterNone hl hn => exact Memo.Defd.single hl
  | sort hl _ hg ho => exact Memo.Defd.cons hl hg.defd
  | sortNone hl hn => exact Memo.Defd.single hl
  | find hl _ hfd => exact Memo.Defd.cons hl hfd.defd
  | findNone hl hn => exact Memo.Defd.single hl
  | any hl _ hg ho => exact Memo.Defd.cons hl hg.defd
  | anyNone hl hn => exact Memo.Defd.single hl
  | all hl _ hg ho => exact Memo.Defd.cons hl hg.defd
  | allNone hl hn => exact Memo.Defd.single hl
  | sum hl _ hg ho => exact Memo.Defd.cons hl hg.defd
  | sumNone hl hn => exact Memo.Defd.single hl
  | product hl _ hg ho => exact Memo.Defd.cons hl hg.defd
  | productNone hl hn => exact Memo.Defd.single hl
  | top hg ho => exact hg.defd
  | first hl _ hfd => exact Memo.Defd.cons hl hfd.defd
  | firstEmpty hl _ => exact Memo.Defd.single hl
  | firstNone hl hn => exact Memo.Defd.single hl
  | last hl _ ht hfd => exact Memo.Defd.cons hl hfd.defd
  | lastEmpty hl _ => exact Memo.Defd.single hl
  | lastNone hl hn => exact Memo.Defd.single hl
  | unique hl _ hk ho => exact Memo.Defd.cons hl hk.defd
  | uniqueNone hl hn => exact Memo.Defd.single hl
  | index hl _ hk ho => exact Memo.Defd.cons hl hk.defd
  | indexNone hl hn => exact Memo.Defd.single hl
  | lookup hg ho => exact hg.defd

end Lemma.Ir
