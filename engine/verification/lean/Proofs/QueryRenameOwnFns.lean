module
public import Proofs.QueryRenameOwn
public import Proofs.BoundCoverVal4

/-! The outcomes that the operations of a rule give from values of a region are of the region: every
instance in them is one of the values read, every thunk an element of a list read, and a keyed table
that `keyedOut` makes has distinct rows. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

variable (K : Key → Prop)

theorem oV_asList {v : Value} (h : oV K v) {ts : List Thunk} (hv : v.asList? = some ts) :
    ∀ t ∈ ts, oT K t := by
  cases v with
  | list ts' => simp [Value.asList?] at hv; subst hv; simpa using h
  | keyed rows =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    simpa using ((oV_keyed K rows).1 h).1 r hr |>.1
  | _ => simp [Value.asList?] at hv

theorem oO_strict' {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hos : ∀ x ∈ os, oO K x) (h : strict os f = some o)
    (hf : ∀ vs, (∀ v ∈ vs, oV K v) → ∀ o', f vs = some o' → oO K o') : oO K o :=
  oO_strict K h fun vs o' hvs ho' =>
    hf vs (fun v hv => (oO_val K).1 (hos (.val v) (value_mem hvs hv))) o' ho'

theorem oO_primOut {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : oO K o := by
  unfold primOut at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v => exact (oO_val K).2 (rigid_oV K (apply_flat hr))
  | error cause => exact oO_raise K _ _ _

theorem oO_rangeOut {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, oV K v)
    (h : rangeOut vs = some o) : oO K o := by
  unfold rangeOut at h
  split at h
  · rename_i a b
    simp only [Option.some.injEq] at h
    subst h
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    rw [oO_val]
    unfold orderedRange
    split
    · exact (oV_range K _ _).2 ⟨hb, ha⟩
    · exact (oV_range K _ _).2 ⟨ha, hb⟩
  · simp at h

theorem oO_endOut {u : Bool} {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, oV K v)
    (h : endOut u vs = some o) : oO K o := by
  unfold endOut at h
  split at h
  · rename_i lo hi
    simp only [Option.some.injEq] at h
    subst h
    have := (oV_range K _ _).1 (hv (.range lo hi) (by simp))
    rw [oO_val]
    split
    · exact this.2
    · exact this.1
  · simp at h

theorem oO_memberOut {vs : List Value} {o : Outcome} (h : memberOut vs = some o) : oO K o := by
  unfold memberOut at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp [oO_val, oV]
    · simp at h
  · simp at h

theorem oO_appendOut {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, oV K v)
    (h : appendOut vs = some o) : oO K o := by
  unfold appendOut at h
  split at h
  · rename_i a b
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    rw [oO_val, oV_list]
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact oV_asList K (hv a (by simp)) hx t ht
    · exact oV_asList K (hv b (by simp)) hy t ht
  · simp at h

theorem oO_foldOut {c : Ctx} {Φ : Frame} {op : Op} : ∀ (vs : List Value) (acc : Value) {o : Outcome},
    oV K acc → foldOut c Φ op acc vs = some o → oO K o
  | [], acc, o, ha, h => by
    simp only [foldOut, Option.some.injEq] at h; subst h; exact (oO_val K).2 ha
  | v :: vs, acc, o, ha, h => by
    simp only [foldOut] at h
    split at h
    · rename_i r hr
      exact oO_foldOut vs r (rigid_oV K (apply_flat hr)) h
    · simp only [Option.some.injEq] at h; subst h; exact oO_raise K _ _ _
    · simp at h

theorem oO_sumOut {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : oO K o := by
  unfold sumOut at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  exact oO_foldOut K vs z (rigid_oV K (zeroOf_rigid hz)) h

theorem oO_productOut {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, oV K v) (h : productOut c Φ vs = some o) : oO K o := by
  cases vs with
  | nil => simp only [productOut, Option.some.injEq] at h; subst h; exact oO_raise K _ _ _
  | cons v vs => exact oO_foldOut K vs v (hv v List.mem_cons_self) h

theorem oO_topOut {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, oV K v) (h : topOut c Φ vs = some o) : oO K o := by
  unfold topOut at h
  split at h
  · rename_i l q
    obtain ⟨ts, hts, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · subst h
      rw [oO_val, oV_list]
      exact fun t ht => oV_asList K (hv l (by simp)) hts t (List.mem_of_mem_take ht)
    · subst h; exact oO_raise K _ _ _
  · simp at h

theorem oO_keyedOut {c : Ctx} {Φ : Frame} {index : Bool} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, oV K v) (h : keyedOut c Φ index vs = some o) : oO K o := by
  unfold keyedOut at h
  obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact oO_raiseAll K h
  · split at h
    · rename_i hd
      simp only [Option.some.injEq] at h
      subst h
      split
      · rw [oO_val, oV_keyed]
        refine ⟨fun r hr => ⟨?_, fun x hx => hv _ (BoundProof.parseRows_key _ _ hrows r hr x hx)⟩, hd⟩
        simpa using hv _ (BoundProof.parseRows_inst _ _ hrows r hr)
      · simp [oO_val, oV]
    · simp only [Option.some.injEq] at h; subst h; simp [oO_val, oV]

theorem oO_lookupOut {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, oV K v) (h : lookupOut c Φ vs = some o) : oO K o := by
  unfold lookupOut at h
  split at h
  · rename_i rows vs'
    obtain ⟨ks, hks, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · rename_i hex
      subst h
      obtain ⟨key, hk, -⟩ := hex.choose_spec
      have := ((oV_keyed K rows).1 (hv (.keyed rows) (by simp))).1 _ hk
      exact (oO_val K).2 ((oV_inst K _).2 this.1)
    · subst h; exact oO_raise K _ _ _
  · simp at h

theorem oO_sizeOut {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) : oO K o := by
  cases oe with
  | violation S hS => simp only [sizeOut, Option.some.injEq] at h; subst h; exact oO_violation K _ _
  | val v =>
    simp only [sizeOut] at h
    split at h
    · rename_i q hq
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact oO_raise K _ _ _
      · simp only [Option.some.injEq] at h; subst h
        rw [oO_val]
        cases v <;> simp [numOf] at hq <;> simp [oV]
    · simp at h

theorem oO_unitOut {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : oO K o := by
  unfold unitOut at h
  obtain ⟨qs, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp [oO_val, oV]
    · simp only [Option.some.injEq] at h; subst h; exact oO_raise K _ _ _
  · simp at h

end Ren

end Lemma.Ir
