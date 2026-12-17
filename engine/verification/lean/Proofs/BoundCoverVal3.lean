module
public import Proofs.BoundCoverVal2

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {cov : Place → Prop} {mad : Instance → Prop}

theorem mapM_value_mem : ∀ {os : List Outcome} {vs : List Value},
    os.mapM Outcome.value? = some vs → ∀ v ∈ vs, Outcome.val v ∈ os
  | [], vs, h, v, hv => by
    simp [List.mapM_nil] at h
    subst h
    simp at hv
  | x :: xs, vs, h, v, hv => by
    cases x with
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h
    | val w =>
      simp only [List.mapM_cons, Outcome.value?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ws, hws, rfl⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mapM_value_mem hws v hv)

theorem strict_oc {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hos : ∀ x ∈ os, OC cov mad x) (h : strict os f = some o)
    (hf : ∀ vs, (∀ v ∈ vs, VC cov mad v) → ∀ o', f vs = some o' → OC cov mad o') :
    OC cov mad o := by
  unfold strict at h
  split at h
  · obtain ⟨vs, hvs, hf'⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs (fun v hv => hos _ (mapM_value_mem hvs v hv)) o hf'
  · unfold Outcome.combined at h
    exact OC.violationOf h

theorem junction_oc {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    OC cov mad o := by
  unfold junction at h
  split at h
  · cases h; exact VC.bool _
  · split at h
    · cases h; exact VC.bool _
    · unfold Outcome.combined at h
      exact OC.violationOf h

theorem primOut_oc {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : OC cov mad o := by
  unfold primOut at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v => exact VC.of_plain (apply_plain hr)
  | error cause => exact OC.raise _ _ _

theorem rangeOut_oc {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, VC cov mad v)
    (h : rangeOut vs = some o) : OC cov mad o := by
  unfold rangeOut at h
  split at h
  · rename_i a b
    simp only [Option.some.injEq] at h
    subst h
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    unfold orderedRange
    split
    · exact VC.range hb ha
    · exact VC.range ha hb
  · simp at h

theorem endOut_oc {u : Bool} {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, VC cov mad v)
    (h : endOut u vs = some o) : OC cov mad o := by
  unfold endOut at h
  split at h
  · rename_i lo hi
    simp only [Option.some.injEq] at h
    subst h
    have := hv (.range lo hi) (by simp)
    cases this with
    | range h1 h2 => split <;> assumption
  · simp at h

theorem memberOut_oc {vs : List Value} {o : Outcome} (h : memberOut vs = some o) :
    OC cov mad o := by
  unfold memberOut at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact VC.bool _
    · simp at h
  · simp at h

theorem appendOut_oc {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, VC cov mad v)
    (h : appendOut vs = some o) : OC cov mad o := by
  unfold appendOut at h
  split at h
  · rename_i a b
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    refine VC.list fun t ht => ?_
    rcases List.mem_append.mp ht with ht | ht
    · exact (hv a (by simp)).asList hx t ht
    · exact (hv b (by simp)).asList hy t ht
  · simp at h

theorem keep_sub {ts : List Thunk} {vs : List Value} : ∀ t ∈ keep ts vs, t ∈ ts := by
  intro t ht
  unfold keep at ht
  obtain ⟨p, hp, hpt⟩ := List.mem_filterMap.mp ht
  split at hpt
  · simp only [Option.some.injEq] at hpt
    subst hpt
    exact (List.of_mem_zip hp).1
  · simp at hpt

theorem insertStable_mem {d : Bool} {x : Value × Thunk} :
    ∀ {l : List (Value × Thunk)} {y : Value × Thunk}, y ∈ insertStable d x l → y = x ∨ y ∈ l
  | [], y, h => by simp [insertStable] at h; exact Or.inl h
  | z :: zs, y, h => by
    unfold insertStable at h
    split_ifs at h <;>
    · rcases List.mem_cons.mp h with rfl | h
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr List.mem_cons_self
        | (rcases insertStable_mem h with rfl | h
           · exact Or.inl rfl
           · exact Or.inr (List.mem_cons_of_mem _ h))
        | exact Or.inr h

theorem foldl_insert_mem {d : Bool} : ∀ (xs : List (Value × Thunk)) (acc : List (Value × Thunk))
    (y : Value × Thunk), y ∈ xs.foldl (fun a x => insertStable d x a) acc → y ∈ acc ∨ y ∈ xs
  | [], acc, y, h => Or.inl h
  | x :: xs, acc, y, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_insert_mem xs _ y h with h | h
    · rcases insertStable_mem h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem sortThunks_sub {d : Bool} {ts : List Thunk} {ks : List Value} :
    ∀ t ∈ sortThunks d ts ks, t ∈ ts := by
  intro t ht
  unfold sortThunks at ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  rcases foldl_insert_mem _ _ y hy with h | h
  · simp at h
  · exact (List.of_mem_zip h).2

theorem foldOut_oc {c : Ctx} {Φ : Frame} {op : Op} : ∀ (vs : List Value) (acc : Value) {o : Outcome},
    VC cov mad acc → (∀ v ∈ vs, VC cov mad v) → foldOut c Φ op acc vs = some o → OC cov mad o
  | [], acc, o, ha, _, h => by
    simp only [foldOut, Option.some.injEq] at h; subst h; exact ha
  | v :: vs, acc, o, ha, hv, h => by
    simp only [foldOut] at h
    split at h
    · rename_i r hr
      exact foldOut_oc vs r (VC.of_plain (apply_plain hr))
        (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) h
    · rename_i cause hc
      simp only [Option.some.injEq] at h; subst h; exact OC.raise _ _ _
    · simp at h

theorem sumOut_oc {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, VC cov mad v) (h : sumOut c Φ ty vs = some o) : OC cov mad o := by
  unfold sumOut at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  refine foldOut_oc vs z ?_ hv h
  unfold zeroOf at hz
  split at hz <;> first | (simp only [Option.some.injEq] at hz; subst hz; constructor) | simp at hz

theorem productOut_oc {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, VC cov mad v) (h : productOut c Φ vs = some o) : OC cov mad o := by
  cases vs with
  | nil => simp only [productOut, Option.some.injEq] at h; subst h; exact OC.raise _ _ _
  | cons v vs =>
    exact foldOut_oc vs v (hv v List.mem_cons_self) (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h

theorem topOut_oc {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, VC cov mad v) (h : topOut c Φ vs = some o) : OC cov mad o := by
  unfold topOut at h
  split at h
  · rename_i l q
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hts, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · subst h
      exact VC.list fun t ht => (hv l (by simp)).asList hts t (List.mem_of_mem_take ht)
    · subst h; exact OC.raise _ _ _
  · simp at h

theorem parseRows_inst {P : Program} : ∀ (fuel : Nat) (vs : List Value)
    {rows : List (Instance × List Value)}, P.parseRows fuel vs = some rows →
    ∀ r ∈ rows, Value.inst r.1 ∈ vs
  | 0, vs, rows, h, r, hr => by
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs => simp [Program.parseRows] at h
  | fuel + 1, vs, rows, h, r, hr => by
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs =>
      cases v <;> simp only [Program.parseRows] at h <;> try simp at h
      rename_i j
      obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.mp h
      have hn' : ¬ vs.length < n := fun hlt => by simp [hlt] at hn
      simp only [hn', ↓reduceIte] at hn
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hn
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop
            (by simpa using parseRows_inst fuel _ hrest r hr))

end BoundProof

end Lemma.Ir
