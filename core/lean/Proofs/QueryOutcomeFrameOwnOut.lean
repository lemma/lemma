module
public import Proofs.QueryOutcomeFrameOwn

/-! Part OE of goal 5, run 27, step (1): **what the functions of the rules give** for the check with
owners (`QueryOutcomeFrameOwn`): the outcome functions, the keys of a keyed operation and the reads of a
supplied value keep the check. Split from `QueryOutcomeFrameOwn` for size. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FrameOwn

open ListKeysProof

variable {C : Check}

/-! ## What the functions of the rules give -/

theorem strict_sit {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hos : ∀ x ∈ os, HoldO C x)
    (hf : ∀ vs, (∀ v ∈ vs, HoldV C v) → f vs = some o → HoldO C o) : HoldO C o := by
  rcases strict_cases h with ⟨S, h', rfl⟩ | ⟨vs, hm, hfv⟩
  · trivial
  · exact hf vs (fun v hv => hos _ ((mapM_value hm).2 v hv)) hfv

/-- A strict outcome whose function gives only outcomes that satisfy `C` satisfies `C`, whatever the
outcomes it reads. -/
theorem strict_triv {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hf : ∀ vs, f vs = some o → HoldO C o) : HoldO C o := by
  rcases strict_cases h with ⟨S, h', rfl⟩ | ⟨vs, _, hfv⟩
  · trivial
  · exact hf vs hfv

theorem needed_sit {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    HoldO C o := HoldO.of_violationOf h

theorem junction_sit {b : Bool} {os : List Outcome} {o : Outcome}
    (h : junction b os = some o) : HoldO C o := by
  unfold junction at h
  split_ifs at h with h1 h2
  · cases h; exact HoldV.bool _
  · cases h; exact HoldV.bool _
  · exact HoldO.of_violationOf h

theorem primOut_sit {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : HoldO C o := by
  unfold primOut at h
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v =>
    subst hro
    exact HoldV.of_flat v (primitiveFlat_flat _ _ _ _ hr)
  | error cause =>
    subst hro
    exact HoldO.raise _ _ _

theorem rangeOut_sit {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, HoldV C v)
    (h : rangeOut vs = some o) : HoldO C o := by
  match vs, h with
  | [a, b], h =>
    simp only [rangeOut, Option.some.injEq] at h
    subst h
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    show HoldV C _
    unfold orderedRange
    split
    · exact HoldV.range hb ha
    · exact HoldV.range ha hb

theorem endOut_sit {u : Bool} {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, HoldV C v)
    (h : endOut u vs = some o) : HoldO C o := by
  match vs, h with
  | [.range lo hi], h =>
    simp only [endOut, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := (hs (.range lo hi) (by simp)).range_inv
    show HoldV C _
    cases u
    · exact h1
    · exact h2

theorem memberOut_sit {vs : List Value} {o : Outcome} (h : memberOut vs = some o) : HoldO C o := by
  unfold memberOut at h
  split at h
  · split at h
    · cases h; exact HoldV.bool _
    · simp at h
  · simp at h

theorem appendOut_sit {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, HoldV C v)
    (h : appendOut vs = some o) : HoldO C o := by
  match vs, h with
  | [a, b], h =>
    simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have ha := (hs a (by simp)).asList_inv hx
    have hb := (hs b (by simp)).asList_inv hy
    refine HoldV.list ?_
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ha t ht
    · exact hb t ht

theorem topOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : topOut c Φ vs = some o) : HoldO C o := by
  match vs, h with
  | [l, .num q], h =>
    simp only [topOut, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, h⟩ := h
    split_ifs at h
    · cases h
      have := (hs l (by simp)).asList_inv hts
      exact HoldV.list (fun t ht => this t (List.mem_of_mem_take ht))
    · cases h
      exact HoldO.raise _ _ _

theorem foldOut_sit {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} :
    ∀ {acc : Value} {o : Outcome}, HoldV C acc → foldOut c Φ op acc vs = some o → HoldO C o := by
  induction vs with
  | nil => intro acc o hacc h; simp only [foldOut, Option.some.injEq] at h; subst h; exact hacc
  | cons v vs ih =>
    intro acc o hacc h
    unfold foldOut at h
    cases hap : op.apply c.δ [acc, v] with
    | none => rw [hap] at h; simp at h
    | some r =>
      rw [hap] at h
      cases r with
      | ok r' => exact ih (HoldV.of_flat r' (primitiveFlat_flat _ _ _ _ hap)) h
      | error cause => simp only [Option.some.injEq] at h; subst h; exact HoldO.raise _ _ _

theorem sumOut_sit {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : HoldO C o := by
  unfold sumOut at h
  obtain ⟨z, hz, hf⟩ := Option.bind_eq_some_iff.mp h
  refine foldOut_sit ?_ hf
  unfold zeroOf at hz
  split at hz
  all_goals first
    | (cases hz; first | exact HoldV.num _ | exact HoldV.amt _ _)
    | simp at hz

theorem productOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : productOut c Φ vs = some o) : HoldO C o := by
  match vs, h with
  | [], h => simp only [productOut, Option.some.injEq] at h; subst h; exact HoldO.raise _ _ _
  | v :: vs, h => exact foldOut_sit (hs v (by simp)) h

theorem unitOut_sit {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : HoldO C o := by
  unfold unitOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : unitProduct 1 (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact HoldO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact HoldV.amt _ _

theorem suppliedOut_sit {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n exps dim vs = some o) : HoldO C o := by
  unfold suppliedOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : suppliedProduct n (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact HoldO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact HoldV.amt _ _

theorem ratioOut_sit {c : Ctx} {Φ : Frame} {n : ℚ} {u : RatioUnit} {o : Outcome}
    (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
      | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) : HoldO C o := by
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
  have h := primOut_sit (C := C) hr
  subst hro
  cases r with
  | val v => cases v <;> first | exact HoldV.amt _ _ | exact h
  | violation _ _ => exact h
theorem HoldV.keyed_inv {rows : List (Instance × List Value)} (h : HoldV C (.keyed rows)) :
    (∀ r ∈ rows, HoldI C r.1) ∧ ∀ r ∈ rows, ∀ p ∈ r.2, HoldV C p := by
  cases h with | keyed h1 h2 => exact ⟨h1, h2⟩

theorem parseRows_sit {P : Program} (fuel : Nat) :
    ∀ (vs : List Value) (rows : List (Instance × List Value)), (∀ v ∈ vs, HoldV C v) →
    P.parseRows fuel vs = some rows → ∀ r ∈ rows, HoldI C r.1 ∧ ∀ p ∈ r.2, HoldV C p := by
  induction fuel with
  | zero =>
    intro vs rows hs h r hr
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs => simp [Program.parseRows] at h
  | succ fuel ih =>
    intro vs rows hs h r hr
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs =>
      cases v with
      | inst j =>
        simp only [Program.parseRows] at h
        obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
        by_cases hlt : vs.length < n
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨(hs _ (by simp)).inst_inv, fun p hp =>
              hs p (List.mem_cons_of_mem _ (List.mem_of_mem_take hp))⟩
          · exact ih _ rest (fun v hv => hs v (List.mem_cons_of_mem _ (List.mem_of_mem_drop hv)))
              hrest r hr
      | _ => simp [Program.parseRows] at h

theorem keyedOut_sit {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : keyedOut c Φ idx vs = some o) : HoldO C o := by
  unfold keyedOut at h
  obtain ⟨rows, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ idx = true ∧ ¬ Distinct rows
  · simp only [h1, ↓reduceIte] at hr
    exact HoldO.of_violationOf hr
  · simp only [h1, ↓reduceIte] at hr
    by_cases h3 : Distinct rows
    · simp only [h3, ↓reduceIte] at hr
      cases idx with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact HoldV.bool _
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at hr
        subst hr
        have hc := parseRows_sit _ vs rows hs hp
        exact HoldV.keyed (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2)
    · simp only [h3, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      exact HoldV.bool _

theorem lookupOut_sit {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, HoldV C v) (h : lookupOut c Φ vs = some o) : HoldO C o := by
  match vs, h with
  | .keyed rows :: vs, h =>
    simp only [lookupOut] at h
    obtain ⟨ks', hks, hif⟩ := Option.map_eq_some_iff.mp h
    split at hif
    · rename_i hex
      subst hif
      obtain ⟨key, hmem, hfa⟩ := hex.choose_spec
      exact HoldV.inst ((hs _ (by simp)).keyed_inv.1 _ hmem)
    · subst hif
      exact HoldO.raise _ _ _

theorem keyPlaces_sit {P : Program} {j : Instance} {ps : List Place} (hj : HoldI C j)
    (hown : ∀ D, P.definitions[j.definition]? = some D → ∀ l ∈ D.key, C.own j (some l))
    (h : keyPlaces P j = some ps) : ∀ p ∈ ps, HoldF C p.frame := by
  intro p hp
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, hr⟩ := FRFoldKeyed.mapM_mem hm p hp
  obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.mp hr
  exact hj.frame (hown D hD l hl)

theorem keys_sit {c : Ctx} {M : Memo} (hM : SoundHold C M) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os)
    (hown : ∀ t ∈ ts, ∀ rt j, Forces M t rt (.val (.inst j)) → HoldI C j →
      ∀ D, c.prog.definitions[j.definition]? = some D → ∀ l ∈ D.key, C.own j (some l)) :
    (∀ t ∈ ts, HoldT C t) → (∀ r ∈ rs, HoldF C r.frame) ∧ ∀ o ∈ os, HoldO C o := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro hts
    obtain ⟨h1, h2⟩ := forces_sit hM hf (hts t (by simp))
    have hj := h1.inst_inv
    have hpc := keyPlaces_sit hj (hown t (by simp) rt j hf hj) hp
    have hoks := gets_sit hM hk hpc
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hown t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact h2 r hr'
        · exact hpc r hr'
      · exact ih1 r hr'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · rcases List.mem_append.mp hx with hx | hx
        · exact hoks x hx
        · exact ih2 x hx
  | @none t rest o rt rr os hf hn hr ih =>
    intro hts
    obtain ⟨h1, h2⟩ := forces_sit hM hf (hts t (by simp))
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hown t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact h2 r hr'
      · exact ih1 r hr'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact ih2 x hx

mutual

/-- **The outcome of a supplied value satisfies `C`** (the paths and sizes it reads for an amount are not
followed: an amount or a violation satisfies every check). -/
theorem readsSup_sit {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (hrow : ∀ dd, (T = .list (.inst {dd}) ∨ T = .list (.row dd)) → ∀ n, rv = .rows n →
      ∀ j < n, C.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) []))
    (h : ReadsSup c M Φ i l Tm T rv rs o) : HoldO C o := by
  cases h with
  | wrong _ => exact HoldO.raise _ _ _
  | bool => exact HoldV.bool _
  | num _ => exact HoldV.num _
  | text _ => exact HoldV.text _
  | amount hs hj hg ho => exact strict_triv ho (fun vs hf => suppliedOut_sit hf)
  | ratio hs ho => exact ratioOut_sit ho
  | range hs ha hb ho =>
    have ha1 := readsSup_sit (fun dd h => by rcases h with h | h <;> cases h) ha
    have hb1 := readsSup_sit (fun dd h => by rcases h with h | h <;> cases h) hb
    refine strict_sit ho ?_ (fun vs hvs hf => rangeOut_sit hvs hf)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha1
    · rw [List.mem_singleton] at hx
      subst hx
      exact hb1
  | list hs hr ho =>
    have h1 := readsItems_sit hr
    refine strict_sit ho h1 ?_
    intro vs hvs hf
    simp only [Option.some.injEq] at hf
    subst hf
    refine HoldV.list ?_
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact HoldT.ready (hvs v hv)
  | rowsInst hS =>
    subst hS
    refine HoldV.list ?_
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (hrow _ (Or.inl rfl) _ rfl j (List.mem_range.mp hj))
      (by simp)))
  | rowsRow =>
    refine HoldV.list ?_
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (hrow _ (Or.inr rfl) _ rfl j (List.mem_range.mp hj))
      (by simp)))

theorem readsItems_sit {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) : ∀ o ∈ os, HoldO C o := by
  cases h with
  | nil => simp
  | cons hx hr =>
    have h1 := readsSup_sit (fun dd h => by rcases h with h | h <;> cases h) hx
    have ih1 := readsItems_sit hr
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact h1
    · exact ih1 x hx'

end

end FrameOwn

end Lemma.Ir
