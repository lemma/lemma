module
public import Proofs.QueryOutcomeFrameHold

/-! Layer 9 of the room (route B), lc-run-24, job 1 step 1: **the provenance of the pending thunks of
list values** (lc-run-23, (P1)).

A list value holds thunks. A pending one is made in two rules only: `Step.list` (an element of a
`list` literal, pending in the frame of the literal) and `Step.map` (the body of a `map`, pending in
the frame of the `map` extended by its element), and `ElemFrom.map` (the body of a `map` at the
unknown element). Every other rule that gives a list takes its thunks from lists it reads (`append`,
`filter`, `sort`, `top`, the rows of `index`), from a request (ready values), or gives no list. So
every pending thunk of a list value of a good place of the world, and every pending thunk that a good
place may have as an element (`ElemFrom`), is at a **site**: `ElemSite w A e Ψ`, an element `e` of a
`list` literal whose place `⟨Ψ, .list es ty⟩` is good, or the body `e` of a `map` whose place
`⟨Φ, .map l e⟩` is good with `Ψ` the frame of `Φ` extended by the `map`.

The values are checked by `PV S` (parametric in the site predicate `S` of the pending thunks of
lists): through ranges, lists, instances (their ready arguments) and keyed tables, the pending
thunks of lists at `S`, the pending arguments of instances at any place. `PO S` of an outcome.

- the pure rules: `strict_p`, `gets_p`, `forces_p`, the outcome functions (`*Out_p`), `readsSup_p`;
- `step_p`: the 54 rules of `Step` at a good place;
- `aStep_p`, `force_p`, `mayOut_p`, `elem_p`: the world, by the mutual structure of `MayOut`
  (`RankedWorld` gives the goodness of every place a rule reads or takes as a premise);
- `mayOut_site`, `elem_site`: every pending thunk of a list of a good place, and every pending
  element of a good place, is at a site. -/

@[expose] public section

open Classical

namespace Lemma.Link.RoomCount.ThunkProv

open Lemma.Ir Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW.Rank

/-! ## Values whose pending list thunks are at sites -/

mutual

/-- A value whose pending thunks of lists satisfy `S`, through ranges, lists, instances and keyed
tables. -/
inductive PV (S : Expr → Frame → Prop) : Value → Prop where
  | bool (b : Bool) : PV S (.bool b)
  | num (q : ℚ) : PV S (.num q)
  | amt (q : ℚ) (m : Meas) : PV S (.amt q m)
  | text (s : List Nat) : PV S (.text s)
  | range {lo hi : Value} : PV S lo → PV S hi → PV S (.range lo hi)
  | list {ts : List Thunk} : (∀ t ∈ ts, PT S t) → PV S (.list ts)
  | inst {i : Instance} : PI S i → PV S (.inst i)
  | keyed {rows : List (Instance × List Value)} : (∀ r ∈ rows, PI S r.1) →
      (∀ r ∈ rows, ∀ p ∈ r.2, PV S p) → PV S (.keyed rows)

/-- A thunk of a list: a ready value of `PV S`, or pending at `S`. -/
inductive PT (S : Expr → Frame → Prop) : Thunk → Prop where
  | ready {v : Value} : PV S v → PT S (.ready v)
  | pending {e : Expr} {Φ : Frame} : S e Φ → PT S (.pending e Φ)

/-- An instance whose ready arguments are of `PV S` (a pending argument is at any place). -/
inductive PI (S : Expr → Frame → Prop) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} : (∀ a ∈ args, PA S a.2) →
      PI S (.mk d p args)

/-- An argument of an instance: a ready value of `PV S`, or pending anywhere. -/
inductive PA (S : Expr → Frame → Prop) : Thunk → Prop where
  | ready {v : Value} : PV S v → PA S (.ready v)
  | pending (e : Expr) (Φ : Frame) : PA S (.pending e Φ)

end

/-- An outcome of `PV S`: a violation, or a value of `PV S`. -/
def PO (S : Expr → Frame → Prop) : Outcome → Prop
  | .val v => PV S v
  | .violation .. => True

/-- A memo whose outcomes are of `PO S`. -/
def MO (S : Expr → Frame → Prop) (M : Memo) : Prop := ∀ π o, M π = some o → PO S o

variable {S : Expr → Frame → Prop}

theorem PV.asList_inv {v : Value} {ts : List Thunk} (h : PV S v) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, PT S t := by
  cases h with
  | list ht => simp only [Value.asList?, Option.some.injEq] at hv; subst hv; exact ht
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact PT.ready (PV.inst (hi r hr))
  | bool => simp [Value.asList?] at hv
  | num => simp [Value.asList?] at hv
  | amt => simp [Value.asList?] at hv
  | text => simp [Value.asList?] at hv
  | range => simp [Value.asList?] at hv
  | inst => simp [Value.asList?] at hv

theorem PV.inst_inv {i : Instance} (h : PV S (.inst i)) : PI S i := by
  cases h with | inst hi => exact hi

theorem PV.range_inv {lo hi : Value} (h : PV S (.range lo hi)) : PV S lo ∧ PV S hi := by
  cases h with | range h1 h2 => exact ⟨h1, h2⟩

theorem PV.keyed_inv {rows : List (Instance × List Value)} (h : PV S (.keyed rows)) :
    (∀ r ∈ rows, PI S r.1) ∧ ∀ r ∈ rows, ∀ p ∈ r.2, PV S p := by
  cases h with | keyed h1 h2 => exact ⟨h1, h2⟩

theorem PI.argument {i : Instance} {l : Nat} {t : Thunk} (h : PI S i) (ha : i.argument l = some t) :
    PA S t := by
  obtain ⟨d, p, args⟩ := i
  simp only [Instance.argument, Option.map_eq_some_iff] at ha
  obtain ⟨a, ha, rfl⟩ := ha
  cases h with
  | mk hs => exact hs a (List.mem_of_find?_eq_some ha)

theorem PO.noValue {o : Outcome} (h : o.NoValue) : PO S o := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation _ _ => trivial

theorem PO.raise (c : Ctx) (Φ : Frame) (r : Requirement) : PO S (c.raise Φ r) := trivial

theorem PO.of_violationOf {s : List Source} {o : Outcome} (h : violationOf s = some o) : PO S o := by
  obtain ⟨S', h', rfl⟩ := violationOf_violation h
  trivial

theorem PV.of_flat : ∀ v : Value, v.Flat → PV S v
  | .bool b, _ => .bool b
  | .num q, _ => .num q
  | .amt q m, _ => .amt q m
  | .text s, _ => .text s
  | .range lo hi, h => .range (PV.of_flat lo h.1) (PV.of_flat hi h.2)
  | .list _, h => absurd h (by simp [Value.Flat])
  | .inst _, h => absurd h (by simp [Value.Flat])
  | .keyed _, h => absurd h (by simp [Value.Flat])

/-- A rigid value is of `PV S`: it holds no list, instance or table. -/
theorem PV.of_rigid {v : Value} (h : v.Rigid) : PV S v := by
  induction h with
  | @scalar v hv =>
    cases v with
    | bool b => exact .bool b
    | num q => exact .num q
    | amt q m => exact .amt q m
    | text s => exact .text s
    | range => simp [view] at hv
    | list => simp [view] at hv
    | inst => simp [view] at hv
    | keyed => simp [view] at hv
  | range _ _ ha hb => exact .range ha hb

theorem PO.of_rigid {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : PO S o := by
  cases o with
  | val v => exact PV.of_rigid (hv v rfl)
  | violation _ _ => trivial

/-! ## The pure parts of the rules -/

theorem mapM_vals {os : List Outcome} {vs : List Value} (h : os.mapM Outcome.value? = some vs)
    (hos : ∀ x ∈ os, PO S x) : ∀ v ∈ vs, PV S v := by
  have heq := ListKeysProof.mapM_value_eq h
  intro v hv
  have hx : Outcome.val v ∈ os := by rw [heq]; exact List.mem_map_of_mem hv
  exact hos _ hx

theorem strict_p {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hos : ∀ x ∈ os, PO S x)
    (hf : ∀ vs, (∀ v ∈ vs, PV S v) → f vs = some o → PO S o) : PO S o := by
  unfold strict at h
  split at h
  · obtain ⟨vs, hm, hfv⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs (mapM_vals hm hos) hfv
  · exact PO.of_violationOf h

/-- `strict` with a function whose outcomes are of `PO S` whatever its values. -/
theorem strict_p' {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hf : ∀ vs, f vs = some o → PO S o) : PO S o := by
  unfold strict at h
  split at h
  · obtain ⟨vs, -, hfv⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs hfv
  · exact PO.of_violationOf h

theorem gets_p {M : Memo} (hM : MO S M) {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ o ∈ os, PO S o := by
  induction h with
  | nil => simp
  | @cons π ps o os hm hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hM _ _ hm
    · exact ih x hx

theorem forces_p {M : Memo} (hM : MO S M) {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (ht : PT S t) : PO S o := by
  cases h with
  | ready =>
    cases ht with
    | ready hv => exact hv
  | pending hm => exact hM _ _ hm

theorem forces_pa {M : Memo} (hM : MO S M) {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (ht : PA S t) : PO S o := by
  cases h with
  | ready =>
    cases ht with
    | ready hv => exact hv
  | pending hm => exact hM _ _ hm

theorem chooses_p {M : Memo} (hM : MO S M) {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) : PO S o := by
  induction h with
  | default hm => exact hM _ _ hm
  | isTrue _ hb => exact hM _ _ hb
  | isFalse _ _ ih => exact ih
  | other _ hn => exact PO.noValue hn

theorem finds_p {c : Ctx} {M : Memo} (hM : MO S M) {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o) :
    (∀ t ∈ ts, PT S t) → PO S o := by
  induction h with
  | nil => exact fun _ => PO.raise _ _ _
  | isTrue _ h => exact fun hts => forces_p hM h (hts _ (by simp))
  | isFalse _ _ ih => exact fun hts => ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
  | other _ hn => exact fun _ => PO.noValue hn

theorem junction_p {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    PO S o := by
  unfold junction at h
  split_ifs at h with h1 h2
  · cases h; exact PV.bool _
  · cases h; exact PV.bool _
  · exact PO.of_violationOf h

theorem primOut_p {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : PO S o := by
  unfold primOut at h
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v =>
    subst hro
    exact PV.of_flat v (primitiveFlat_flat _ _ _ _ hr)
  | error cause =>
    subst hro
    exact PO.raise _ _ _

theorem rangeOut_p {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, PV S v)
    (h : rangeOut vs = some o) : PO S o := by
  match vs, h with
  | [a, b], h =>
    simp only [rangeOut, Option.some.injEq] at h
    subst h
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    show PV S _
    unfold orderedRange
    split
    · exact PV.range hb ha
    · exact PV.range ha hb

theorem endOut_p {u : Bool} {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, PV S v)
    (h : endOut u vs = some o) : PO S o := by
  match vs, h with
  | [.range lo hi], h =>
    simp only [endOut, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := (hs (.range lo hi) (by simp)).range_inv
    show PV S _
    cases u
    · exact h1
    · exact h2

theorem memberOut_p {vs : List Value} {o : Outcome} (h : memberOut vs = some o) : PO S o := by
  unfold memberOut at h
  split at h
  · split at h
    · cases h; exact PV.bool _
    · simp at h
  · simp at h

theorem appendOut_p {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, PV S v)
    (h : appendOut vs = some o) : PO S o := by
  match vs, h with
  | [a, b], h =>
    simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have ha := (hs a (by simp)).asList_inv hx
    have hb := (hs b (by simp)).asList_inv hy
    refine PV.list ?_
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ha t ht
    · exact hb t ht

theorem topOut_p {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, PV S v) (h : topOut c Φ vs = some o) : PO S o := by
  match vs, h with
  | [l, .num q], h =>
    simp only [topOut, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, h⟩ := h
    split_ifs at h
    · cases h
      have := (hs l (by simp)).asList_inv hts
      exact PV.list (fun t ht => this t (List.mem_of_mem_take ht))
    · cases h
      exact PO.raise _ _ _

theorem foldOut_p {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} :
    ∀ {acc : Value} {o : Outcome}, PV S acc → foldOut c Φ op acc vs = some o → PO S o := by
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
      | ok r' => exact ih (PV.of_flat r' (primitiveFlat_flat _ _ _ _ hap)) h
      | error cause => simp only [Option.some.injEq] at h; subst h; exact PO.raise _ _ _

theorem sumOut_p {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : PO S o := by
  unfold sumOut at h
  obtain ⟨z, hz, hf⟩ := Option.bind_eq_some_iff.mp h
  refine foldOut_p ?_ hf
  unfold zeroOf at hz
  split at hz
  all_goals first
    | (cases hz; first | exact PV.num _ | exact PV.amt _ _)
    | simp at hz

theorem productOut_p {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, PV S v) (h : productOut c Φ vs = some o) : PO S o := by
  match vs, h with
  | [], h => simp only [productOut, Option.some.injEq] at h; subst h; exact PO.raise _ _ _
  | v :: vs, h => exact foldOut_p (hs v (by simp)) h

theorem unitOut_p {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : PO S o := by
  unfold unitOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : unitProduct 1 (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact PO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact PV.amt _ _

theorem suppliedOut_p {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n exps dim vs = some o) : PO S o := by
  unfold suppliedOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : suppliedProduct n (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact PO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact PV.amt _ _

theorem ratioOut_p {c : Ctx} {Φ : Frame} {n : ℚ} {u : RatioUnit} {o : Outcome}
    (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
      | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) : PO S o := by
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
  have h := primOut_p (S := S) hr
  subst hro
  cases r with
  | val v => cases v <;> first | exact PV.amt _ _ | exact h
  | violation _ _ => exact h

theorem parseRows_p {P : Program} (fuel : Nat) :
    ∀ (vs : List Value) (rows : List (Instance × List Value)), (∀ v ∈ vs, PV S v) →
    P.parseRows fuel vs = some rows → ∀ r ∈ rows, PI S r.1 ∧ ∀ p ∈ r.2, PV S p := by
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

theorem keyedOut_p {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, PV S v) (h : keyedOut c Φ idx vs = some o) : PO S o := by
  unfold keyedOut at h
  obtain ⟨rows, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ idx = true ∧ ¬ Distinct rows
  · simp only [h1, ↓reduceIte] at hr
    exact PO.of_violationOf hr
  · simp only [h1, ↓reduceIte] at hr
    by_cases h3 : Distinct rows
    · simp only [h3, ↓reduceIte] at hr
      cases idx with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact PV.bool _
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at hr
        subst hr
        have hc := parseRows_p _ vs rows hs hp
        exact PV.keyed (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2)
    · simp only [h3, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      exact PV.bool _

theorem lookupOut_p {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, PV S v) (h : lookupOut c Φ vs = some o) : PO S o := by
  match vs, h with
  | .keyed rows :: vs, h =>
    simp only [lookupOut] at h
    obtain ⟨ks', hks, hif⟩ := Option.map_eq_some_iff.mp h
    split at hif
    · rename_i hex
      subst hif
      obtain ⟨key, hmem, hfa⟩ := hex.choose_spec
      exact PV.inst ((hs _ (by simp)).keyed_inv.1 _ hmem)
    · subst hif
      exact PO.raise _ _ _

theorem sizeOut_p {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome} (h : sizeOut c Φ m u oe = some o)
    (he : PO S oe) : PO S o := by
  unfold sizeOut at h
  split at h
  · cases h; trivial
  · split at h
    · split at h
      · cases h; exact PO.raise _ _ _
      · cases h; exact he
    · cases h

theorem keys_p {c : Ctx} {M : Memo} (hM : MO S M) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) : (∀ t ∈ ts, PT S t) → ∀ o ∈ os, PO S o := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro hts x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact forces_p hM hf (hts t (by simp))
    rcases List.mem_append.mp hx with hx | hx
    · exact gets_p hM hk x hx
    · exact ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) x hx
  | @none t rest o rt rr os hf hn hr ih =>
    intro hts x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact PO.noValue hn
    · exact ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) x hx

mutual

theorem readsSup_p {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) : PO S o := by
  cases h with
  | wrong _ => exact PO.raise _ _ _
  | bool => exact PV.bool _
  | num _ => exact PV.num _
  | text _ => exact PV.text _
  | amount hs hj hg ho => exact strict_p' ho (fun vs hf => suppliedOut_p hf)
  | ratio hs ho => exact ratioOut_p ho
  | range hs ha hb ho =>
    have h1 := readsSup_p ha
    have h2 := readsSup_p hb
    refine strict_p ho ?_ (fun vs hvs hf => rangeOut_p hvs hf)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · rw [List.mem_singleton] at hx
      subst hx
      exact h2
  | list hs hr ho =>
    have h1 := readsItems_p hr
    refine strict_p ho h1 ?_
    intro vs hvs hf
    simp only [Option.some.injEq] at hf
    subst hf
    refine PV.list ?_
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact PT.ready (hvs v hv)
  | rowsInst hS =>
    refine PV.list ?_
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact PT.ready (PV.inst (PI.mk (by simp)))
  | rowsRow =>
    refine PV.list ?_
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact PT.ready (PV.inst (PI.mk (by simp)))

theorem readsItems_p {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) : ∀ o ∈ os, PO S o := by
  cases h with
  | nil => simp
  | cons hx hr =>
    have h1 := readsSup_p hx
    have ih := readsItems_p hr
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact h1
    · exact ih x hx'

end

/-! ## The site of a pending thunk of a list -/

/-- **The site of a pending thunk of a list**: an element `e` of a `list` literal whose place in the
frame `Ψ` is good (`Step.list`), or the body `e` of a `map` whose place `⟨Φ, .map l e⟩` is good,
`Ψ` the frame `Φ` extended by the `map` (`Step.map`, `ElemFrom.map`). -/
def ElemSite (w : World) (A : Annotations) (e : Expr) (Ψ : Frame) : Prop :=
  (∃ es ty, e ∈ es ∧ GoodP w A ⟨Ψ, .list es ty⟩) ∨
    ∃ Φ l t j, Ψ = Φ.extend (.map l e) t j ∧ GoodP w A ⟨Φ, .map l e⟩

variable {w : World} {A : Annotations}

/-! ## Frames of good places -/

theorem goodF_inst {Φ : Frame} (h : GoodF w A Φ) : GoodI w A Φ.instance := by
  obtain ⟨i, bs, ow⟩ := Φ
  cases h with
  | mk hi _ => exact hi

/-- A good instance has only pending arguments (`GoodA`), so it is of `PI S`. -/
theorem goodI_pi {i : Instance} (h : GoodI w A i) : PI S i := by
  cases h with
  | mk hr ha =>
    refine PI.mk fun a hx => ?_
    cases ha a hx with
    | mk hg hr' => exact PA.pending _ _

/-- A value of an element type is flat. -/
theorem ofElem_flat : ∀ (v : Value) (E : Elem), v.OfElem E → v.Flat
  | .bool _, _, _ => trivial
  | .num _, _, _ => trivial
  | .amt _ _, _, _ => trivial
  | .text _, _, _ => trivial
  | .range lo hi, E, h => by
    cases E with
    | range r => exact ⟨ofElem_flat lo _ h.1, ofElem_flat hi _ h.2.1⟩
    | _ => exact absurd h (by simp [Value.OfElem])
  | .list _, E, h => by cases E <;> simp [Value.OfElem] at h
  | .inst _, E, h => by cases E <;> simp [Value.OfElem] at h
  | .keyed _, E, h => by cases E <;> simp [Value.OfElem] at h

/-- The scope of a tied occurrence binds element types only. -/
theorem occR_binders {P : Program} {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)}
    {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) : ∀ T ∈ Γ.binders, ∃ E, T = .elem E := by
  induction h with
  | member => simp
  | size => simp
  | sizeOf => simp
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ _ ih =>
    intro T hT'
    simp only [Scope.push, List.mem_cons] at hT'
    rcases hT' with rfl | hT'
    · exact ⟨_, rfl⟩
    · exact ih T hT'
  | fallback _ _ ih => exact ih

/-- **A binder of the frame of a good place is of `PA S`**: a pending thunk, or a ready one of the
type of its element (typed by `TiedW`), a flat value or a good instance (`GoodB.pos`), whose
arguments are pending. -/
theorem binder_pa {Φ : Frame} {e : Expr} (hg : GoodP w A ⟨Φ, e⟩) {k : Nat} {t : Thunk}
    (ht : Φ.binders[k]? = some t) : PA S t := by
  cases t with
  | pending e' Ψ => exact PA.pending _ _
  | ready v =>
    obtain ⟨⟨r, l, hT⟩, hF⟩ := hg.inv
    obtain ⟨d, Γ, ns, ops, a, -, hocc, hFT, -⟩ := hT
    simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨⟨⟨t', j⟩, op⟩, hk, ht'⟩ := ht
    simp only at ht'
    subst ht'
    have hel := occR_binders hocc
    obtain ⟨i, bs, ow⟩ := Φ
    cases hF with
    | mk hi hb =>
      have hB := hb k (.ready v) j op hk
      cases hB with
      | pos hbo hj hgt =>
        cases hgt with
        | ready hgv =>
          cases hFT with
          | mk hw hiT hd hl hn hbT hz =>
            have hk1 : k < bs.length := (List.getElem?_eq_some_iff.mp hk).1
            simp only [Frame.bound] at hl
            have hkΓ : k < Γ.binders.length := by omega
            have hkn : k < ns.length := by omega
            have hz' : (bs.zip (Γ.binders.zip ns))[k]? =
                some (((Thunk.ready v, j), op), (Γ.binders[k], ns[k])) := by
              rw [List.getElem?_zip_eq_some]
              refine ⟨hk, ?_⟩
              rw [List.getElem?_zip_eq_some]
              exact ⟨List.getElem?_eq_getElem hkΓ, List.getElem?_eq_getElem hkn⟩
            have hty := hbT _ (List.mem_of_getElem? hz') hj
            obtain ⟨E, hE⟩ := hel _ (List.getElem_mem hkΓ)
            simp only [hE] at hty
            cases hty with
            | ready hv =>
              cases hv with
              | scalar h => exact PA.ready (PV.of_flat v (ofElem_flat v E h))
              | inst hi' hs =>
                cases hgv with
                | inst hgi => exact PA.ready (PV.inst (goodI_pi hgi))
              | row hi' hd' hr =>
                cases hgv with
                | inst hgi => exact PA.ready (PV.inst (goodI_pi hgi))

theorem memo_restrict {M : Memo} {rs : List Place} (hM : ∀ r ∈ rs, ∀ o', M r = some o' → PO S o') :
    MO S (restrict M rs) := by
  intro r o h
  simp only [restrict] at h
  split at h
  · exact hM r (by assumption) o h
  · cases h

/-- **The rule of a good place**, read in a memo of `PO (ElemSite w A)`, gives an outcome of
`PO (ElemSite w A)` (the 54 rules of `Step`): `list` and `map` make their pending thunks at the
site of their own place, every other rule keeps the thunks it reads or makes none. -/
theorem step_p {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (hg : GoodP w A π)
    (hM : MO (ElemSite w A) M) (h : Step w.ctx M π rs o) : PO (ElemSite w A) o := by
  obtain ⟨Φ, e⟩ := π
  cases h with
  | boolean => exact PV.bool _
  | number => exact PV.num _
  | text => exact PV.text _
  | self => exact PV.inst (goodI_pi (goodF_inst hg.inv.2))
  | «name» hD hm h => exact hM _ _ h
  | binder ht h => exact forces_pa hM h (binder_pa hg ht)
  | project he hD hm h => exact hM _ _ h
  | projectNone he hn => exact PO.noValue hn
  | @apply _ f n args =>
    refine PV.inst (PI.mk ?_)
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact PA.pending _ _
  | givenBound hb h => exact forces_pa hM h ((goodI_pi (goodF_inst hg.inv.2)).argument hb)
  | givenSupplied hb hD hm hr h => exact readsSup_p h
  | givenFallback hb hr h => exact hM _ _ h
  | givenPresent hb hr => exact PO.raise _ _ _
  | unit h hs ho => exact strict_p' ho (fun vs hf => unitOut_p hf)
  | sizeOf hΦ hD he hh ho => exact sizeOut_p ho (hM _ _ hh)
  | prim h ho => exact strict_p' ho (fun vs hf => primOut_p hf)
  | range h ho => exact strict_p ho (gets_p hM h) (fun vs hvs hf => rangeOut_p hvs hf)
  | lower h ho => exact strict_p ho (gets_p hM h) (fun vs hvs hf => endOut_p hvs hf)
  | upper h ho => exact strict_p ho (gets_p hM h) (fun vs hvs hf => endOut_p hvs hf)
  | member h ho => exact strict_p' ho (fun vs hf => memberOut_p hf)
  | and h ho => exact junction_p ho
  | or h ho => exact junction_p ho
  | choose h => exact chooses_p hM h
  | violate h ho =>
    refine strict_p' ho ?_
    intro vs hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact PO.raise _ _ _
  | @list _ es ty =>
    refine PV.list ?_
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact PT.pending (Or.inl ⟨es, ty, hx, hg⟩)
  | append h ho => exact strict_p ho (gets_p hM h) (fun vs hvs hf => appendOut_p hvs hf)
  | @map _ l body ts v hl hva =>
    refine PV.list ?_
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact PT.pending (Or.inr ⟨Φ, l, ts[i], i + 1, rfl, hg⟩)
  | mapNone hl hn => exact PO.noValue hn
  | filter hl hva h ho =>
    have hts := (hM _ _ hl).asList_inv hva
    refine strict_p' ho ?_
    intro vs hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact PV.list (fun t ht => hts t (ListKeysProof.keep_sub t ht))
  | filterNone hl hn => exact PO.noValue hn
  | sort hl hva h ho =>
    have hts := (hM _ _ hl).asList_inv hva
    refine strict_p' ho ?_
    intro vs hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact PV.list (fun t ht => hts t (ListKeysProof.sortThunks_sub t ht))
  | sortNone hl hn => exact PO.noValue hn
  | find hl hva h => exact finds_p hM h ((hM _ _ hl).asList_inv hva)
  | findNone hl hn => exact PO.noValue hn
  | any hl hva h ho => exact junction_p ho
  | anyNone hl hn => exact PO.noValue hn
  | all hl hva h ho => exact junction_p ho
  | allNone hl hn => exact PO.noValue hn
  | sum hl hva h ho => exact strict_p' ho (fun vs hf => sumOut_p hf)
  | sumNone hl hn => exact PO.noValue hn
  | product hl hva h ho =>
    exact strict_p ho (gets_p hM h) (fun vs hvs hf => productOut_p hvs hf)
  | productNone hl hn => exact PO.noValue hn
  | top h ho => exact strict_p ho (gets_p hM h) (fun vs hvs hf => topOut_p hvs hf)
  | first hl hva h => exact forces_p hM h ((hM _ _ hl).asList_inv hva _ (by simp))
  | firstEmpty hl hva => exact PO.raise _ _ _
  | firstNone hl hn => exact PO.noValue hn
  | last hl hva ht h =>
    exact forces_p hM h ((hM _ _ hl).asList_inv hva _ (List.mem_of_getLast? ht))
  | lastEmpty hl hva => exact PO.raise _ _ _
  | lastNone hl hn => exact PO.noValue hn
  | unique hl hva h ho =>
    exact strict_p ho (keys_p hM h ((hM _ _ hl).asList_inv hva))
      (fun vs hvs hf => keyedOut_p hvs hf)
  | uniqueNone hl hn => exact PO.noValue hn
  | index hl hva h ho =>
    exact strict_p ho (keys_p hM h ((hM _ _ hl).asList_inv hva))
      (fun vs hvs hf => keyedOut_p hvs hf)
  | indexNone hl hn => exact PO.noValue hn
  | lookup h ho => exact strict_p ho (gets_p hM h) (fun vs hvs hf => lookupOut_p hvs hf)

/-! ## The world -/

theorem supplied_p {c : Ctx} {N : Nat} {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome}
    (h : Supplied c N Φ l T o) : PO S o := by
  cases h with
  | shape => exact PO.raise _ _ _
  | rows hT hN =>
    refine PV.list ?_
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact PT.ready (PV.inst (PI.mk (by simp)))

mutual

theorem aStep_p (hR : RankedWorld w A) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep w M π rs o) : GoodP w A π →
    (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') →
    (∀ r ∈ rs, ∀ o', M r = some o' → PO (ElemSite w A) o') → PO (ElemSite w A) o :=
  match h with
  | @AStep.step _ M π rs o hs _ _ _ => fun hg _ hM =>
    step_p hg (memo_restrict hM) (hs.congr (FrameHold.eqOn_restrict M rs))
  | .supplied _ _ _ _ ho => fun _ _ _ => supplied_p ho
  | .openReads .. => fun _ _ _ => PO.raise _ _ _
  | .member _ _ _ hM' => fun _ _ hM => hM _ (by simp) _ hM'
  | @AStep.head _ M Φ l v t ts rt o hl hv hFo => fun hg _ hM =>
    have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
    have hv' := (mayOut_p hR hl hl').asList_inv hv
    forces_p (memo_restrict (rs := rt) (fun r hr => hM r (List.mem_cons_of_mem _ hr)))
      (hFo.congr (FrameHold.eqOn_restrict M rt)) (hv' t (by simp))
  | @AStep.tail _ M Φ l v t ts rt o hl hv ht hFo => fun hg _ hM =>
    have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
    have hv' := (mayOut_p hR hl hl').asList_inv hv
    forces_p (memo_restrict (rs := rt) (fun r hr => hM r (List.mem_cons_of_mem _ hr)))
      (hFo.congr (FrameHold.eqOn_restrict M rt)) (hv' t (List.mem_of_getLast? ht))
  | @AStep.found _ M Φ l cond v ts k t rt o hl hv ht _ _ hFo _ => fun hg _ hM =>
    have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
    have hv' := (mayOut_p hR hl hl').asList_inv hv
    forces_p (memo_restrict (rs := rt) (fun r hr => hM r (List.mem_append_right _ hr)))
      (hFo.congr (FrameHold.eqOn_restrict M rt)) (hv' t (List.mem_of_getElem? ht))
  | @AStep.keys _ M Φ x l b v ts rk os o hx hl hv hK ho => fun hg hr _ =>
    have hrs := hR.step hg (AStep.keys hx hl hv hK ho) hr
    have hx' : x = .unique l ∨ x = .index l := by
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    have hl' := (hR.operand hg (Or.inr (Or.inr hx'))).1
    have hv' := (mayOut_p hR hl hl').asList_inv hv
    strict_p ho (keysW_p hR hK hv' (fun r h => (hrs r (List.mem_cons_of_mem _ h)).1))
      (fun vs hvs hf => keyedOut_p hvs hf)
termination_by structural h

theorem keysW_p (hR : RankedWorld w A) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : KeysW w ts rs os) : (∀ t ∈ ts, PT (ElemSite w A) t) → (∀ r ∈ rs, GoodP w A r) →
    ∀ o ∈ os, PO (ElemSite w A) o :=
  match h with
  | .nil => fun _ _ => by simp
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hJ := force_p hR hf hT (fun r h => hgr r (by simp [h]))
    have hrest := keysW_p hR hr (fun t' h => ht t' (by simp [h])) (fun r h => hgr r (by simp [h]))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hJ
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hx
      have hn' : n < ps.length := by omega
      have hpn : ps[n]? = some ps[n] := List.getElem?_eq_getElem hn'
      have hxn' : oks[n]? = some x := by rw [List.getElem?_eq_getElem hn, hxn]
      exact mayOut_p hR (hk n _ x hpn hxn') (hgr _ (by simp [List.getElem_mem hn']))
    · exact hrest x hx
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht hgr => by
    have hrest := keysW_p hR hr (fun t' h => ht t' (by simp [h])) (fun r h => hgr r (by simp [h]))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact PO.noValue hn
    · exact hrest x hx
termination_by structural h

theorem force_p (hR : RankedWorld w A) {t : Thunk} {o : Outcome} (h : ForceOut w t o) :
    PT (ElemSite w A) t → (∀ r ∈ t.reads, GoodP w A r) → PO (ElemSite w A) o :=
  match h with
  | .ready => fun ht _ => by
    cases ht with
    | ready hv => exact hv
  | .pending hm => fun _ hg => mayOut_p hR hm (hg _ (by simp [Thunk.reads]))
termination_by structural h

/-- **The outcomes of a good place are of `PO (ElemSite w A)`.** -/
theorem mayOut_p (hR : RankedWorld w A) {π : Place} {o : Outcome} (h : MayOut w π o) :
    GoodP w A π → PO (ElemSite w A) o :=
  match h with
  | .step hA hr => fun hg =>
    have hrs := hR.step hg hA hr
    aStep_p hR hA hg hr (fun r h o' hM => mayOut_p hR (hr r h o' hM) (hrs r h).1)
  | .free _ _ hv => fun _ => PO.of_rigid hv
  | .split _ _ _ hv => fun _ => PO.of_rigid hv
  | .opened _ _ _ _ hv => fun _ => PO.of_rigid hv
  | .unknown _ hv => fun _ => PO.of_rigid hv
  | .element hk ht ho => fun hg =>
    have hl := hR.element hg hk
    force_p hR ho (elem_p hR ht hl.1) (FrameHold.elem_good hR hl.1 ht)
  | .pick hx _ _ ht ho => fun hg =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    force_p hR ho (elem_p hR ht hl.1) (FrameHold.elem_good hR hl.1 ht)
  | .pickFree _ _ _ hv => fun _ => PO.of_rigid hv
  | .product _ _ ho => fun hg =>
    mayOut_p hR ho (hR.body hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))).1
  | .changing _ _ hv => fun _ => PO.of_rigid hv
termination_by structural h

/-- **The elements of a good place are of `PT (ElemSite w A)`.** -/
theorem elem_p (hR : RankedWorld w A) {π : Place} {t : Thunk} (h : ElemFrom w π t) :
    GoodP w A π → PT (ElemSite w A) t :=
  match h with
  | .list hm hv ht => fun hg => (mayOut_p hR hm hg).asList_inv hv _ ht
  | @ElemFrom.map _ Φ l b _ _ _ => fun hg => PT.pending (Or.inr ⟨Φ, l, _, 0, rfl, hg⟩)
  | .pass hr _ ht => fun hg => elem_p hR ht (hR.read hg hr).1
  | .member _ _ _ hr ht => fun hg => elem_p hR ht (hR.read hg hr).1
  | @ElemFrom.picked _ Φ x l e Ψ o₁ t hx _ _ hl ht => fun hg =>
    have hl' := (hR.operand hg (Or.inr (Or.inl hx))).1
    elem_p hR ht (hR.elem hl' hl).1
  | @ElemFrom.head _ Φ l e Ψ v ts o t hl hv _ ht => fun hg =>
    have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
    elem_p hR ht (hR.elem hl' (ElemFrom.list hl hv (by simp))).1
  | @ElemFrom.tail _ Φ l e Ψ v ts o t hl hv hlt _ ht => fun hg =>
    have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
    elem_p hR ht (hR.elem hl' (ElemFrom.list hl hv (List.mem_of_getLast? hlt))).1
  | @ElemFrom.found _ Φ l cond e Ψ v ts k o t hl hv hk _ _ _ _ ht => fun hg =>
    have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
    elem_p hR ht (hR.elem hl' (ElemFrom.list hl hv (List.mem_of_getElem? hk))).1
  | @ElemFrom.fallback _ Φ l e o t hb hr ho ht => fun hg =>
    elem_p hR ht (hR.read hg (ElemReads.fallback_read hb hr ho)).1
termination_by structural h

end

/-! ## The sites -/

/-- **(P1) A pending thunk of a list of a good place is at a site.** -/
theorem mayOut_site (hR : RankedWorld w A) {π : Place} {v : Value} {ts : List Thunk} {e : Expr}
    {Ψ : Frame} (hg : GoodP w A π) (h : MayOut w π (.val v)) (hv : v.asList? = some ts)
    (ht : Thunk.pending e Ψ ∈ ts) : ElemSite w A e Ψ := by
  have := (mayOut_p hR h hg).asList_inv hv _ ht
  cases this with
  | pending hs => exact hs

/-- **(P1) A pending element of a good place is at a site.** -/
theorem elem_site (hR : RankedWorld w A) {π : Place} {e : Expr} {Ψ : Frame} (hg : GoodP w A π)
    (h : ElemFrom w π (.pending e Ψ)) : ElemSite w A e Ψ := by
  have := elem_p hR h hg
  cases this with
  | pending hs => exact hs

/-- The check of the sites of binders: a binder at a position other than `0` that is pending is at
a site. -/
def SiteC (w : World) (A : Annotations) : Check where
  inst _ := True
  bind _ _ t j := j ≠ 0 → ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ

/-- **(P1) The world keeps `SiteC`**: a binder at a position `j + 1` is bound to an element of a
list value of a good place, which is at a site (`mayOut_site`). -/
theorem worldCheck_site (hR : RankedWorld w A) : WorldCheck w A (SiteC w A) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := by
    intro π v ts j t hg _ _ hm hv ht op b _ _ e Ψ hte
    subst hte
    exact mayOut_site hR hg hm hv (List.mem_of_getElem? ht)
  pend := by
    intro Φ op l b _ _ _ h
    exact absurd rfl h

end Lemma.Link.RoomCount.ThunkProv
