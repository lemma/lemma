module

public import Proofs.QueryOutcomeReach
public import Proofs.QueryDepthW

/-! Part OE of goal 5, run 4b: **the premise `WorldDepth`** (`Proofs/QueryOutcomeReach.lean`).

A step of the rule of a place (`Step`) gives an outcome that nests no deeper than what it reads and
what it makes: every value in it is a value read (an outcome in the memo, a ready element of a list
read, a ready thunk of the frame), a value with no thunk (a scalar, a violation, a row with no
argument), or a thunk it makes. Only three rules make thunks: `apply` (its arguments, pending in the
frame), `list` (its elements, pending in the frame) and `map` (its body, pending in the frame extended
by an element of the list it reads, at a position of at least `1`). `self` gives the instance of the
frame, and `binder` and a `given` that an argument binds give a ready thunk of the frame when it is
one.

`Makes n M π` says that what the rule of `π` takes from its frame, or makes, nests at most `n` deep
(`step_depth`). So `WorldDepth` is exactly `NestRoom`: at a reached place, what a step over outcomes
of the world takes from the frame or makes nests within `World.depthLimit`
(`worldDepth_iff_nestRoom`). Outcomes of the world are within the limit (`MayOut.depth`), so the
reads need nothing. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepth QueryDepthW BoundProof

namespace OutcomeDepth

variable {n : Nat}

/-! ## The operations -/

theorem plain_depth {v : Value} (h : IsPlain v) : Value.DepthLE n v := by
  cases v <;> first | exact False.elim h | constructor

/-- A strict operator whose operation gives outcomes within `n` gives an outcome within `n`. -/
theorem strict_any {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hf : ∀ vs o', f vs = some o' → o'.DepthLE n) : o.DepthLE n := by
  unfold strict at h
  split at h
  · obtain ⟨vs, -, hf'⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs o hf'
  · unfold Outcome.combined at h
    exact violationOf_depth h

theorem junction_depth {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    o.DepthLE n := by
  unfold junction at h
  split at h
  · cases h; exact Value.DepthLE.bool
  · split at h
    · cases h; exact Value.DepthLE.bool
    · unfold Outcome.combined at h
      exact violationOf_depth h

theorem primOut_depth {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : o.DepthLE n := by
  unfold primOut at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v => exact plain_depth (apply_plain hr)
  | error cause => exact raise_depth _ _ _

theorem rangeOut_depth {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, Value.DepthLE n v)
    (h : rangeOut vs = some o) : o.DepthLE n := by
  unfold rangeOut at h
  split at h
  · rename_i a b
    simp only [Option.some.injEq] at h
    subst h
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    unfold orderedRange
    split
    · exact Value.DepthLE.range hb ha
    · exact Value.DepthLE.range ha hb
  · simp at h

theorem endOut_depth {u : Bool} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, Value.DepthLE n v) (h : endOut u vs = some o) : o.DepthLE n := by
  unfold endOut at h
  split at h
  · rename_i lo hi
    simp only [Option.some.injEq] at h
    subst h
    have := hv (.range lo hi) (by simp)
    cases this with
    | range h1 h2 => split <;> assumption
  · simp at h

theorem memberOut_depth {vs : List Value} {o : Outcome} (h : memberOut vs = some o) :
    o.DepthLE n := by
  unfold memberOut at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact Value.DepthLE.bool
    · simp at h
  · simp at h

theorem appendOut_depth {vs : List Value} {o : Outcome} (hv : ∀ v ∈ vs, Value.DepthLE n v)
    (h : appendOut vs = some o) : o.DepthLE n := by
  unfold appendOut at h
  split at h
  · rename_i a b
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    refine Value.DepthLE.list fun t ht => ?_
    rcases List.mem_append.mp ht with ht | ht
    · exact asList_depth (hv a (by simp)) hx t ht
    · exact asList_depth (hv b (by simp)) hy t ht
  · simp at h

theorem foldOut_depth {c : Ctx} {Φ : Frame} {op : Op} : ∀ (vs : List Value) (acc : Value)
    {o : Outcome}, Value.DepthLE n acc → foldOut c Φ op acc vs = some o → o.DepthLE n
  | [], acc, o, ha, h => by
    simp only [foldOut, Option.some.injEq] at h; subst h; exact ha
  | v :: vs, acc, o, ha, h => by
    simp only [foldOut] at h
    split at h
    · rename_i r hr
      exact foldOut_depth vs r (plain_depth (apply_plain hr)) h
    · rename_i cause hc
      simp only [Option.some.injEq] at h; subst h; exact raise_depth _ _ _
    · simp at h

theorem sumOut_depth {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : o.DepthLE n := by
  unfold sumOut at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  refine foldOut_depth vs z ?_ h
  unfold zeroOf at hz
  split at hz <;> first | (simp only [Option.some.injEq] at hz; subst hz; constructor) | simp at hz

theorem productOut_depth {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, Value.DepthLE n v) (h : productOut c Φ vs = some o) : o.DepthLE n := by
  cases vs with
  | nil => simp only [productOut, Option.some.injEq] at h; subst h; exact raise_depth _ _ _
  | cons v vs => exact foldOut_depth vs v (hv v List.mem_cons_self) h

theorem topOut_depth {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, Value.DepthLE n v) (h : topOut c Φ vs = some o) : o.DepthLE n := by
  unfold topOut at h
  split at h
  · rename_i l q
    obtain ⟨ts, hts, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · subst h
      exact Value.DepthLE.list fun t ht =>
        asList_depth (hv l (by simp)) hts t (List.mem_of_mem_take ht)
    · subst h; exact raise_depth _ _ _
  · simp at h

theorem lookupOut_depth {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, Value.DepthLE n v) (h : lookupOut c Φ vs = some o) : o.DepthLE n := by
  unfold lookupOut at h
  split at h
  · rename_i rows vs'
    obtain ⟨ks, hks, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · rename_i hex
      subst h
      obtain ⟨key, hk, -⟩ := hex.choose_spec
      have := hv (.keyed rows) (by simp)
      cases this with
      | keyed hr _ => exact Value.DepthLE.inst (hr _ hk)
    · subst h; exact raise_depth _ _ _
  · simp at h

theorem sizeOut_depth {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) : o.DepthLE n := by
  cases oe with
  | violation S hS => simp only [sizeOut, Option.some.injEq] at h; subst h; trivial
  | val v =>
    simp only [sizeOut] at h
    split at h
    · rename_i q hq
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact raise_depth _ _ _
      · simp only [Option.some.injEq] at h; subst h
        cases v <;> simp [numOf] at hq <;> constructor
    · simp at h

theorem unitOut_depth {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : o.DepthLE n := by
  unfold unitOut at h
  obtain ⟨qs, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact Value.DepthLE.amt
    · simp only [Option.some.injEq] at h; subst h; exact raise_depth _ _ _
  · simp at h

theorem suppliedOut_depth {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {q : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names q exps dim vs = some o) : o.DepthLE n := by
  unfold suppliedOut at h
  obtain ⟨qs, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact Value.DepthLE.amt
    · simp only [Option.some.injEq] at h; subst h; exact raise_depth _ _ _
  · simp at h

/-! ## The reads -/

theorem gets_depth {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os)
    (hM : ∀ r ∈ ps, ∀ o', M r = some o' → o'.DepthLE n) : ∀ o ∈ os, o.DepthLE n := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hM _ List.mem_cons_self _ h
    · exact ih (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h') o ho

theorem chooses_depth {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o)
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → o'.DepthLE n) : o.DepthLE n := by
  induction h with
  | default h => exact hM _ List.mem_cons_self _ h
  | isTrue _ hb => exact hM _ (by simp) _ hb
  | isFalse _ _ ih => exact ih fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h'
  | other hc _ => exact hM _ List.mem_cons_self _ hc

theorem finds_depth {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hts : ∀ t ∈ ts, ∀ v, t = .ready v → Value.DepthLE n v)
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → o'.DepthLE n) : o.DepthLE n := by
  induction h with
  | nil => exact raise_depth _ _ _
  | isTrue _ h =>
    exact forces_depth h (hts _ List.mem_cons_self)
      (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h')
  | isFalse _ _ ih =>
    exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
      (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h')
  | other hc _ => exact hM _ List.mem_cons_self _ hc

theorem keys_depth {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) (hts : ∀ t ∈ ts, ∀ v, t = .ready v → Value.DepthLE n v)
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → o'.DepthLE n) : ∀ o ∈ os, o.DepthLE n := by
  induction h with
  | nil => simp
  | cons h _ hk _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact forces_depth h (hts _ List.mem_cons_self)
        (fun r hr o' h' => hM r (by simp [hr]) o' h')
    · rcases List.mem_append.mp ho with ho | ho
      · exact gets_depth hk (fun r hr o' h' => hM r (by simp [hr]) o' h') o ho
      · exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
          (fun r hr o' h' => hM r (by simp [hr]) o' h') o ho
  | none h _ _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact forces_depth h (hts _ List.mem_cons_self)
        (fun r hr o' h' => hM r (by simp [hr]) o' h')
    · exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
        (fun r hr o' h' => hM r (by simp [hr]) o' h') o ho

mutual

/-- A supplied value gives an outcome with no thunk: scalars, ranges and lists of them, rows with
no argument, violations. -/
theorem readsSup_depth {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    o.DepthLE n := by
  cases h with
  | wrong h => exact raise_depth _ _ _
  | bool => exact Value.DepthLE.bool
  | num h => exact Value.DepthLE.num
  | text h => exact Value.DepthLE.text
  | amount hs hj h ho => exact strict_any ho fun _ _ ho' => suppliedOut_depth ho'
  | ratio hs ho =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hr' : r.DepthLE n := primOut_depth hr
    cases r with
    | violation S hS => exact hr'
    | val v => cases v <;> first | exact Value.DepthLE.amt | exact hr'
  | range hs ha hb ho =>
    have ha' := readsSup_depth ha
    have hb' := readsSup_depth hb
    refine strict_depth (fun x hx => ?_) ho (fun vs hv o' ho' => rangeOut_depth hv ho')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha'
    · exact hb'
  | list hs h ho =>
    refine strict_depth (readsItems_depth h) ho (fun vs hv o' ho' => ?_)
    simp only [Option.some.injEq] at ho'
    subst ho'
    exact Value.DepthLE.list fun t ht => by
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ht
      exact Thunk.DepthLE.ready (hv v hv')
  | rowsInst hS =>
    refine Value.DepthLE.list fun t ht => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    exact Thunk.DepthLE.ready (.inst (.mk (by simp)))
  | rowsRow =>
    refine Value.DepthLE.list fun t ht => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    exact Thunk.DepthLE.ready (.inst (.mk (by simp)))

theorem readsItems_depth {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e items rs os) : ∀ o ∈ os, o.DepthLE n := by
  cases h with
  | nil => simp
  | cons h hr =>
    have h1 := readsSup_depth h
    have h2 := readsItems_depth hr
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact h1
    · exact h2 o ho

end

/-! ## A step -/

/-- **What the rule of `π` takes from its frame, or makes, nests at most `n` deep**: the instance of
`self`; a ready thunk of the frame that a `binder` or a `given` takes; the arguments that `apply` makes,
the elements that `list` makes, and the elements that `map` makes over the list it reads in `M`. -/
def Makes (n : Nat) (M : Memo) (π : Place) : Prop :=
  match π.expr with
  | .self => Instance.DepthLE n π.frame.instance
  | .binder k => ∀ v, π.frame.binders[k]? = some (.ready v) → Value.DepthLE n v
  | .given l _ => ∀ v, π.frame.instance.argument l = some (.ready v) → Value.DepthLE n v
  | .apply _ _ args => ∀ a ∈ args, Thunk.DepthLE n (.pending a.2 π.frame)
  | .list es _ => ∀ e ∈ es, Thunk.DepthLE n (.pending e π.frame)
  | .map l b => ∀ (v : Value) (ts : List Thunk), M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        Thunk.DepthLE n (.pending b (π.frame.extend (.map l b) t (j + 1)))
  | _ => True

/-- **A step nests no deeper than what it reads, takes from its frame and makes.** -/
theorem step_depth {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) (hM : ∀ r ∈ rs, ∀ o', M r = some o' → o'.DepthLE n)
    (hR : Makes n M π) : o.DepthLE n := by
  have tl : ∀ {p : Place} {ps : List Place}, (∀ r ∈ p :: ps, ∀ o', M r = some o' → o'.DepthLE n) →
      ∀ r ∈ ps, ∀ o', M r = some o' → o'.DepthLE n :=
    fun hM r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h'
  cases h with
  | boolean => exact Value.DepthLE.bool
  | number => exact Value.DepthLE.num
  | text => exact Value.DepthLE.text
  | self => exact Value.DepthLE.inst hR
  | @«name» Φ l D m o hD hm h => exact hM _ List.mem_cons_self _ h
  | @binder Φ k t rs' o ht h =>
    refine forces_depth h (fun v hv => ?_) hM
    subst hv
    exact hR v ht
  | project _ _ _ h => exact hM _ (by simp) _ h
  | projectNone he _ => exact hM _ List.mem_cons_self _ he
  | apply =>
    refine Value.DepthLE.inst (.mk fun a ha => ?_)
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    exact hR a0 ha0
  | @givenBound Φ l fb t rt o hb h =>
    refine forces_depth h (fun v hv => ?_) hM
    subst hv
    exact hR v hb
  | givenSupplied _ _ _ _ h => exact readsSup_depth h
  | givenFallback _ _ h => exact hM _ List.mem_cons_self _ h
  | givenPresent _ _ => exact raise_depth _ _ _
  | unit _ _ ho => exact strict_any ho fun _ _ ho' => unitOut_depth ho'
  | sizeOf _ _ _ _ ho => exact sizeOut_depth ho
  | prim _ ho => exact strict_any ho fun _ _ ho' => primOut_depth ho'
  | range h ho => exact strict_depth (gets_depth h hM) ho fun _ hv _ ho' => rangeOut_depth hv ho'
  | lower h ho => exact strict_depth (gets_depth h hM) ho fun _ hv _ ho' => endOut_depth hv ho'
  | upper h ho => exact strict_depth (gets_depth h hM) ho fun _ hv _ ho' => endOut_depth hv ho'
  | member _ ho => exact strict_any ho fun _ _ ho' => memberOut_depth ho'
  | and _ ho => exact junction_depth ho
  | or _ ho => exact junction_depth ho
  | choose h => exact chooses_depth h hM
  | violate _ ho =>
    refine strict_any ho fun _ _ ho' => ?_
    simp only [Option.some.injEq] at ho'
    subst ho'
    exact raise_depth _ _ _
  | list =>
    refine Value.DepthLE.list fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact hR e he
  | append h ho => exact strict_depth (gets_depth h hM) ho fun _ hv _ ho' => appendOut_depth hv ho'
  | @map Φ l body ts v hl hv =>
    refine Value.DepthLE.list fun t ht => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp ht
    exact hR v ts hl hv j ts[j] (List.getElem?_eq_getElem hj)
  | mapNone hl _ => exact hM _ List.mem_cons_self _ hl
  | @filter Φ l cond ts os o v hl hv h ho =>
    have hts := asList_depth (hM _ List.mem_cons_self _ hl) hv
    refine strict_any ho fun _ _ ho' => ?_
    simp only [Option.some.injEq] at ho'
    subst ho'
    exact Value.DepthLE.list fun t ht => hts t (keep_sub t ht)
  | filterNone hl _ => exact hM _ List.mem_cons_self _ hl
  | @sort Φ l key dir ts os o v hl hv h ho =>
    have hts := asList_depth (hM _ List.mem_cons_self _ hl) hv
    refine strict_any ho fun _ _ ho' => ?_
    simp only [Option.some.injEq] at ho'
    subst ho'
    exact Value.DepthLE.list fun t ht => hts t (sortThunks_sub t ht)
  | sortNone hl _ => exact hM _ List.mem_cons_self _ hl
  | find hl hv h =>
    have hts := asList_depth (hM _ List.mem_cons_self _ hl) hv
    exact finds_depth h (fun t ht => ready_depth (hts t ht)) (tl hM)
  | findNone hl _ => exact hM _ List.mem_cons_self _ hl
  | any _ _ _ ho => exact junction_depth ho
  | anyNone hl _ => exact hM _ List.mem_cons_self _ hl
  | all _ _ _ ho => exact junction_depth ho
  | allNone hl _ => exact hM _ List.mem_cons_self _ hl
  | sum _ _ _ ho => exact strict_any ho fun _ _ ho' => sumOut_depth ho'
  | sumNone hl _ => exact hM _ List.mem_cons_self _ hl
  | product _ _ h ho =>
    exact strict_depth (gets_depth h (tl hM)) ho fun _ hv _ ho' => productOut_depth hv ho'
  | productNone hl _ => exact hM _ List.mem_cons_self _ hl
  | top h ho => exact strict_depth (gets_depth h hM) ho fun _ hv _ ho' => topOut_depth hv ho'
  | first hl hv h =>
    have hts := asList_depth (hM _ List.mem_cons_self _ hl) hv
    exact forces_depth h (ready_depth (hts _ List.mem_cons_self)) (tl hM)
  | firstEmpty _ _ => exact raise_depth _ _ _
  | firstNone hl _ => exact hM _ List.mem_cons_self _ hl
  | last hl hv ht h =>
    have hts := asList_depth (hM _ List.mem_cons_self _ hl) hv
    exact forces_depth h (ready_depth (hts _ (List.mem_of_getLast? ht))) (tl hM)
  | lastEmpty _ _ => exact raise_depth _ _ _
  | lastNone hl _ => exact hM _ List.mem_cons_self _ hl
  | unique hl hv h ho =>
    have hts := asList_depth (hM _ List.mem_cons_self _ hl) hv
    exact strict_depth (keys_depth h (fun t ht => ready_depth (hts t ht)) (tl hM)) ho
      fun _ hv' _ ho' => keyedOut_depth hv' ho'
  | uniqueNone hl _ => exact hM _ List.mem_cons_self _ hl
  | index hl hv h ho =>
    have hts := asList_depth (hM _ List.mem_cons_self _ hl) hv
    exact strict_depth (keys_depth h (fun t ht => ready_depth (hts t ht)) (tl hM)) ho
      fun _ hv' _ ho' => keyedOut_depth hv' ho'
  | indexNone hl _ => exact hM _ List.mem_cons_self _ hl
  | lookup h ho => exact strict_depth (gets_depth h hM) ho fun _ hv _ ho' => lookupOut_depth hv ho'

end OutcomeDepth

namespace OutcomeReach

open OutcomeDepth Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **What a step at a reached place takes from its frame or makes nests within the limit**: at a
reached place that is no unknown element and no list operator whose list may change, for a step of
its rule over outcomes of the world, `Makes w.depthLimit`. -/
def NestRoom (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs → Makes w.depthLimit M π

/-- `NestRoom` gives `WorldDepth`: the reads are outcomes of the world, within the limit. -/
theorem worldDepth_of_nestRoom (h : NestRoom w A) : WorldDepth w A := by
  intro π M rs o hπ he hc hs hV
  exact step_depth hs (fun r hr o' hM => MayOut.depth (hV r hr o' hM)) (h π M rs o hπ he hc hs hV)

/-- The place read first by a step of `map`. -/
theorem map_reads_list {c : Ctx} {M : Memo} {Φ : Frame} {l b : Expr} {rs : List Place}
    {o : Outcome} (h : Step c M ⟨Φ, .map l b⟩ rs o) : (⟨Φ, l⟩ : Place) ∈ rs := by
  cases h <;> exact List.mem_cons_self

/-- `WorldDepth` gives `NestRoom`: each part of `Makes` is the outcome of a step of the rule at
the place, over the same memo. So `NestRoom` is exactly `WorldDepth`. -/
theorem nestRoom_of_worldDepth (h : WorldDepth w A) : NestRoom w A := by
  intro π M rs o hπ he hc hs hV
  obtain ⟨Φ, e⟩ := π
  have hD : ∀ {rs' : List Place} {o' : Outcome}, Step w.ctx M ⟨Φ, e⟩ rs' o' → Valid w M rs' →
      o'.DepthLE w.depthLimit := fun hs' hV' => h _ M _ _ hπ he hc hs' hV'
  have hV0 : Valid w M [] := fun r hr => by simp at hr
  cases e with
  | self => exact (by
      have := hD (Step.self (c := w.ctx) (M := M) (Φ := Φ)) hV0
      cases this with
      | inst h => exact h)
  | binder k =>
    intro v hv
    exact hD (Step.binder (M := M) hv Forces.ready) hV0
  | given l fb =>
    intro v hv
    exact hD (Step.givenBound (M := M) (fb := fb) hv Forces.ready) hV0
  | apply f k args =>
    intro a ha
    have := hD (Step.apply (c := w.ctx) (M := M) (Φ := Φ) (f := f) (n := k) (args := args)) hV0
    cases this with
    | inst h =>
      cases h with
      | mk h => exact h (a.1, .pending a.2 Φ) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  | list es ty =>
    intro x hx
    have := hD (Step.list (c := w.ctx) (M := M) (Φ := Φ) (es := es) (ty := ty)) hV0
    cases this with
    | list h => exact h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  | map l b =>
    intro v ts hl hv j t ht
    have hVl : Valid w M [⟨Φ, l⟩] := by
      intro r hr o' hM
      simp only [List.mem_singleton] at hr
      subst hr
      exact hV _ (map_reads_list hs) o' hM
    have := hD (Step.map hl hv) hVl
    cases this with
    | list h =>
      refine h _ (List.mem_mapIdx.mpr ⟨j, (List.getElem?_eq_some_iff.mp ht).1, ?_⟩)
      rw [(List.getElem?_eq_some_iff.mp ht).2]
  | _ => trivial

/-- `WorldDepth` is exactly `NestRoom`. -/
theorem worldDepth_iff_nestRoom : WorldDepth w A ↔ NestRoom w A :=
  ⟨nestRoom_of_worldDepth, worldDepth_of_nestRoom⟩

end OutcomeReach

end Lemma.Ir
