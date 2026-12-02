module
public import Proofs.TypeSound.Main5
public import Proofs.PrimitiveSound

/-! Theorem 9, list keys: every key of a keyed table matches some values, and no
values match the keys of two of its rows; an `index` that gives a value holds the rows of every
element, in order; a `lookup` that gives a value gives the instance of the row whose key matches.

The statement holds for an answer whose entries are all reachable (swept, or read by a later entry):
an answer that `IsAnswer` alone describes may hold a place in a frame that no rule makes, whose
binder is a ready thunk of a keyed table with two conflicting rows. The proof needs no plan and no
request. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace ListKeysProof

/-! ## The rows of a keyed table: `index` and `lookup` -/

theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {l : List α} {r : List β}
    (h : (x :: l).mapM f = some r) : ∃ y r', f x = some y ∧ l.mapM f = some r' ∧ r = y :: r' := by
  simp only [List.mapM_cons] at h
  cases hx : f x with
  | none => rw [hx] at h; simp at h
  | some y =>
    rw [hx] at h
    cases hr : l.mapM f with
    | none => rw [hr] at h; simp at h
    | some r' =>
      rw [hr] at h
      simp at h
      exact ⟨y, r', rfl, rfl, h.symm⟩

theorem mapM_append_some {α β : Type} {f : α → Option β} {a b : List α} {r : List β}
    (h : (a ++ b).mapM f = some r) :
    ∃ ra rb, a.mapM f = some ra ∧ b.mapM f = some rb ∧ r = ra ++ rb := by
  induction a generalizing r with
  | nil => exact ⟨[], r, by simp, by simpa using h, by simp⟩
  | cons x a ih =>
    rw [List.cons_append] at h
    obtain ⟨y, r', hx, hr, rfl⟩ := mapM_cons_some h
    obtain ⟨ra, rb, h1, h2, h3⟩ := ih hr
    refine ⟨y :: ra, rb, ?_, h2, by simp [h3]⟩
    simp [List.mapM_cons, hx, h1]

theorem mapM_length_some {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons x l ih =>
    obtain ⟨y, r', hx, hr, rfl⟩ := mapM_cons_some h
    simp [ih hr]

theorem mapM_filterMap {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : l.filterMap f = r := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons x l ih =>
    obtain ⟨y, r', hx, hr, rfl⟩ := mapM_cons_some h
    simp [hx, ih hr]

theorem mapM_value_eq {os : List Outcome} {vs : List Value} (h : os.mapM Outcome.value? = some vs) :
    os = vs.map Outcome.val := by
  induction os generalizing vs with
  | nil => simp at h; subst h; rfl
  | cons o os ih =>
    obtain ⟨y, r', hx, hr, rfl⟩ := mapM_cons_some h
    cases o with
    | violation _ _ => simp [Outcome.value?] at hx
    | val v =>
      simp only [Outcome.value?, Option.some.injEq] at hx
      subst hx
      simp [ih hr]

theorem gets_length {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem keyPlaces_length {P : Program} {j : Instance} {ps : List Place}
    (h : keyPlaces P j = some ps) : P.keyLen j.definition = some ps.length := by
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  simp only [Program.keyLen, hD, Option.map_some]
  rw [← mapM_length_some hm]

/-- What `keyedOut` gives when it gives a keyed table: the rows that the values are, distinct, and
no key part that is a range containing no value. -/
theorem keyedOut_keyed {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value}
    {rows : List (Instance × List Value)} (h : keyedOut c Φ idx vs = some (.val (.keyed rows))) :
    c.prog.parseRows vs.length vs = some rows ∧ emptyParts rows = [] ∧ Distinct rows := by
  unfold keyedOut at h
  obtain ⟨rows', hp, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows' ≠ [] ∨ idx = true ∧ ¬ Distinct rows'
  · simp only [h1, ↓reduceIte] at hr
    unfold Ctx.raiseAll at hr
    obtain ⟨S, h', hS⟩ := violationOf_violation hr
    cases hS
  · simp only [h1, ↓reduceIte] at hr
    have h2 := not_or.mp h1
    by_cases h3 : Distinct rows'
    · simp only [h3, ↓reduceIte] at hr
      cases idx with
      | true =>
        simp only [↓reduceIte, Option.some.injEq, Outcome.val.injEq, Value.keyed.injEq] at hr
        subst hr
        exact ⟨hp, not_not.mp h2.1, h3⟩
      | false => simp at hr
    · simp only [h3, ↓reduceIte] at hr
      simp at hr

theorem keys_rows {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : ∀ (vs : List Value) (fuel : Nat) (rows : List (Instance × List Value)),
    os.mapM Outcome.value? = some vs → vs.length ≤ fuel → c.prog.parseRows fuel vs = some rows →
    ts.length = rows.length ∧ ∀ p ∈ ts.zip rows, ∃ rs' ps, Forces M p.1 rs' (.val (.inst p.2.1)) ∧
      keyPlaces c.prog p.2.1 = some ps ∧ Gets M ps (p.2.2.map Outcome.val) := by
  induction h with
  | nil =>
    intro vs fuel rows hm hl hp
    simp at hm
    subst hm
    cases fuel <;> simp [Program.parseRows] at hp <;> subst hp <;> simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro vs fuel rows hm hl hpr
    obtain ⟨y, r', hy, hr', rfl⟩ := mapM_cons_some hm
    simp only [Outcome.value?, Option.some.injEq] at hy
    subst hy
    obtain ⟨ra, rb, h1, h2, rfl⟩ := mapM_append_some hr'
    have hra : oks = ra.map Outcome.val := mapM_value_eq h1
    have hlen : c.prog.keyLen j.definition = some ra.length := by
      rw [keyPlaces_length hp, ← gets_length hk, hra]
      simp
    cases fuel with
    | zero => simp at hl
    | succ f =>
      simp only [Program.parseRows] at hpr
      rw [hlen] at hpr
      simp only [Option.bind_some, List.length_append, Nat.not_lt.mpr (Nat.le_add_right _ _),
        ↓reduceIte, List.take_left', List.drop_left'] at hpr
      obtain ⟨rest', hrest, rfl⟩ := Option.map_eq_some_iff.mp hpr
      have hl' : rb.length ≤ f := by simp at hl; omega
      obtain ⟨hlen', hF⟩ := ih rb f rest' h2 hl' hrest
      refine ⟨by simp [hlen'], ?_⟩
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨rt, ps, hf, hp, by rw [hra] at hk; simpa using hk⟩
      · exact hF p hp'
  | @none t rest o rt rr os hf hn hr ih =>
    intro vs fuel rows hm
    obtain ⟨y, r', hy, -, -⟩ := mapM_cons_some hm
    cases o with
    | val v => exact absurd rfl (hn v)
    | violation _ _ => simp [Outcome.value?] at hy

theorem index_rows {c : Ctx} {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place}
    {rows : List (Instance × List Value)} (h : Step c M ⟨Φ, .index l⟩ rs (.val (.keyed rows))) :
    ∃ v ts, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ ts.length = rows.length ∧
      ∀ p ∈ ts.zip rows, ∃ rs' ps, Forces M p.1 rs' (.val (.inst p.2.1)) ∧
        keyPlaces c.prog p.2.1 = some ps ∧ Gets M ps (p.2.2.map Outcome.val) := by
  cases h with
  | index hl hva hk ho =>
    rcases strict_cases ho with ⟨S, h', hS⟩ | ⟨vs, hm, hf⟩
    · cases hS
    · obtain ⟨hp, -, -⟩ := keyedOut_keyed hf
      exact ⟨_, _, hl, hva, keys_rows hk vs vs.length rows hm le_rfl hp⟩
  | indexNone hl hn => exact absurd rfl (hn _)

theorem lookup_row {c : Ctx} {M : Memo} {Φ : Frame} {t : Expr} {ks : List Expr} {rs : List Place}
    {j : Instance} (h : Step c M ⟨Φ, .lookup t ks⟩ rs (.val (.inst j))) :
    ∃ (rows : List (Instance × List Value)) (key : List Value) (vs : List Value),
      M ⟨Φ, t⟩ = some (.val (.keyed rows)) ∧ (j, key) ∈ rows ∧
      Gets M (ks.map fun k => ⟨Φ, k⟩) (vs.map Outcome.val) ∧
      ∃ ks, vs.mapM scOf = some ks ∧ List.Forall₂ partMatches key ks := by
  cases h with
  | lookup hg ho =>
    cases hg with
    | cons h0 hr =>
      rename_i o0 os'
      rcases strict_cases ho with ⟨S, h', hS⟩ | ⟨vs0, hm, hf⟩
      · cases hS
      · obtain ⟨y, r', hy, hr', rfl⟩ := mapM_cons_some hm
        cases o0 with
        | violation _ _ => simp [Outcome.value?] at hy
        | val v0 =>
          simp only [Outcome.value?, Option.some.injEq] at hy
          subst hy
          cases v0 <;> try (simp [lookupOut] at hf; done)
          rename_i rows
          simp only [lookupOut] at hf
          obtain ⟨ks', hks, hif⟩ := Option.map_eq_some_iff.mp hf
          split at hif
          · rename_i hex
            cases hif
            obtain ⟨key, hmem, hfa⟩ := hex.choose_spec
            refine ⟨rows, key, r', h0, hmem, ?_, ?_⟩
            · rw [← mapM_value_eq hr']; exact hr
            · exact ⟨ks', hks, hfa⟩
          · simp [Ctx.raise] at hif

/-! ## Clean values: no ready thunk holds a keyed table that is not one of `index` -/

mutual

/-- A value is clean when every keyed table in it, through ranges, ready thunks, instances and the
frames of pending thunks, has distinct rows and no key part that is a range containing no value. -/
inductive CleanV (P : Program) : Value → Prop where
  | bool (b : Bool) : CleanV P (.bool b)
  | num (q : ℚ) : CleanV P (.num q)
  | amt (q : ℚ) (m : Meas) : CleanV P (.amt q m)
  | text (s : List Nat) : CleanV P (.text s)
  | range {lo hi : Value} : CleanV P lo → CleanV P hi → CleanV P (.range lo hi)
  | list {ts : List Thunk} : (∀ t ∈ ts, CleanT P t) → CleanV P (.list ts)
  | inst {i : Instance} : CleanI P i → CleanV P (.inst i)
  | keyed {rows : List (Instance × List Value)} : Distinct rows →
      (∀ r ∈ rows, ∀ p ∈ r.2, ¬ EmptyPart p) → (∀ r ∈ rows, CleanI P r.1) →
      (∀ r ∈ rows, ∀ p ∈ r.2, CleanV P p) →
      (∀ r ∈ rows, P.keyLen r.1.definition = some r.2.length) → CleanV P (.keyed rows)

inductive CleanT (P : Program) : Thunk → Prop where
  | ready {v : Value} : CleanV P v → CleanT P (.ready v)
  | pending {e : Expr} {Φ : Frame} : CleanF P Φ → CleanT P (.pending e Φ)

inductive CleanI (P : Program) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} :
      (∀ a ∈ args, CleanT P a.2) → CleanI P (.mk d p args)

inductive CleanF (P : Program) : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {o : Option Nat} :
      CleanI P i → (∀ b ∈ bs, CleanT P b.1.1) → CleanF P (.mk i bs o)

end

/-- An outcome is clean: a violation, or a clean value. -/
def CleanO (P : Program) : Outcome → Prop
  | .val v => CleanV P v
  | .violation .. => True

/-- A memo is clean: a place in a clean frame has a clean outcome. -/
def SoundC (P : Program) (M : Memo) : Prop :=
  ∀ π o, M π = some o → CleanF P π.frame → CleanO P o

variable {P : Program}

theorem CleanF.instance' {Φ : Frame} (h : CleanF P Φ) : CleanI P Φ.instance := by
  cases h with | mk hi _ => exact hi

theorem CleanF.bound {Φ : Frame} (h : CleanF P Φ) : ∀ b ∈ Φ.bound, CleanT P b.1.1 := by
  cases h with | mk _ hb => exact hb

theorem CleanF.of_parts {Φ : Frame} (hi : CleanI P Φ.instance) (hb : ∀ b ∈ Φ.bound, CleanT P b.1.1) :
    CleanF P Φ := by
  cases Φ with | mk i bs o => exact CleanF.mk hi hb

theorem CleanF.binder {Φ : Frame} {k : Nat} {t : Thunk} (h : CleanF P Φ) (hk : Φ.binders[k]? = some t) :
    CleanT P t := by
  have hm : t ∈ Φ.binders := List.mem_of_getElem? hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  exact h.bound b hb

theorem CleanF.extend {op : Expr} {Φ : Frame} (h : CleanF P Φ) {t : Thunk} (ht : CleanT P t) (j : Nat) :
    CleanF P (Φ.extend op t j) := by
  refine CleanF.of_parts h.instance' ?_
  intro b hb
  simp only [Frame.extend, Frame.bound] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ht
  · exact h.bound b hb

theorem CleanI.frame {i : Instance} (h : CleanI P i) (l : Nat) : CleanF P (i.frame l) :=
  CleanF.mk h (by simp)

theorem CleanI.frameOf {i : Instance} (h : CleanI P i) (l : Option Nat) : CleanF P (i.frameOf l) :=
  CleanF.mk h (by simp)

theorem CleanI.sizeFrame {i : Instance} (h : CleanI P i) : CleanF P i.sizeFrame :=
  CleanF.mk h (by simp)

theorem CleanI.argument {i : Instance} {l : Nat} {t : Thunk} (h : CleanI P i)
    (ht : i.argument l = some t) : CleanT P t := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
  cases h with
  | mk hs => exact hs a (List.mem_of_find?_eq_some ha)

theorem CleanV.inst_inv {i : Instance} (h : CleanV P (.inst i)) : CleanI P i := by
  cases h with | inst hi => exact hi

theorem CleanV.list_inv {ts : List Thunk} (h : CleanV P (.list ts)) : ∀ t ∈ ts, CleanT P t := by
  cases h with | list ht => exact ht

theorem CleanV.asList_inv {v : Value} {ts : List Thunk} (h : CleanV P v) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, CleanT P t := by
  cases h with
  | list ht => simp only [Value.asList?, Option.some.injEq] at hv; subst hv; exact ht
  | keyed _ _ hi _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact CleanT.ready (CleanV.inst (hi r hr))
  | bool => simp [Value.asList?] at hv
  | num => simp [Value.asList?] at hv
  | amt => simp [Value.asList?] at hv
  | text => simp [Value.asList?] at hv
  | range => simp [Value.asList?] at hv
  | inst => simp [Value.asList?] at hv

theorem CleanV.range_inv {lo hi : Value} (h : CleanV P (.range lo hi)) : CleanV P lo ∧ CleanV P hi := by
  cases h with | range h1 h2 => exact ⟨h1, h2⟩

theorem CleanO.noValue {o : Outcome} (h : o.NoValue) : CleanO P o := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation _ _ => trivial

theorem CleanO.violation (S : List Source) (h : S ≠ []) : CleanO P (.violation S h) := trivial

theorem CleanO.raise (c : Ctx) (Φ : Frame) (r : Requirement) : CleanO P (c.raise Φ r) := trivial

theorem CleanO.of_violationOf {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    CleanO P o := by
  obtain ⟨S', h', rfl⟩ := violationOf_violation h
  trivial

theorem CleanV.of_flat : ∀ v : Value, v.Flat → CleanV P v
  | .bool b, _ => .bool b
  | .num q, _ => .num q
  | .amt q m, _ => .amt q m
  | .text s, _ => .text s
  | .range lo hi, h => .range (CleanV.of_flat lo h.1) (CleanV.of_flat hi h.2)
  | .list _, h => absurd h (by simp [Value.Flat])
  | .inst _, h => absurd h (by simp [Value.Flat])
  | .keyed _, h => absurd h (by simp [Value.Flat])

theorem places_clean {Φ : Frame} (hF : CleanF P Φ) (es : List Expr) :
    ∀ r ∈ es.map (fun e => (⟨Φ, e⟩ : Place)), CleanF P r.frame := by
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hF

theorem places_clean_f {α : Type} {Φ : Frame} (hF : CleanF P Φ) (es : List α) (f : α → Expr) :
    ∀ r ∈ es.map (fun x => (⟨Φ, f x⟩ : Place)), CleanF P r.frame := by
  intro r hr
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
  exact hF

theorem forces_clean {M : Memo} (hM : SoundC P M) {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (ht : CleanT P t) : CleanO P o ∧ ∀ r ∈ rs, CleanF P r.frame := by
  cases h with
  | ready =>
    cases ht with
    | ready hv => exact ⟨hv, by simp⟩
  | pending hm =>
    cases ht with
    | pending hf =>
      refine ⟨hM _ _ hm hf, ?_⟩
      intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact hf

theorem gets_clean {M : Memo} (hM : SoundC P M) {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) (hp : ∀ p ∈ ps, CleanF P p.frame) : ∀ o ∈ os, CleanO P o := by
  induction h with
  | nil => simp
  | @cons π ps o os hm hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hM _ _ hm (hp π (by simp))
    · exact ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) x hx

theorem getJunction_clean {M : Memo} (hM : SoundC P M) {b : Bool} {ps rs : List Place}
    {os : List Outcome} (h : GetJunction M b ps rs os) (hp : ∀ p ∈ ps, CleanF P p.frame) :
    (∀ r ∈ rs, CleanF P r.frame) ∧ ∀ o ∈ os, CleanO P o := by
  induction h with
  | nil => simp
  | @hit π ps o hm hd =>
    refine ⟨?_, ?_⟩
    · intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact hp _ (by simp)
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hM _ _ hm (hp π (by simp))
  | @next π ps rs o os hm hd hr ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hp _ (by simp)
      · exact ih1 r hr'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hM _ _ hm (hp π (by simp))
      · exact ih2 x hx

theorem chooses_clean {M : Memo} (hM : SoundC P M) {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) (hF : CleanF P Φ) :
    CleanO P o ∧ ∀ r ∈ rs, CleanF P r.frame := by
  induction h with
  | default hm => exact ⟨hM _ _ hm hF, by simpa using hF⟩
  | isTrue hc hb =>
    refine ⟨hM _ _ hb hF, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · rw [List.mem_singleton] at hr
      subst hr
      exact hF
  | isFalse hc hr ih =>
    refine ⟨ih.1, ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hF
    · exact ih.2 r hr'
  | other hc hn => exact ⟨CleanO.noValue hn, by simpa using hF⟩

theorem finds_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hF : CleanF c.prog Φ) : (∀ t ∈ ts, CleanT c.prog t) → CleanO c.prog o ∧ ∀ r ∈ rs, CleanF c.prog r.frame := by
  induction h with
  | nil => exact fun _ => ⟨CleanO.raise _ _ _, by simp⟩
  | isTrue hc h =>
    rename_i k t rest rt o
    intro hts
    obtain ⟨h1, h2⟩ := forces_clean hM h (hts t (by simp))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF.extend (hts t (by simp)) k
    · exact h2 r hr
  | isFalse hc hr ih =>
    rename_i k t rest rs o
    intro hts
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    refine ⟨ih1, ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hF.extend (hts t (by simp)) k
    · exact ih2 r hr'
  | other hc hn =>
    rename_i k t rest o
    intro hts
    refine ⟨CleanO.noValue hn, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hF.extend (hts t (by simp)) k

theorem elementPlaces_clean {op : Expr} {Φ : Frame} (hF : CleanF P Φ) {ts : List Thunk}
    (hts : ∀ t ∈ ts, CleanT P t) (e : Expr) : ∀ r ∈ elementPlaces op Φ ts e, CleanF P r.frame := by
  intro r hr
  unfold elementPlaces at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
  exact hF.extend (hts _ (List.getElem_mem hi)) _

theorem instanceAt_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {q : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt c M q i rs) : CleanI c.prog i ∧ ∀ r ∈ rs, CleanF c.prog r.frame := by
  induction h with
  | root hq => exact ⟨CleanI.mk (by simp), by simp⟩
  | app hi he h hp hq ih =>
    obtain ⟨ihi, ihr⟩ := ih
    refine ⟨(hM _ _ h (ihi.frameOf _)).inst_inv, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ihr r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact ihi.frameOf _
  | row hi hD hmm hm ht h hp hq ih =>
    obtain ⟨ihi, ihr⟩ := ih
    have hts := (hM _ _ hm (ihi.frame _)).list_inv
    obtain ⟨h1, h2⟩ := forces_clean hM h (hts _ (List.mem_of_getElem? ht))
    refine ⟨h1.inst_inv, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ihr r hr
      · rw [List.mem_singleton] at hr
        subst hr
        exact ihi.frame _
    · exact h2 r hr

theorem instancesAt_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {ks : List Key}
    {js : List Instance} {rs : List Place} (h : InstancesAt c M ks js rs) :
    (∀ j ∈ js, CleanI c.prog j) ∧ ∀ r ∈ rs, CleanF c.prog r.frame := by
  induction h with
  | nil => simp
  | cons h hr ih =>
    obtain ⟨h1, h2⟩ := instanceAt_clean hM h
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h1
      · exact ih.1 j hj
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact h2 r hr'
      · exact ih.2 r hr'

theorem pathRead_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {q : Key} {o : Outcome}
    {rs : List Place} (h : PathRead c M q o rs) : ∀ r ∈ rs, CleanF c.prog r.frame := by
  cases h with
  | inst hi _ => exact (instanceAt_clean hM hi).2
  | missing hi _ _ _ _ _ _ _ _ =>
    obtain ⟨ihi, ihr⟩ := instanceAt_clean hM hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ihr r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact ihi.frame _

theorem pathsRead_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsRead c M ks os rs) :
    ∀ r ∈ rs, CleanF c.prog r.frame := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact pathRead_clean hM hp r hr
    · exact ih r hr

theorem pathsRead_cleanO {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsRead c M ks os rs) :
    ∀ o ∈ os, CleanO c.prog o := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · cases hp with
      | inst hi _ => exact CleanV.inst (instanceAt_clean hM hi).1
      | missing => exact CleanO.raise _ _ _
    · exact ih o ho

theorem pathsReadW_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M w ks os rs) (hw : CleanO c.prog w) :
    (∀ r ∈ rs, CleanF c.prog r.frame) ∧ ∀ o ∈ os, CleanO c.prog o := by
  induction h with
  | nil => simp
  | read hok hp _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact pathRead_clean hM hp r hr
      · exact ih1 r hr
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · cases hp with
        | inst hi _ => exact CleanV.inst (instanceAt_clean hM hi).1
        | missing => exact CleanO.raise _ _ _
      · exact ih2 o ho
  | wrong hw' _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih1, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hw
    · exact ih2 o ho

theorem sizePlaces_clean {names : List (Nat × Nat)} {os : List Outcome}
    (hos : ∀ x ∈ os, CleanO P x) : ∀ p ∈ sizePlaces names os, CleanF P p.frame := by
  intro p hp
  obtain ⟨m, u, j, hj, rfl⟩ := sizePlaces_mem hp
  exact (hos _ hj).inst_inv.sizeFrame

/-! ## What the functions of the rules give -/

theorem strict_clean {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hos : ∀ x ∈ os, CleanO P x)
    (hf : ∀ vs, (∀ v ∈ vs, CleanV P v) → f vs = some o → CleanO P o) : CleanO P o := by
  rcases strict_cases h with ⟨S, h', rfl⟩ | ⟨vs, hm, hfv⟩
  · trivial
  · exact hf vs (fun v hv => hos _ ((mapM_value hm).2 v hv)) hfv

theorem needed_clean {os : List Outcome} {o : Outcome} (h : Outcome.needed os = some o) :
    CleanO P o := CleanO.of_violationOf h

theorem junction_clean {b : Bool} {os : List Outcome} {o : Outcome}
    (h : junction b os = some o) : CleanO P o := by
  unfold junction at h
  split_ifs at h with h1 h2
  · cases h; exact CleanV.bool _
  · cases h; exact CleanV.bool _
  · exact CleanO.of_violationOf h

theorem primOut_clean {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    (h : primOut c Φ op vs = some o) : CleanO c.prog o := by
  unfold primOut at h
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v =>
    subst hro
    exact CleanV.of_flat v (primitiveFlat_flat _ _ _ _ hr)
  | error cause =>
    subst hro
    exact CleanO.raise _ _ _

theorem rangeOut_clean {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, CleanV P v)
    (h : rangeOut vs = some o) : CleanO P o := by
  match vs, h with
  | [a, b], h =>
    simp only [rangeOut, Option.some.injEq] at h
    subst h
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    show CleanV P _
    unfold orderedRange
    split
    · exact CleanV.range hb ha
    · exact CleanV.range ha hb

theorem endOut_clean {u : Bool} {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, CleanV P v)
    (h : endOut u vs = some o) : CleanO P o := by
  match vs, h with
  | [.range lo hi], h =>
    simp only [endOut, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := (hs (.range lo hi) (by simp)).range_inv
    show CleanV P _
    cases u
    · exact h1
    · exact h2

theorem memberOut_clean {vs : List Value} {o : Outcome} (h : memberOut vs = some o) : CleanO P o := by
  unfold memberOut at h
  split at h
  · split at h
    · cases h; exact CleanV.bool _
    · simp at h
  · simp at h

theorem appendOut_clean {vs : List Value} {o : Outcome} (hs : ∀ v ∈ vs, CleanV P v)
    (h : appendOut vs = some o) : CleanO P o := by
  match vs, h with
  | [a, b], h =>
    simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have ha := (hs a (by simp)).asList_inv hx
    have hb := (hs b (by simp)).asList_inv hy
    refine CleanV.list ?_
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ha t ht
    · exact hb t ht

theorem keep_sub {ts : List Thunk} {vs : List Value} : ∀ t ∈ keep ts vs, t ∈ ts := by
  intro t ht
  unfold keep at ht
  obtain ⟨p, hp, hpt⟩ := List.mem_filterMap.mp ht
  split at hpt
  · cases hpt
    exact (List.of_mem_zip hp).1
  · simp at hpt

theorem insertStable_mem {d : Bool} {x y : Value × Thunk} {l : List (Value × Thunk)}
    (h : y ∈ insertStable d x l) : y = x ∨ y ∈ l := by
  induction l with
  | nil => simpa [insertStable] using h
  | cons z l ih =>
    unfold insertStable at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (by simp)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (by simp)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h

theorem sortThunks_sub {d : Bool} {ts : List Thunk} {ks : List Value} :
    ∀ t ∈ sortThunks d ts ks, t ∈ ts := by
  intro t ht
  unfold sortThunks at ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  have key : ∀ (l : List (Value × Thunk)) (acc : List (Value × Thunk)),
      (∀ z ∈ acc, z.2 ∈ ts) → (∀ z ∈ l, z.2 ∈ ts) →
      ∀ z ∈ l.foldl (fun acc x => insertStable d x acc) acc, z.2 ∈ ts := by
    intro l
    induction l with
    | nil => intro acc ha _ z hz; exact ha z hz
    | cons x l ih =>
      intro acc ha hl z hz
      refine ih _ ?_ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) z hz
      intro w hw
      rcases insertStable_mem hw with rfl | hw
      · exact hl _ (by simp)
      · exact ha w hw
  exact key _ [] (by simp) (fun z hz => (List.of_mem_zip hz).2) y hy

theorem topOut_clean {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, CleanV c.prog v) (h : topOut c Φ vs = some o) : CleanO c.prog o := by
  match vs, h with
  | [l, .num q], h =>
    simp only [topOut, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, h⟩ := h
    split_ifs at h
    · cases h
      have := (hs l (by simp)).asList_inv hts
      exact CleanV.list (fun t ht => this t (List.mem_of_mem_take ht))
    · cases h
      exact CleanO.raise _ _ _

theorem foldOut_clean {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} :
    ∀ {acc : Value} {o : Outcome}, CleanV c.prog acc → foldOut c Φ op acc vs = some o → CleanO c.prog o := by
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
      | ok r' => exact ih (CleanV.of_flat r' (primitiveFlat_flat _ _ _ _ hap)) h
      | error cause => simp only [Option.some.injEq] at h; subst h; exact CleanO.raise _ _ _

theorem sumOut_clean {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : CleanO c.prog o := by
  unfold sumOut at h
  obtain ⟨z, hz, hf⟩ := Option.bind_eq_some_iff.mp h
  refine foldOut_clean ?_ hf
  unfold zeroOf at hz
  split at hz
  all_goals first
    | (cases hz; first | exact CleanV.num _ | exact CleanV.amt _ _)
    | simp at hz

theorem productOut_clean {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, CleanV c.prog v) (h : productOut c Φ vs = some o) : CleanO c.prog o := by
  match vs, h with
  | [], h => simp only [productOut, Option.some.injEq] at h; subst h; exact CleanO.raise _ _ _
  | v :: vs, h => exact foldOut_clean (hs v (by simp)) h

theorem unitOut_clean {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : CleanO c.prog o := by
  unfold unitOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at hro with hz
  cases hp : unitProduct 1 (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact CleanO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact CleanV.amt _ _

theorem suppliedOut_clean {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n exps dim vs = some o) : CleanO c.prog o := by
  unfold suppliedOut at h
  obtain ⟨qs, hq, hro⟩ := Option.bind_eq_some_iff.mp h
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hro
    exact absurd hro (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hro
  cases hp : suppliedProduct n (qs.zip exps) with
  | error cause => rw [hp] at hro; cases hro; exact CleanO.raise _ _ _
  | ok p => rw [hp] at hro; cases hro; exact CleanV.amt _ _

theorem sizeOut_clean {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) (hoe : CleanO c.prog oe) : CleanO c.prog o := by
  cases oe with
  | violation S hS => simp only [sizeOut, Option.some.injEq] at h; subst h; exact hoe
  | val v =>
    simp only [sizeOut] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact CleanO.raise _ _ _
      · simp only [Option.some.injEq] at h; subst h; exact hoe
    · simp at h

theorem ratioOut_clean {c : Ctx} {Φ : Frame} {n : ℚ} {u : RatioUnit} {o : Outcome}
    (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
      | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) : CleanO c.prog o := by
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
  have h := primOut_clean hr
  subst hro
  cases r with
  | val v => cases v <;> first | exact CleanV.amt _ _ | exact h
  | violation _ _ => exact h

theorem CleanV.keyed_inv {rows : List (Instance × List Value)} (h : CleanV P (.keyed rows)) :
    Distinct rows ∧ (∀ r ∈ rows, ∀ p ∈ r.2, ¬ EmptyPart p) ∧ (∀ r ∈ rows, CleanI P r.1) ∧
      (∀ r ∈ rows, ∀ p ∈ r.2, CleanV P p) ∧
      ∀ r ∈ rows, P.keyLen r.1.definition = some r.2.length := by
  cases h with | keyed h1 h2 h3 h4 h5 => exact ⟨h1, h2, h3, h4, h5⟩

theorem parseRows_clean {P : Program} (fuel : Nat) :
    ∀ (vs : List Value) (rows : List (Instance × List Value)), (∀ v ∈ vs, CleanV P v) →
    P.parseRows fuel vs = some rows → ∀ r ∈ rows, CleanI P r.1 ∧ (∀ p ∈ r.2, CleanV P p) ∧
      P.keyLen r.1.definition = some r.2.length := by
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
        obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
        by_cases hlt : vs.length < n
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hr with rfl | hr
          · refine ⟨(hs _ (by simp)).inst_inv, fun p hp =>
              hs p (List.mem_cons_of_mem _ (List.mem_of_mem_take hp)), ?_⟩
            simp only [List.length_take]
            rw [hn]
            congr 2
            omega
          · exact ih _ rest (fun v hv => hs v (List.mem_cons_of_mem _ (List.mem_of_mem_drop hv)))
              hrest r hr
      | _ => simp [Program.parseRows] at h

theorem keyedOut_clean {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, CleanV c.prog v) (h : keyedOut c Φ idx vs = some o) : CleanO c.prog o := by
  unfold keyedOut at h
  obtain ⟨rows, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ idx = true ∧ ¬ Distinct rows
  · simp only [h1, ↓reduceIte] at hr
    exact CleanO.of_violationOf hr
  · simp only [h1, ↓reduceIte] at hr
    by_cases h3 : Distinct rows
    · simp only [h3, ↓reduceIte] at hr
      cases idx with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact CleanV.bool _
      | true =>
        simp only [↓reduceIte, Option.some.injEq] at hr
        subst hr
        have hc := parseRows_clean _ vs rows hs hp
        have he : emptyParts rows = [] := not_not.mp (not_or.mp h1).1
        refine CleanV.keyed h3 ?_ (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2.1)
          (fun r hr => (hc r hr).2.2)
        intro r hr p hpr hE
        have : p ∈ emptyParts rows :=
          List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r, hr, hpr⟩, by simpa using hE⟩
        rw [he] at this
        simp at this
    · simp only [h3, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      exact CleanV.bool _

theorem lookupOut_clean {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hs : ∀ v ∈ vs, CleanV c.prog v) (h : lookupOut c Φ vs = some o) : CleanO c.prog o := by
  match vs, h with
  | .keyed rows :: vs, h =>
    simp only [lookupOut] at h
    obtain ⟨ks', hks, hif⟩ := Option.map_eq_some_iff.mp h
    split at hif
    · rename_i hex
      subst hif
      obtain ⟨key, hmem, hfa⟩ := hex.choose_spec
      exact CleanV.inst ((hs _ (by simp)).keyed_inv.2.2.1 _ hmem)
    · subst hif
      exact CleanO.raise _ _ _

theorem keyPlaces_clean {P : Program} {j : Instance} {ps : List Place} (hj : CleanI P j)
    (h : keyPlaces P j = some ps) : ∀ p ∈ ps, CleanF P p.frame := by
  intro p hp
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, hr⟩ := FRFoldKeyed.mapM_mem hm p hp
  obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.mp hr
  exact hj.frame l

theorem keys_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    (∀ t ∈ ts, CleanT c.prog t) → (∀ r ∈ rs, CleanF c.prog r.frame) ∧ ∀ o ∈ os, CleanO c.prog o := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro hts
    obtain ⟨h1, h2⟩ := forces_clean hM hf (hts t (by simp))
    have hj := h1.inst_inv
    have hpc := keyPlaces_clean hj hp
    have hoks := gets_clean hM hk hpc
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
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
    obtain ⟨h1, h2⟩ := forces_clean hM hf (hts t (by simp))
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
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

theorem readsSup_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {Φ : Frame} {i : Instance} {l : Nat}
    {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    CleanO c.prog o ∧ ∀ r ∈ rs, CleanF c.prog r.frame := by
  cases h with
  | wrong _ => exact ⟨CleanO.raise _ _ _, by simp⟩
  | bool => exact ⟨CleanV.bool _, by simp⟩
  | num _ => exact ⟨CleanV.num _, by simp⟩
  | text _ => exact ⟨CleanV.text _, by simp⟩
  | amount hs hj hg ho =>
    obtain ⟨hrj, hoj⟩ := pathsReadW_clean hM hj (CleanO.raise _ _ _)
    have hos := gets_clean hM hg (sizePlaces_clean hoj)
    refine ⟨strict_clean ho ?_ (fun vs _ hf => suppliedOut_clean hf), ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hoj x hx
      · exact hos x hx
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hrj r hr
    · exact sizePlaces_clean hoj r hr
  | ratio hs ho => exact ⟨ratioOut_clean ho, by simp⟩
  | range hs ha hb ho =>
    obtain ⟨ha1, ha2⟩ := readsSup_clean hM ha
    obtain ⟨hb1, hb2⟩ := readsSup_clean hM hb
    refine ⟨strict_clean ho ?_ (fun vs hvs hf => rangeOut_clean hvs hf), ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha1
      · rw [List.mem_singleton] at hx
        subst hx
        exact hb1
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ha2 r hr
      · exact hb2 r hr
  | list hs hr ho =>
    obtain ⟨h1, h2⟩ := readsItems_clean hM hr
    refine ⟨strict_clean ho h1 ?_, h2⟩
    intro vs hvs hf
    simp only [Option.some.injEq] at hf
    subst hf
    refine CleanV.list ?_
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact CleanT.ready (hvs v hv)
  | rowsInst hS =>
    refine ⟨CleanV.list ?_, by simp⟩
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact CleanT.ready (CleanV.inst (CleanI.mk (by simp)))
  | rowsRow =>
    refine ⟨CleanV.list ?_, by simp⟩
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact CleanT.ready (CleanV.inst (CleanI.mk (by simp)))

theorem readsItems_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {Φ : Frame} {i : Instance} {l : Nat}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) :
    (∀ o ∈ os, CleanO c.prog o) ∧ ∀ r ∈ rs, CleanF c.prog r.frame := by
  cases h with
  | nil => simp
  | cons hx hr =>
    obtain ⟨h1, h2⟩ := readsSup_clean hM hx
    obtain ⟨ih1, ih2⟩ := readsItems_clean hM hr
    refine ⟨?_, ?_⟩
    · intro x hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact h1
      · exact ih1 x hx'
    · intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact h2 r hr'
      · exact ih2 r hr'

end

theorem mapM_inst_clean {os : List Outcome} {js : List Instance} (hos : ∀ x ∈ os, CleanO P x)
    (hj : os.mapM Outcome.inst? = some js) : ∀ j ∈ js, CleanI P j := by
  intro j hj'
  obtain ⟨x, hx, hxj⟩ := FRFoldKeyed.mapM_mem hj j hj'
  cases x with
  | val v =>
    cases v <;> simp [Outcome.inst?] at hxj
    subst hxj
    exact (hos _ hx).inst_inv
  | violation _ _ => simp [Outcome.inst?] at hxj

/-- The rule of a place in a clean frame, read in a clean memo, gives a clean outcome and reads
places in clean frames. -/
theorem step_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {π : Place} {rs : List Place}
    {o : Outcome} (hF : CleanF c.prog π.frame) (h : Step c M π rs o) :
    CleanO c.prog o ∧ ∀ r ∈ rs, CleanF c.prog r.frame := by
  obtain ⟨Φ, e⟩ := π
  change CleanF c.prog Φ at hF
  cases h with
  | boolean => exact ⟨CleanV.bool _, by simp⟩
  | number => exact ⟨CleanV.num _, by simp⟩
  | text => exact ⟨CleanV.text _, by simp⟩
  | self => exact ⟨CleanV.inst hF.instance', by simp⟩
  | name hD hm h =>
    exact ⟨hM _ _ h (hF.instance'.frame _), by simpa using hF.instance'.frame _⟩
  | binder ht h => exact forces_clean hM h (hF.binder ht)
  | project he hD hm h =>
    have hj := (hM _ _ he hF).inst_inv
    refine ⟨hM _ _ h (hj.frame _), ?_⟩
    simp [hF, hj.frame _]
  | projectNone he hn => exact ⟨CleanO.noValue hn, by simpa using hF⟩
  | apply =>
    refine ⟨CleanV.inst (CleanI.mk ?_), by simp⟩
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact CleanT.pending hF
  | givenBound hb h => exact forces_clean hM h (hF.instance'.argument hb)
  | givenSupplied hb hD hm hr h => exact readsSup_clean hM h
  | givenFallback hb hr h => exact ⟨hM _ _ h hF, by simpa using hF⟩
  | givenPresent hb hr => exact ⟨CleanO.raise _ _ _, by simp⟩
  | sizeOf hΦ hD he h ho => exact ⟨sizeOut_clean ho (hM _ _ h hF), by simpa using hF⟩
  | unit h hs ho =>
    have hos := gets_clean hM h (places_clean_f hF _ _)
    have hosS := gets_clean hM hs (sizePlaces_clean hos)
    refine ⟨strict_clean ho ?_ (fun vs _ hf => unitOut_clean hf), ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hos x hx
      · exact hosS x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact places_clean_f hF _ _ r hr
      · exact sizePlaces_clean hos r hr
  | prim h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (places_clean hF _))
      (fun vs _ hf => primOut_clean hf), places_clean hF _⟩
  | range h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (by simp [hF]))
      (fun vs hvs hf => rangeOut_clean hvs hf), by simp [hF]⟩
  | lower h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (by simp [hF]))
      (fun vs hvs hf => endOut_clean hvs hf), by simp [hF]⟩
  | upper h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (by simp [hF]))
      (fun vs hvs hf => endOut_clean hvs hf), by simp [hF]⟩
  | member h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (by simp [hF]))
      (fun vs hvs hf => memberOut_clean hf), by simp [hF]⟩
  | and h ho =>
    exact ⟨junction_clean ho, (getJunction_clean hM h (places_clean hF _)).1⟩
  | or h ho =>
    exact ⟨junction_clean ho, (getJunction_clean hM h (places_clean hF _)).1⟩
  | choose h => exact chooses_clean hM h hF
  | violate h ho =>
    refine ⟨strict_clean ho (gets_clean hM h (places_clean hF _)) ?_, places_clean hF _⟩
    intro vs _ hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact CleanO.raise _ _ _
  | list =>
    refine ⟨CleanV.list ?_, by simp⟩
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact CleanT.pending hF
  | append h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (by simp [hF]))
      (fun vs hvs hf => appendOut_clean hvs hf), by simp [hF]⟩
  | map hl hva =>
    have hts := (hM _ _ hl hF).asList_inv hva
    refine ⟨CleanV.list ?_, by simp [hF]⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact CleanT.pending (hF.extend (hts _ (List.getElem_mem hi)) _)
  | mapNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | filter hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_clean (op := op) hF hts
    refine ⟨strict_clean ho (gets_clean hM h (hep _ _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact CleanV.list (fun t ht => hts t (keep_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ _ r hr
  | filterNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | sort hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_clean (op := op) hF hts
    refine ⟨strict_clean ho (gets_clean hM h (hep _ _)) ?_, ?_⟩
    · intro vs _ hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact CleanV.list (fun t ht => hts t (sortThunks_sub t ht))
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact hep _ _ r hr
  | sortNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | find hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := finds_clean hM h hF hts
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | findNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | any hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_clean hM h (elementPlaces_clean hF hts _)
    refine ⟨junction_clean ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | anyNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | all hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, -⟩ := getJunction_clean hM h (elementPlaces_clean hF hts _)
    refine ⟨junction_clean ho, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | allNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | sum hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_clean (op := op) hF hts
    refine ⟨strict_clean ho (gets_clean hM h (hep _ _)) (fun vs _ hf => sumOut_clean hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ _ r hr
  | sumNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | product hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    have hep := fun op => elementPlaces_clean (op := op) hF hts
    refine ⟨strict_clean ho (gets_clean hM h (hep _ _))
      (fun vs hvs hf => productOut_clean hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hep _ _ r hr
  | productNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | top h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (by simp [hF]))
      (fun vs hvs hf => topOut_clean hvs hf), by simp [hF]⟩
  | first hl hva h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := forces_clean hM h (hts _ (by simp))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | firstEmpty hl _ => exact ⟨CleanO.raise _ _ _, by simp [hF]⟩
  | firstNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | last hl hva ht h =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := forces_clean hM h (hts _ (List.mem_of_getLast? ht))
    refine ⟨h1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h2 r hr
  | lastEmpty hl _ => exact ⟨CleanO.raise _ _ _, by simp [hF]⟩
  | lastNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | unique hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_clean hM h hts
    refine ⟨strict_clean ho h2 (fun vs hvs hf => keyedOut_clean hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | uniqueNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | index hl hva h ho =>
    have hts := (hM _ _ hl hF).asList_inv hva
    obtain ⟨h1, h2⟩ := keys_clean hM h hts
    refine ⟨strict_clean ho h2 (fun vs hvs hf => keyedOut_clean hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact h1 r hr
  | indexNone hl hn => exact ⟨CleanO.noValue hn, by simp [hF]⟩
  | lookup h ho =>
    exact ⟨strict_clean ho (gets_clean hM h (places_clean hF (_ :: _)))
      (fun vs hvs hf => lookupOut_clean hvs hf), places_clean hF (_ :: _)⟩

/-! ## Every entry of a reachable answer is in a clean frame -/

theorem soundC_take {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    ∀ i, SoundC c.prog (Memo.ofEntries (es.take i)) := by
  intro i
  induction i with
  | zero =>
    intro π o h
    simp [Memo.ofEntries] at h
  | succ i ih =>
    by_cases hi : i < es.length
    · have he : es[i]? = some es[i] := by simp [hi]
      have hstep := hA.2 i es[i] he
      rw [List.take_add_one, he]
      intro π o hπ hF
      simp only [Option.toList_some] at hπ
      rcases Memo.ofEntries_snoc hπ with h1 | ⟨h1, h2⟩
      · exact ih π o h1 hF
      · subst h1
        subst h2
        exact (step_clean ih hF hstep).1
    · have h1 : es.length ≤ i := by omega
      rw [List.take_of_length_le h1] at ih
      rw [List.take_of_length_le (by omega)]
      exact ih

theorem root_clean {c : Ctx} {π : Place} (h : c.RootPlace π) : CleanF c.prog π.frame := by
  obtain ⟨D, m, hD, hm, rfl⟩ := h
  exact (CleanI.mk (by simp) : CleanI c.prog c.rootInstance).frame _

theorem CleanT.frame_of_eq {t : Thunk} {e : Expr} {Φ : Frame} (h : CleanT P t)
    (he : t = .pending e Φ) : CleanF P Φ := by
  subst he
  cases h with
  | pending hf => exact hf

theorem CleanT.value_of_eq {t : Thunk} {v : Value} (h : CleanT P t) (he : t = .ready v) :
    CleanV P v := by
  subst he
  cases h with
  | ready hv => exact hv

theorem CleanV.inst_of_eq {v : Value} {j : Instance} (h : CleanV P v) (hj : v = .inst j) :
    CleanI P j := by
  subst hj
  exact h.inst_inv

mutual

theorem swept_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {π : Place} (h : Swept c M π) :
    CleanF c.prog π.frame :=
  match π, h with
  | _, .root hr => root_clean hr
  | _, .list hπ hv ht he =>
    ((hM _ _ hv (swept_clean hM hπ)).list_inv _ ht).frame_of_eq he
  | _, .inst _ hv hj _ _ => ((sweptValue_clean hM hv).inst_of_eq hj).frame _

theorem sweptValue_clean {c : Ctx} {M : Memo} (hM : SoundC c.prog M) {v : Value}
    (h : SweptValue c M v) : CleanV c.prog v :=
  match v, h with
  | _, .place hπ hv => hM _ _ hv (swept_clean hM hπ)
  | _, .ready hl ht hr => ((sweptValue_clean hM hl).list_inv _ ht).value_of_eq hr
  | _, .row hk hr => CleanV.inst ((sweptValue_clean hM hk).keyed_inv.2.2.1 _ hr)

end

/-- Every entry of an answer that is swept, or read by a later entry, is in a clean frame. -/
theorem clean_all {c : Ctx} {es : List Entry} (hA : IsAnswer c es)
    (hR : ∀ (i : Nat) (e : Entry), es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → CleanF c.prog e.place.frame := by
  have hfull : SoundC c.prog (Memo.ofEntries es) := by
    have := soundC_take hA es.length
    rwa [List.take_length] at this
  have key : ∀ k i e, es.length - i ≤ k → es[i]? = some e → CleanF c.prog e.place.frame := by
    intro k
    induction k with
    | zero =>
      intro i e hk he
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
    | succ k ih =>
      intro i e hk he
      rcases hR i e he with hsw | ⟨j, e1, e2, hij, h1, h2, hr⟩
      · exact swept_clean hfull hsw
      · have h1' : e1 = e := by rw [he] at h1; exact (Option.some.inj h1).symm
        subst h1'
        have hf2 := ih j e2 (by
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega) h2
        exact (step_clean (soundC_take hA j) hf2 (hA.2 j e2 h2)).2 _ hr
  intro i e he
  exact key es.length i e (Nat.sub_le _ _) he

/-- **List keys** for an answer whose entries are swept or read by a later entry. -/
theorem listKeys_of_reachable {c : Ctx} {es : List Entry} (hA : IsAnswer c es)
    (hR : ∀ (i : Nat) (e : Entry), es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    ListKeys c.prog es := by
  intro i e he
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro rows ho
    have hF := clean_all hA hR i e he
    have hc := (step_clean (soundC_take hA i) hF (hA.2 i e he)).1
    rw [ho] at hc
    obtain ⟨hd, hne, -, -, -⟩ := CleanV.keyed_inv hc
    exact ⟨hd, hne⟩
  · intro Φ l rows hp ho
    have hstep : Step c (Memo.ofEntries (es.take i)) ⟨Φ, .index l⟩ e.reads (.val (.keyed rows)) := by
      have := hA.2 i e he
      rwa [hp, ho] at this
    exact index_rows hstep
  · intro Φ t ks j hp ho
    have hstep : Step c (Memo.ofEntries (es.take i)) ⟨Φ, .lookup t ks⟩ e.reads (.val (.inst j)) := by
      have := hA.2 i e he
      rwa [hp, ho] at this
    exact lookup_row hstep

/-- The rows of a keyed table of a reachable answer: the key of a row has the length of the key of
its definition. -/
theorem keyLens_of_reachable {c : Ctx} {es : List Entry} (hA : IsAnswer c es)
    (hR : ∀ (i : Nat) (e : Entry), es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i)
    (i : Nat) (e : Entry) (he : es[i]? = some e) (rows : List (Instance × List Value))
    (ho : e.outcome = .val (.keyed rows)) :
    ∀ r ∈ rows, c.prog.keyLen r.1.definition = some r.2.length := by
  have hF := clean_all hA hR i e he
  have hc := (step_clean (soundC_take hA i) hF (hA.2 i e he)).1
  rw [ho] at hc
  exact (CleanV.keyed_inv hc).2.2.2.2

end ListKeysProof

/-- **Theorem 9, list keys**: for every answer of a sweep, every key of a keyed
table matches some values, and no values match the keys of two of its rows; an `index` that gives a
value holds the rows of every element, in order; a `lookup` that gives a value gives the instance of
the row whose key matches. It needs the reachability of the entries that the law of the sweep gives,
and no plan, no request and no evidence. -/
theorem listKeys {c : Ctx} {bound : Nat} {es : List Entry} (hL : SweepLaw c bound es) :
    ListKeys c.prog es :=
  ListKeysProof.listKeys_of_reachable hL.1 hL.2.2.2

/-- The same for an answer of `eval`: its entries are for root places or read by a later one. -/
theorem listKeys_eval {c : Ctx} {bound : Nat} {es : List Entry} (hL : EvalLaw c bound es) :
    ListKeys c.prog es := by
  refine ListKeysProof.listKeys_of_reachable hL.1 ?_
  intro i e he
  rcases hL.2.2.2 i e he with hr | hr
  · exact Or.inl (Swept.root hr)
  · exact Or.inr hr

end Lemma.Ir
