module
public import Proofs.BoundNodes

/-! The totals of the length bound (`Long`, `Program.bound`), the local part: how many elements the value of
a place holds, from what its rule reads. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-- The memo of the first `k` entries of an answer. -/
noncomputable def memoAt (es : List Entry) (k : Nat) : Memo := Memo.ofEntries (es.take k)

theorem memoAt_mono {es : List Entry} {j k : Nat} (h : j ≤ k) {π : Place} {o : Outcome}
    (hj : memoAt es j π = some o) : memoAt es k π = some o := by
  unfold memoAt Memo.ofEntries at hj ⊢
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add]
  rcases hf : (es.take j).find? (·.place = π) with _ | e
  · rw [hf] at hj; simp at hj
  · rw [hf] at hj
    rw [List.find?_append, hf]
    simpa using hj

theorem lenOf_mono {M M' : Memo} (h : ∀ π o, M π = some o → M' π = some o) (π : Place) :
    lenOf (M π) ≤ lenOf (M' π) := by
  rcases hM : M π with _ | o
  · simp [lenOf]
  · rw [h π o hM]

theorem lenOf_memoAt {es : List Entry} {j k : Nat} (h : j ≤ k) (π : Place) :
    lenOf (memoAt es j π) ≤ lenOf (memoAt es k π) :=
  lenOf_mono (fun _ _ hh => memoAt_mono h hh) π

theorem memoAt_le_full {es : List Entry} {k : Nat} {π : Place} {o : Outcome}
    (h : memoAt es k π = some o) : Memo.ofEntries es π = some o := by
  unfold memoAt Memo.ofEntries at h
  unfold Memo.ofEntries
  rcases hf : (es.take k).find? (·.place = π) with _ | e
  · rw [hf] at h; simp at h
  · rw [hf] at h
    conv_lhs => rw [← List.take_append_drop k es]
    rw [List.find?_append, hf]
    simpa using h

theorem lenOf_memoAt_le_full {es : List Entry} (k : Nat) (π : Place) :
    lenOf (memoAt es k π) ≤ lenOf (Memo.ofEntries es π) :=
  lenOf_mono (fun _ _ hh => memoAt_le_full hh) π

theorem memoAt_length {es : List Entry} : memoAt es es.length = Memo.ofEntries es := by
  unfold memoAt; rw [List.take_length]

/-- An outcome of the memo of the first `k + 1` entries is that of an entry, whose rule reads the
memo of the entries before it, which the memo of the first `k` holds. -/
theorem step_of_memo {c : Ctx} {es : List Entry} (hA : IsAnswer c es) {k : Nat} {π : Place}
    {o : Outcome} (h : memoAt es (k + 1) π = some o) :
    ∃ j ≤ k, ∃ rs, Step c (memoAt es j) π rs o := by
  unfold memoAt Memo.ofEntries at h
  rcases hf : (es.take (k + 1)).find? (·.place = π) with _ | e
  · rw [hf] at h; simp at h
  · rw [hf] at h
    obtain ⟨hp, i, hi, hie, -⟩ := List.find?_eq_some_iff_getElem.mp hf
    simp only [List.length_take, lt_min_iff] at hi
    have hget : es[i]? = some e := by
      rw [List.getElem?_eq_getElem hi.2]
      simpa using hie
    have hstep := hA.2 i e hget
    have hpe : e.place = π := by simpa using hp
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    subst hpe
    exact ⟨i, by omega, e.reads, hstep⟩

theorem strict_val {os : List Outcome} {f : List Value → Option Outcome} {v : Value}
    (h : strict os f = some (.val v)) : ∃ vs, os = vs.map Outcome.val ∧ f vs = some (.val v) := by
  unfold strict at h
  by_cases hall : os.all Outcome.IsVal = true
  · simp only [hall] at h
    obtain ⟨vs, hvs, hf⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨vs, ?_, hf⟩
    clear hf h
    induction os generalizing vs with
    | nil => simp at hvs; subst hvs; rfl
    | cons o os ih =>
      rw [List.all_cons, Bool.and_eq_true] at hall
      cases o with
      | violation S hS => simp [Outcome.IsVal] at hall
      | val w =>
        rw [List.mapM_cons] at hvs
        simp only [Outcome.value?, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hvs
        obtain ⟨ws, hws, hw⟩ := Option.bind_eq_some_iff.mp hvs
        simp only [Option.some.injEq] at hw
        subst hw
        simp only [List.map_cons, List.cons.injEq, true_and]
        exact ih hall.2 ws hws
  · split at h
    · exact absurd ‹_› hall
    · unfold Outcome.combined violationOf at h
      split at h <;> simp at h

theorem gets_cons {M : Memo} {p : Place} {ps : List Place} {os : List Outcome}
    (h : Gets M (p :: ps) os) : ∃ o os', os = o :: os' ∧ M p = some o ∧ Gets M ps os' := by
  cases h with
  | cons h hr => exact ⟨_, _, rfl, h, hr⟩

theorem gets_two {M : Memo} {p q : Place} {os : List Outcome} (h : Gets M [p, q] os) :
    ∃ o₁ o₂, os = [o₁, o₂] ∧ M p = some o₁ ∧ M q = some o₂ := by
  obtain ⟨o₁, os', rfl, h1, h'⟩ := gets_cons h
  obtain ⟨o₂, os'', rfl, h2, h''⟩ := gets_cons h'
  cases h''
  exact ⟨o₁, o₂, rfl, h1, h2⟩

theorem lenOf_val (v : Value) : lenOf (some (.val v)) = ((v.asList?).map List.length).getD 0 := rfl

theorem lenOf_noValue {o : Outcome} (h : o.NoValue) : lenOf (some o) = 0 := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation S hS => rfl

theorem lenOf_none : lenOf none = 0 := rfl

theorem lenOf_asList {v : Value} {ts : List Thunk} (h : v.asList? = some ts) :
    lenOf (some (.val v)) = ts.length := by
  simp [lenOf, h]

theorem len_read {es : List Entry} {j k : Nat} (hjk : j ≤ k) {π : Place} {v : Value}
    {ts : List Thunk} (hm : memoAt es j π = some (.val v)) (hv : v.asList? = some ts) :
    ts.length ≤ lenOf (memoAt es k π) := by
  have := lenOf_memoAt (es := es) hjk π
  rw [hm, lenOf_asList hv] at this
  exact this

theorem loc_append {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (x y : Expr) : lenOf (memoAt es (k + 1) ⟨Φ, .append x y⟩) ≤
      lenOf (memoAt es k ⟨Φ, x⟩) + lenOf (memoAt es k ⟨Φ, y⟩) := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .append x y⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | append h ho =>
      obtain ⟨o₁, o₂, rfl, h1, h2⟩ := gets_two h
      cases o with
      | violation S hS => simp [lenOf]
      | val w =>
        obtain ⟨vs, hvs, hf⟩ := strict_val ho
        match vs, hvs with
        | [v₁, v₂], hvs =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
          obtain ⟨rfl, rfl⟩ := hvs
          simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff,
            Outcome.val.injEq] at hf
          obtain ⟨xs, hxs, ys, hys, rfl⟩ := hf
          have a1 := len_read hj h1 hxs
          have a2 := len_read hj h2 hys
          simp only [lenOf_asList (v := .list (xs ++ ys)) (ts := xs ++ ys) rfl, List.length_append]
          omega
        | [], hvs => simp at hvs
        | [_], hvs => simp at hvs
        | _ :: _ :: _ :: _, hvs => simp at hvs

theorem loc_map {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l body : Expr) : lenOf (memoAt es (k + 1) ⟨Φ, .map l body⟩) ≤ lenOf (memoAt es k ⟨Φ, l⟩) := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .map l body⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | map hl hv =>
      have := len_read hj hl hv
      simpa [lenOf_asList (v := .list _) (ts := _) rfl] using this
    | mapNone hl hn => rw [lenOf_noValue hn]; exact Nat.zero_le _

theorem keep_length_le (ts : List Thunk) (vs : List Value) : (keep ts vs).length ≤ ts.length := by
  unfold keep
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem insertStable_length (d : Bool) (x : Value × Thunk) :
    ∀ l : List (Value × Thunk), (insertStable d x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [insertStable]
    split_ifs <;> simp [insertStable_length d x ys]

theorem foldl_insertStable_length (d : Bool) :
    ∀ (zs acc : List (Value × Thunk)),
      (zs.foldl (fun acc x => insertStable d x acc) acc).length = acc.length + zs.length
  | [], acc => by simp
  | z :: zs, acc => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_insertStable_length d zs, insertStable_length]
    omega

theorem sortThunks_length_le (d : Bool) (ts : List Thunk) (ks : List Value) :
    (sortThunks d ts ks).length ≤ ts.length := by
  unfold sortThunks
  rw [List.length_map, foldl_insertStable_length]
  simp

theorem loc_filter {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l cond : Expr) :
    lenOf (memoAt es (k + 1) ⟨Φ, .filter l cond⟩) ≤ lenOf (memoAt es k ⟨Φ, l⟩) := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .filter l cond⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | filter hl hv h ho =>
      cases o with
      | violation S hS => simp [lenOf]
      | val w =>
        obtain ⟨vs, -, hf⟩ := strict_val ho
        simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        rename_i ts _ _
        have := len_read hj hl hv
        have h2 := keep_length_le ts vs
        simp only [lenOf_asList (v := .list _) (ts := _) rfl]
        omega
    | filterNone hl hn => rw [lenOf_noValue hn]; exact Nat.zero_le _

theorem loc_sort {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l key : Expr) (dir : Direction) :
    lenOf (memoAt es (k + 1) ⟨Φ, .sort l key dir⟩) ≤ lenOf (memoAt es k ⟨Φ, l⟩) := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .sort l key dir⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | sort hl hv h ho =>
      cases o with
      | violation S hS => simp [lenOf]
      | val w =>
        obtain ⟨vs, -, hf⟩ := strict_val ho
        simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        rename_i ts _ _
        have := len_read hj hl hv
        have h2 := sortThunks_length_le (dir == .desc) ts vs
        simp only [lenOf_asList (v := .list _) (ts := _) rfl]
        omega
    | sortNone hl hn => rw [lenOf_noValue hn]; exact Nat.zero_le _

theorem loc_top {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l n : Expr) :
    lenOf (memoAt es (k + 1) ⟨Φ, .top l n⟩) ≤ lenOf (memoAt es k ⟨Φ, l⟩) := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .top l n⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | top h ho =>
      obtain ⟨o₁, o₂, rfl, h1, h2⟩ := gets_two h
      cases o with
      | violation S hS => simp [lenOf]
      | val w =>
        obtain ⟨vs, hvs, hf⟩ := strict_val ho
        match vs, hvs with
        | [v₁, v₂], hvs =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
          obtain ⟨rfl, rfl⟩ := hvs
          cases v₂ <;> simp only [topOut, reduceCtorEq] at hf
          rename_i q
          simp only [Option.map_eq_some_iff] at hf
          obtain ⟨ts, hts, hw⟩ := hf
          split at hw
          · simp only [Outcome.val.injEq] at hw
            subst hw
            have := len_read hj h1 hts
            simp only [lenOf_asList (v := .list _) (ts := _) rfl, List.length_take]
            omega
          · simp [Ctx.raise] at hw
        | [], hvs => simp at hvs
        | [_], hvs => simp at hvs
        | _ :: _ :: _ :: _, hvs => simp at hvs

theorem chooses_len {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) :
    lenOf (some o) ≤ lenOf (M ⟨Φ, d⟩) + (bs.map fun b => lenOf (M ⟨Φ, b.2⟩)).sum := by
  induction h with
  | default h => rw [h]; simp
  | @isTrue cond body rest d' o' hc hb =>
    have h1 : lenOf (some o') = lenOf (M ⟨Φ, body⟩) := by rw [hb]
    rw [h1]
    simp only [List.map_cons, List.sum_cons]
    omega
  | isFalse hc hr ih => simp only [List.map_cons, List.sum_cons]; omega
  | other hc hn => rw [lenOf_noValue hn]; exact Nat.zero_le _

theorem loc_choose {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (d : Expr) (bs : List (Expr × Expr)) (ty : Ty) :
    lenOf (memoAt es (k + 1) ⟨Φ, .choose d bs ty⟩) ≤
      lenOf (memoAt es k ⟨Φ, d⟩) + (bs.map fun b => lenOf (memoAt es k ⟨Φ, b.2⟩)).sum := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .choose d bs ty⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | choose h =>
      have h1 := chooses_len h
      rw [List.map_reverse, List.sum_reverse] at h1
      refine h1.trans (Nat.add_le_add (lenOf_memoAt hj _) ?_)
      exact list_sum_le _ _ _ fun b _ => lenOf_memoAt hj _

theorem gets_length {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem keyPlaces_length {P : Program} {j : Instance} {ps : List Place}
    (h : keyPlaces P j = some ps) : P.keyLen j.definition = some ps.length := by
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  have := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  unfold Program.keyLen
  rw [hD]
  simp [this]

theorem keys_parse {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : ∀ vs : List Value, os = vs.map Outcome.val → ∀ fuel, vs.length ≤ fuel →
      ∃ rows, c.prog.parseRows fuel vs = some rows ∧ rows.length = ts.length := by
  induction h with
  | nil =>
    intro vs hvs fuel _
    have : vs = [] := by
      cases vs with
      | nil => rfl
      | cons _ _ => simp at hvs
    subst this
    cases fuel <;> exact ⟨[], rfl, rfl⟩
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro vs hvs fuel hfuel
    cases vs with
    | nil => simp at hvs
    | cons v0 vs0 =>
      simp only [List.map_cons, List.cons.injEq] at hvs
      obtain ⟨h0, h1⟩ := hvs
      have hv0 : v0 = .inst j := by cases h0; rfl
      subst hv0
      obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp h1.symm
      have hlen : c.prog.keyLen j.definition = some a.length := by
        have := gets_length hk
        rw [keyPlaces_length hp, ← this, ← ha]
        simp
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      have hfb : b.length ≤ f' := by simp at hfuel; omega
      obtain ⟨rows, hrows, hlr⟩ := ih b hb.symm f' hfb
      refine ⟨(j, (a ++ b).take a.length) :: rows, ?_, by simp [hlr]⟩
      have hnlt : ¬ ((a ++ b).length < a.length) := by
        simp only [List.length_append]; omega
      simp only [Program.parseRows, hlen, Option.bind_some, hnlt, ↓reduceIte]
      rw [List.drop_left' rfl, hrows]
      rfl
  | none hf hn hr ih =>
    intro vs hvs fuel hfuel
    cases vs with
    | nil => simp at hvs
    | cons v0 vs0 =>
      simp only [List.map_cons, List.cons.injEq] at hvs
      exact absurd hvs.1 (hn v0)

theorem loc_index {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l : Expr) :
    lenOf (memoAt es (k + 1) ⟨Φ, .index l⟩) ≤ lenOf (memoAt es k ⟨Φ, l⟩) := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .index l⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | index hl hv h ho =>
      cases o with
      | violation S hS => simp [lenOf]
      | val w =>
        obtain ⟨vs, hvs, hf⟩ := strict_val ho
        obtain ⟨rows, hrows, hlr⟩ := keys_parse h vs hvs vs.length (le_refl _)
        have hlen := len_read hj hl hv
        unfold keyedOut at hf
        rw [hrows] at hf
        simp only [Option.bind_some] at hf
        split at hf
        · unfold Ctx.raiseAll violationOf at hf
          split at hf <;> simp at hf
        · split at hf
          · simp only [Option.some.injEq, ite_true, Outcome.val.injEq] at hf
            subst hf
            have h3 : lenOf (some (.val (.keyed rows))) = rows.length := by
              simp [lenOf, Value.asList?]
            rw [h3]
            omega
          · simp only [Option.some.injEq, Outcome.val.injEq] at hf
            subst hf
            simp [lenOf, Value.asList?]
    | indexNone hl hn => rw [lenOf_noValue hn]; exact Nat.zero_le _

theorem loc_member_none {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l : Nat) (D : Definition) (hD : c.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = none) : lenOf (memoAt es (k + 1) ⟨Φ, .name l⟩) = 0 := by
  rcases hm' : memoAt es (k + 1) ⟨Φ, .name l⟩ with _ | o
  · rfl
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm'
    cases hstep with
    | name hD' hm'' h =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm''
      cases hm''

theorem loc_member {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l : Nat) (D : Definition) (m : MemberDecl)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m) :
    lenOf (memoAt es (k + 1) ⟨Φ, .name l⟩) ≤
      lenOf (memoAt es k ⟨Φ.instance.frame l, m.expr⟩) := by
  rcases hm' : memoAt es (k + 1) ⟨Φ, .name l⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm'
    cases hstep with
    | name hD' hm'' h =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm''
      cases hm''
      have := lenOf_memoAt (es := es) hj ⟨Φ.instance.frame l, m.expr⟩
      rw [h] at this
      exact this

/-! ## The `given` -/

/-- The number of elements of the value of a thunk. -/
def lenThunk (M : Memo) : Thunk → Nat
  | .ready v => lenOf (some (.val v))
  | .pending e Φ => lenOf (M ⟨Φ, e⟩)

/-- The number of elements of the argument that binds a member of an instance, none if no argument
does. -/
def argLen (M : Memo) (i : Instance) (l : Nat) : Nat :=
  match i.argument l with
  | some t => lenThunk M t
  | none => 0

/-- The number of elements of the fallback of a `given`. -/
def fbLen (M : Memo) (Φ : Frame) : Option Expr → Nat
  | some e => lenOf (M ⟨Φ, e⟩)
  | none => 0

/-- What the request supplies for a member of an instance: the rows and the elements. -/
def suppLen (c : Ctx) (i : Instance) (l : Nat) : Nat :=
  ((c.req (i.path ++ [.label l])).map ReqVal.weight).getD 0

theorem readsItems_length {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} : ∀ {items : List ReqVal} {rs : List Place} {os : List Outcome},
    ReadsItems c M Φ i l Tm e items rs os → os.length = items.length
  | [], _, _, h => by cases h; rfl
  | x :: rest, _, _, h => by
    cases h with
    | cons h hr => simp [readsItems_length hr]

theorem readsSup_len {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o)
    (hT : T.IsSeq) : lenOf (some o) ≤ rv.weight := by
  cases h with
  | wrong h => simp [Ctx.raise, lenOf]
  | bool => simp [Ty.IsSeq] at hT
  | num => simp [Ty.IsSeq] at hT
  | text => simp [Ty.IsSeq] at hT
  | amount => simp [Ty.IsSeq] at hT
  | ratio => simp [Ty.IsSeq] at hT
  | range => simp [Ty.IsSeq] at hT
  | list hs h ho =>
    cases o with
    | violation S hS => simp [lenOf]
    | val w =>
      obtain ⟨vs, hvs, hf⟩ := strict_val ho
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      have h1 := readsItems_length h
      have h2 := congrArg List.length hvs
      simp only [List.length_map] at h2
      simp [lenOf, Value.asList?, ReqVal.weight, ← h1, h2]
  | rowsInst hS => simp [lenOf, Value.asList?, ReqVal.weight]
  | rowsRow => simp [lenOf, Value.asList?, ReqVal.weight]

theorem loc_given {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (k : Nat) (Φ : Frame)
    (l : Nat) (fb : Option Expr) (T : Ty)
    (hT : c.prog.memberTy Φ.instance.definition l = some T) (hseq : T.IsSeq) :
    lenOf (memoAt es (k + 1) ⟨Φ, .given l fb⟩) ≤
      argLen (memoAt es k) Φ.instance l + fbLen (memoAt es k) Φ fb + suppLen c Φ.instance l := by
  rcases hm : memoAt es (k + 1) ⟨Φ, .given l fb⟩ with _ | o
  · simp [lenOf]
  · obtain ⟨j, hj, rs, hstep⟩ := step_of_memo hA hm
    cases hstep with
    | givenBound hb h =>
      have : lenOf (some o) ≤ argLen (memoAt es k) Φ.instance l := by
        unfold argLen
        rw [hb]
        cases h with
        | ready => simp [lenThunk]
        | @pending e' Φ' _ h =>
          simp only [lenThunk]
          have := lenOf_memoAt (es := es) hj ⟨Φ', e'⟩
          rw [h] at this
          exact this
      omega
    | @givenSupplied _ _ _ D m rv rr _ hb hD hm' hr h =>
      have hTm : T = m.ty := by
        unfold Program.memberTy at hT
        rw [hD] at hT
        simp only [Option.bind_some, hm', Option.map_some, Option.some.injEq] at hT
        exact hT.symm
      have := readsSup_len h (hTm ▸ hseq)
      have h2 : suppLen c Φ.instance l = rv.weight := by
        unfold suppLen; rw [hr]; rfl
      omega
    | @givenFallback _ _ e' _ hb hr h =>
      have := lenOf_memoAt (es := es) hj ⟨Φ, e'⟩
      rw [h] at this
      simp only [fbLen]
      omega
    | givenPresent hb hr => simp [Ctx.raise, lenOf]

end BoundProof

end Lemma.Ir
