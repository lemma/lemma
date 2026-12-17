module
public import Proofs.Math.Symbolic
public import Proofs.QueryRenameDefs

/-! The pure parts of the rules commute with a renaming of keys (`Ren.rV`, `Ren.rO`): they read
values only through their scalars (`view`), lists through their thunks, instances through their
definitions, and they make violations in a frame whose subject renames with it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

section

variable {fk : Key → Key}

/-! ## Flat values -/

/-- A value of a primitive: a scalar. -/
theorem make_rigid (s : Sc) (d : Dimension) : (make s d).Rigid := by
  apply Value.Rigid.scalar
  cases s <;> simp only [make] <;> (try split) <;> simp [view]

/-- A result of a primitive is a scalar, and so is the value of a cause. -/
def ResFlat : Res → Prop
  | .ok v => v.Rigid
  | .error (.stepNotPositive v) => v.Rigid
  | .error _ => True

theorem exact_flat (k : ℚ → Sc) (d : Dimension) (q : ℚ) : ResFlat (exact k d q) := by
  unfold exact; split <;> simp [ResFlat, make_rigid]

theorem holds_flat (b : Prop) [Decidable b] : ResFlat (holds b) :=
  .scalar (by simp [view])

theorem divided_flat (k : ℚ → Sc) (d : Dimension) (q x : ℚ) : ResFlat (divided k d q x) := by
  unfold divided; split
  · simp [ResFlat]
  · exact exact_flat _ _ _

theorem stepped_flat (k : ℚ → Sc) (d : Dimension) (r : ℚ → Int) (q s : ℚ) :
    ResFlat (stepped k d r q s) := by
  unfold stepped; split
  · exact exact_flat _ _ _
  · exact make_rigid _ _

theorem radicalStep_rigid (op : Op) (a : Radical) (d : Dimension) (s : ℚ) :
    ResFlat (radicalStep op a d s) := by
  cases a <;> simp only [radicalStep] <;> (try split_ifs) <;> first | exact make_rigid _ _ | trivial

theorem root_rigid (q : ℚ) : ResFlat (squareRoot q) := by
  unfold squareRoot
  split_ifs <;> first | trivial | exact .scalar (by simp [view])

theorem approximate_flat (δ : Precision) (k : ℚ → Sc) (op : Op) (x y : ℚ) :
    ResFlat (approximate δ k op x y) := by
  unfold approximate
  split
  · simp [ResFlat]
  · split
    · split
      · exact exact_flat _ _ _
      · split
        · exact exact_flat _ _ _
        · simp [ResFlat]
    · simp [ResFlat]

theorem powered_flat {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ} {r : Res}
    (h : powered δ a d n = some r) : ResFlat r := by
  unfold powered at h
  split at h
  · cases h; exact approximate_flat _ _ _ _ _
  · split at h
    · split at h
      · cases h; simp [ResFlat]
      · cases h; exact exact_flat _ _ _
    · simp at h

theorem symbolic_rigid {op : Op} {args} {r : Res} (h : symbolic op args = some r) :
    ResFlat r := by
  rcases symbolic_result h with ⟨b,rfl⟩ | rfl | ⟨_,_,_,_,_,rfl⟩ | ⟨x,y,d,e,_,rfl⟩
  · exact .scalar (by simp [view])
  · trivial
  · exact radicalStep_rigid _ _ _ _
  · rcases algebraic_result op x y d e with he | he | ⟨a,_,he⟩ <;> rw [he] <;>
      first | trivial | exact make_rigid _ _

theorem apply_flat {δ : Precision} {op : Op} {vs : List Value} {r : Res}
    (h : op.apply δ vs = some r) : ResFlat r := by
  unfold Op.apply at h
  split at h <;> (repeat' split at h) <;> (try simp only [Option.some.injEq] at h) <;>
    (try subst h) <;>
    first
    | exact exact_flat _ _ _
    | exact divided_flat _ _ _ _
    | exact stepped_flat _ _ _ _ _
    | exact approximate_flat _ _ _ _ _
    | exact root_rigid _
    | exact holds_flat _
    | exact make_rigid _ _
    | exact symbolic_rigid h
    | exact powered_flat h
    | (simp only [ResFlat]; exact .scalar (by simp [view]))
    | simp at h

theorem mapM_view_rV (vs : List Value) :
    (vs.map (rV fk)).mapM view = vs.mapM view := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.mapM_cons, view_rV, ih]

theorem apply_rV (δ : Precision) (op : Op) (vs : List Value) :
    op.apply δ (vs.map (rV fk)) = op.apply δ vs := by
  unfold Op.apply
  rw [mapM_view_rV]

/-! ## Violations -/

theorem about_rF (c : Ctx) (Φ : Frame) : c.about (rF fk Φ) = c.about Φ := by
  simp [Ctx.about]

theorem raise_rF (c : Ctx) (Φ : Frame) (r : Requirement) :
    c.raise (rF fk Φ) (rReq fk r) = rO fk (c.raise Φ r) := by
  simp [Ctx.raise, rO, rS, Ctx.subject, about_rF]

theorem rReq_present : rReq fk .present = .present := rfl

theorem rReq_listNotEmpty : rReq fk .listNotEmpty = .listNotEmpty := rfl

theorem rReq_shape (ty : Ty) : rReq fk (.shape ty) = .shape ty := rfl

theorem raise_rF' (c : Ctx) (Φ : Frame) (r : Requirement) (hr : rReq fk r = r) :
    c.raise (rF fk Φ) r = rO fk (c.raise Φ r) := by
  rw [← raise_rF, hr]

theorem dedup_map (hk : ∀ k, fk (fk k) = k) (ss : List Source) :
    Sources.dedup (ss.map (rS fk)) = (Sources.dedup ss).map (rS fk) := by
  unfold Sources.dedup
  suffices h : ∀ acc, (ss.map (rS fk)).foldl (fun acc s => if s ∈ acc then acc else acc ++ [s])
      (acc.map (rS fk)) =
      (ss.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) acc).map (rS fk) by
    simpa using h []
  induction ss with
  | nil => simp
  | cons s ss ih =>
    intro acc
    have hm : (rS fk s ∈ acc.map (rS fk)) ↔ s ∈ acc := by
      constructor
      · intro h
        obtain ⟨x, hx, he⟩ := List.mem_map.1 h
        rwa [← rS_inj hk he]
      · intro h; exact List.mem_map_of_mem h
    by_cases h : s ∈ acc
    · simp only [List.map_cons, List.foldl_cons, hm, h, ite_true]
      exact ih acc
    · simp only [List.map_cons, List.foldl_cons, hm, h, ite_false]
      have := ih (acc ++ [s])
      simpa using this

theorem violationOf_map (S : List Source) :
    violationOf (S.map (rS fk)) = (violationOf S).map (rO fk) := by
  unfold violationOf
  by_cases h : S = []
  · subst h; simp
  · simp [h, rO]

theorem sources_rO (o : Outcome) : (rO fk o).sources = o.sources.map (rS fk) := by
  cases o <;> simp [rO, Outcome.sources]

theorem combined_rO (hk : ∀ k, fk (fk k) = k) (os : List Outcome) :
    Outcome.combined (os.map (rO fk)) = (Outcome.combined os).map (rO fk) := by
  unfold Outcome.combined
  rw [← violationOf_map, ← dedup_map hk]
  congr 2
  simp [List.flatMap_map, sources_rO, List.map_flatMap]

theorem raiseAll_rF (hk : ∀ k, fk (fk k) = k) (c : Ctx) (Φ : Frame) (rs : List Requirement) :
    c.raiseAll (rF fk Φ) (rs.map (rReq fk)) = (c.raiseAll Φ rs).map (rO fk) := by
  unfold Ctx.raiseAll
  rw [← violationOf_map, ← dedup_map hk]
  congr 2
  simp [rS, Ctx.subject, about_rF]

/-! ## Outcomes as values -/

theorem isVal_rO (o : Outcome) : (rO fk o).IsVal = o.IsVal := by
  cases o <;> rfl

theorem value_rO (o : Outcome) : (rO fk o).value? = o.value?.map (rV fk) := by
  cases o <;> rfl

theorem isBool_rO (b : Bool) (o : Outcome) : (rO fk o).IsBool b = o.IsBool b := by
  cases o with
  | val v => cases v <;> rfl
  | violation => rfl

theorem noValue_rO (o : Outcome) : (rO fk o).NoValue ↔ o.NoValue := by
  cases o <;> simp [Outcome.NoValue, rO]

theorem mapM_value_rO (os : List Outcome) :
    (os.map (rO fk)).mapM Outcome.value? = (os.mapM Outcome.value?).map (List.map (rV fk)) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.map_cons, List.mapM_cons, rO, Outcome.value?, ih]
      cases os.mapM Outcome.value? <;> simp
    | violation S h => simp [List.mapM_cons, rO, Outcome.value?]

theorem strict_rO (hk : ∀ k, fk (fk k) = k) (os : List Outcome) (f g : List Value → Option Outcome)
    (hf : ∀ vs, os.mapM Outcome.value? = some vs → g (vs.map (rV fk)) = (f vs).map (rO fk)) :
    strict (os.map (rO fk)) g = (strict os f).map (rO fk) := by
  unfold strict
  have hall : (os.map (rO fk)).all Outcome.IsVal = os.all Outcome.IsVal := by
    rw [List.all_map]; congr 1; funext o; exact isVal_rO o
  rw [hall]
  split
  · rw [mapM_value_rO]
    cases h : os.mapM Outcome.value? with
    | none => simp
    | some vs => simpa using hf vs h
  · exact combined_rO hk os

theorem junction_rO (hk : ∀ k, fk (fk k) = k) (b : Bool) (os : List Outcome) :
    junction b (os.map (rO fk)) = (junction b os).map (rO fk) := by
  unfold junction
  simp only [List.any_map, List.all_map, Function.comp_def, isBool_rO, isVal_rO]
  split
  · rfl
  · split
    · rfl
    · exact combined_rO hk os

/-! ## The operations -/

theorem primOut_rV (c : Ctx) (Φ : Frame) (op : Op) (vs : List Value) :
    primOut c (rF fk Φ) op (vs.map (rV fk)) = (primOut c Φ op vs).map (rO fk) := by
  unfold primOut
  rw [apply_rV]
  cases h : op.apply c.δ vs with
  | none => simp
  | some r =>
    have hf := apply_flat h
    cases r with
    | ok v => simp [ResFlat] at hf; simp [rigid_rV fk hf]
    | error cause =>
      simp only [Option.map_some]
      congr 1
      rw [← raise_rF]
      congr 1
      cases cause <;> simp_all [Cause.requirement, rReq, ResFlat, rigid_rV]

theorem rangeOut_rV (vs : List Value) :
    rangeOut (vs.map (rV fk)) = (rangeOut vs).map (rO fk) := by
  match vs with
  | [a, b] =>
    simp [rangeOut, orderedRange, opCmp_rV]
    split <;> rfl
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ :: _ => rfl

theorem endOut_rV (u : Bool) (vs : List Value) :
    endOut u (vs.map (rV fk)) = (endOut u vs).map (rO fk) := by
  match vs with
  | [.range a b] => cases u <;> simp [endOut]
  | [] => rfl
  | [.bool _] | [.num _] | [.radical _ _] | [.amt _ _] | [.text _] | [.list _] | [.inst _] | [.keyed _] => rfl
  | _ :: _ :: _ => simp [endOut]

theorem memberOut_rV (vs : List Value) :
    memberOut (vs.map (rV fk)) = (memberOut vs).map (rO fk) := by
  match vs with
  | [x, .range lo hi] =>
    simp only [List.map, rV_range, memberOut, opCmp_rV]
    split <;> rfl
  | [] => rfl
  | [_] => rfl
  | [_, .bool _] | [_, .num _] | [_, .radical _ _] | [_, .amt _ _] | [_, .text _] | [_, .list _] | [_, .inst _]
  | [_, .keyed _] => rfl
  | _ :: _ :: _ :: _ => simp [memberOut]

theorem appendOut_rV (vs : List Value) :
    appendOut (vs.map (rV fk)) = (appendOut vs).map (rO fk) := by
  match vs with
  | [a, b] =>
    simp only [List.map, appendOut, asList_rV]
    cases a.asList? <;> cases b.asList? <;> simp
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ :: _ => rfl

theorem keep_rT (ts : List Thunk) (vs : List Value) :
    keep (ts.map (rT fk)) (vs.map (rV fk)) = (keep ts vs).map (rT fk) := by
  induction ts generalizing vs with
  | nil => simp [keep]
  | cons t ts ih =>
    cases vs with
    | nil => simp [keep]
    | cons v vs =>
      have := ih vs
      simp only [keep] at this ⊢
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, isTrue_rV]
      by_cases hv : v.IsTrue = true <;> simp [hv, this]

theorem insertStable_rT (d : Bool) (x : Value × Thunk) (acc : List (Value × Thunk)) :
    insertStable d (rV fk x.1, rT fk x.2) (acc.map fun p => (rV fk p.1, rT fk p.2)) =
      (insertStable d x acc).map fun p => (rV fk p.1, rT fk p.2) := by
  induction acc with
  | nil => simp [insertStable]
  | cons y ys ih =>
    simp only [List.map_cons, insertStable, opCmp_rV]
    split_ifs <;> simp [ih]

theorem sortThunks_rT (d : Bool) (ts : List Thunk) (ks : List Value) :
    sortThunks d (ts.map (rT fk)) (ks.map (rV fk)) = (sortThunks d ts ks).map (rT fk) := by
  unfold sortThunks
  suffices h : ∀ (acc : List (Value × Thunk)),
      ((ks.map (rV fk)).zip (ts.map (rT fk))).foldl (fun acc x => insertStable d x acc)
        (acc.map fun p => (rV fk p.1, rT fk p.2)) =
      ((ks.zip ts).foldl (fun acc x => insertStable d x acc) acc).map
        fun p => (rV fk p.1, rT fk p.2) by
    have := h []
    simp only [List.map_nil] at this
    rw [this]; simp
  induction ks generalizing ts with
  | nil => intro acc; simp
  | cons k ks ih =>
    intro acc
    cases ts with
    | nil => simp
    | cons t ts =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      have := insertStable_rT (fk := fk) d (k, t) acc
      simp only at this
      rw [this]
      exact ih ts _

theorem topOut_rV (c : Ctx) (Φ : Frame) (vs : List Value) :
    topOut c (rF fk Φ) (vs.map (rV fk)) = (topOut c Φ vs).map (rO fk) := by
  match vs with
  | [l, v] =>
    have mag : (rV fk v).countMagnitude = v.countMagnitude := by cases v <;> rfl
    simp only [List.map, topOut, mag, asList_rV]
    cases v.countMagnitude with
    | none => rfl
    | some q =>
      cases l.asList? with
      | none => rfl
      | some ts =>
        simp only [Option.bind_some, Option.map_some]
        congr 1
        split
        · simp [List.map_take]
        · simpa [rReq] using raise_rF (fk := fk) c Φ (.countWhole v)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ :: _ => simp [topOut]

theorem sizeOut_rO (c : Ctx) (Φ : Frame) (m u : Nat) (o : Outcome) :
    sizeOut c (rF fk Φ) m u (rO fk o) = (sizeOut c Φ m u o).map (rO fk) := by
  cases o with
  | violation S h => simp [sizeOut, rO]
  | val v =>
    simp only [rO]
    cases v <;> simp [sizeOut, rV, Value.magnitude, Value.countMagnitude, scaleFault, numOf]
    all_goals split_ifs <;> first | rfl | (rw [← raise_rF]; rfl)

theorem mapM_numOf_rV (vs : List Value) :
    (vs.map (rV fk)).mapM numOf = vs.mapM numOf := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.mapM_cons, numOf_rV, ih]

theorem unitProduct_error {acc : ℚ} {xs : List (ℚ × Int)} {e : Op × Cause}
    (h : unitProduct acc xs = .error e) : e.2 = .beyondExact := by
  induction xs generalizing acc with
  | nil => simp [unitProduct] at h
  | cons x xs ih =>
    unfold unitProduct at h
    split at h
    · split at h
      · exact ih h
      · cases h; rfl
    · cases h; rfl

/-- A unit product only raises requirements on its original factors. -/
private def scaleSafe (s : ScaleResult) : Prop :=
  ∀ op v, s ≠ .error (op,.stepNotPositive v)

private theorem scaleSafe_bind {s : ScaleResult} {f : Sc → ScaleResult}
    (hs : scaleSafe s) (hf : ∀ x, scaleSafe (f x)) : scaleSafe (s >>= f) := by
  cases s with
  | ok x => exact hf x
  | error => exact hs

private theorem scaleSafe_op (op : Op) (x y : Sc) : scaleSafe (scaleOp op x y) := by
  intro o v
  unfold scaleOp
  repeat' split
  all_goals simp
  all_goals split <;> simp

private theorem scaleSafe_pow (n : Nat) (x y : Sc) : scaleSafe (scalePow x y n) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rw [scalePow]
    split
    · exact fun _ _ => nofun
    apply scaleSafe_bind
    · split
      · exact fun _ _ => nofun
      · exact scaleSafe_op _ _ _
    intro a
    split
    · exact fun _ _ => nofun
    exact scaleSafe_bind (scaleSafe_op _ _ _) fun b => ih (n / 2) (by omega) a b

private theorem scaleSafe_product (xs : List (Sc × Int)) (a : Sc) :
    scaleSafe (scaleProduct a xs) := by
  induction xs generalizing a with
  | nil => exact fun _ _ => nofun
  | cons x xs ih =>
    rw [scaleProduct]
    apply scaleSafe_bind _ ih
    unfold scalePower
    apply scaleSafe_bind
    · split
      · exact scaleSafe_op _ _ _
      · exact fun _ _ => nofun
    exact fun b => scaleSafe_pow _ a b

theorem symbolicAmount_rV (c : Ctx) (Φ : Frame) (n : Option ℚ) (exps : List Int)
    (dim : Dimension) (vs : List Value) :
    symbolicAmount c (rF fk Φ) n exps dim (vs.map (rV fk)) =
      (symbolicAmount c Φ n exps dim vs).map (rO fk) := by
  have mapped : (vs.map (rV fk)).mapM scaleFactor = vs.mapM scaleFactor := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have eq : scaleFactor (rV fk v) = scaleFactor v := by cases v <;> rfl
      simp only [List.map_cons,List.mapM_cons,eq,ih]
  unfold symbolicAmount
  rw [mapped,List.length_map]
  split
  · cases vs.mapM scaleFactor with
    | none => rfl
    | some xs =>
      simp only [Option.map_some]
      have safe : scaleSafe (scaleAmount n xs exps) := by
        unfold scaleAmount
        apply scaleSafe_bind (scaleSafe_product _ _)
        intro y
        cases n with
        | none => exact fun _ _ => nofun
        | some => exact scaleSafe_op _ _ _
      cases he : scaleAmount n xs exps with
      | ok z =>
        cases z <;> rfl
      | error e =>
        rw [← raise_rF]
        obtain ⟨op,cause⟩ := e
        cases cause <;> first | rfl | exact False.elim (safe _ _ he)
  · rfl

theorem unitOut_rV (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (exps : List Int)
    (dim : Dimension) (vs : List Value) :
    unitOut c (rF fk Φ) names exps dim (vs.map (rV fk)) =
      (unitOut c Φ names exps dim vs).map (rO fk) := by
  unfold unitOut
  rw [mapM_numOf_rV]
  cases vs.mapM numOf with
  | none =>
    simp only
    split
    · exact symbolicAmount_rV _ _ _ _ _ _
    · rfl
  | some qs =>
    simp only
    split
    · split
      · simp [rO, rV]
      · rename_i e he
        simp only [Option.map_some]
        rw [← raise_rF]
        congr 1
        rw [unitProduct_error he]
        rfl
    · simp

theorem foldOut_rV (c : Ctx) (Φ : Frame) (op : Op) (acc : Value) (vs : List Value) :
    foldOut c (rF fk Φ) op (rV fk acc) (vs.map (rV fk)) = (foldOut c Φ op acc vs).map (rO fk) := by
  induction vs generalizing acc with
  | nil => simp [foldOut]
  | cons v vs ih =>
    simp only [List.map_cons, foldOut]
    have ha : op.apply c.δ [rV fk acc, rV fk v] = op.apply c.δ [acc, v] := by
      have := apply_rV (fk := fk) c.δ op [acc, v]
      simpa using this
    rw [ha]
    cases h : op.apply c.δ [acc, v] with
    | none => simp
    | some r =>
      have hf := apply_flat h
      cases r with
      | ok r =>
        simp [ResFlat] at hf
        simp only
        rw [← ih r, rigid_rV fk hf]
      | error cause =>
        simp only [Option.map_some]
        rw [← raise_rF]
        congr 2
        cases cause <;> simp_all [Cause.requirement, rReq, ResFlat, rigid_rV]

theorem zeroOf_rigid {ty : Elem} {z : Value} (h : zeroOf ty = some z) : z.Rigid := by
  unfold zeroOf at h
  split at h <;> simp at h <;> (subst h; exact .scalar (by simp [view]))

theorem sumOut_rV (c : Ctx) (Φ : Frame) (ty : Elem) (vs : List Value) :
    sumOut c (rF fk Φ) ty (vs.map (rV fk)) = (sumOut c Φ ty vs).map (rO fk) := by
  unfold sumOut
  cases h : zeroOf ty with
  | none => simp
  | some z =>
    simp only [Option.bind_some]
    rw [← foldOut_rV, rigid_rV fk (zeroOf_rigid h)]

theorem productOut_rV (c : Ctx) (Φ : Frame) (vs : List Value) :
    productOut c (rF fk Φ) (vs.map (rV fk)) = (productOut c Φ vs).map (rO fk) := by
  cases vs with
  | nil => simp [productOut, ← raise_rF, rReq]
  | cons v vs => simp only [List.map_cons, productOut]; exact foldOut_rV c Φ .mul v vs

/-! ## Keyed tables -/

theorem partMatches_rV (p : Value) (x : Sc) : partMatches (rV fk p) x ↔ partMatches p x := by
  cases p with
  | range a b => simp only [rV_range, partMatches, scOf_rV]
  | _ => simp [partMatches, rV, scOf, view]

theorem forall2_partMatches_rV (k : List Value) (xs : List Sc) :
    List.Forall₂ partMatches (k.map (rV fk)) xs ↔ List.Forall₂ partMatches k xs := by
  induction k generalizing xs with
  | nil => cases xs <;> simp
  | cons p k ih => cases xs <;> simp [partMatches_rV, ih]

theorem conflict_rV (a b : List Value) : Conflict (a.map (rV fk)) (b.map (rV fk)) ↔ Conflict a b := by
  simp only [Conflict, forall2_partMatches_rV]

theorem emptyPart_rV (p : Value) : EmptyPart (rV fk p) ↔ EmptyPart p := by
  cases p <;> simp [EmptyPart, scOf_rV, rV]

/-- A row of a table renamed. -/
def rRow (fk : Key → Key) (r : Instance × List Value) : Instance × List Value :=
  (rI fk r.1, r.2.map (rV fk))

theorem rV_keyed' (rows : List (Instance × List Value)) :
    rV fk (.keyed rows) = .keyed (rows.map (rRow fk)) := by
  simp [rRow]

theorem distinct_rV (rows : List (Instance × List Value)) :
    Distinct (rows.map (rRow fk)) ↔ Distinct rows := by
  simp [Distinct, List.pairwise_map, rRow, conflict_rV]

theorem emptyParts_rV (rows : List (Instance × List Value)) :
    emptyParts (rows.map (rRow fk)) = (emptyParts rows).map (rV fk) := by
  have hf : (rows.map (rRow fk)).flatMap (·.2) = (rows.flatMap (·.2)).map (rV fk) := by
    simp [rRow, List.map_flatMap, List.flatMap_map]
  simp only [emptyParts, hf, List.filter_map]
  congr 2
  funext p
  simp [emptyPart_rV]

theorem conflictKeys_rV (rows : List (Instance × List Value)) :
    conflictKeys (rows.map (rRow fk)) = (conflictKeys rows).map (List.map (rV fk)) := by
  unfold conflictKeys
  rw [List.zipIdx_map, List.filterMap_map, List.map_filterMap]
  congr 1
  funext r
  have hc : (∃ s ∈ (rows.map (rRow fk)).eraseIdx r.2, Conflict (rRow fk r.1).2 s.2) ↔
      ∃ s ∈ rows.eraseIdx r.2, Conflict r.1.2 s.2 := by
    rw [List.eraseIdx_map]
    simp [rRow, conflict_rV]
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
  by_cases h : ∃ s ∈ rows.eraseIdx r.2, Conflict r.1.2 s.2
  · simp only [hc.2 h, h, ite_true]; simp [rRow]
  · simp only [mt hc.1 h, h, ite_false]; simp

theorem keyLen_def (P : Program) (i : Instance) : P.keyLen (rI fk i).definition = P.keyLen i.definition := by
  simp

theorem parseRows_rV (P : Program) (n : Nat) (vs : List Value) :
    P.parseRows n (vs.map (rV fk)) = (P.parseRows n vs).map (List.map (rRow fk)) := by
  induction n generalizing vs with
  | zero => cases vs <;> simp [Program.parseRows]
  | succ n ih =>
    cases vs with
    | nil => simp [Program.parseRows]
    | cons v vs =>
      cases v with
      | inst j =>
        simp only [List.map_cons, rV_inst, Program.parseRows, rI_definition]
        cases P.keyLen j.definition with
        | none => simp
        | some k =>
          simp only [Option.bind_some, List.length_map]
          split
          · simp
          · rw [← List.map_drop, ih]
            cases P.parseRows n (List.drop k vs) <;> simp [rRow, List.map_take]
      | _ => simp [Program.parseRows, rV]

theorem keyedOut_rV (hk : ∀ k, fk (fk k) = k) (c : Ctx) (Φ : Frame) (b : Bool) (vs : List Value) :
    keyedOut c (rF fk Φ) b (vs.map (rV fk)) = (keyedOut c Φ b vs).map (rO fk) := by
  unfold keyedOut
  rw [List.length_map, parseRows_rV]
  cases c.prog.parseRows vs.length vs with
  | none => simp
  | some rows =>
    simp only [Option.map_some, Option.bind_some, emptyParts_rV, distinct_rV, conflictKeys_rV]
    have he : (emptyParts rows).map (rV fk) ≠ [] ↔ emptyParts rows ≠ [] := by simp
    by_cases h1 : emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)
    · have h1' : (emptyParts rows).map (rV fk) ≠ [] ∨ (b = true ∧ ¬ Distinct rows) := by
        rwa [he]
      simp only [h1', h1, ↓reduceIte]
      have := raiseAll_rF hk c Φ ((emptyParts rows).map .keyContainsValue ++
        (if b then (conflictKeys rows).map .keysDistinct else []))
      rw [← this]
      congr 1
      cases b <;> simp [rReq, Function.comp_def]
    · have h1' : ¬ ((emptyParts rows).map (rV fk) ≠ [] ∨ (b = true ∧ ¬ Distinct rows)) := by
        rwa [he]
      simp only [h1', h1, ↓reduceIte]
      split <;> cases b <;> simp [rRow]

theorem distinct_unique {rows : List (Instance × List Value)} (hd : Distinct rows)
    {r₁ r₂ : Instance} {k₁ k₂ : List Value} {ks : List Sc} (h₁ : (r₁, k₁) ∈ rows)
    (h₂ : (r₂, k₂) ∈ rows) (m₁ : List.Forall₂ partMatches k₁ ks)
    (m₂ : List.Forall₂ partMatches k₂ ks) : r₁ = r₂ := by
  by_contra hne
  have hne' : (r₁, k₁) ≠ (r₂, k₂) := fun h => hne (by cases h; rfl)
  have hsymm : Std.Symm (fun (r s : Instance × List Value) => ¬ Conflict r.2 s.2) :=
    ⟨fun a b h hc => h (by obtain ⟨vs, h1, h2⟩ := hc; exact ⟨vs, h2, h1⟩)⟩
  exact List.Pairwise.forall hd h₁ h₂ hne' ⟨ks, m₁, m₂⟩

theorem mapM_scOf_rV (vs : List Value) : (vs.map (rV fk)).mapM scOf = vs.mapM scOf := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.mapM_cons, scOf_rV, ih]

theorem lookupOut_rV (c : Ctx) (Φ : Frame) (vs : List Value)
    (hd : ∀ rows rest, vs = .keyed rows :: rest → Distinct rows) :
    lookupOut c (rF fk Φ) (vs.map (rV fk)) = (lookupOut c Φ vs).map (rO fk) := by
  match vs, hd with
  | .keyed rows :: rest, hd =>
    have hd := hd rows rest rfl
    simp only [List.map_cons, rV_keyed', lookupOut, mapM_scOf_rV]
    cases rest.mapM scOf with
    | none => simp
    | some ks =>
      simp only [Option.map_some]
      congr 1
      have hex : (∃ r, ∃ key, (r, key) ∈ rows.map (rRow fk) ∧ List.Forall₂ partMatches key ks) ↔
          ∃ r, ∃ key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key ks := by
        constructor
        · rintro ⟨r, key, hm, hp⟩
          obtain ⟨⟨r0, k0⟩, hm0, he⟩ := List.mem_map.1 hm
          simp [rRow] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨r0, k0, hm0, (forall2_partMatches_rV k0 ks).1 hp⟩
        · rintro ⟨r, key, hm, hp⟩
          exact ⟨rI fk r, key.map (rV fk), List.mem_map_of_mem (f := rRow fk) hm,
            (forall2_partMatches_rV key ks).2 hp⟩
      by_cases h : ∃ r, ∃ key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key ks
      · have key : ∀ H : (∃ r, ∃ key, (r, key) ∈ rows.map (rRow fk) ∧
            List.Forall₂ partMatches key ks), H.choose = rI fk h.choose := by
          intro H
          obtain ⟨key', hm', hp'⟩ := H.choose_spec
          obtain ⟨key, hm, hp⟩ := h.choose_spec
          obtain ⟨⟨r0, k0⟩, hm0, he⟩ := List.mem_map.1 hm'
          have he1 : rI fk r0 = H.choose := congrArg Prod.fst he
          have he2 : k0.map (rV fk) = key' := congrArg Prod.snd he
          subst he2
          exact he1.symm.trans
            (by rw [distinct_unique hd hm0 hm ((forall2_partMatches_rV k0 ks).1 hp') hp])
        rw [dite_eq_left_of_eq_true (eq_true (hex.2 h)), dite_eq_left_of_eq_true (eq_true h), key]
        rfl
      · rw [dite_eq_right_of_eq_false (eq_false (mt hex.1 h)), dite_eq_right_of_eq_false (eq_false h)]
        rw [← raise_rF]
        simp [rReq]
  | [], _ => rfl
  | .bool _ :: _, _ | .num _ :: _, _ | .radical _ _ :: _, _ | .amt _ _ :: _, _ | .text _ :: _, _ | .range _ _ :: _, _
  | .list _ :: _, _ | .inst _ :: _, _ => simp [lookupOut, rV]

/-! ## Places -/

theorem sizePlaces_rO (names : List (Nat × Nat)) (os : List Outcome) :
    sizePlaces names (os.map (rO fk)) = (sizePlaces names os).map (rP fk) := by
  induction names generalizing os with
  | nil => simp [sizePlaces]
  | cons n names ih =>
    cases os with
    | nil => simp [sizePlaces]
    | cons o os =>
      have := ih os
      simp only [sizePlaces] at this ⊢
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons]
      cases o with
      | val v => cases v <;> simp [this, rP, rV]
      | violation => simp [this, rO]

theorem keyPlaces_rI (P : Program) (j : Instance) :
    keyPlaces P (rI fk j) = (keyPlaces P j).map (List.map (rP fk)) := by
  unfold keyPlaces
  rw [rI_definition]
  cases P.definitions[j.definition]? with
  | none => simp
  | some D =>
    simp only [Option.bind_some]
    induction D.key with
    | nil => simp
    | cons l ls ih =>
      simp only [List.mapM_cons]
      cases D.member l with
      | none => simp
      | some m =>
        simp only [Option.map_some]
        rw [ih]
        cases ls.mapM (fun l => (D.member l).map fun m => (⟨j.frame l, m.expr⟩ : Place)) <;>
          simp [rP]

theorem elementPlaces_rT (op : Expr) (Φ : Frame) (ts : List Thunk) (e : Expr) :
    elementPlaces op (rF fk Φ) (ts.map (rT fk)) e = (elementPlaces op Φ ts e).map (rP fk) := by
  simp [elementPlaces, List.mapIdx_eq_zipIdx_map, List.zipIdx_map, rP]


end

end Ren

end Lemma.Ir
