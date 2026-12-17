module

public import Proofs.Query.RustSearchReadPlace

/-! **The objects of a `given` at every node of a search are those of one memo of
the world** (the field `hOb` of `SearchStatic`).

The objects that reading a supplied value interns (`GrowObjs.given`, `reqObjs`) depend on the memo
only through the sizes of the units of an amount (`amountVal`) and the outcome of the reading
(`readOut`, `ReadsSup`). Both are monotone in the memo: a memo that holds the outcomes of another
gives the same sizes and the same outcome where the other gives one (`readsSup_mono`). So the
objects at a memo are among the objects at any memo above it (`growObjs_given_mono`).

The memo of a node of the search at a supplied `given` is below one memo of the world, which does
not depend on the exact records the run is given (`worldMemo`): every place of a frame of that
search is a place that reading a supplied value reads (`frames_readPlace`), where an exact record
has in the mode `pass` only witnesses that are the outcome of the world there
(`witnesses_worldMemo`): the `present` violation of the place when it may be `present`, the final
violation of the place when it may be a violation, its one value otherwise (`PinPresent`). So the
objects of the `given` at every node are among `GrowObjs.given w.ctx (worldMemo w) π`
(`nodeMemo_le_world`, `growObjs_given_mono`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Lemma.Link.RoomCount Lemma.Link.RoomLedger

/-! ## The objects of a reading are monotone in the memo -/

section Mono

variable {c : Ctx} {M M' : Memo}

/-- A reading keeps its reads and its outcome in a memo that holds the outcomes of the memo. -/
theorem readsSup_mono (hM : ∀ π o, M π = some o → M' π = some o) {Φ : Ir.Frame} {i : Instance}
    {l : Nat} {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) : ReadsSup c M' Φ i l Tm T rv rs o := by
  refine ReadsSup.congr h ?_
  intro r hr
  obtain ⟨x, hx⟩ := ReadsSup.defd h r hr
  rw [hx, hM r x hx]

/-- **The outcome of a reading is kept in a larger memo.** -/
theorem readOut_mono (hM : ∀ π o, M π = some o → M' π = some o) {Φ : Ir.Frame} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {o : Outcome} (h : readOut c M Φ l Tm T rv = some o) :
    readOut c M' Φ l Tm T rv = some o := by
  unfold readOut at h
  split at h
  · rename_i hex
    cases Option.some.inj h
    exact readOut_eq (readsSup_mono hM hex.choose_spec.choose_spec)
  · cases h

/-- A `mapM` into `Option` that succeeds with `f` succeeds with the same results with any `g` that
gives what `f` gives. -/
theorem mapM_some_mono {α β : Type} {f g : α → Option β} (h : ∀ x y, f x = some y → g x = some y) :
    ∀ (xs : List α) {ys : List β}, xs.mapM f = some ys → xs.mapM g = some ys
  | [], ys, hx => by simpa using hx
  | x :: xs, ys, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hx ⊢
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨ys', hys, hx⟩ := Option.bind_eq_some_iff.mp hx
    rw [h x y hy, Option.bind_some, mapM_some_mono h xs hys, Option.bind_some]
    exact hx

/-- **The value of a supplied amount is kept in a larger memo.** -/
theorem amountVal_mono (hM : ∀ π o, M π = some o → M' π = some o) {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)} {v : Value} (h : amountVal c M n fs = some v) :
    amountVal c M' n fs = some v := by
  unfold amountVal at h ⊢
  obtain ⟨js, hjs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.mp h
  rw [hjs, Option.bind_some]
  refine Option.bind_eq_some_iff.mpr ⟨vs, mapM_some_mono ?_ _ hvs, h⟩
  intro p y hp
  revert hp
  cases hq : M ⟨p.1.sizeFrame, .sizeOf p.2.2.1 p.2.2.2.1⟩ with
  | none => simp
  | some o => rw [hM _ _ hq]; exact id

mutual

/-- **The value of a supplied value is kept in a larger memo.** -/
theorem supVal_mono (hM : ∀ π o, M π = some o → M' π = some o) :
    ∀ (rv : ReqVal) {v : Value}, supVal c M rv = some v → supVal c M' rv = some v
  | .bool b, v, h => by simpa [supVal] using h
  | .num q, v, h => by simpa [supVal] using h
  | .text s, v, h => by simpa [supVal] using h
  | .amount n fs, v, h => by
    simp only [supVal] at h ⊢
    exact amountVal_mono hM h
  | .ratio n u, v, h => by simpa [supVal] using h
  | .range a b, v, h => by
    simp only [supVal] at h ⊢
    obtain ⟨va, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vb, hb, h⟩ := Option.map_eq_some_iff.mp h
    rw [supVal_mono hM a ha, Option.bind_some, supVal_mono hM b hb, Option.map_some]
    rw [h]
  | .list items, v, h => by
    simp only [supVal] at h ⊢
    obtain ⟨vs, hvs, h⟩ := Option.map_eq_some_iff.mp h
    rw [supVals_mono hM items hvs, Option.map_some, h]
  | .rows n, v, h => by simp [supVal] at h

theorem supVals_mono (hM : ∀ π o, M π = some o → M' π = some o) :
    ∀ (xs : List ReqVal) {vs : List Value}, supVals c M xs = some vs → supVals c M' xs = some vs
  | [], vs, h => by simpa [supVals] using h
  | x :: xs, vs, h => by
    simp only [supVals] at h ⊢
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs, h⟩ := Option.map_eq_some_iff.mp h
    rw [supVal_mono hM x hv, Option.bind_some, supVals_mono hM xs hvs, Option.map_some, h]

end

/-- An element of an option that is kept is an element of the larger option. -/
theorem toList_mono {α : Type} {a b : Option α} (h : ∀ v, a = some v → b = some v) {x : α}
    (hx : x ∈ a.toList) : x ∈ b.toList := by
  cases a with
  | none => simp at hx
  | some v => rw [h v rfl]; exact hx

/-- The violation object of a reading is kept in a larger memo. -/
theorem srcsOf_readOut_mono (hM : ∀ π o, M π = some o → M' π = some o) {Φ : Ir.Frame} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {x : SObj} (h : x ∈ srcsOf (readOut c M Φ l Tm T rv)) :
    x ∈ srcsOf (readOut c M' Φ l Tm T rv) := by
  cases hr : readOut c M Φ l Tm T rv with
  | none => rw [hr] at h; simp [srcsOf] at h
  | some o => rw [hr] at h; rw [readOut_mono hM hr]; exact h

/-- An element of the image of a kept option. -/
theorem toList_map_mono {α β : Type} {a b : Option α} (f : α → β)
    (h : ∀ v, a = some v → b = some v) {x : β} (hx : x ∈ a.toList.map f) : x ∈ b.toList.map f := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨v, toList_mono h hv, rfl⟩

theorem operandObjs_mono {a b : Option Value} (h : ∀ v, a = some v → b = some v)
    {x : SObj} (hx : x ∈ a.toList.flatMap operandObjs) : x ∈ b.toList.flatMap operandObjs := by
  obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨v,toList_mono h hv,mem⟩

mutual

/-- **The objects of reading a supplied value at a memo are among those at a larger memo.** -/
theorem supObjs_mono (hM : ∀ π o, M π = some o → M' π = some o) (a : ReadAt) (T : Ty) (key : Key) :
    ∀ (rv : ReqVal) {x : SObj}, x ∈ supObjs c M a T key rv → x ∈ supObjs c M' a T key rv
  | .bool b, x, h => by simpa [supObjs] using h
  | .num q, x, h => by simpa [supObjs] using h
  | .text s, x, h => by simpa [supObjs] using h
  | .amount n fs, x, h => by
    simp only [supObjs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      obtain ⟨o,ho,hx⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨o,by simpa using readOut_mono hM (by simpa using ho :
        readOut c M a.frame a.label a.ty T (.amount n fs) = some o),hx⟩
  | .ratio n u, x, h => by simpa [supObjs] using h
  | .range y z, x, h => by
    simp only [supObjs, List.mem_append] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (supObjs_mono hM a (endTy T) key y h)))
    · exact Or.inl (Or.inl (Or.inr (supObjs_mono hM a (endTy T) key z h)))
    · exact Or.inl (Or.inr (operandObjs_mono (fun _ => supVal_mono hM (.range y z)) h))
    · exact Or.inr (srcsOf_readOut_mono hM h)
  | .list items, x, h => by
    simp only [supObjs, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (supObjsL_mono hM a (itemTy T) key items h))
    · exact Or.inl (Or.inr (operandObjs_mono (fun _ => supVal_mono hM (.list items)) h))
    · exact Or.inr (srcsOf_readOut_mono hM h)
  | .rows n, x, h => by simpa [supObjs] using h

theorem supObjsL_mono (hM : ∀ π o, M π = some o → M' π = some o) (a : ReadAt) (T : Ty) (key : Key) :
    ∀ (items : List ReqVal) {x : SObj}, x ∈ supObjsL c M a T key items →
      x ∈ supObjsL c M' a T key items
  | [], x, h => by simp [supObjsL] at h
  | y :: ys, x, h => by
    simp only [supObjsL, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (supObjs_mono hM a T key y h))
    · exact Or.inl (Or.inr (toList_map_mono _ (fun _ => supVal_mono hM y) h))
    · exact Or.inr (supObjsL_mono hM a T key ys h)

end

/-- **The objects of reading the value at a key are kept in a larger memo.** -/
theorem reqObjs_mono (hM : ∀ π o, M π = some o → M' π = some o) (a : ReadAt) (key : Key)
    {x : SObj} (h : x ∈ reqObjs c M a key) : x ∈ reqObjs c M' a key := by
  unfold reqObjs at h ⊢
  cases hk : c.req key with
  | none => rw [hk] at h; simp at h
  | some rv =>
    rw [hk] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (supObjs_mono hM a a.ty key rv h)

/-- **The objects of a `given` at a memo are among those at a larger memo.** -/
theorem growObjs_given_mono (hM : ∀ π o, M π = some o → M' π = some o) (π : Place) {x : SObj}
    (h : x ∈ GrowObjs.given c M π) : x ∈ GrowObjs.given c M' π := by
  unfold GrowObjs.given at h ⊢
  split at h
  · split at h
    · simp at h
    · split at h
      · exact reqObjs_mono hM _ _ h
      · simp at h
  · simp at h

end Mono

/-! ## The memo of the world -/

/-- **The outcome of the world at a place, as a memo of one witness**: the `present` violation of
the place when it may be `present`; else its final violation when it may be a violation; else a
value it may be; else none. Where the world has at most one outcome when no `present` source is
possible (`PinPresent`), this is the one witness every exact record of the place gives in the mode
`pass` (`witnesses_worldMemo`). It depends on the world only. -/
noncomputable def worldMemo (w : World) : Memo := fun ρ =>
  if MayBePresent w ρ then some (presentWitness w.ctx ρ)
  else if ∃ o, MayOut w ρ o ∧ o.NoValue then some (finalWitness w.ctx ρ)
  else if h : ∃ v, MayOut w ρ (.val v) then some (.val h.choose)
  else none

/-- **Every witness in the mode `pass` of an exact record is the world's memo** at a place that has
at most one outcome when it may not be `present`, and whose values are rigid or lists when it may. -/
theorem witnesses_worldMemo {w : World} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a)
    (hpin : ¬ MayBePresent w ρ → ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o')
    (htop : MayBePresent w ρ → ∀ v, MayOut w ρ (.val v) → v.Rigid ∨ v.IsListLike)
    {o : Outcome} (ho : o ∈ witnesses w.ctx ρ a.rep .pass) : worldMemo w ρ = some o := by
  have hparts : ∀ o ∈ partOuts a.rep.parts, MayOut w ρ o := by
    intro o ho
    obtain ⟨y, hy, -, hye⟩ := witness_real h w.ctx .pass (o := o) (parts_mem ho)
    obtain ⟨v, rfl, -⟩ := partOuts_cases ho
    rw [← hye v rfl]
    exact hy
  rcases hrep : a.rep with p | x | ⟨f, p⟩
  · have hp := h.top.mp ⟨p, hrep⟩
    have hnil : partOuts p = [] := by
      have hpart : ∀ o, o ∉ partOuts p := by
        intro o ho
        obtain ⟨v, rfl, hk⟩ := partOuts_cases ho
        rcases hk with ⟨j, rfl, hj⟩ | hv | hv
        · have hm := (h.insts j).mpr (by rw [hrep]; exact hj)
          rcases htop hp _ hm with hr | ⟨ts, hts⟩
          · exact TS.rigid_not_inst hr j rfl
          · simp [Value.asList?] at hts
        · rw [h.topLists p hrep] at hv
          simp at hv
        · obtain ⟨h1, h2, h3⟩ := h.otherKind v (by rw [hrep]; exact hv)
          have hm := (h.other v h1 h2 h3).mpr (by rw [hrep]; exact hv)
          rcases htop hp _ hm with hr | hl
          · exact h1 hr
          · exact h2 hl
      cases hq : partOuts p with
      | nil => rfl
      | cons o _ => exact absurd (by rw [hq]; exact List.mem_cons_self) (hpart o)
    rw [hrep] at ho
    simp only [witnesses, hnil, List.mem_singleton] at ho
    subst ho
    simp [worldMemo, hp]
  · have hnp : ¬ MayBePresent w ρ := fun hp => by
      obtain ⟨q, hq⟩ := h.top.mpr hp
      rw [hrep] at hq
      cases hq
    have hs := (h.single x hrep).2
    rw [hrep] at ho
    simp only [witnesses, List.mem_singleton] at ho
    subst ho
    have hnv : ¬ ∃ o, MayOut w ρ o ∧ o.NoValue := fun ⟨o, hm, hn⟩ => hn x ((hs o).mp hm)
    have hex : ∃ v, MayOut w ρ (.val v) := ⟨x, (hs _).mpr rfl⟩
    unfold worldMemo
    rw [ite_eq_right hnp, ite_eq_right hnv, dite_eq_left hex]
    exact congrArg some ((hs _).mp hex.choose_spec)
  · have hnp : ¬ MayBePresent w ρ := fun hp => by
      obtain ⟨q, hq⟩ := h.top.mpr hp
      rw [hrep] at hq
      cases hq
    have hall := hpin hnp
    have hparts' : ∀ o ∈ partOuts p, MayOut w ρ o := by
      intro o ho; apply hparts; rw [hrep]; exact ho
    have hpl := (h.plain f p hrep).2
    rw [hrep] at ho
    cases f with
    | false =>
      simp only [witnesses, Bool.false_eq_true, ↓reduceIte, List.nil_append] at ho
      have hm := hparts' o ho
      obtain ⟨v, rfl, -⟩ := partOuts_cases ho
      have hnv : ¬ ∃ o, MayOut w ρ o ∧ o.NoValue := fun hx => by
        have := hpl.mp hx
        cases this
      have hex : ∃ v, MayOut w ρ (.val v) := ⟨v, hm⟩
      unfold worldMemo
      rw [ite_eq_right hnp, ite_eq_right hnv, dite_eq_left hex]
      exact congrArg some (hall _ _ hex.choose_spec hm)
    | true =>
      obtain ⟨y, hy, hyn⟩ := hpl.mpr rfl
      have hnil : partOuts p = [] := by
        cases hq : partOuts p with
        | nil => rfl
        | cons o _ =>
          have ho : o ∈ partOuts p := by rw [hq]; exact List.mem_cons_self
          obtain ⟨v, rfl, -⟩ := partOuts_cases ho
          exact absurd (hall _ _ hy (hparts' _ ho)) (hyn v)
      simp only [witnesses, ↓reduceIte, hnil, List.append_nil, List.mem_singleton] at ho
      subst ho
      unfold worldMemo
      rw [ite_eq_right hnp, ite_eq_left ⟨y, hy, hyn⟩]

/-- **The memo of every node of the search at a supplied `given` is below the world's memo**: each
of its entries is the witness of a frame at a place that reading a supplied value reads
(`frames_readPlace`), which is the world's memo there (`witnesses_worldMemo`). -/
theorem nodeMemo_le_world {w : World} {A : Annotations} {L : Limits} (hP : PinPresent w A)
    (hS : Setup w.ctx w.ctx.ann L) {R : Place → ARec} {ps : List Place} {Φ : Ir.Frame} {l : Nat}
    {fb : Option Expr} {rv : ReqVal} (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some rv)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    (hTot : SearchTotal w.ctx ⟨Φ, .given l fb⟩ (SK w.ctx R ps .pass ⟨Φ, .given l fb⟩) [])
    {fs : List LFrame} (hfs : Reach (SK w.ctx R ps .pass ⟨Φ, .given l fb⟩) fs) :
    ∀ ρ o, Memo.ofEntries (nodeEntries [] fs) ρ = some o → worldMemo w ρ = some o := by
  intro ρ o h
  unfold Memo.ofEntries at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some he
  have hp : e.place = ρ := by simpa using List.find?_some he
  subst hp
  simp only [nodeEntries, List.nil_append] at hmem
  obtain ⟨g, hg', hge⟩ := List.mem_filterMap.mp hmem
  obtain ⟨hgp, hgw, -⟩ := reachFrom_frames hfs g hg'
  simp only [chosenE] at hge
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hge
  have hxw : x ∈ witnesses w.ctx g.p (R g.p).rep .pass := by
    rw [← hgw]; exact List.mem_of_getElem? hx
  exact witnesses_worldMemo (hA _ hgp) (hP _ (hg _ hgp))
    (readPlace_top (frames_readPlace hS hb hr hA hTot hfs g hg')) hxw

/-- **The objects of a supplied `given` at every node of its search are those at the world's
memo.** -/
theorem given_objs_world {w : World} {A : Annotations} {L : Limits} (hP : PinPresent w A)
    (hS : Setup w.ctx w.ctx.ann L) {R : Place → ARec} {ps : List Place} {Φ : Ir.Frame} {l : Nat}
    {fb : Option Expr} {rv : ReqVal} (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some rv)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    (hTot : SearchTotal w.ctx ⟨Φ, .given l fb⟩ (SK w.ctx R ps .pass ⟨Φ, .given l fb⟩) [])
    {fs : List LFrame} (hfs : Reach (SK w.ctx R ps .pass ⟨Φ, .given l fb⟩) fs) :
    ∀ x ∈ GrowObjs.given w.ctx (Memo.ofEntries (nodeEntries [] fs)) ⟨Φ, .given l fb⟩,
      x ∈ GrowObjs.given w.ctx (worldMemo w) ⟨Φ, .given l fb⟩ :=
  fun _ hx => growObjs_given_mono (nodeMemo_le_world hP hS hb hr hA hg hTot hfs) _ hx

end Lemma.Link.QuerySearch
