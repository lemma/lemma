module

public import Proofs.Query.RustSearchGather

/-! Part C7a of goal 5 (proof plan 2.5, design B.2): the strict makers folded per operand
(`strict_fold` of `astep.rs`), the abstract side.

The fold reads the sets of its operands (`operand_kind`): if one has no outcome the maker has none;
if one is `Top` the maker is `Top` with no parts; otherwise the maker may be a final violation when
an operand may be one, and its values are those of the concrete `step` over memos of values
witnesses (`search` in the mode `values`), or the final flag for `violate`.

- `ARep.isFin`, `ARep.foldValues`: `OperandKind::fin`, `OperandKind::values`.
- `foldRep`, `foldAny`: the rep and the flag `any` that `strict_fold` gives, from the reps of the
  operands and what its search gives.
- `foldRep_exact`: the rep is exact for the closure of `StepOut`, and `any` holds exactly when the
  maker has an outcome (the operands are its reads then, `OpRule`). -/

@[expose] public section

namespace Lemma.Ir

/-- `OperandKind::fin`: the set may be a final violation (read only when it is not `Top`). -/
def ARep.isFin : ARep → Bool
  | .plain f _ => f
  | _ => false

/-- `OperandKind::values`: the set may be a value, or is `Top`. -/
def ARep.foldValues : ARep → Bool
  | .plain _ p => !p.isEmpty
  | _ => true

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : World}

/-- The rep that `strict_fold` gives from the reps `xs` of its operands, whether the maker is
`violate`, and the rep `sv` of its search in the mode `values`. -/
def foldRep (eqv : Value → Value → Bool) (xs : List ARep) (violate : Bool) (sv : ARep) : ARep :=
  if xs.any ARep.isEmptyB then ARep.empty
  else if xs.any ARep.isTop then .top AParts.empty
  else if xs.all ARep.foldValues then
    (if violate then .plain true AParts.empty
     else ARep.join eqv (if xs.any ARep.isFin then .plain true AParts.empty else ARep.empty) sv)
  else if xs.any ARep.isFin then .plain true AParts.empty else ARep.empty

/-- The flag `any` of `strict_fold`: the maker has an outcome, from the reps of the operands and
the flag `svAny` of its search. -/
def foldAny (xs : List ARep) (violate svAny : Bool) : Bool :=
  !xs.any ARep.isEmptyB &&
    (xs.any ARep.isTop || xs.any ARep.isFin || (xs.all ARep.foldValues && (violate || svAny)))

section Fold

variable {π : Place} {ps : List Place} {op : List Outcome → Option Outcome}
  {f : List Value → Option Outcome} {R : Place → ARec}

/-- The final flag of a set that is not `Top` says whether it may have no value. -/
theorem rep_isFin {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) (ht : a.rep.isTop = false) :
    a.rep.isFin = true ↔ ∃ o, MayOut w ρ o ∧ o.NoValue := by
  rw [← rep_mayViolation h]
  rcases hr : a.rep with p | r | ⟨g, p⟩
  · rw [hr] at ht
    cases ht
  · rfl
  · rfl

/-- `foldValues` of a set that is not `Top` says whether it may be a value. -/
theorem rep_foldValues {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) (ht : a.rep.isTop = false) :
    a.rep.foldValues = true ↔ ∃ u, MayOut w ρ (.val u) := by
  have hv := rep_hasValues h
  rw [ht] at hv
  simp only [true_and] at hv
  rw [← hv]
  rcases hr : a.rep with p | r | ⟨g, p⟩
  · rw [hr] at ht
    cases ht
  · rfl
  · rfl

theorem stepOut_out (hR : OpRule w π ps op) {o : Outcome} :
    StepOut w π o ↔ Out w ps op o ∧ o.DepthLE w.depthLimit :=
  out_iff hR o

theorem any_map_iff (g : ARep → Bool) :
    (ps.map fun ρ => (R ρ).rep).any g = true ↔ ∃ ρ ∈ ps, g (R ρ).rep = true := by
  simp

variable (hR : OpRule w π ps op) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
include hR hA

/-- **Empty**: an operand with no outcome gives no outcome. -/
theorem fold_empty_none (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = true) (o : Outcome) :
    ¬ StepOut w π o := by
  obtain ⟨ρ, hρ, hb⟩ := (any_map_iff _).mp he
  intro ho
  exact fold_empty hρ (fun x hx => (rep_isEmpty (hA ρ hρ)).mp hb ⟨x, hx⟩) o
    ((stepOut_out hR).mp ho).1

omit hR in
theorem fold_some (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false) :
    ∀ ρ ∈ ps, ∃ x, MayOut w ρ x := by
  intro ρ hρ
  by_contra hn
  have := (rep_isEmpty (hA ρ hρ)).mpr hn
  have h2 : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = true :=
    (any_map_iff _).mpr ⟨ρ, hρ, this⟩
  rw [he] at h2
  cases h2

/-- **Top**: over operands with outcomes, a `Top` operand makes the maker `Top` with no parts, its
values being rigid. -/
theorem fold_top_exact (hS : StrictLike ps op f)
    (hrig : ∀ M rs v, AStep w M π rs (.val v) → Valid w M rs → v.Rigid)
    (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = true) :
    Exact (Clo (StepOut w π)) (.top AParts.empty) ∧ ∃ o, StepOut w π o := by
  obtain ⟨ρ, hρ, hb⟩ := (any_map_iff _).mp ht
  obtain ⟨o, ho, hp, hd⟩ := fold_top hS (fold_some hA he) hρ ((rep_isTop (hA ρ hρ)).mp hb)
  have hso : StepOut w π o := (stepOut_out hR).mpr ⟨ho, hd⟩
  have nr : ∀ v, StepOut w π (.val v) → v.Rigid := by
    rintro v ⟨M, rs, hA', hV⟩
    exact hrig M rs v hA' hV
  refine ⟨mkTop (Or.inl ⟨o, hso, hp⟩) rfl ?_ ?_ (fun v hv => by simp [AParts.empty] at hv), o, hso⟩
  · intro j
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact fun h => not_rigid_inst' j (nr _ h)
  · intro v hv _ _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact fun h => hv (nr _ h)

/-- **No `present` source** when no operand is `Top`. -/
theorem fold_noPresent (hS : StrictLike ps op f) (hf : ∀ vs o, f vs = some o → ¬ o.HasPresent)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) {o : Outcome} (ho : StepOut w π o) :
    ¬ o.HasPresent := by
  intro hp
  obtain ⟨ρ, hρ, hm⟩ := fold_present hS hf ((stepOut_out hR).mp ho).1 hp
  have h1 := (rep_isTop (hA ρ hρ)).mpr hm
  have h2 : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = true :=
    (any_map_iff _).mpr ⟨ρ, hρ, h1⟩
  rw [ht] at h2
  cases h2

omit hR hA in
theorem fold_notTop (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) :
    ∀ ρ ∈ ps, (R ρ).rep.isTop = false := by
  intro ρ hρ
  cases hb : (R ρ).rep.isTop
  · rfl
  · have h2 : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = true :=
      (any_map_iff _).mpr ⟨ρ, hρ, hb⟩
    rw [ht] at h2
    cases h2

omit hR in
/-- The final flag of the operands: one may have no value. -/
theorem fold_fin_iff (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) :
    (ps.map fun ρ => (R ρ).rep).any ARep.isFin = true ↔
      ∃ ρ ∈ ps, ∃ x, MayOut w ρ x ∧ x.NoValue := by
  rw [any_map_iff]
  exact exists_congr fun ρ => and_congr_right fun hρ =>
    rep_isFin (hA ρ hρ) (fold_notTop ht ρ hρ)

/-- The violations of the maker that an operand gives, when one may give one. -/
def FinOut (w : World) (π : Place) (fin : Bool) (o : Outcome) : Prop :=
  fin = true ∧ StepOut w π o ∧ o.NoValue

/-- The rep of the final flag (`gathered.rep` before the values): exact for `FinOut`. -/
theorem fold_fin_exact (hS : StrictLike ps op f) (hf : ∀ vs o, f vs = some o → ¬ o.HasPresent)
    (he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) :
    Exact (Clo (FinOut w π ((ps.map fun ρ => (R ρ).rep).any ARep.isFin)))
      (if (ps.map fun ρ => (R ρ).rep).any ARep.isFin then .plain true AParts.empty
       else ARep.empty) := by
  cases hfin : (ps.map fun ρ => (R ρ).rep).any ARep.isFin
  · exact exact_congr (clo_congr (fun o => by simp [FinOut])) exact_empty
  · simp only [↓reduceIte]
    obtain ⟨ρ, hρ, x, hx, hxn⟩ := (fold_fin_iff hA ht).mp hfin
    obtain ⟨o, ho, hon⟩ := (fold_violation hS (fold_some hA he)).mpr
      (Or.inl ⟨ρ, hρ, x, hx, hxn⟩)
    have hd : o.DepthLE w.depthLimit := depth_noValue hon _
    have hso : StepOut w π o := (stepOut_out hR).mpr ⟨ho, hd⟩
    have hnp : ∀ o, FinOut w π true o → ¬ o.HasPresent := fun o h =>
      fold_noPresent hR hA hS hf ht h.2.1
    have hnv : ∀ v, ¬ FinOut w π true (.val v) := fun v h => h.2.2 v rfl
    have hns : ¬ Spread (FinOut w π true) := by
      rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, -, ⟨v, rfl, -⟩ | ⟨v, rfl, -⟩⟩)
      · exact hnp o ho hp
      · exact hnv v h₁
      · exact hnv v h₂
    refine mkPlain hns (fun v _ => hnv v) ⟨fun _ => rfl, fun _ => ⟨o, ⟨rfl, hso, hon⟩, hon⟩⟩
      (fun v _ => by simp [AParts.empty, hnv v]) (fun v hv => by simp [AParts.empty] at hv)
      (fun j => by simp [AParts.empty, hnv]) (fun v _ _ _ => by simp [AParts.empty, hnv v])
      (fun v hv => by simp [AParts.empty] at hv)

/-- **The outcomes**, when no operand is empty or `Top`: the violations of the operands and the
outcomes of the values within the depth limit. -/
theorem fold_union (hS : StrictLike ps op f)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) (o : Outcome) :
    StepOut w π o ↔ Union (FinOut w π ((ps.map fun ρ => (R ρ).rep).any ARep.isFin))
      (fun o => ValOut w ps f o ∧ o.DepthLE w.depthLimit) o := by
  constructor
  · intro ho
    obtain ⟨hout, hd⟩ := (stepOut_out hR).mp ho
    rcases fold_cases hS hout with hv | ⟨hon, ρ, hρ, x, hx, hxn⟩
    · exact Or.inr ⟨hv, hd⟩
    · exact Or.inl ⟨(fold_fin_iff hA ht).mpr ⟨ρ, hρ, x, hx, hxn⟩, ho, hon⟩
  · rintro (⟨-, ho, -⟩ | ⟨⟨M, vs, hg, hV, hfv⟩, hd⟩)
    · exact ho
    · exact (stepOut_out hR).mpr ⟨⟨M, ⟨_, hg, by rw [hS.vals]; exact hfv⟩, hV⟩, hd⟩

omit hR in
/-- An operand that may be no value: the operation on values gives nothing. -/
theorem fold_noValues (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false)
    (hv : (ps.map fun ρ => (R ρ).rep).all ARep.foldValues = false) (o : Outcome) :
    ¬ ValOut w ps f o := by
  rintro ⟨M, vs, hg, hV, -⟩
  have hall : (ps.map fun ρ => (R ρ).rep).all ARep.foldValues = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
    refine (rep_foldValues (hA ρ hρ) (fold_notTop ht ρ hρ)).mpr ?_
    obtain ⟨v, hx⟩ := f2_left (List.forall₂_map_right_iff.mp (gets_iff.mp hg)) ρ hρ
    exact ⟨v, hV ρ hρ _ hx⟩
  rw [hv] at hall
  cases hall

/-- **`violate`**, when every operand may be a value: its values give only final violations. -/
theorem fold_violate_exact (hS : StrictLike ps op f)
    (hf : ∀ vs, ∃ o, f vs = some o ∧ o.NoValue ∧ ¬ o.HasPresent)
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false)
    (hv : (ps.map fun ρ => (R ρ).rep).all ARep.foldValues = true) :
    Exact (Clo (StepOut w π)) (.plain true AParts.empty) ∧ ∃ o, StepOut w π o := by
  have hval : ∀ ρ ∈ ps, ∃ u, MayOut w ρ (.val u) := by
    intro ρ hρ
    refine (rep_foldValues (hA ρ hρ) (fold_notTop ht ρ hρ)).mp ?_
    exact List.all_eq_true.mp hv _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
  let ch : Place → Value := fun r => if h : ∃ u, MayOut w r (.val u) then h.choose else .bool true
  have hch : ∀ ρ ∈ ps, MayOut w ρ (.val (ch ρ)) := by
    intro ρ hρ
    simp only [ch, hval ρ hρ, ↓reduceDIte]
    exact (hval ρ hρ).choose_spec
  obtain ⟨o, hfo, hon, -⟩ := hf (ps.map ch)
  have hg : Gets (fun r => some (Outcome.val (ch r))) ps ((ps.map ch).map Outcome.val) := by
    rw [List.map_map]
    exact gets_fun (fun r => Outcome.val (ch r)) ps
  have hso : StepOut w π o := (stepOut_out hR).mpr
    ⟨⟨_, ⟨_, hg, by rw [hS.vals]; exact hfo⟩, valid_fun hch⟩, depth_noValue hon _⟩
  have nv : ∀ v, ¬ StepOut w π (.val v) := by
    intro v h
    rcases fold_cases hS ((stepOut_out hR).mp h).1 with ⟨M, vs, -, -, hfv⟩ | ⟨hn, -⟩
    · obtain ⟨o', ho', hn', -⟩ := hf vs
      rw [hfv] at ho'
      cases ho'
      exact hn' v rfl
    · exact hn v rfl
  have hns : ¬ Spread (StepOut w π) := by
    rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, -, ⟨v, rfl, -⟩ | ⟨v, rfl, -⟩⟩)
    · exact fold_noPresent hR hA hS (fun vs o h => by
        obtain ⟨o', ho', -, hp'⟩ := hf vs
        rw [h] at ho'
        cases ho'
        exact hp') ht ho hp
    · exact nv v h₁
    · exact nv v h₂
  refine ⟨mkPlain hns (fun v _ => nv v) ⟨fun _ => rfl, fun _ => ⟨o, hso, hon⟩⟩
      (fun v _ => by simp [AParts.empty, nv v]) (fun v hv => by simp [AParts.empty] at hv)
      (fun j => by simp [AParts.empty, nv]) (fun v _ _ _ => by simp [AParts.empty, nv v])
      (fun v hv => by simp [AParts.empty] at hv), o, hso⟩

end Fold

/-! ### The searched values -/

/-- The strict makers that `abstract_step` folds per operand. -/
def Folded : Expr → Prop
  | .prim .. | .range .. | .lower _ | .upper _ | .member .. | .violate .. | .sizeOf .. => True
  | _ => False

theorem folded_notElement {π : Place} (hk : Folded π.expr) : ¬ π.IsElement := by
  rintro ⟨k, hk', -⟩
  rw [hk'] at hk
  exact hk.elim

theorem folded_bodyOp {π : Place} (hk : Folded π.expr) :
    ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩ := by
  intro l b hb
  obtain ⟨Φ, x⟩ := π
  cases x <;> first | exact hk.elim | cases hb

/-- The steps of a folded maker within the depth limit are those of its `OpRule`. -/
theorem step_opRule {π : Place} {ps : List Place} {op : List Outcome → Option Outcome}
    (hk : Folded π.expr) (hR : OpRule w π ps op) {M : Memo} {rs : List Place} {o : Outcome}
    (hd : o.DepthLE w.depthLimit) :
    Step w.ctx M π rs o ↔ rs = ps ∧ ∃ os, Gets M ps os ∧ op os = some o := by
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := (hR M rs o).mp (AStep.step h (folded_notElement hk) (folded_bodyOp hk) hd)
    exact ⟨h1, h2⟩
  · rintro ⟨hrs, hg⟩
    rw [hrs]
    have hA := (hR M ps o).mpr ⟨rfl, hg, hd⟩
    cases hA with
    | step h => exact h
    | supplied => exact hk.elim
    | openReads => exact hk.elim
    | member => exact hk.elim
    | head => exact hk.elim
    | tail => exact hk.elim
    | found => exact hk.elim
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hk <;> exact hk.elim

/-- **The search in the mode `values`** of a folded maker whose operands are not `Top`: the
outcomes of its complete branches are those of the operation on values, within the depth limit. -/
theorem witOut_values {π : Place} {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} {R : Place → ARec} (hk : Folded π.expr)
    (hR : OpRule w π ps op) (hS : StrictLike ps op f) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false) (o : Outcome) :
    WitOut w R .values π o ↔ ValOut w ps f o ∧ o.DepthLE w.depthLimit := by
  have hnt : ∀ ρ ∈ ps, ∀ p, (R ρ).rep ≠ .top p := by
    intro ρ hρ p hp
    have := fold_notTop ht ρ hρ
    rw [hp] at this
    cases this
  constructor
  · rintro ⟨-, M, rs, hW, -, hs, hd⟩
    obtain ⟨rfl, os, hg, hop⟩ := (step_opRule hk hR hd).mp hs
    refine ⟨(fold_values hS w.ctx hA hnt o).mpr ⟨M, fun ρ hρ => ?_, os, hg, hop⟩, hd⟩
    obtain ⟨x, hx⟩ := gets_mem_left hg hρ
    exact ⟨x, hx, hW ρ hρ x hx⟩
  · rintro ⟨hv, hd⟩
    obtain ⟨M, hW, os, hg, hop⟩ := (fold_values hS w.ctx hA hnt o).mp hv
    refine ⟨folded_notElement hk, M, ps, fun ρ hρ x hx => ?_, hA, (step_opRule hk hR hd).mpr
      ⟨rfl, os, hg, hop⟩, hd⟩
    obtain ⟨y, hy, hw⟩ := hW ρ hρ
    rw [hx] at hy
    cases hy
    exact hw

/-! ### The rep of the fold -/

/-- **The rep of `strict_fold`** (B6's premises `st`, `S1`, `S2` with `S = StepOut`): over operands
with exact records, the rep that `strict_fold` gives is exact for the closure of the outcomes of the
maker, and its flag `any` says whether the maker has one. `sv`, `svAny`: what the search in the mode
`values` gives, when it runs. -/
theorem foldRep_exact {π : Place} {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} {R : Place → ARec} {eqv : Value → Value → Bool}
    (heqv : ∀ r s, r.Rigid → s.Rigid → (eqv r s = true ↔ r = s)) (hk : Folded π.expr)
    (hR : OpRule w π ps op) (hS : StrictLike ps op f) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hf : ∀ vs o, f vs = some o → ¬ o.HasPresent)
    (hrig : ∀ M rs v, AStep w M π rs (.val v) → Valid w M rs → v.Rigid)
    (violate : Bool) (hvi : violate = true → ∀ vs, ∃ o, f vs = some o ∧ o.NoValue)
    {sv : ARep} {svAny : Bool}
    (hsv : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false →
      (ps.map fun ρ => (R ρ).rep).any ARep.isTop = false →
      (ps.map fun ρ => (R ρ).rep).all ARep.foldValues = true → violate = false →
      Exact (Clo (WitOut w R .values π)) sv ∧ (svAny = true ↔ ∃ o, WitOut w R .values π o)) :
    Exact (Clo (StepOut w π)) (foldRep eqv (ps.map fun ρ => (R ρ).rep) violate sv) ∧
      (foldAny (ps.map fun ρ => (R ρ).rep) violate svAny = true ↔ ∃ o, StepOut w π o) := by
  unfold foldRep foldAny
  cases he : (ps.map fun ρ => (R ρ).rep).any ARep.isEmptyB
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    cases ht : (ps.map fun ρ => (R ρ).rep).any ARep.isTop
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      have hfin := fold_fin_exact hR hA hS hf he ht
      have hfin_iff : ∀ b, (ps.map fun ρ => (R ρ).rep).any ARep.isFin = b →
          (b = true ↔ ∃ o, FinOut w π b o) := by
        rintro b rfl
        constructor
        · intro hb
          obtain ⟨ρ, hρ, x, hx, hxn⟩ := (fold_fin_iff hA ht).mp hb
          obtain ⟨o, ho, hon⟩ := (fold_violation hS (fold_some hA he)).mpr
            (Or.inl ⟨ρ, hρ, x, hx, hxn⟩)
          exact ⟨o, hb, (stepOut_out hR).mpr ⟨ho, depth_noValue hon _⟩, hon⟩
        · rintro ⟨o, hb, -⟩
          exact hb
      cases hv : (ps.map fun ρ => (R ρ).rep).all ARep.foldValues
      · -- an operand may be no value: only the violations of the operands
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false]
        have heq : ∀ o, StepOut w π o ↔
            FinOut w π ((ps.map fun ρ => (R ρ).rep).any ARep.isFin) o := by
          intro o
          rw [fold_union hR hA hS ht o]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact (fold_noValues hA ht hv o h).elim
          · exact Or.inl
        refine ⟨exact_congr (clo_congr (fun o => (heq o).symm)) hfin, ?_⟩
        rw [hfin_iff _ rfl]
        exact ⟨fun ⟨o, ho⟩ => ⟨o, (heq o).mpr ho⟩, fun ⟨o, ho⟩ => ⟨o, (heq o).mp ho⟩⟩
      · simp only [↓reduceIte, Bool.true_and]
        cases hvio : violate
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          obtain ⟨hsvx, hsva⟩ := hsv he ht hv hvio
          have hwv := witOut_values hk hR hS hA ht
          have hU : ∀ o, Union (FinOut w π ((ps.map fun ρ => (R ρ).rep).any ARep.isFin))
              (WitOut w R .values π) o ↔ StepOut w π o := by
            intro o
            rw [fold_union hR hA hS ht o, RecordJoin.Union, RecordJoin.Union, hwv o]
          refine ⟨exact_congr (clo_congr hU) (join_exact_clo heqv hfin hsvx), ?_⟩
          rw [Bool.or_eq_true, hfin_iff _ rfl, hsva]
          constructor
          · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
            · exact ⟨o, (hU o).mp (Or.inl ho)⟩
            · exact ⟨o, (hU o).mp (Or.inr ho)⟩
          · rintro ⟨o, ho⟩
            rcases (hU o).mpr ho with h | h
            · exact Or.inl ⟨o, h⟩
            · exact Or.inr ⟨o, h⟩
        · simp only [↓reduceIte]
          obtain ⟨hx, o, ho⟩ := fold_violate_exact hR hA hS (fun vs => by
            obtain ⟨o, ho, hon⟩ := hvi hvio vs
            exact ⟨o, ho, hon, fun hp => hf vs o ho hp⟩) ht hv
          exact ⟨hx, ⟨fun _ => ⟨o, ho⟩, fun _ => by simp⟩⟩
    · simp only [↓reduceIte, Bool.true_or]
      obtain ⟨hx, o, ho⟩ := fold_top_exact hR hA hS hrig he ht
      exact ⟨hx, ⟨fun _ => ⟨o, ho⟩, fun _ => trivial⟩⟩
  · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true, false_iff,
      not_exists]
    have hn := fold_empty_none hR hA he
    exact ⟨exact_congr (clo_congr (fun o => by simp [hn o])) exact_empty, hn⟩

end AbsStep

end Lemma.Ir

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin Lemma.Ir.AbsStep
open Lemma.Link.QueryWorld (repRep_mono)

/-! ## `operand_kind` and the first loop of `strict_fold` -/

/-- `Rep::is_empty` is `ARep.isEmptyB`. -/
theorem rep_isEmptyB_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.table.Rep.is_empty r ⦃ b => b = A.isEmptyB ⦄ := by
  refine spec_mono (rep_is_empty_spec h) ?_
  intro b hb
  rcases A with p | r | ⟨f, p⟩
  · cases b <;> simp_all [ARep.isEmptyB]
  · cases b <;> simp_all [ARep.isEmptyB]
  · cases b <;> cases f <;> simp_all [ARep.isEmptyB]

/-- **`operand_kind`**: none for a place not given; for a place given, the four flags of its rep. -/
theorem operand_kind_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    {q : eval.outcome.Place} {π : Place} (hq : PlaceRep nodes heap q π) :
    eval.query.astep.operand_kind rr q ⦃ r => (r = none ↔ π ∉ ps) ∧ ∀ k, r = some k →
      π ∈ ps ∧ k.empty = (R π).rep.isEmptyB ∧ k.top = (R π).rep.isTop ∧
        k.fin = (R π).rep.isFin ∧ k.values = (R π).rep.foldValues ⦄ := by
  unfold eval.query.astep.operand_kind
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_spec hn hw h hq)
  rw [ho, bind_ok]
  cases o with
  | none =>
    rw [spec_ok]
    exact ⟨⟨fun _ => hon.mp rfl, fun _ => rfl⟩, fun k hk => by cases hk⟩
  | some x =>
    obtain ⟨hin, hx⟩ := hos x rfl
    have hne : (some x = none ↔ π ∉ ps) := ⟨fun h => (nomatch h), fun h => absurd hin h⟩
    obtain ⟨b, hb, hbv⟩ := spec_imp_exists (rep_isEmptyB_spec hx)
    cases x with
    | Top p =>
      obtain ⟨P, hP, -⟩ := repRep_top hx
      simp only [hb, bind_ok, spec_ok]
      refine ⟨by simpa using hin, fun k hk => ?_⟩
      cases hk
      exact ⟨hin, hbv, by simp [hP, ARep.isTop], by simp [hP, ARep.isFin],
        by simp [hP, ARep.foldValues]⟩
    | Single v =>
      obtain ⟨V, hV, -⟩ := repRep_single hx
      simp only [hb, bind_ok, spec_ok]
      refine ⟨by simpa using hin, fun k hk => ?_⟩
      cases hk
      exact ⟨hin, hbv, by simp [hV, ARep.isTop], by simp [hV, ARep.isFin],
        by simp [hV, ARep.foldValues]⟩
    | Plain f p =>
      obtain ⟨P, hP, hPr⟩ := repRep_plain hx
      obtain ⟨c, hc, hcv⟩ := spec_imp_exists (parts_is_empty_spec hPr)
      simp only [hb, hc, bind_ok, spec_ok]
      refine ⟨by simpa using hin, fun k hk => ?_⟩
      cases hk
      exact ⟨hin, hbv, by simp [hP, ARep.isTop], by simp [hP, ARep.isFin],
        by simp [hP, ARep.foldValues, hcv]⟩

/-- The flags of the operands read so far (`any_empty`, `any_top`, `any_final`, `all_values`). -/
def foldFlags (xs : List ARep) : Bool × Bool × Bool × Bool :=
  (xs.any ARep.isEmptyB, xs.any ARep.isTop, xs.any ARep.isFin, xs.all ARep.foldValues)

/-- The first operand not given: at the position `k`. -/
def FirstMissing (ps : List Place) (πs : List Place) (k : Nat) : Prop :=
  (∃ π, πs[k]? = some π ∧ π ∉ ps) ∧ ∀ j < k, ∀ π, πs[j]? = some π → π ∈ ps

/-- A place stops a strict rule that reads in order: its set is given and empty (no run reads past
it). -/
def Stops (gs : List Place) (R : Place → ARec) (π : Place) : Prop :=
  π ∈ gs ∧ (R π).rep.isEmptyB = true

open Classical in
/-- **The places a strict rule reads in order** (`strict_fold`, `need_in_order`), the sets of the
places `gs` given: up to and with the first place that stops it (`Stops`). -/
noncomputable def readPrefix (gs : List Place) (R : Place → ARec) : List Place → List Place
  | [] => []
  | π :: πs => if Stops gs R π then [π] else π :: readPrefix gs R πs

section ReadPrefix

variable {gs : List Place} {R : Place → ARec}

open Classical in
theorem readPrefix_append_of {l : List Place} (h : ∀ π ∈ l, ¬ Stops gs R π) (m : List Place) :
    readPrefix gs R (l ++ m) = l ++ readPrefix gs R m := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.cons_append, readPrefix, h x List.mem_cons_self, ↓reduceIte]
    rw [ih fun π hπ => h π (List.mem_cons_of_mem _ hπ)]

open Classical in
theorem readPrefix_append_stop {l : List Place} (h : ∀ π ∈ l, ¬ Stops gs R π) {ρ : Place}
    (hs : Stops gs R ρ) (m : List Place) : readPrefix gs R (l ++ ρ :: m) = l ++ [ρ] := by
  rw [readPrefix_append_of h]
  simp only [readPrefix, hs, ↓reduceIte]

theorem readPrefix_self {πs : List Place} (h : ∀ π ∈ πs, ¬ Stops gs R π) :
    readPrefix gs R πs = πs := by
  have := readPrefix_append_of (gs := gs) (R := R) h []
  simp only [List.append_nil, readPrefix] at this
  exact this

open Classical in
theorem readPrefix_prefix : ∀ πs : List Place, readPrefix gs R πs <+: πs
  | [] => List.prefix_refl _
  | π :: πs => by
    simp only [readPrefix]
    split
    · exact ⟨πs, rfl⟩
    · exact (List.prefix_cons_inj π).mpr (readPrefix_prefix πs)

theorem mem_of_mem_readPrefix {πs : List Place} {ρ : Place} (h : ρ ∈ readPrefix gs R πs) :
    ρ ∈ πs :=
  (readPrefix_prefix πs).subset h

open Classical in
/-- The reads in order are all the places, or end at one that stops them. -/
theorem readPrefix_self_or_stop : ∀ πs : List Place,
    readPrefix gs R πs = πs ∨ ∃ ρ ∈ readPrefix gs R πs, Stops gs R ρ
  | [] => Or.inl rfl
  | π :: πs => by
    simp only [readPrefix]
    split
    · next h => exact Or.inr ⟨π, List.mem_singleton_self _, h⟩
    · rcases readPrefix_self_or_stop πs with h | ⟨ρ, hρ, hs⟩
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨ρ, List.mem_cons_of_mem _ hρ, hs⟩

open Classical in
/-- **The first place read in order without a set**: every place before it is given, with a set
that is not empty. -/
theorem readPrefix_first : ∀ {πs : List Place} {σ : Place} {tl : List Place},
    (readPrefix gs R πs).filter (fun π => π ∉ gs) = σ :: tl →
    ∃ k : Nat, πs[k]? = some σ ∧ σ ∉ gs ∧
      ∀ j < k, ∀ π, πs[j]? = some π → π ∈ gs ∧ (R π).rep.isEmptyB = false
  | [], _, _, h => by simp [readPrefix] at h
  | π :: πs, σ, tl, h => by
    simp only [readPrefix] at h
    by_cases hg : π ∈ gs
    · have hne : (R π).rep.isEmptyB = false := by
        by_contra hc
        simp only [Bool.not_eq_false] at hc
        simp only [show Stops gs R π from ⟨hg, hc⟩, ↓reduceIte] at h
        simp [hg] at h
      have hns : ¬ Stops gs R π := fun hs => by rw [hs.2] at hne; cases hne
      simp only [hns, ↓reduceIte] at h
      rw [List.filter_cons_of_neg
        (by simpa using hg)] at h
      obtain ⟨k, hk, hσ, hpre⟩ := readPrefix_first h
      refine ⟨k + 1, by simpa using hk, hσ, fun j hj ρ hρ => ?_⟩
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hρ
        subst hρ
        exact ⟨hg, hne⟩
      · exact hpre j (by omega) ρ (by simpa using hρ)
    · have hns : ¬ Stops gs R π := fun hs => hg hs.1
      simp only [hns, ↓reduceIte] at h
      rw [List.filter_cons_of_pos (by simpa using hg)] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨0, rfl, hg, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

end ReadPrefix

open Classical in
/-- **The first loop of `strict_fold`**: it reads the operands in order and stops at the first one
not given or with an empty set. When none is missing, the operands it read are the reads in order
(`readPrefix`), all given, and the flags are theirs; else the first operand not given, every one
before it given with a set that is not empty. -/
theorem strict_fold_loop0_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    {ops : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (ho : List.Forall₂ (PlaceRep nodes heap) ops.val πs) :
    eval.query.astep.strict_fold_loop0 rr ops false false false true none 0#usize ⦃ r =>
      (r.2.2.2.2 = none → (∀ π ∈ readPrefix ps R πs, π ∈ ps) ∧
        (r.1, r.2.1, r.2.2.1, r.2.2.2.1) = foldFlags ((readPrefix ps R πs).map fun π => (R π).rep)) ∧
      ∀ q, r.2.2.2.2 = some q → ∃ k, ops.val[k]? = some q ∧ FirstMissing ps πs k ∧
        ∀ j < k, ∀ π, πs[j]? = some π → (R π).rep.isEmptyB = false ⦄ := by
  have hlen : ops.val.length = πs.length := ho.length_eq
  unfold eval.query.astep.strict_fold_loop0
  apply loop.spec_decr_nat
    (measure := fun x : Bool × Bool × Bool × Bool × Option eval.outcome.Place × Usize =>
      πs.length + 1 - x.2.2.2.2.2.val)
    (inv := fun x => x.2.2.2.2.2.val ≤ πs.length ∧
      (x.2.2.2.2.1 = none → (∀ π ∈ πs.take x.2.2.2.2.2.val, π ∈ ps) ∧
        (x.1, x.2.1, x.2.2.1, x.2.2.2.1) =
          foldFlags ((πs.take x.2.2.2.2.2.val).map fun π => (R π).rep) ∧
        (x.1 = true → readPrefix ps R πs = πs.take x.2.2.2.2.2.val)) ∧
      ∀ q, x.2.2.2.2.1 = some q → ∃ k, ops.val[k]? = some q ∧ FirstMissing ps πs k ∧
        ∀ j < k, ∀ π, πs[j]? = some π → (R π).rep.isEmptyB = false)
  · rintro ⟨e, t, f, v, need, i⟩ ⟨hi, hnone, hsome⟩
    dsimp only at hi hnone hsome ⊢
    unfold eval.query.astep.strict_fold_loop0.body
    cases need with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨fun h => (nomatch h), hsome⟩
    | none =>
      obtain ⟨hpre, hfl, hstop⟩ := hnone rfl
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      cases e with
      | true =>
        simp only [↓reduceIte, spec_ok]
        exact ⟨fun _ => by rw [hstop rfl]; exact ⟨hpre, hfl⟩, fun q hq => by cases hq⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnoE' : ∀ π ∈ πs.take i.val, ¬ Stops ps R π := by
          intro π hπ hs
          simp only [foldFlags, Prod.mk.injEq] at hfl
          have : (List.map (fun π => (R π).rep) (List.take i.val πs)).any ARep.isEmptyB = true :=
            List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hπ, hs.2⟩
          rw [← hfl.1] at this
          cases this
        have hneE : ∀ j < i.val, ∀ π, πs[j]? = some π → (R π).rep.isEmptyB = false := by
          intro j hj π hπ
          have hm : π ∈ πs.take i.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hπ)
          cases hb : (R π).rep.isEmptyB
          · rfl
          · exact absurd ⟨hpre π hm, hb⟩ (hnoE' π hm)
        by_cases hlt : i < alloc.vec.Vec.len ops
        · have hlt' : i.val < πs.length := by
            have := alloc.vec.Vec.len_val ops
            rw [← hlen]; scalar_tac
          obtain ⟨π, hπ⟩ : ∃ π, πs[i.val]? = some π := ⟨_, List.getElem?_eq_getElem hlt'⟩
          obtain ⟨p, hp, hpr⟩ := Lists.forall₂_getElem?_right ho hπ
          simp only [hlt, ↓reduceIte, vec_index_ok hp, bind_ok]
          obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
          have htake : πs.take (i.val + 1) = πs.take i.val ++ [π] := by
            rw [List.take_add_one, hπ]; rfl
          obtain ⟨r, hr, hrn, hrs⟩ := spec_imp_exists (operand_kind_spec hn hw h hpr)
          rw [hr, bind_ok]
          have hi1' : i1.val = i.val + 1 := by simpa using hi1v
          rw [hi1]
          cases r with
          | none =>
            simp only [bind_ok]
            show (ok (cont (false, t, f, v, some p, i1)) : Result _) ⦃ _ ⦄
            rw [spec_ok]
            dsimp only
            refine ⟨⟨by omega, fun h => (nomatch h), fun q hq => ?_⟩, by omega⟩
            cases hq
            refine ⟨i.val, hp, ⟨⟨π, hπ, hrn.mp rfl⟩, fun j hj π' hπ' => hpre π' ?_⟩, hneE⟩
            exact List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hπ')
          | some kind =>
            obtain ⟨hin, hke, hkt, hkf, hkv⟩ := hrs kind rfl
            have hmem : ∀ π' ∈ πs.take i1.val, π' ∈ ps := by
              rw [hi1', htake]
              intro π' hπ'
              rcases List.mem_append.mp hπ' with h' | h'
              · exact hpre π' h'
              · rw [List.mem_singleton.mp h']
                exact hin
            have key : (false || kind.empty, t || kind.top, f || kind.fin, v && kind.values) =
                foldFlags ((πs.take i1.val).map fun π => (R π).rep) := by
              rw [hi1', htake]
              simp only [foldFlags, Prod.mk.injEq] at hfl ⊢
              obtain ⟨h0, rfl, rfl, rfl⟩ := hfl
              simp [List.any_append, List.all_append, hke, hkt, hkf, hkv]
              intro y hy hye
              exfalso
              have : (List.map (fun π => (R π).rep) (List.take (↑i) πs)).any ARep.isEmptyB = true :=
                List.any_eq_true.mpr ⟨y, by simpa using hy, hye⟩
              rw [← h0] at this
              cases this
            have hst : (false || kind.empty) = true → readPrefix ps R πs = πs.take i1.val := by
              intro hk
              simp only [Bool.false_or] at hk
              have hs : Stops ps R π := ⟨hin, by rw [← hke]; exact hk⟩
              rw [hi1', htake]
              conv_lhs => rw [← List.take_append_drop (i.val + 1) πs, htake, List.append_assoc]
              exact readPrefix_append_stop hnoE' hs _
            refine spec_bind (Pₘ := fun x => x = (false || kind.empty, t || kind.top, f || kind.fin,
              v && kind.values, none)) ?_ ?_
            · simp only []
              refine spec_bind (Pₘ := fun x => x = (kind, t || kind.top)) (by cases t <;> simp) ?_
              rintro x rfl
              refine spec_bind (Pₘ := fun x => x = (kind, f || kind.fin)) (by cases f <;> simp) ?_
              rintro x rfl
              refine spec_bind (Pₘ := fun x => x = (v && kind.values)) (by cases v <;> simp) ?_
              rintro x rfl
              exact (spec_ok _).mpr rfl
            · rintro x rfl
              simp only [bind_ok]
              show (ok (cont (false || kind.empty, t || kind.top, f || kind.fin, v && kind.values,
                none, i1)) : Result _) ⦃ _ ⦄
              rw [spec_ok]
              dsimp only
              exact ⟨⟨by omega, fun _ => ⟨hmem, key, hst⟩, fun q hq => by cases hq⟩, by omega⟩
        · simp only [hlt, ↓reduceIte, spec_ok]
          have hge : πs.length ≤ i.val := by
            have := alloc.vec.Vec.len_val ops
            rw [← hlen]; scalar_tac
          rw [List.take_of_length_le hge] at hpre hfl hnoE'
          rw [readPrefix_self hnoE']
          exact ⟨fun _ => ⟨hpre, hfl⟩, fun q hq => by cases hq⟩
  · exact ⟨by simp, fun _ => ⟨by simp, by simp [foldFlags], fun h => by cases h⟩,
      fun q hq => by cases hq⟩

/-! ## Reading places (`Gathered::read` over a list) -/

open Classical in
/-- The reads after reading the places `πs` in order, each added when new. -/
noncomputable def readsAdd (rs : List Place) : List Place → List Place
  | [] => rs
  | π :: πs => readsAdd (if π ∈ rs then rs else rs ++ [π]) πs

open Classical in
theorem readsAdd_append (rs l : List Place) (π : Place) :
    readsAdd rs (l ++ [π]) = (if π ∈ readsAdd rs l then readsAdd rs l else readsAdd rs l ++ [π]) := by
  induction l generalizing rs with
  | nil => rfl
  | cons x l ih => exact ih _

open Classical in
theorem mem_readsAdd (rs πs : List Place) (ρ : Place) : ρ ∈ readsAdd rs πs ↔ ρ ∈ rs ∨ ρ ∈ πs := by
  induction πs generalizing rs with
  | nil => simp [readsAdd]
  | cons x l ih =>
    simp only [readsAdd]
    rw [ih]
    by_cases hx : x ∈ rs
    · simp only [hx, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h ▸ hx)
        · exact Or.inr h
    · simp only [hx, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        or_assoc]

open Classical in
theorem nodup_readsAdd {rs : List Place} (h : rs.Nodup) (πs : List Place) :
    (readsAdd rs πs).Nodup := by
  induction πs generalizing rs with
  | nil => exact h
  | cons x l ih =>
    simp only [readsAdd]
    split
    · exact ih h
    · rename_i hx
      exact ih (List.nodup_append.mpr ⟨h, List.nodup_singleton _,
        fun a ha b hb hab => by simp at hb; subst hb hab; exact hx ha⟩)

open Classical in
theorem length_readsAdd (rs πs : List Place) : (readsAdd rs πs).length ≤ rs.length + πs.length := by
  induction πs generalizing rs with
  | nil => simp [readsAdd]
  | cons x l ih =>
    simp only [readsAdd, List.length_cons]
    split
    · have := ih rs; omega
    · have := ih (rs ++ [x]); simp at this; omega

/-- Every retained prefix fits in the final first-seen list, including when a raw read repeats. -/
theorem length_readsAdd_take {rs : List Place} (h : rs.Nodup) (πs : List Place) (k : Nat) :
    (readsAdd rs (πs.take k)).length ≤ (readsAdd rs πs).length := by
  apply ((nodup_readsAdd h _).subperm ?_).length_le
  intro ρ hρ
  exact (mem_readsAdd _ _ _).mpr (((mem_readsAdd _ _ _).mp hρ).imp_right List.mem_of_mem_take)

open Classical in
/-- Each distinct place in the raw input can add at most one retained place. -/
theorem length_readsAdd_distinct {rs : List Place} (h : rs.Nodup) (πs : List Place) :
    (readsAdd rs πs).length ≤ rs.length + πs.dedup.length := by
  rw [← List.length_append]
  apply ((nodup_readsAdd h _).subperm ?_).length_le
  intro ρ hρ
  simpa only [List.mem_append, List.mem_dedup] using (mem_readsAdd _ _ _).mp hρ

/-- **The second loop of `strict_fold`**: every operand is read, in order. -/
theorem strict_fold_loop1_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {g : eval.query.astep.Gathered} {a : ARep}
    {rs : List Place} {any : Bool} (hg : GatheredRep nodes heap g a rs any)
    {ops : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (ho : List.Forall₂ (PlaceRep nodes heap) ops.val πs)
    (hroom : (readsAdd rs πs).length + 2 ≤ Usize.max) :
    eval.query.astep.strict_fold_loop1 ops g 0#usize ⦃ g' =>
      GatheredRep nodes heap g' a (readsAdd rs πs) any ∧ g'.rep = g.rep ⦄ := by
  have hlen : ops.val.length = πs.length := ho.length_eq
  unfold eval.query.astep.strict_fold_loop1
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.astep.Gathered × Usize => πs.length - x.2.val)
    (inv := fun x => x.2.val ≤ πs.length ∧
      GatheredRep nodes heap x.1 a (readsAdd rs (πs.take x.2.val)) any ∧ x.1.rep = g.rep)
  · rintro ⟨g1, i⟩ ⟨hi, hg1, hr1⟩
    dsimp only at hi hg1 hr1 ⊢
    unfold eval.query.astep.strict_fold_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len ops
    · have hlt' : i.val < πs.length := by
        have := alloc.vec.Vec.len_val ops
        rw [← hlen]; scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[i.val]? = some π := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hp, hpr⟩ := Lists.forall₂_getElem?_right ho hπ
      simp only [hlt, ↓reduceIte, vec_index_ok hp, bind_ok]
      have hl1 := length_readsAdd_take hg.2.1.2.1 πs i.val
      obtain ⟨g2, hg2, hg2r, hg2e⟩ := spec_imp_exists (gathered_read_spec hn hw hg1 hpr
        (by omega))
      rw [hg2, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      rw [hi1, bind_ok, spec_ok]
      have hi1' : i1.val = i.val + 1 := by simpa using hi1v
      have htake : πs.take (i.val + 1) = πs.take i.val ++ [π] := by
        rw [List.take_add_one, hπ]; rfl
      dsimp only
      refine ⟨⟨by omega, ?_, hg2e.trans hr1⟩, by omega⟩
      show GatheredRep nodes heap g2 a (readsAdd rs (πs.take i1.val)) any
      rw [hi1', htake, readsAdd_append]
      exact hg2r
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ i.val := by
        have := alloc.vec.Vec.len_val ops
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hg1
      exact ⟨hg1, hr1⟩
  · exact ⟨by simp, by simpa [readsAdd] using hg, rfl⟩

/-! ## `strict_fold` -/

/-- What `search` gives when every place it needs is given (part 5 of C7a proves it of `search`):
the heap grows, the table of depths holds, the rep gathered is exact for the closure of the outcomes
of the complete branches (`WitOut`), the reads are those of the branches (`WitRead`), each once,
and `any` says whether a branch completed within the depth limit. -/
def SearchOk (nodes : List ir.program.Node) (w : World) (R : Place → ARec) (m : Mode) (π : Place)
    (heap heap' : eval.heap.Heap) (depths' : eval.query.table.DepthTable)
    (g : eval.query.astep.Gathered) : Prop :=
  HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧ DepthRep nodes heap' depths' ∧
    ∃ sv rs, GatheredRep nodes heap' g sv rs g.any ∧ Exact (Clo (WitOut w R m π)) sv ∧
      (∀ ρ, ρ ∈ rs ↔ WitRead w R m π ρ) ∧ (g.any = true ↔ ∃ o, WitOut w R m π o) ∧
      sv.size + 2 ≤ Usize.max

theorem aRep_same_symm : ∀ {a b : ARep}, ARep.Same a b → ARep.Same b a
  | .top _, .top _, ⟨h1, h2, h3⟩ => ⟨fun v => (h1 v).symm, fun j => (h2 j).symm, fun v => (h3 v).symm⟩
  | .single _, .single _, h => h.symm
  | .plain _ _, .plain _ _, ⟨hf, h1, h2, h3⟩ =>
    ⟨hf.symm, fun v => (h1 v).symm, fun j => (h2 j).symm, fun v => (h3 v).symm⟩

theorem finRep_size (b : Bool) :
    (if b then ARep.plain true AParts.empty else ARep.empty).size = 0 := by
  cases b <;> rfl

/-- The reads of a folded maker: its operands, when it has an outcome. -/
theorem fold_reads_iff {w : World} {π : Place} {πs : List Place}
    {op : List Outcome → Option Outcome} (hR : OpRule w π πs op) (any : Bool)
    (hany : any = true ↔ ∃ o, StepOut w π o) (ρ : Place) :
    ρ ∈ (if any then readsAdd [] πs else []) ↔
      ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  rw [reads_iff hR ρ]
  have hs : (∃ o, Out w πs op o ∧ o.DepthLE w.depthLimit) ↔ ∃ o, StepOut w π o :=
    exists_congr fun o => (stepOut_out hR).symm
  rw [hs, ← hany]
  cases any <;> simp [mem_readsAdd]

theorem nodup_fold_reads (any : Bool) (πs : List Place) :
    (if any then readsAdd [] πs else []).Nodup := by
  cases any
  · exact List.nodup_nil
  · exact nodup_readsAdd List.nodup_nil πs

/-- **Determinism of `strict_fold`**: it ends `Err` exactly when an operand it reads in order
(`readPrefix`) has no set given. -/
def FoldDet (ps : List Place) (R : Place → ARec) (πs : List Place)
    (x : core.result.Result eval.query.astep.AResult eval.outcome.Place) : Prop :=
  (∀ q, x = .Err q → ∃ ρ ∈ readPrefix ps R πs, ρ ∉ ps) ∧
    ∀ res, x = .Ok res → ∀ ρ ∈ readPrefix ps R πs, ρ ∈ ps

open Classical in
/-- The first operand not given, every one before it given with a set that is not empty, is read
in order. -/
theorem mem_readPrefix_of_first {ps : List Place} {R : Place → ARec} :
    ∀ {πs : List Place} {k : Nat} {σ : Place}, πs[k]? = some σ →
      (∀ j < k, ∀ π, πs[j]? = some π → π ∈ ps ∧ (R π).rep.isEmptyB = false) →
      σ ∈ readPrefix ps R πs
  | [], _, _, hk, _ => by simp at hk
  | π :: πs, 0, σ, hk, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp only [readPrefix]
    split <;> simp
  | π :: πs, k + 1, σ, hk, hpre => by
    obtain ⟨hπ, hne⟩ := hpre 0 (by omega) π rfl
    have hns : ¬ Stops ps R π := fun hs => by rw [hs.2] at hne; cases hne
    simp only [readPrefix, hns, ↓reduceIte, List.mem_cons]
    exact Or.inr (mem_readPrefix_of_first (by simpa using hk)
      fun j hj ρ hρ => hpre (j + 1) (by omega) ρ (by simpa using hρ))

open Classical in
/-- **`strict_fold`** (B6's premises `st`, `S1`, `S2` and the reads, for a folded maker): it reads
the operands in order and stops at an operand given with an empty set (the maker has no outcome
then); when an operand before that is not given, the first one is the error, every operand before
it given with a set that is not empty; otherwise the rep is exact for the closure of the
outcomes of the maker (`StepOut`) and the reads are its operands, each once, when it has an outcome.
`hs`: what the search in the mode `values` gives (`SearchOk`, part 5). -/
theorem strict_fold_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {fold : eval.query.astep.Fold} {πs : List Place} {w : World}
    {op : List Outcome → Option Outcome} {f : List Value → Option Outcome} {Gs : Nat}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hsm : CellsSmall heap) (hd : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R)
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hk : Folded π.expr) (hR : OpRule w π πs op) (hS : StrictLike πs op f)
    (hf : ∀ vs o, f vs = some o → ¬ o.HasPresent)
    (hrig : ∀ M rs v, AStep w M π rs (.val v) → Valid w M rs → v.Rigid)
    (hvi : fold.violate = true → ∀ vs, ∃ o, f vs = some o ∧ o.NoValue)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hs : fold.violate = false → (∀ ρ ∈ πs, ρ ∈ ps) → (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false →
      eval.query.astep.search heap depths { ctx := ctx, reps := rr, limit := limit } place
        .Values (Array.to_slice (Std.Array.empty eval.outcome.Entry))
        (alloc.vec.Vec.new eval.outcome.Place) ⦃ r =>
        ∃ g, r.1 = .Ok g ∧ SearchOk ctx.program.exprs.nodes.val w R .values π heap r.2.1 r.2.2.1 g ∧
          r.2.1.cells.val.length ≤ heap.cells.val.length + Gs ⦄)
    (hroom : πs.dedup.length + 2 ≤ Usize.max) :
    eval.query.astep.strict_fold ctx heap depths limit rr place fold ⦃ r =>
      (HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep ctx.program.exprs.nodes.val r.2.1 r.2.2 ∧
      (∀ q, r.1 = .Err q → ∃ k, fold.operands.val[k]? = some q ∧ FirstMissing ps πs k ∧
        ∀ j < k, ∀ ρ, πs[j]? = some ρ → (R ρ).rep.isEmptyB = false) ∧
      (((∀ ρ ∈ πs, ρ ∈ ps) → ∃ res, r.1 = .Ok res) ∧ FoldDet ps R πs r.1) ∧
      ∀ res, r.1 = .Ok res → ∃ a rds, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep a ∧
        Exact (Clo (StepOut w π)) a ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rds ∧ rds.Nodup ∧
        ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + Gs ⦄ := by
  unfold eval.query.astep.strict_fold
  refine spec_bind (strict_fold_loop0_spec hn hw h ho) ?_
  rintro ⟨e, t, fl, v, need⟩ ⟨hnone, hsome⟩
  simp only [Std.uncurry_apply_pair]
  cases need with
  | some q =>
    simp only [spec_ok]
    refine ⟨⟨heapExtends_refl heap, hw, hsm, hd, fun q' hq' => ?_, ⟨fun hall => ?_, fun q' hq' => ?_,
      fun res hres => nomatch hres⟩,
      fun res hres => nomatch hres⟩, Nat.le_add_right _ _⟩
    · cases hq'
      exact hsome q rfl
    · obtain ⟨k, -, ⟨⟨π', hπ', hn'⟩, -⟩, -⟩ := hsome q rfl
      exact absurd (hall π' (List.mem_of_getElem? hπ')) hn'
    · cases hq'
      obtain ⟨k, -, ⟨⟨σ, hσ, hσn⟩, hgv⟩, hne⟩ := hsome q rfl
      exact ⟨σ, mem_readPrefix_of_first hσ fun j hj ρ hρ => ⟨hgv j hj ρ hρ, hne j hj ρ hρ⟩, hσn⟩
  | none =>
    obtain ⟨hpre, hfl⟩ := hnone rfl
    obtain ⟨g0, hg0, hg0r⟩ := spec_imp_exists (gathered_new_spec ctx.program.exprs.nodes.val heap)
    cases e with
    | true =>
      have hfe : ((readPrefix ps R πs).map fun ρ => (R ρ).rep).any ARep.isEmptyB = true := by
        simp only [foldFlags, Prod.mk.injEq] at hfl
        exact hfl.1.symm
      obtain ⟨a, ha, hb⟩ := List.any_eq_true.mp hfe
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
      have hno : ∀ o, ¬ StepOut w π o := fun o ho =>
        fold_empty (mem_of_mem_readPrefix hρ)
          (fun x hx => (Decide.rep_isEmpty (hA ρ (hpre ρ hρ))).mp hb ⟨x, hx⟩) o
          ((stepOut_out hR).mp ho).1
      simp only [hg0, bind_ok, ↓reduceIte, eval.query.astep.Gathered.into_result, spec_ok]
      refine ⟨⟨heapExtends_refl heap, hw, hsm, hd, fun q hq => (by cases hq), ⟨fun _ => ⟨_, rfl⟩,
        fun q hq => (by cases hq), fun _ _ => hpre⟩,
        fun res hres => ?_⟩, Nat.le_add_right _ _⟩
      cases hres
      refine ⟨ARep.empty, [], hg0r.1,
        exact_congr (clo_congr fun o => ⟨False.elim, hno o⟩) exact_empty, hg0r.2.1.1,
        List.nodup_nil, fun ρ => ?_⟩
      have := fold_reads_iff hR false (by simpa using hno) ρ
      simpa using this
    | false =>
      have hrp : readPrefix ps R πs = πs := by
        rcases readPrefix_self_or_stop (gs := ps) (R := R) πs with h' | ⟨ρ, hρ, hs⟩
        · exact h'
        · exfalso
          simp only [foldFlags, Prod.mk.injEq] at hfl
          have : ((readPrefix ps R πs).map fun π => (R π).rep).any ARep.isEmptyB = true :=
            List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hρ, hs.2⟩
          rw [← hfl.1] at this
          cases this
      rw [hrp] at hpre hfl
      have hall : ∀ ρ ∈ πs, ρ ∈ ps := hpre
      have hAπ : ∀ ρ ∈ πs, ARec.Rep w ρ (R ρ) := fun ρ hρ => hA ρ (hall ρ hρ)
      obtain ⟨he, ht, hfin, hv⟩ : false = (πs.map fun ρ => (R ρ).rep).any ARep.isEmptyB ∧
          t = (πs.map fun ρ => (R ρ).rep).any ARep.isTop ∧
          fl = (πs.map fun ρ => (R ρ).rep).any ARep.isFin ∧
          v = (πs.map fun ρ => (R ρ).rep).all ARep.foldValues := by
        simp only [foldFlags, Prod.mk.injEq] at hfl
        exact hfl
      have key := fun (sv : ARep) (svAny : Bool) hsv =>
        foldRep_exact (eqv := fun x y => @decide (x = y) (Classical.propDecidable _))
          (fun r s _ _ => by simp) hk hR hS hAπ hf hrig fold.violate hvi (sv := sv)
          (svAny := svAny) hsv
      simp only [hg0, bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (Pₘ := fun x => HeapExtends heap x.1 ∧ WfHeap ctx.program.exprs.nodes.val x.1 ∧ CellsSmall x.1 ∧
        DepthRep ctx.program.exprs.nodes.val x.1 x.2.1 ∧ (∃ A', GatheredRep ctx.program.exprs.nodes.val x.1 x.2.2 A' [] x.2.2.any ∧
          Exact (Clo (StepOut w π)) A' ∧ (x.2.2.any = true ↔ ∃ o, StepOut w π o)) ∧
          x.1.cells.val.length ≤ heap.cells.val.length + Gs) ?_ ?_
      · cases t with
        | true =>
          obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec ctx.program.exprs.nodes.val heap)
          simp only [↓reduceIte, hp, bind_ok, spec_ok]
          obtain ⟨hx, hany⟩ := key ARep.empty false (fun _ h' => by rw [← ht] at h'; cases h')
          have hfr : foldRep (fun x y => @decide (x = y) (Classical.propDecidable _)) (πs.map fun ρ => (R ρ).rep)
              fold.violate ARep.empty = .top AParts.empty := by simp [foldRep, ← he, ← ht]
          have hfa : foldAny (πs.map fun ρ => (R ρ).rep) fold.violate false = true := by simp [foldAny, ← he, ← ht]
          rw [hfr] at hx
          rw [hfa] at hany
          exact ⟨heapExtends_refl heap, hw, hsm, hd, ⟨.top AParts.empty, ⟨hpr, hg0r.2.1, rfl⟩, hx,
            by simpa using hany⟩, Nat.le_add_right _ _⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine spec_bind (Pₘ := fun g2 => GatheredRep ctx.program.exprs.nodes.val heap g2
            (if fl then .plain true AParts.empty else ARep.empty) [] fl) ?_ ?_
          · cases fl with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
              exact hg0r
            | true =>
              obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec ctx.program.exprs.nodes.val heap)
              simp only [↓reduceIte, hp, bind_ok, spec_ok]
              exact ⟨⟨rfl, hpr⟩, hg0r.2.1, rfl⟩
          · intro g2 hg2
            cases v with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
              obtain ⟨hx, hany⟩ := key ARep.empty false (fun _ _ h' => by rw [← hv] at h'; cases h')
              have hfr : foldRep (fun x y => @decide (x = y) (Classical.propDecidable _)) (πs.map fun ρ => (R ρ).rep)
                  fold.violate ARep.empty = (if fl then .plain true AParts.empty else ARep.empty) := by
                simp [foldRep, ← he, ← ht, ← hv, ← hfin]
              have hfa : foldAny (πs.map fun ρ => (R ρ).rep) fold.violate false = fl := by
                simp [foldAny, ← he, ← ht, ← hv, ← hfin]
              rw [hfr] at hx
              rw [hfa] at hany
              refine ⟨heapExtends_refl heap, hw, hsm, hd, ⟨_, ⟨hg2.1, hg2.2.1, rfl⟩, hx, ?_⟩,
                Nat.le_add_right _ _⟩
              rw [hg2.2.2]
              exact hany
            | true =>
              simp only [↓reduceIte]
              refine spec_bind (Pₘ := fun x => HeapExtends heap x.1 ∧ WfHeap ctx.program.exprs.nodes.val x.1 ∧
                CellsSmall x.1 ∧ DepthRep ctx.program.exprs.nodes.val x.1 x.2.1 ∧ (∃ A', RepRep ctx.program.exprs.nodes.val x.1 x.2.2.1 A' ∧
                  Exact (Clo (StepOut w π)) A' ∧ (x.2.2.2 = true ↔ ∃ o, StepOut w π o)) ∧
                  x.1.cells.val.length ≤ heap.cells.val.length + Gs) ?_ ?_
              · cases hvio : fold.violate with
                | true =>
                  obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec ctx.program.exprs.nodes.val heap)
                  simp only [↓reduceIte, hp, bind_ok, spec_ok]
                  obtain ⟨hx, hany⟩ := key ARep.empty false
                    (fun _ _ _ h' => by rw [hvio] at h'; cases h')
                  have hfr : foldRep (fun x y => @decide (x = y) (Classical.propDecidable _)) (πs.map fun ρ => (R ρ).rep)
                      fold.violate ARep.empty = .plain true AParts.empty := by
                    simp [foldRep, ← he, ← ht, ← hv, hvio]
                  have hfa : foldAny (πs.map fun ρ => (R ρ).rep) fold.violate false = true := by
                    simp [foldAny, ← he, ← ht, ← hv, hvio]
                  rw [hfr] at hx
                  rw [hfa] at hany
                  exact ⟨heapExtends_refl heap, hw, hsm, hd, ⟨ARep.plain true AParts.empty, ⟨rfl, hpr⟩,
                    hx, by simpa using hany⟩, Nat.le_add_right _ _⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
                  refine spec_bind (hs hvio hall (by rw [← ht])) ?_
                  rintro ⟨r1, heap2, depths2, more2⟩ ⟨g, hr1, ⟨hx2, hw2, hsm2, hd2, sv, rs2, hgr, hsx,
                    -, hsa, hsz⟩, hcl2⟩
                  simp only at hr1
                  subst hr1
                  simp only [Std.uncurry_apply_pair]
                  have h2r := repRep_mono hx2 hg2.1
                  refine spec_bind (rep_join_spec_wf hw2 h2r hgr.1
                    (by rw [finRep_size]; omega)) ?_
                  rintro rj ⟨C, hC, hCs⟩
                  have hb1 : (if g2.any = true then ok true else ok g.any : Result Bool) =
                      ok (g2.any || g.any) := by cases g2.any <;> rfl
                  simp only [hb1, bind_ok, spec_ok]
                  obtain ⟨hx, hany⟩ := key sv g.any (fun _ _ _ _ => ⟨hsx, hsa⟩)
                  have hfr : foldRep (fun x y => @decide (x = y) (Classical.propDecidable _)) (πs.map fun ρ => (R ρ).rep)
                      fold.violate sv = ARep.join (fun x y => @decide (x = y)
                        (Classical.propDecidable _))
                        (if fl then .plain true AParts.empty else ARep.empty) sv := by
                    simp [foldRep, ← he, ← ht, ← hv, hvio, hfin]
                  have hfa : foldAny (πs.map fun ρ => (R ρ).rep) fold.violate g.any = (fl || g.any) := by
                    simp [foldAny, ← he, ← ht, ← hv, hvio, ← hfin]
                  rw [hfr] at hx
                  rw [hfa] at hany
                  refine ⟨hx2, hw2, hsm2, hd2, ⟨C, hC, exact_same (aRep_same_symm hCs) hx, ?_⟩, hcl2⟩
                  rw [hg2.2.2]
                  exact hany
              · rintro ⟨h1, dt, r, b⟩ ⟨hx1, hw1, hsm1, hd1, ⟨A', hA', hex, hany⟩, hcl1⟩
                simp only [Std.uncurry_apply_pair, spec_ok]
                exact ⟨hx1, hw1, hsm1, hd1, ⟨A', ⟨hA', seenRep_mono hx1 hg2.2.1, rfl⟩, hex, hany⟩, hcl1⟩
      · rintro ⟨heap1, depths1, g1⟩ ⟨hx1, hw1, hsm1, hd1, ⟨A', hg1, hex, hany⟩, hcl1⟩
        simp only [Std.uncurry_apply_pair]
        have ho1 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) fold.operands.val πs :=
          ho.imp fun _ _ hp => ⟨Lists.frameMono hx1 hp.1, hp.2⟩
        cases hb : g1.any with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, eval.query.astep.Gathered.into_result,
            bind_ok, spec_ok]
          refine ⟨⟨hx1, hw1, hsm1, hd1, fun q hq => (by cases hq), ⟨fun _ => ⟨_, rfl⟩,
            fun q hq => (by cases hq), fun _ _ ρ hρ => hall ρ (mem_of_mem_readPrefix hρ)⟩,
            fun res hres => ?_⟩,
            hcl1⟩
          cases hres
          refine ⟨A', [], hg1.1, hex, hg1.2.1.1, List.nodup_nil, fun ρ => ?_⟩
          have := fold_reads_iff hR false (by simpa [hb] using hany) ρ
          simpa using this
        | true =>
          simp only [↓reduceIte]
          refine spec_bind (strict_fold_loop1_spec hn hw1 hg1 ho1 (by
            have := length_readsAdd_distinct List.nodup_nil πs
            simp only [List.length_nil, Nat.zero_add] at this
            omega)) ?_
          rintro g2 ⟨hg2, -⟩
          simp only [eval.query.astep.Gathered.into_result, bind_ok, spec_ok]
          refine ⟨⟨hx1, hw1, hsm1, hd1, fun q hq => (by cases hq), ⟨fun _ => ⟨_, rfl⟩,
            fun q hq => (by cases hq), fun _ _ ρ hρ => hall ρ (mem_of_mem_readPrefix hρ)⟩,
            fun res hres => ?_⟩,
            hcl1⟩
          cases hres
          refine ⟨A', readsAdd [] πs, hg2.1, hex, hg2.2.1.1, nodup_readsAdd List.nodup_nil πs,
            fun ρ => ?_⟩
          have := fold_reads_iff hR true (by simpa [hb] using hany) ρ
          simpa using this

end Lemma.Link.QuerySearch
