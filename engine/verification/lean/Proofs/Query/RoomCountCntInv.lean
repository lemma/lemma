module
public import Proofs.Query.RoomCountCntSets
public import Proofs.QueryFamilyLists
public import Proofs.RankFamA2
public import Proofs.Steps.RigidStep

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 2: **what the type of a place says of its
count**.

A good place that is no size has a type (`occTyped`), and its principal type is that of its form
(`Typed.principal`). A place whose types are those of an element has no element (`ElOK`); one whose
types are lists or tables has no instance; one whose types are elements with no instance has no
instance (`OutOK`). So:

- the scalar forms (`ScalarExpr`: literals, units, operators, ranges and their ends, `member`,
  `and`, `or`, `any`, `all`, `sum`, `product`, `unique`) have neither, and every count bounds them
  (`cntOK_scalar`);
- `self` and `apply` have one instance and no element (`cntOK_self`, `cntOK_apply`);
- `violate` has no value (`cntOK_violate`), and the size of a unit has a number (`cntOK_sizeOf`);
- the forms of a list (`ListExpr`) have no instance (`listExpr_noInst`), and the forms whose types are
  those of an element have no element (`elemExpr_noElem`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The type of a good place -/

theorem inst_nr (j : Instance) : ¬ (Value.inst j).Rigid := by
  intro hr
  cases hr with
  | scalar hv => simp [view] at hv

/-- A good place that is no size has a principal type in the scope of an occurrence of it. -/
theorem good_typed (H : TS.Hyp w A L) {π : Place} (hg : GoodP w A π) (hne : ¬ π.expr.IsSizeOf) :
    ∃ d Γ ns a T T', PlaceTyW w.ctx.prog A π d Γ ns a ∧ Typed w.ctx.prog Γ π.expr T ∧
      Ty.Sub T' T ∧ TypedP w.ctx.prog Γ π.expr T' := by
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hTy⟩ := infra.occTyped w.ctx A L d Γ ns π.expr a H.setup hP.1 hne
  obtain ⟨T', hs, hTP⟩ := Typed.principal hTy
  exact ⟨d, Γ, ns, a, T, T', hP, hTy, hs, hTP⟩

theorem sub_noInstance {E : Elem} {T : Ty} (hE : E.NoInstance) (h : Ty.Sub (.elem E) T) :
    T = .elem E := by
  cases h with
  | refl => rfl
  | elem h' =>
    cases h' with
    | refl => rfl
    | inst => exact absurd hE (by simp [Elem.NoInstance])
    | row => exact absurd hE (by simp [Elem.NoInstance])

/-- An instance of a well-typed place: its type is one of an instance or a row. -/
theorem inst_typed (H : TS.Hyp w A L) {π : Place} {j : Instance}
    (h : MayOut w π (.val (.inst j))) {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A π d Γ ns a) {T : Ty} (hT : Typed w.ctx.prog Γ π.expr T) :
    ∃ E, T = .elem E ∧ ¬ E.NoInstance := by
  have hv := TS.mayOut_ok H h (.inst j) rfl (inst_nr j) d Γ ns a hP T hT
  cases hv with
  | scalar h => cases j; simp [Value.OfElem] at h
  | inst => exact ⟨_, rfl, by simp [Elem.NoInstance]⟩
  | row => exact ⟨_, rfl, by simp [Elem.NoInstance]⟩

/-- A good place whose principal types are elements with no instance has no instance. -/
theorem noInst_of_elemTy (H : TS.Hyp w A L) {π : Place} (hg : GoodP w A π)
    (hne : ¬ π.expr.IsSizeOf)
    (hT : ∀ Γ T, (∀ T ∈ Γ.binders, ∃ E, T = .elem E) → TypedP w.ctx.prog Γ π.expr T →
      ∃ E, T = .elem E ∧ E.NoInstance)
    (j : Instance) : ¬ MayOut w π (.val (.inst j)) := by
  intro h
  obtain ⟨d, Γ, ns, a, T, T', hP, hTy, hs, hTP⟩ := good_typed H hg hne
  obtain ⟨E, rfl, hE⟩ := hT Γ T' (occ_scope_elem hP.1) hTP
  rw [sub_noInstance hE hs] at hTy
  obtain ⟨E', hE', hn⟩ := inst_typed H h hP hTy
  cases hE'
  exact hn hE

/-- A good place whose principal types are elements has no element. -/
theorem noElem_of_elemTy (H : TS.Hyp w A L) {π : Place} (hg : GoodP w A π)
    (hne : ¬ π.expr.IsSizeOf)
    (hT : ∀ Γ T, (∀ T ∈ Γ.binders, ∃ E, T = .elem E) → TypedP w.ctx.prog Γ π.expr T →
      ∃ E, T = .elem E)
    (t : Thunk) : ¬ ElemFrom w π t := by
  intro h
  obtain ⟨d, Γ, ns, a, T, T', hP, hTy, hs, hTP⟩ := good_typed H hg hne
  obtain ⟨E, rfl⟩ := hT Γ T' (occ_scope_elem hP.1) hTP
  obtain ⟨E', rfl⟩ := sub_elem hs
  exact TS.elemTy_of_elem (TS.elemFrom_ok H h d Γ ns a hP _ hTy)

/-- A good place whose principal types are lists or tables has no instance. -/
theorem noInst_of_listTy (H : TS.Hyp w A L) {π : Place} (hg : GoodP w A π)
    (hne : ¬ π.expr.IsSizeOf)
    (hT : ∀ Γ T, (∀ T ∈ Γ.binders, ∃ E, T = .elem E) → TypedP w.ctx.prog Γ π.expr T →
      ∀ E, T ≠ .elem E)
    (j : Instance) : ¬ MayOut w π (.val (.inst j)) := by
  intro h
  obtain ⟨d, Γ, ns, a, T, T', hP, hTy, hs, hTP⟩ := good_typed H hg hne
  obtain ⟨E, rfl, -⟩ := inst_typed H h hP hTy
  cases hs with
  | refl => exact hT Γ _ (occ_scope_elem hP.1) hTP E rfl
  | elem => exact hT Γ _ (occ_scope_elem hP.1) hTP _ rfl

/-! ## The forms of a scalar -/

/-- The forms whose types are elements with no instance. -/
def ScalarExpr : Expr → Prop
  | .boolean _ | .number _ | .text _ | .unit _ | .prim _ _ | .range _ _ | .lower _ | .upper _
  | .member _ _ | .and _ | .or _ | .any _ _ | .all _ _ | .sum _ _ _ | .product _ _
  | .unique _ => True
  | _ => False

theorem scalarExpr_typed {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (hE : ScalarExpr e)
    (h : TypedP P Γ e T) : ∃ E, T = .elem E ∧ E.NoInstance := by
  cases h <;> simp only [ScalarExpr] at hE
  case prim ho _ => exact ⟨_, rfl, RankA.opType_noInst ho⟩
  case lower r _ => exact ⟨_, rfl, TS.rangeOf_noInstance r⟩
  case upper r _ => exact ⟨_, rfl, TS.rangeOf_noInstance r⟩
  case sum hT _ =>
    refine ⟨_, rfl, ?_⟩
    rcases hT with rfl | ⟨m, rfl⟩ <;> simp [Elem.NoInstance]
  case product hT =>
    refine ⟨_, rfl, ?_⟩
    rcases hT with rfl | rfl <;> simp [Elem.NoInstance]
  all_goals exact ⟨_, rfl, by simp [Elem.NoInstance]⟩

theorem scalarExpr_not_sizeOf {e : Expr} (hE : ScalarExpr e) : ¬ e.IsSizeOf := by
  cases e <;> simp_all [ScalarExpr, Expr.IsSizeOf]

/-- The forms whose rule passes no family on: no `Place.Flows`, no projection, pick or `given`. -/
def NoFamExpr : Expr → Prop
  | .boolean _ | .number _ | .text _ | .unit _ | .prim _ _ | .member _ _ | .and _ | .or _
  | .any _ _ | .all _ _ | .sum _ _ _ | .unique _ | .self | .apply _ _ _ | .violate _ _ _
  | .sizeOf _ _ | .list _ _ | .map _ _ => True
  | _ => False

/-- A place of a form that passes no family on has no `FamStep`. -/
theorem noFam_famStep {Φ : Frame} {e : Expr} (hE : NoFamExpr e) (ρ : Place) :
    ¬ FamStep w ⟨Φ, e⟩ ρ :=
  famStep_none (fun ρ hf => by cases e <;> simp_all [NoFamExpr, Place.Flows])
    (by cases e <;> simp_all [NoFamExpr, Expr.picksFrom?])
    (fun _ _ _ _ h => by subst h; simp [NoFamExpr] at hE)
    (fun _ _ h => by subst h; simp [NoFamExpr] at hE) ρ

/-- **The scalar forms**: a good place of one has no instance and no element; a count of at least
one value bounds it, with at least one family when the form passes none on. -/
theorem cntOK_scalar (H : TS.Hyp w A L) {Φ : Frame} {e : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hE : ScalarExpr e) (hN : NoFamExpr e) {k : Cnt} (hv : 1 ≤ k.v) (hfa : 1 ≤ k.fa) :
    CntOK w ⟨Φ, e⟩ k :=
  CntOK.none
    (noInst_of_elemTy H hg (scalarExpr_not_sizeOf hE) fun _ _ _ hT => scalarExpr_typed hE hT)
    (noElem_of_elemTy H hg (scalarExpr_not_sizeOf hE) fun _ _ _ hT => by
      obtain ⟨E, h, -⟩ := scalarExpr_typed hE hT
      exact ⟨E, h⟩) (noFam_famStep hN) hv hfa

/-- **The sets of a scalar form**: no instance and no element. -/
theorem cntB_scalar (H : TS.Hyp w A L) {π : Place} (hg : GoodP w A π) (hE : ScalarExpr π.expr)
    (k : Cnt) : CntB w π k :=
  CntB.none
    (noInst_of_elemTy H hg (scalarExpr_not_sizeOf hE) fun _ _ _ hT => scalarExpr_typed hE hT)
    (noElem_of_elemTy H hg (scalarExpr_not_sizeOf hE) fun _ _ _ hT => by
      obtain ⟨E, h, -⟩ := scalarExpr_typed hE hT
      exact ⟨E, h⟩) k

/-! ## Elements and lists -/

/-- The forms whose types are those of an element have no element. -/
theorem elemExpr_noElem (H : TS.Hyp w A L) {π : Place} (hg : GoodP w A π) (hE : ElemExpr π.expr)
    (t : Thunk) : ¬ ElemFrom w π t :=
  noElem_of_elemTy H hg (elemExpr_not_sizeOf hE) (fun _ _ hΓ hT => elemExpr_typed hE hΓ hT) t

/-- The forms whose types are lists or tables. -/
def ListExpr : Expr → Prop
  | .list _ _ | .append _ _ | .map _ _ | .filter _ _ | .sort _ _ _ | .top _ _ | .index _ => True
  | _ => False

theorem listExpr_typed {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (hE : ListExpr e)
    (h : TypedP P Γ e T) (E : Elem) : T ≠ .elem E := by
  cases h <;> simp_all [ListExpr]

theorem listExpr_not_sizeOf {e : Expr} (hE : ListExpr e) : ¬ e.IsSizeOf := by
  cases e <;> simp_all [ListExpr, Expr.IsSizeOf]

/-- The forms of a list have no instance. -/
theorem listExpr_noInst (H : TS.Hyp w A L) {π : Place} (hg : GoodP w A π) (hE : ListExpr π.expr)
    (j : Instance) : ¬ MayOut w π (.val (.inst j)) :=
  noInst_of_listTy H hg (listExpr_not_sizeOf hE) (fun _ _ _ hT => listExpr_typed hE hT) j

/-! ## Instances that a place has by its rule alone -/

/-- An instance of a place: by a rule of the world that gives a value that need not be rigid. -/
theorem inst_step {π : Place} {j : Instance} (h : MayOut w π (.val (.inst j))) :
    (∃ M rs, AStep w M π rs (.val (.inst j)) ∧ ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∨
    (∃ Φ k l Ψ op t, π = ⟨Φ, .binder k⟩ ∧ Φ.bound[k]? = some ((.pending l Ψ, 0), op) ∧
      ElemFrom w ⟨Ψ, l⟩ t ∧ ForceOut w t (.val (.inst j))) ∨
    (∃ Φ x l t, π = ⟨Φ, x⟩ ∧ x.picksFrom? = some l ∧ ElemFrom w ⟨Φ, l⟩ t ∧
      ForceOut w t (.val (.inst j))) ∨
    (∃ Φ l b, π = ⟨Φ, .product l b⟩) := by
  have hrig := inst_nr j
  generalize ho : (Outcome.val (.inst j)) = o at h
  cases h with
  | step hA hr => subst ho; exact Or.inl ⟨_, _, hA, hr⟩
  | free _ _ hv => exact absurd (hv _ ho.symm) hrig
  | split _ _ _ hv => exact absurd (hv _ ho.symm) hrig
  | opened _ _ _ _ hv => exact absurd (hv _ ho.symm) hrig
  | unknown _ hv => exact absurd (hv _ ho.symm) hrig
  | element hk ht hf => subst ho; exact Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, hk, ht, hf⟩)
  | pick hx _ _ ht hf => subst ho; exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, hx, ht, hf⟩))
  | pickFree _ _ _ hv => exact absurd (hv _ ho.symm) hrig
  | product => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
  | changing _ _ hv => exact absurd (hv _ ho.symm) hrig

/-- A value of a place that is no rigid one: by a rule of the world that gives a value that need
not be rigid. -/
theorem val_step {π : Place} {v : Value} (h : MayOut w π (.val v)) (hrig : ¬ v.Rigid) :
    (∃ M rs, AStep w M π rs (.val v) ∧ ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∨
    (∃ Φ k l Ψ op t, π = ⟨Φ, .binder k⟩ ∧ Φ.bound[k]? = some ((.pending l Ψ, 0), op) ∧
      ElemFrom w ⟨Ψ, l⟩ t ∧ ForceOut w t (.val v)) ∨
    (∃ Φ x l t, π = ⟨Φ, x⟩ ∧ x.picksFrom? = some l ∧ ElemFrom w ⟨Φ, l⟩ t ∧
      ForceOut w t (.val v)) ∨
    (∃ Φ l b, π = ⟨Φ, .product l b⟩) := by
  generalize ho : (Outcome.val v) = o at h
  cases h with
  | step hA hr => subst ho; exact Or.inl ⟨_, _, hA, hr⟩
  | free _ _ hv => exact absurd (hv _ ho.symm) hrig
  | split _ _ _ hv => exact absurd (hv _ ho.symm) hrig
  | opened _ _ _ _ hv => exact absurd (hv _ ho.symm) hrig
  | unknown _ hv => exact absurd (hv _ ho.symm) hrig
  | element hk ht hf => subst ho; exact Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, hk, ht, hf⟩)
  | pick hx _ _ ht hf => subst ho; exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, hx, ht, hf⟩))
  | pickFree _ _ _ hv => exact absurd (hv _ ho.symm) hrig
  | product => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
  | changing _ _ hv => exact absurd (hv _ ho.symm) hrig

/-- A list is no rigid value. -/
theorem listLike_not_rigid {v : Value} (h : v.IsListLike) : ¬ v.Rigid := by
  intro hr
  obtain ⟨ts, hts⟩ := h
  rw [hr.asList_none] at hts
  cases hts

/-- An instance of `self` is the instance of its frame. -/
theorem self_inst {Φ : Frame} {j : Instance} (h : MayOut w ⟨Φ, .self⟩ (.val (.inst j))) :
    j = Φ.instance := by
  rcases inst_step h with ⟨M, rs, hA, -⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
      ⟨_, x, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs =>
      cases hs
      rfl
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · cases h'
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

/-- An instance of an application is the one it makes. -/
theorem apply_inst {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} {j : Instance}
    (h : MayOut w ⟨Φ, .apply f n args⟩ (.val (.inst j))) :
    j = .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ)) := by
  rcases inst_step h with ⟨M, rs, hA, -⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
      ⟨_, x, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs =>
      cases hs
      rfl
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · cases h'
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

/-- **`self`**: one instance, no element, its own place as its one family. -/
theorem cntOK_self (H : TS.Hyp w A L) {Φ : Frame} (hg : GoodP w A ⟨Φ, .self⟩) :
    CntOK w ⟨Φ, .self⟩ Cnt.one.own := by
  have hne := elemExpr_noElem H hg (by simp [ElemExpr])
  refine ⟨⟨(AtMost.singleton Φ.instance).mono (fun j hj => self_inst hj) le_rfl,
    AtMost.none (fun _ hj => by obtain ⟨t, ht, _⟩ := hj; exact hne t ht) _,
    AtMost.none (fun _ h => hne _ h) _, fun t ht => absurd ht (hne t)⟩,
    pending_empty (fun _ h => hne _ h),
    fun _ _ _ => le_rfl, fun _ hR _ ha => fams_self hR ha (noFam_famStep trivial),
    fun _ _ _ hρ => absurd hρ (hne _)⟩

/-- **`apply`**: one instance, no element, its own place as its one family. -/
theorem cntOK_apply (H : TS.Hyp w A L) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) : CntOK w ⟨Φ, .apply f n args⟩ Cnt.one.own := by
  have hne := elemExpr_noElem H hg (by simp [ElemExpr])
  refine ⟨⟨(AtMost.singleton _).mono (fun j hj => apply_inst hj) le_rfl,
    AtMost.none (fun _ hj => by obtain ⟨t, ht, _⟩ := hj; exact hne t ht) _,
    AtMost.none (fun _ h => hne _ h) _, fun t ht => absurd ht (hne t)⟩,
    pending_empty (fun _ h => hne _ h),
    fun _ _ _ => le_rfl, fun _ hR _ ha => fams_self hR ha (noFam_famStep trivial),
    fun _ _ _ hρ => absurd hρ (hne _)⟩

end Lemma.Link.RoomCount.CntS
