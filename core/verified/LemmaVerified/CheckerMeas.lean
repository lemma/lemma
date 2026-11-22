import LemmaVerified.CheckerScope
import LemmaCore.Soundness

/-!
# Proof 2: the helpers of measure typing

The checker's measure helpers (`check.family_of`, `check.unit_of`, `check.is_static`,
`check.owner_ok`, `check.measure_of`, `check.first_family`, `check.one_family`,
`check.base_ty`, ...) return `ok`, with results described by functions on the program
(`staticL`, `measOfP`, `firstFamP`, `oneFamP`, `baseTyP`) that are related here to the
model's `Family.static`, `measFamTy`, `OneFam` and `baseTy`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

instance : Inhabited check.Syn := ⟨⟨0#usize, .Any⟩⟩

theorem get!_eq {T : Type} [Inhabited T] (l : List T) (i : Nat) (h : i < l.length) : l[i]! = l[i] := by
  simp [h]

def numberTy : program.Ty := ⟨0#usize, .Scalar .Number⟩

/-- A scale term. -/
def isTermL : program.Scale S → Bool
  | .Term _ => true
  | .Lit _ => false

/-- Every unit of the family has a literal scale. -/
def staticL (fam : program.Family S) : Bool := fam.units.val.all (fun sc => !isTermL sc)

/-- Unit `u` of family `f`, which is `fam`. -/
def UnitOf (P : program.Program S) (f u : Usize) (fam : program.Family S) : Prop :=
  P.families.val[f.val]? = some fam ∧ u.val < fam.units.val.length

/-- Unit `u` of `fam` has a literal scale (`check.dynamic_unit` is false). -/
def LitUnit (fam : program.Family S) (u : Usize) : Prop :=
  ∀ a, fam.units.val[u.val]? = some (.Term a) → False

theorem litUnit_of {fam : program.Family S} {u : Usize} (h : u.val < fam.units.val.length)
    (hd : isTermL (fam.units.val[u.val]'h) = false) : LitUnit fam u := by
  intro a ha
  rw [List.getElem?_eq_getElem h] at ha
  rw [Option.some.inj ha] at hd
  simp [isTermL] at hd

/-- What `owner_ok` establishes of the owner of a literal or of a fresh result. -/
def OwnLocal (syns : List check.Syn) (fam : program.Family S) : program.OwnKind → Option Usize → Prop
  | .Static, w => w = none ∧ staticL fam = true
  | .Frame, w => w = none
  | .Term, w => ∃ c, w = some c ∧ Sem syns[c.val]! (.inst [fam.owner.val])

/-- The family and sizedness of a measure type. -/
def measOfP (ty : program.Ty) : Option (Usize × Bool) :=
  if ty.lists.val = 0 then
    match ty.base with
    | .Measure f s => some (f, s)
    | _ => none
  else none

def measFamP (ty : program.Ty) : Option Usize := (measOfP ty).map (·.1)

/-- The family and sizedness of the measures of a type, under its list constructors. -/
def elemMeasP (ty : program.Ty) : Option (Usize × Bool) :=
  match ty.base with
  | .Measure f s => some (f, s)
  | _ => none

theorem elemMeasP_of_meas {ty : program.Ty} {x : Usize × Bool} (h : measOfP ty = some x) :
    elemMeasP ty = some x := by
  unfold measOfP at h
  unfold elemMeasP
  split at h
  · cases hb : ty.base <;> simp_all
  · cases h

def firstStepP (found : Option Usize) (ty : program.Ty) : Option Usize :=
  match found with
  | some f => some f
  | none => measFamP ty

/-- The family of the first measure among types. -/
def firstFamP (l : List program.Ty) : Option Usize := l.foldl firstStepP none

def inFamP (ty : program.Ty) (f : Usize) : Bool :=
  match measFamP ty with
  | some g => decide (g = f)
  | none => true

/-- The measures among the types are of one family, for an additive operator. -/
def oneFamP (o : program.Op) (l : List program.Ty) : Bool :=
  if (absOp o).additive then
    match firstFamP l with
    | none => true
    | some f => l.all (fun ty => inFamP ty f)
  else true

/-- The type a primitive reads for an operand: a measure's base magnitude is a number. -/
def baseTyP (ty : program.Ty) : program.Ty :=
  match measOfP ty with
  | some _ => numberTy
  | none => ty

/-- The scalar kinds with an order (`program.ScalarKind.ordered`), the model's
`PrimTyping.ordered`. -/
def kindOrdered : program.ScalarKind → Bool
  | .Number | .Ratio | .Date => true
  | _ => false

/-- A type with an order: the model's `OrdTy` at `kindOrdered`. -/
def OrdL : LTy → Prop
  | .scalar k => kindOrdered k = true
  | .measure _ _ => True
  | _ => False

/-- Whether a program type has an order (`check.ordered_ty`). -/
def ordTyP (ty : program.Ty) : Bool :=
  if ty.lists.val = 0 then
    match ty.base with
    | .Scalar k => kindOrdered k
    | .Measure _ _ => true
    | _ => false
  else false

/-! ## The model's reading -/

theorem measOfP_abs {ty : program.Ty} {f : Usize} {s : Bool} (h : measOfP ty = some (f, s)) :
    absTy ty = .measure f.val s := by
  unfold measOfP at h
  split at h
  · rename_i h0
    split at h
    · rename_i f' s' hb
      cases h
      simp [absTy, h0, hb, wrap, absBase]
    · cases h
  · cases h

theorem measOfP_of_abs {ty : program.Ty} {F : Nat} {s : Bool} (h : absTy ty = .measure F s) :
    ∃ f : Usize, measOfP ty = some (f, s) ∧ f.val = F := by
  obtain ⟨h0, f, hb, hf⟩ := absTy_measure h
  exact ⟨f, by simp [measOfP, h0, hb], hf⟩

theorem measOfP_none {ty : program.Ty} (h : measOfP ty = none) (F : Nat) (s : Bool) :
    absTy ty ≠ .measure F s := by
  intro ha
  obtain ⟨f, hf, -⟩ := measOfP_of_abs ha
  rw [h] at hf; cases hf

theorem firstStep_some (l : List program.Ty) (f : Usize) : l.foldl firstStepP (some f) = some f := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.foldl, firstStepP] using ih

theorem firstFamP_cons (x : program.Ty) (l : List program.Ty) :
    firstFamP (x :: l) = match measFamP x with
      | some f => some f
      | none => firstFamP l := by
  unfold firstFamP
  simp only [List.foldl, firstStepP]
  cases measFamP x with
  | none => rfl
  | some f => exact firstStep_some l f

theorem firstFamP_abs (l : List program.Ty) :
    (firstFamP l).map (·.val) = LemmaCore.measFamTy (l.map absTy) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [firstFamP_cons]
    cases hx : measOfP x with
    | none =>
      have hm : measFamP x = none := by simp [measFamP, hx]
      simp only [hm, ih]
      cases ha : absTy x with
      | measure F s => exact absurd ha (measOfP_none hx F s)
      | _ => rw [List.map_cons, ha]; rfl
    | some p =>
      obtain ⟨f, s⟩ := p
      have hm : measFamP x = some f := by simp [measFamP, hx]
      simp only [hm, List.map_cons, measOfP_abs hx, LemmaCore.measFamTy, Option.map_some]

theorem firstFamP_mem {l : List program.Ty} {f : Usize} (h : firstFamP l = some f) :
    ∃ x ∈ l, measFamP x = some f := by
  induction l with
  | nil => simp [firstFamP] at h
  | cons x l ih =>
    rw [firstFamP_cons] at h
    cases hx : measFamP x with
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hy'⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    | some g =>
      rw [hx] at h
      cases h
      exact ⟨x, List.mem_cons_self, hx⟩

theorem measFamP_of_abs {ty : program.Ty} {F : Nat} {s : Bool} (h : absTy ty = .measure F s) :
    ∃ f : Usize, measFamP ty = some f ∧ f.val = F := by
  obtain ⟨f, hf, hv⟩ := measOfP_of_abs h
  exact ⟨f, by simp [measFamP, hf], hv⟩

theorem measFamTy_isSome (l : List LTy) (F : Nat) (s : Bool) (h : LemmaCore.Ty.measure F s ∈ l) :
    (LemmaCore.measFamTy l).isSome = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases a with
    | measure G r => rfl
    | _ => simp only [LemmaCore.measFamTy]; exact ih (by simpa using h)

/-- A program type with a family is a measure: the program has no ranges of measures. -/
theorem absTy_fam {t : program.Ty} {F : Nat} (h : (absTy t).fam = some F) :
    ∃ sz, absTy t = .measure F sz := by
  unfold absTy at h ⊢
  cases hn : t.lists.val with
  | zero =>
    rw [hn] at h
    cases hb : t.base <;> rw [hb] at h <;> simp [wrap, absBase, LemmaCore.Ty.fam] at h
    subst h
    exact ⟨_, rfl⟩
  | succ n => rw [hn] at h; simp [wrap, LemmaCore.Ty.fam] at h

/-- No program type is a range of measures: the program has none. -/
theorem absTy_not_mrange (t : program.Ty) (F : Nat) (sz : Bool) : absTy t ≠ .mrange F sz := by
  intro h
  have : (absTy t).fam = some F := by rw [h]; rfl
  obtain ⟨s, hs⟩ := absTy_fam this
  rw [hs] at h
  cases h

theorem oneFamP_abs {o : program.Op} {l : List program.Ty} (h : oneFamP o l = true) :
    LemmaCore.OneFam (absOp o) (l.map absTy) := by
  intro hadd a b F G ha hb haF hbG
  unfold oneFamP at h
  rw [hadd] at h
  simp only [ite_true] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  obtain ⟨s, hxF⟩ := absTy_fam haF
  obtain ⟨r, hyG⟩ := absTy_fam hbG
  have hF : LemmaCore.Ty.measure F s ∈ l.map absTy := hxF ▸ List.mem_map_of_mem hx
  obtain ⟨fx, hfx, hfxv⟩ := measFamP_of_abs hxF
  obtain ⟨fy, hfy, hfyv⟩ := measFamP_of_abs hyG
  cases hff : firstFamP l with
  | none =>
    exfalso
    have := firstFamP_abs l
    rw [hff] at this
    have h2 := measFamTy_isSome _ F s hF
    rw [← this] at h2
    cases h2
  | some f =>
    rw [hff] at h
    simp only [List.all_eq_true] at h
    have h1 := h x hx
    have h2 := h y hy
    simp only [inFamP, hfx, decide_eq_true_eq] at h1
    simp only [inFamP, hfy, decide_eq_true_eq] at h2
    rw [← hfxv, ← hfyv, h1, h2]

theorem baseTyP_abs (T : LemmaCore.PrimTyping program.ScalarKind) (hT : T.number = .Number) (ty : program.Ty) :
    absTy (baseTyP ty) = LemmaCore.baseTy T (absTy ty) := by
  unfold baseTyP
  cases h : measOfP ty with
  | some p =>
    obtain ⟨f, s⟩ := p
    rw [measOfP_abs h]
    simp [LemmaCore.baseTy, numberTy, absTy, wrap, absBase, hT]
  | none =>
    simp only
    cases ha : absTy ty with
    | measure F s => exact absurd ha (measOfP_none h F s)
    | _ => rfl

theorem staticL_abs_units {fam : program.Family S} (h : staticL fam = true) (u : Nat) (a : Usize) :
    fam.units.val[u]? ≠ some (.Term a) := by
  intro hu
  unfold staticL at h
  rw [List.all_eq_true] at h
  have := h _ (List.mem_of_getElem? hu)
  simp [isTermL] at this

theorem ordTyP_abs {ty : program.Ty} (h : ordTyP ty = true) : OrdL (absTy ty) := by
  rcases ty with ⟨n, base⟩
  unfold ordTyP at h
  split at h
  · rename_i h0
    simp only at h0
    unfold absTy
    simp only [h0, wrap]
    cases base <;> simp_all [absBase, OrdL]
  · cases h

/-- The order of a scalar kind, as the translation reads it. -/
theorem scalar_ordered_eq (k : program.ScalarKind) : program.ScalarKind.ordered k = ok (kindOrdered k) := by
  cases k <;> rfl

theorem ordered_ty_eq (ty : program.Ty) : check.ordered_ty ty = ok (ordTyP ty) := by
  rcases ty with ⟨n, base⟩
  unfold check.ordered_ty ordTyP
  by_cases h0 : n = 0#usize
  · subst h0
    cases base <;> simp [scalar_ordered_eq]
  · have : n.val ≠ 0 := fun h => h0 (by scalar_tac)
    simp [h0, this]

/-! ## The helpers -/

theorem is_term_scale_eq (sc : program.Scale S) : check.is_term_scale sc = ok (isTermL sc) := by
  cases sc <;> rfl

theorem is_static_eq (fam : program.Family S) : check.is_static fam = ok (staticL fam) := by
  unfold check.is_static check.is_static_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  generalize hs : alloc.vec.Vec.deref fam.units = s
  have hsv : s.val = fam.units.val := by rw [← hs]; simp
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.is_static_loop.body p.1 p.2) s id
    (fun i all => all = (s.val.take i).all (fun sc => !isTermL sc))
    (by
      intro i st hi hinv
      refine ⟨if isTermL s.val[i] then false else st, ?_, ?_⟩
      · cases hx : isTermL s.val[i] <;> simp [check.is_static_loop.body, next_lt s i hi, is_term_scale_eq, hx]
      · rw [List.take_succ_eq_append_getElem hi, List.all_append, ← hinv]
        cases hx : isTermL s.val[i] <;> simp [hx])
    (by intro i st hi; simp [check.is_static_loop.body, next_ge s i hi])
    0 true (by simp) (Nat.zero_le _)
  rw [hl, hi, List.take_of_length_le (Nat.le_refl _), hsv]
  rfl

theorem dynamic_unit_eq (fam : program.Family S) (u : Usize) (h : u.val < fam.units.val.length) :
    check.dynamic_unit fam u = ok (isTermL fam.units.val[u.val]) := by
  simp [check.dynamic_unit, vec_index _ _ h, is_term_scale_eq]

theorem family_of_spec (P : program.Program S) (f t : Usize) :
    ∃ r, check.family_of P f t = ok r ∧ ∀ fam, r = .Ok fam → P.families.val[f.val]? = some fam := by
  unfold check.family_of
  by_cases h : P.families.val.length ≤ f.val
  · exact ⟨_, by simp [h]; rfl, fun fam hf => by cases hf⟩
  · have h' : f.val < P.families.val.length := by omega
    exact ⟨_, by simp [h, vec_index _ _ h']; rfl, fun fam hf => by cases hf; simp [h']⟩

theorem unit_of_spec (P : program.Program S) (f u t : Usize) :
    ∃ r, check.unit_of P f u t = ok r ∧ ∀ fam, r = .Ok fam → UnitOf P f u fam := by
  unfold check.unit_of
  obtain ⟨r, hr, hri⟩ := family_of_spec P f t
  cases r with
  | Err e => exact ⟨_, by simp [hr]; rfl, fun fam h => by cases h⟩
  | Ok fam =>
    by_cases hu : fam.units.val.length ≤ u.val
    · exact ⟨_, by simp [hr, hu]; rfl, fun fam' h => by cases h⟩
    · exact ⟨_, by simp [hr, hu]; rfl, fun fam' h => by cases h; exact ⟨hri fam rfl, by omega⟩⟩

@[simp] theorem number_ty_eq : check.number_ty = ok numberTy := rfl

theorem inst_ty_spec (d : Usize) :
    ∃ v, check.inst_ty d = ok ⟨0#usize, .Inst v⟩ ∧ v.val = [d] := by
  refine ⟨_, by simp [check.inst_ty, lift, alloc.slice.Slice.to_vec, Slice.clone,
    list_clone_eq clone_usize_lawful]; rfl, ?_⟩
  simp [alloc.vec.Vec.val]

theorem absTy_inst (v : alloc.vec.Vec Usize) (d : Usize) (h : v.val = [d]) :
    absTy ⟨0#usize, .Inst v⟩ = .inst [d.val] := by
  simp [absTy, wrap, absBase, ids, h]

@[simp] theorem is_none_term_eq (c : Option Usize) : check.is_none_term c = ok c.isNone := by
  simp [check.is_none_term]

theorem owner_ok_spec (fam : program.Family S) (o : program.OwnKind) (w : Option Usize) (t : Usize)
    (syns : Slice check.Syn) (hw : ∀ c, w = some c → c.val < syns.val.length) :
    ∃ r, check.owner_ok fam o w t syns = ok r ∧ (r = .Ok () → OwnLocal syns.val fam o w) := by
  unfold check.owner_ok
  cases o with
  | Static =>
    cases w with
    | some c => exact ⟨_, by simp; rfl, fun h => by cases h⟩
    | none =>
      cases hs : staticL fam with
      | false => exact ⟨_, by simp [is_static_eq, hs]; rfl, fun h => by cases h⟩
      | true => exact ⟨_, by simp [is_static_eq, hs]; rfl, fun _ => ⟨rfl, hs⟩⟩
  | Frame =>
    cases w with
    | some c => exact ⟨_, by simp; rfl, fun h => by cases h⟩
    | none => exact ⟨_, by simp; rfl, fun _ => rfl⟩
  | Term =>
    cases w with
    | none => exact ⟨_, by simp; rfl, fun h => by cases h⟩
    | some c =>
      have hc := hw c rfl
      obtain ⟨v, hv, hvv⟩ := inst_ty_spec fam.owner
      obtain ⟨b, hb, hbi⟩ := fits_spec syns.val[c.val] ⟨0#usize, .Inst v⟩
      cases b with
      | false => exact ⟨_, by simp [slice_index syns c hc, hv, hb]; rfl, fun h => by cases h⟩
      | true =>
        refine ⟨_, by simp [slice_index syns c hc, hv, hb]; rfl, fun _ => ⟨c, rfl, ?_⟩⟩
        rw [get!_eq _ _ hc, ← absTy_inst v fam.owner hvv]
        exact hbi rfl

/-- A literal without an owner in a unit with a literal scale of a dynamic family
(`check.is_loose_lit`). -/
def looseLitB (fam : program.Family S) (u : Usize) : program.OwnKind → Option Usize → Bool
  | .Static, w => w.isNone && !staticL fam && (fam.units.val[u.val]?.all (fun sc => !isTermL sc))
  | _, _ => false

theorem is_loose_lit_eq (fam : program.Family S) (u : Usize) (h : u.val < fam.units.val.length)
    (o : program.OwnKind) (w : Option Usize) : check.is_loose_lit fam u o w = ok (looseLitB fam u o w) := by
  unfold check.is_loose_lit
  cases o with
  | Static =>
    cases w with
    | some c => simp [looseLitB]
    | none =>
      cases hs : staticL fam <;>
        simp [looseLitB, is_static_eq, hs, dynamic_unit_eq fam u h, List.getElem?_eq_getElem h]
  | Frame => simp [looseLitB]
  | Term => simp [looseLitB]

theorem looseLitB_static {fam : program.Family S} {u : Usize} {o : program.OwnKind} {w : Option Usize}
    (h : looseLitB fam u o w = true) : o = .Static ∧ w = none ∧ staticL fam = false ∧
      ∀ a, fam.units.val[u.val]? = some (.Term a) → False := by
  cases o with
  | Static =>
    simp only [looseLitB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hw, hs⟩, hl⟩ := h
    refine ⟨rfl, Option.isNone_iff_eq_none.1 hw, hs, fun a ha => ?_⟩
    rw [ha] at hl
    simp [isTermL] at hl
  | Frame => simp [looseLitB] at h
  | Term => simp [looseLitB] at h

theorem require_number_spec (inst : program.Scalar S) (hk : ∀ s, ∃ k, inst.kind s = ok k) (n : S) (t : Usize) :
    ∃ r, check.require_number inst n t = ok r ∧ (r = .Ok () → inst.kind n = ok .Number) := by
  unfold check.require_number
  obtain ⟨k, hkn⟩ := hk n
  obtain ⟨b, hb, hbi⟩ := same_eq k .Number
  cases b with
  | false => exact ⟨_, by simp [hkn, hb]; rfl, fun h => by cases h⟩
  | true => exact ⟨_, by simp [hkn, hb]; rfl, fun _ => by rw [hkn, hbi.1 rfl]⟩

theorem elem_measure_of_eq (ty : program.Ty) : check.elem_measure_of ty = ok (elemMeasP ty) := by
  unfold check.elem_measure_of elemMeasP
  cases ty.base <;> rfl

theorem family_known_ok (P : program.Program S) (ty : program.Ty) :
    ∃ b, check.family_known P ty = ok b ∧
      (b = true → ∀ f s, ty.base = .Measure f s → f.val < P.families.val.length) := by
  unfold check.family_known
  rw [elem_measure_of_eq]
  cases he : elemMeasP ty with
  | none => exact ⟨true, by simp, fun _ f s hb => by simp [elemMeasP, hb] at he⟩
  | some x =>
    obtain ⟨f, s⟩ := x
    refine ⟨_, by simp; rfl, fun hb f' s' hb' => ?_⟩
    simp [elemMeasP, hb'] at he
    obtain ⟨rfl, rfl⟩ := he
    simpa using hb

theorem measure_of_eq (ty : program.Ty) : check.measure_of ty = ok (measOfP ty) := by
  unfold check.measure_of measOfP
  by_cases h : ty.lists = 0#usize
  · have h' : ty.lists.val = 0 := by rw [h]; rfl
    cases hb : ty.base <;> simp_all
  · have h' : ¬ ty.lists.val = 0 := fun e => h ((usize_eq_iff _ _).2 e)
    simp [h, h']

theorem measure_family_eq (ty : program.Ty) : check.measure_family ty = ok (measFamP ty) := by
  unfold check.measure_family measFamP measOfP
  by_cases h : ty.lists = 0#usize
  · have h' : ty.lists.val = 0 := by rw [h]; rfl
    cases hb : ty.base <;> simp_all
  · have h' : ¬ ty.lists.val = 0 := fun e => h ((usize_eq_iff _ _).2 e)
    simp [h, h']

theorem first_step_eq (found : Option Usize) (ty : program.Ty) :
    check.first_step found ty = ok (firstStepP found ty) := by
  cases found <;> simp [check.first_step, firstStepP, measure_family_eq]

theorem first_family_eq (tys : Slice program.Ty) : check.first_family tys = ok (firstFamP tys.val) := by
  unfold check.first_family check.first_family_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.first_family_loop.body p.1 p.2) tys id
    (fun i found => found = (tys.val.take i).foldl firstStepP none)
    (by
      intro i st hi hinv
      refine ⟨firstStepP st tys.val[i], by simp [check.first_family_loop.body, next_lt tys i hi,
        first_step_eq], ?_⟩
      rw [List.take_succ_eq_append_getElem hi, List.foldl_append, ← hinv]
      rfl)
    (by intro i st hi; simp [check.first_family_loop.body, next_ge tys i hi])
    0 none (by simp) (Nat.zero_le _)
  rw [hl, hi, List.take_of_length_le (Nat.le_refl _)]
  rfl

theorem in_family_eq (ty : program.Ty) (f : Usize) : check.in_family ty f = ok (inFamP ty f) := by
  unfold check.in_family inFamP
  simp only [measure_family_eq, bind_ok]
  cases measFamP ty <;> simp

theorem additive_eq (o : program.Op) : check.additive o = ok (absOp o).additive := by
  cases o <;> rfl

theorem one_family_eq (o : program.Op) (tys : Slice program.Ty) :
    check.one_family o tys = ok (oneFamP o tys.val) := by
  unfold check.one_family oneFamP
  simp only [additive_eq, bind_ok]
  cases hadd : (absOp o).additive with
  | false => simp
  | true =>
    simp only [ite_true, first_family_eq, bind_ok]
    cases hf : firstFamP tys.val with
    | none => simp
    | some f =>
      simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
      unfold check.one_family_loop
      obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.one_family_loop.body f p.1 p.2) tys id
        (fun i all => all = (tys.val.take i).all (fun ty => inFamP ty f))
        (by
          intro i st hi hinv
          refine ⟨if inFamP tys.val[i] f then st else false, ?_, ?_⟩
          · cases hx : inFamP tys.val[i] f <;>
              simp [check.one_family_loop.body, next_lt tys i hi, in_family_eq, hx]
          · rw [List.take_succ_eq_append_getElem hi, List.all_append, ← hinv]
            cases hx : inFamP tys.val[i] f <;> simp [hx])
        (by intro i st hi; simp [check.one_family_loop.body, next_ge tys i hi])
        0 true (by simp) (Nat.zero_le _)
      rw [hl, hi, List.take_of_length_le (Nat.le_refl _)]
      rfl

theorem base_ty_eq (ty : program.Ty) : check.base_ty ty = ok (baseTyP ty) := by
  unfold check.base_ty baseTyP
  simp only [measure_of_eq, bind_ok]
  cases measOfP ty <;> simp

theorem base_tys_spec (tys : Slice program.Ty) (t : Usize) :
    ∃ r, check.base_tys tys t = ok r ∧ ∀ v, r = .Ok v → v.val = tys.val.map baseTyP := by
  unfold check.base_tys check.base_tys_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.base_tys_loop.body t p.1 p.2) tys id
    (fun i (v : alloc.vec.Vec program.Ty) => v.val = (tys.val.take i).map baseTyP)
    (by
      intro i v hi hv
      obtain ⟨r, hr, hrv⟩ := push_checked_spec v (baseTyP tys.val[i]) t
      refine ⟨r, by simp [check.base_tys_loop.body, next_lt tys i hi, check.base_step, base_ty_eq, hr],
        fun v' h => ?_⟩
      rw [hrv v' h, hv, List.take_succ_eq_append_getElem hi, List.map_append]
      rfl)
    (by intro i e hi; exact ⟨e, by simp [check.base_tys_loop.body, next_lt tys i hi, check.base_step]⟩)
    (by intro i st hi; simp [check.base_tys_loop.body, next_ge tys i hi])
    (alloc.vec.Vec.new _) (by simp)
  exact ⟨r, hl, fun v h => by rw [hr v h, List.take_of_length_le (Nat.le_refl _)]⟩

theorem measure_in_spec (s : check.Syn) (f : Usize) :
    ∃ r, check.measure_in s f = ok r ∧ ∀ b, r = some b → Sem s (.measure f.val b) := by
  unfold check.measure_in
  rcases s with ⟨n, fl⟩
  by_cases h : n = 0#usize
  · subst h
    cases fl with
    | Any => exact ⟨_, by simp; rfl, fun b hb => by cases hb; exact ⟨_, rfl⟩⟩
    | AtLeast ds => exact ⟨_, by simp; rfl, fun b hb => by cases hb⟩
    | Exact b =>
      cases b with
      | Bool => exact ⟨_, by simp; rfl, fun b hb => by cases hb⟩
      | Scalar k => exact ⟨_, by simp; rfl, fun b hb => by cases hb⟩
      | Inst ds => exact ⟨_, by simp; rfl, fun b hb => by cases hb⟩
      | Measure g sz =>
        by_cases hg : g = f
        · subst hg
          exact ⟨_, by simp; rfl, fun b hb => by cases hb; simp [Sem, wrap, absBase]⟩
        · exact ⟨_, by simp [hg]; rfl, fun b hb => by cases hb⟩
  · exact ⟨_, by simp [h]; rfl, fun b hb => by cases hb⟩

theorem measure_syn_of_spec (s : check.Syn) :
    ∃ r, check.measure_syn_of s = ok r ∧ ∀ f b, r = some (f, b) → Sem s (.measure f.val b) := by
  unfold check.measure_syn_of
  rcases s with ⟨n, fl⟩
  by_cases h : n = 0#usize
  · subst h
    cases fl with
    | Any => exact ⟨_, by simp; rfl, fun f b hb => by cases hb⟩
    | AtLeast ds => exact ⟨_, by simp; rfl, fun f b hb => by cases hb⟩
    | Exact b =>
      cases b with
      | Bool => exact ⟨_, by simp; rfl, fun f b hb => by cases hb⟩
      | Scalar k => exact ⟨_, by simp; rfl, fun f b hb => by cases hb⟩
      | Inst ds => exact ⟨_, by simp; rfl, fun f b hb => by cases hb⟩
      | Measure g sz => exact ⟨_, by simp; rfl, fun f b hb => by cases hb; simp [Sem, wrap, absBase]⟩
  · exact ⟨_, by simp [h]; rfl, fun f b hb => by cases hb⟩

/-- A measure literal. -/
def isMeasLitP : program.Term S → Bool
  | .MeasLit _ _ _ _ _ => true
  | _ => false

theorem is_meas_lit_eq (term : program.Term S) : check.is_meas_lit term = ok (isMeasLitP term) := by
  cases term <;> rfl

theorem sem_measure (f : Usize) (s : Bool) (ty : LTy) :
    Sem ⟨0#usize, .Exact (.Measure f s)⟩ ty ↔ ty = .measure f.val s := by
  simp [Sem, wrap, absBase]

end LemmaVerified
