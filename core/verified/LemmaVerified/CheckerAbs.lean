import LemmaVerified.CheckerMain
import LemmaCore.Termination

/-!
# Proof 2: the abstraction of a program

`absProgram` maps a `program.Program` to `LemmaCore.Program`. Terms are read from the
arena with fuel (`absT`): an accepted program's children come before their parents, so
the fuel of the number of terms reaches every leaf. Names are read from the name table
(`nameOf`); proof 2 assumes the table holds no name twice.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

def absLit : program.Lit S → LemmaCore.Lit S
  | .Bool b => .bool b
  | .Scalar s => .scalar s

def absOwn : program.OwnKind → LemmaCore.OwnKind
  | .Static => .static
  | .Frame => .self
  | .Term => .term

def absMRes : program.MRes → LemmaCore.MRes
  | .Plain => .plain
  | .Keep k => .keep k.val
  | .Loose u => .loose u.val
  | .Fresh f u o => .fresh f.val u.val (absOwn o)

/-- A literal of an application sized by the instance it binds, as the model's argument. -/
def absCallee (c : program.CalleeLit S) : Nat × LemmaCore.Term S :=
  (c.param.val, .measLit c.n c.family.val c.unit.val .callee none)

/-- The name with id `n`. -/
def nameOf (P : program.Program S) (n : Usize) : String := P.names.val[n.val]!

/-- One node, with its children read by `f`. -/
def absNode (P : program.Program S) (f : Usize → LemmaCore.Term S) : program.Term S → LemmaCore.Term S
  | .Lit l => .lit (absLit l)
  | .Veto m => .veto m
  | .Param d i => .param d.val i.val
  | .Result d i => .result d.val i.val
  | .Bound b => .bound b.val
  | .Implicit g => .implicit g.val
  | .Project r fl => .project (f r) (nameOf P fl)
  | .Apply d nm args provides callees => .apply d.val (nameOf P nm)
      (args.val.map (fun a => (a.1.val, f a.2)) ++ callees.val.map absCallee)
      (provides.val.map fun a => (a.1.val, f a.2))
  | .Select key cands => .select (f key) (cands.val.map fun c => (c.1, f c.2))
  | .Rows d i => .rows d.val i.val
  | .Op o ts => .op (absOp o) (ts.val.map f)
  | .And ts => .and (ts.val.map f)
  | .Or ts => .or (ts.val.map f)
  | .Choose d bs => .choose (f d) (bs.val.map fun b => (f b.1, f b.2))
  | .IsVeto c => .isVeto (f c)
  | .ListLit ts => .listLit (ts.val.map f)
  | .EmptyList => .emptyList
  | .Map l b body => .map (f l) b.val (f body)
  | .Fold k l b body z => .fold (absFold k) (f l) b.val (f body) z
  | .Filter l b body => .filter (f l) b.val (f body)
  | .First c => .first (f c)
  | .Last c => .last (f c)
  | .Sort l b body desc => .sort (f l) b.val (f body) desc
  | .Top l c => .top (f l) (f c)
  | .Find l b body => .find (f l) b.val (f body)
  | .Append l r => .append (f l) (f r)
  | .MeasLit n F u o w => .measLit n F.val u.val (absOwn o) (w.map f)
  | .Conv e F u b => .conv (f e) F.val u.val b
  | .Mop o ts r w => .mop (absOp o) (ts.val.map f) (absMRes r) (w.map f)
  | .Mfold k l b body r z => .mfold (absFold k) (f l) b.val (f body) (absMRes r) (z.map f)

/-- Term `i`, read with fuel `n`. -/
def absT (P : program.Program S) : Nat → Usize → LemmaCore.Term S
  | 0, _ => .veto none
  | n + 1, i => match P.terms.val[i.val]? with
    | some tm => absNode P (absT P n) tm
    | none => .veto none

/-- No term is a literal sized by the instance it binds: such literals are the
`callees` of an application. -/
theorem absNode_not_callee (P : program.Program S) (f : Usize → LemmaCore.Term S)
    (tm : program.Term S) : ¬ LemmaCore.IsCallee (absNode P f tm) := by
  intro h
  generalize hx : absNode P f tm = x at h
  cases h with
  | lit n F u o =>
    cases tm <;> simp [absNode] at hx
    case MeasLit o' w => cases o' <;> simp [absOwn] at hx
  | range =>
    cases tm <;> simp [absNode] at hx
    case Mop o' ts r w => cases r <;> simp [absMRes] at hx

theorem absT_not_callee (P : program.Program S) : ∀ m i, ¬ LemmaCore.IsCallee (absT P m i)
  | 0, _ => by intro h; simp only [absT] at h; cases h
  | n + 1, i => by
    unfold absT
    split
    · exact absNode_not_callee P _ _
    · intro h; cases h

/-- Term `i` of the program. -/
def absTerm (P : program.Program S) (i : Usize) : LemmaCore.Term S := absT P P.terms.val.length i

def absPred (P : program.Program S) : program.Pred → LemmaCore.Pred S
  | .Minimum a => .minimum (absTerm P a)
  | .Maximum a => .maximum (absTerm P a)
  | .Options ts => .options (ts.val.map (absTerm P))

def absKind : program.ParamKind → LemmaCore.ParamKind
  | .Scalar => .scalar
  | .List => .list
  | .Rows rd => .rows rd.val

def absParam (P : program.Program S) (pd : program.ParamDecl) : LemmaCore.ParamDecl S program.ScalarKind where
  «name» := nameOf P pd.name
  kind := absKind pd.kind
  ty := absTy pd.ty
  default := pd.default.map (absTerm P)
  preds := pd.preds.val.map (absPred P)
  origin := pd.origin.map (absTerm P)

def absResult (P : program.Program S) (rd : program.ResultDecl) : LemmaCore.ResultDecl S program.ScalarKind where
  «name» := nameOf P rd.name
  ty := absTy rd.ty
  body := absTerm P rd.body

def absDef (P : program.Program S) (dd : program.Def) : LemmaCore.Def S program.ScalarKind where
  «name» := nameOf P dd.name
  params := dd.params.val.map (absParam P)
  results := dd.results.val.map (absResult P)
  providers := dd.providers.val.map fun pv => (pv.1.val, absTerm P pv.2)

def absRoot (P : program.Program S) : program.RootBinding → LemmaCore.RootBinding S
  | .Now => .now
  | .Effective => .effective
  | .Global a => .global (absTerm P a)

def absScale (P : program.Program S) : program.Scale S → LemmaCore.Scale S
  | .Lit s => .lit s
  | .Term a => .term (absTerm P a)

def absFamily (P : program.Program S) (fam : program.Family S) : LemmaCore.Family S where
  owner := fam.owner.val
  units := fam.units.val.map (absScale P)

/-- The program in the model. -/
def absProgram (P : program.Program S) : LemmaCore.Program S program.ScalarKind where
  defs := P.defs.val.map (absDef P)
  implicits := P.implicits.val.map fun ig => (absRoot P ig.root, absTy ig.ty)
  binders := P.binders.val.map (nameOf P)
  families := P.families.val.map (absFamily P)

/-- The operator typing of the scalar instance (`LemmaCore.PrimTyping`): `op_type` on the
argument types, with numbers and dates of their kinds. -/
def typingOf (inst : program.Scalar S) : LemmaCore.PrimTyping program.ScalarKind where
  opTy o tys r := ∃ (o' : program.Op) (args : Slice program.Ty) (r' : program.Ty), absOp o' = o ∧
    args.val.map absTy = tys ∧ inst.op_type o' args = ok (some r') ∧ absTy r' = r
  number := .Number
  date := .Date
  ordered := kindOrdered

/-- A type with an order in the checker has one in the model. -/
theorem ordL_ordTy (inst : program.Scalar S) {ty : LTy} (h : OrdL ty) :
    LemmaCore.OrdTy (typingOf inst) ty := by
  cases ty <;> simp_all [OrdL, LemmaCore.OrdTy, typingOf]

/-! ## Reading the abstract program -/

theorem absT_succ (P : program.Program S) (n : Nat) (i : Usize) (h : i.val < P.terms.val.length) :
    absT P (n + 1) i = absNode P (absT P n) P.terms.val[i.val] := by
  simp [absT, h]

theorem abs_defs (P : program.Program S) (d : Nat) (dd : LemmaCore.Def S program.ScalarKind) :
    (absProgram P).defs[d]? = some dd ↔ ∃ (h : d < P.defs.val.length), dd = absDef P P.defs.val[d] := by
  simp only [absProgram, List.getElem?_map]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    exact ⟨hd, rfl⟩
  · rintro ⟨hd, rfl⟩
    simp [hd]

theorem abs_implTy (P : program.Program S) (g : Nat) (ty : LTy) :
    LemmaCore.implTy (absProgram P) g = some ty ↔
      ∃ (h : g < P.implicits.val.length), ty = absTy P.implicits.val[g].ty := by
  simp only [LemmaCore.implTy, absProgram, List.getElem?_map]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    exact ⟨hg, rfl⟩
  · rintro ⟨hg, rfl⟩
    simp [hg]

theorem abs_binders (P : program.Program S) (b : Nat) (h : b < P.binders.val.length) :
    ((absProgram P).binders[b]?).isSome = true := by
  simp [absProgram, h]

/-! ## Names -/

theorem nameOf_inj (P : program.Program S) (hn : P.names.val.Nodup) (a b : Usize)
    (ha : a.val < P.names.val.length) (hb : b.val < P.names.val.length) (h : nameOf P a = nameOf P b) :
    a = b := by
  simp only [nameOf, get!_eq _ _ ha, get!_eq _ _ hb] at h
  have := (List.Nodup.getElem_inj_iff hn).1 h
  scalar_tac

/-- The first element of a `zipIdx` whose element satisfies `p`. -/
theorem find_zipIdx_some {α : Type} (p : α → Bool) : ∀ (l : List α) (n i : Nat) (hi : i < l.length),
    p l[i] = true → (∀ j (hj : j < i), p (l[j]'(by omega)) = false) →
    (l.zipIdx n).find? (fun x => p x.1) = some (l[i], n + i) := by
  intro l
  induction l with
  | nil => intro n i hi; simp at hi
  | cons x l ih =>
    intro n i hi hp hj
    cases i with
    | zero => simp only [List.zipIdx_cons, List.find?_cons]; simp at hp; simp [hp]
    | succ i =>
      have hx : p x = false := by simpa using hj 0 (Nat.zero_lt_succ _)
      simp only [List.zipIdx_cons, List.find?_cons, hx]
      rw [ih (n + 1) i (by simpa using hi) (by simpa using hp)
        (fun j hj' => by
          have := hj (j + 1) (by omega)
          simp only [List.getElem_cons_succ] at this
          exact this)]
      simp [Nat.add_assoc, Nat.add_comm 1 i]

theorem find_zipIdx_none {α : Type} (p : α → Bool) : ∀ (l : List α) (n : Nat),
    (∀ j (hj : j < l.length), p l[j] = false) → (l.zipIdx n).find? (fun x => p x.1) = none := by
  intro l
  induction l with
  | nil => intro n _; rfl
  | cons x l ih =>
    intro n hj
    have hx : p x = false := by simpa using hj 0 (Nat.zero_lt_succ _)
    simp only [List.zipIdx_cons, List.find?_cons, hx]
    exact ih (n + 1) (fun j h => by
      have := hj (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      exact this)

/-- The model's term for a field. -/
def fieldTermOf (d : Nat) : check.Field → LemmaCore.Term S
  | .Param i => .param d i.val
  | .Result i => .result d i.val

/-- All names of a definition's parameters and results are in the table. -/
def NamesIn (P : program.Program S) (dd : program.Def) : Prop :=
  (∀ pd ∈ dd.params.val, pd.name.val < P.names.val.length) ∧
    ∀ rd ∈ dd.results.val, rd.name.val < P.names.val.length

theorem firstIn_pred (P : program.Program S) (hn : P.names.val.Nodup) {T : Type} (l : List T)
    (nm : T → Usize) (f : Usize) (hf : f.val < P.names.val.length)
    (hl : ∀ x ∈ l, (nm x).val < P.names.val.length) (k : Nat) (hk : k < l.length) :
    ((nameOf P (nm l[k]) == nameOf P f) = true ↔ (l.map nm)[k]? = some f) := by
  simp only [beq_iff_eq, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq]
  constructor
  · exact nameOf_inj P hn _ _ (hl _ (List.getElem_mem hk)) hf
  · intro h; rw [h]

theorem fieldTerm_abs (P : program.Program S) (hn : P.names.val.Nodup) (dd : program.Def)
    (hdd : NamesIn P dd) (f : Usize) (hf : f.val < P.names.val.length) (fld : check.Field)
    (hfi : FieldIs dd f (some fld)) (d : Nat) :
    LemmaCore.fieldTerm (absDef P dd) (nameOf P f) d = some (fieldTermOf d fld) := by
  unfold LemmaCore.fieldTerm
  have hp := firstIn_pred P hn dd.params.val (·.name) f hf hdd.1
  have hr := firstIn_pred P hn dd.results.val (·.name) f hf hdd.2
  have e1 : (absDef P dd).params.zipIdx.find? (fun x => x.1.name == nameOf P f) =
      (dd.params.val.zipIdx.find? (fun x => (nameOf P x.1.name == nameOf P f))).map
        (fun x => (absParam P x.1, x.2)) := by
    simp only [absDef, absParam]
    rw [List.zipIdx_map, List.find?_map]
    rfl
  have e2 : (absDef P dd).results.zipIdx.find? (fun x => x.1.name == nameOf P f) =
      (dd.results.val.zipIdx.find? (fun x => (nameOf P x.1.name == nameOf P f))).map
        (fun x => (absResult P x.1, x.2)) := by
    simp only [absDef, absResult]
    rw [List.zipIdx_map, List.find?_map]
    rfl
  cases fld with
  | Param i =>
    obtain ⟨h1, h2, h3⟩ := hfi
    rw [e1, find_zipIdx_some (fun x => nameOf P x.name == nameOf P f) dd.params.val 0 i.val h1
      ((hp i.val h1).2 h2) (fun j hj => by
        have := h3 j hj
        cases h : (nameOf P dd.params.val[j].name == nameOf P f)
        · rfl
        · exact absurd ((hp j (by omega)).1 h) this)]
    simp [fieldTermOf]
  | Result i =>
    obtain ⟨h0, h1, h2, h3⟩ := hfi
    rw [e1, find_zipIdx_none (fun x => nameOf P x.name == nameOf P f) dd.params.val 0 (fun j hj => by
        have := h0 j (by simpa using hj)
        cases h : (nameOf P dd.params.val[j].name == nameOf P f)
        · rfl
        · exact absurd ((hp j hj).1 h) this)]
    simp only [Option.map_none]
    rw [e2, find_zipIdx_some (fun x => nameOf P x.name == nameOf P f) dd.results.val 0 i.val h1
      ((hr i.val h1).2 h2) (fun j hj => by
        have := h3 j hj
        cases h : (nameOf P dd.results.val[j].name == nameOf P f)
        · rfl
        · exact absurd ((hr j (by omega)).1 h) this)]
    simp [fieldTermOf]

end LemmaVerified
