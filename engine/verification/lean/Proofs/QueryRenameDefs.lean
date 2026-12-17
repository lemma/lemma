module
public import Specification.Ir.QueryWorld

/-! The renaming of a world: a map of keys applied to every key of a value,
a thunk, an instance, a frame, a source, an outcome and a place, structurally. For two region roots
`R1` and `R2` the map of keys swaps their prefixes (`swapK`); it is an involution when neither root
is a prefix of the other. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

section

variable (fk : Key → Key)

mutual

/-- A value with every key renamed. -/
def rV : Value → Value
  | .bool b => .bool b
  | .num q => .num q
  | .radical x d => .radical x d
  | .amt q m => .amt q m
  | .text s => .text s
  | .range a b => .range (rV a) (rV b)
  | .list ts => .list (rTs ts)
  | .inst i => .inst (rI i)
  | .keyed rows => .keyed (rRows rows)

/-- A thunk with every key renamed. -/
def rT : Thunk → Thunk
  | .ready v => .ready (rV v)
  | .pending e Φ => .pending e (rF Φ)

/-- An instance with every key renamed: its path, and its arguments. -/
def rI : Instance → Instance
  | .mk d p args => .mk d (fk p) (rArgs args)

/-- A frame with every key renamed: its instance and the thunks of its binders. -/
def rF : Frame → Frame
  | .mk i bs ow => .mk (rI i) (rBs bs) ow

def rTs : List Thunk → List Thunk
  | [] => []
  | t :: ts => rT t :: rTs ts

def rArgs : List (Nat × Thunk) → List (Nat × Thunk)
  | [] => []
  | a :: as => (a.1, rT a.2) :: rArgs as

def rBs : List ((Thunk × Nat) × Expr) → List ((Thunk × Nat) × Expr)
  | [] => []
  | b :: bs => ((rT b.1.1, b.1.2), b.2) :: rBs bs

def rRows : List (Instance × List Value) → List (Instance × List Value)
  | [] => []
  | r :: rs => (rI r.1, rVs r.2) :: rRows rs

def rVs : List Value → List Value
  | [] => []
  | v :: vs => rV v :: rVs vs

end

theorem rTs_eq (ts : List Thunk) : rTs fk ts = ts.map (rT fk) := by
  induction ts with
  | nil => simp [rTs]
  | cons t ts ih => simp [rTs, ih]

theorem rArgs_eq (as : List (Nat × Thunk)) : rArgs fk as = as.map fun a => (a.1, rT fk a.2) := by
  induction as with
  | nil => simp [rArgs]
  | cons a as ih => simp [rArgs, ih]

theorem rBs_eq (bs : List ((Thunk × Nat) × Expr)) :
    rBs fk bs = bs.map fun b => ((rT fk b.1.1, b.1.2), b.2) := by
  induction bs with
  | nil => simp [rBs]
  | cons b bs ih => simp [rBs, ih]

theorem rVs_eq (vs : List Value) : rVs fk vs = vs.map (rV fk) := by
  induction vs with
  | nil => simp [rVs]
  | cons v vs ih => simp [rVs, ih]

theorem rRows_eq (rows : List (Instance × List Value)) :
    rRows fk rows = rows.map fun r => (rI fk r.1, r.2.map (rV fk)) := by
  induction rows with
  | nil => simp [rRows]
  | cons r rs ih => simp [rRows, ih, rVs_eq]

/-- A requirement with every key in its values renamed. -/
def rReq : Requirement → Requirement
  | .stepPositive v => .stepPositive (rV fk v)
  | .insideDomain op vs => .insideDomain op (vs.map (rV fk))
  | .precisionEnough op vs => .precisionEnough op (vs.map (rV fk))
  | .countWhole v => .countWhole (rV fk v)
  | .match_ vs => .match_ (vs.map (rV fk))
  | .keyContainsValue v => .keyContainsValue (rV fk v)
  | .keysDistinct vs => .keysDistinct (vs.map (rV fk))
  | .stated g vs => .stated g (vs.map (rV fk))
  | r => r

/-- A source with the path of its subject and the values of its requirement renamed. -/
def rS (s : Source) : Source :=
  ⟨⟨fk s.subject.path, s.subject.member, s.subject.binders⟩, rReq fk s.requirement⟩

/-- An outcome with every key renamed. -/
def rO : Outcome → Outcome
  | .val v => .val (rV fk v)
  | .violation S h => .violation (S.map (rS fk)) (by simpa using h)

/-- A place with every key of its frame renamed. -/
def rP (π : Place) : Place := ⟨rF fk π.frame, π.expr⟩

/-- A memo of the renamed world: the outcome of the place that renames to it, renamed. -/
noncomputable def rM (M : Memo) : Memo := fun π => (M (rP fk π)).map (rO fk)

end

/-! ## Involutions -/

section

variable {fk : Key → Key}

mutual

theorem rV_rV (hk : ∀ k, fk (fk k) = k) : ∀ v, rV fk (rV fk v) = v
  | .bool _ => rfl
  | .num _ => rfl
  | .radical _ _ => rfl
  | .amt _ _ => rfl
  | .text _ => rfl
  | .range a b => by simp [rV, rV_rV hk a, rV_rV hk b]
  | .list ts => by simp [rV, rTs_rTs hk ts]
  | .inst i => by simp [rV, rI_rI hk i]
  | .keyed rows => by simp [rV, rRows_rRows hk rows]

theorem rT_rT (hk : ∀ k, fk (fk k) = k) : ∀ t, rT fk (rT fk t) = t
  | .ready v => by simp [rT, rV_rV hk v]
  | .pending e Φ => by simp [rT, rF_rF hk Φ]

theorem rI_rI (hk : ∀ k, fk (fk k) = k) : ∀ i, rI fk (rI fk i) = i
  | .mk d p args => by simp [rI, hk, rArgs_rArgs hk args]

theorem rF_rF (hk : ∀ k, fk (fk k) = k) : ∀ Φ, rF fk (rF fk Φ) = Φ
  | .mk i bs ow => by simp [rF, rI_rI hk i, rBs_rBs hk bs]

theorem rTs_rTs (hk : ∀ k, fk (fk k) = k) : ∀ ts, rTs fk (rTs fk ts) = ts
  | [] => rfl
  | t :: ts => by simp [rTs, rT_rT hk t, rTs_rTs hk ts]

theorem rArgs_rArgs (hk : ∀ k, fk (fk k) = k) : ∀ as, rArgs fk (rArgs fk as) = as
  | [] => rfl
  | a :: as => by simp [rArgs, rT_rT hk a.2, rArgs_rArgs hk as]

theorem rBs_rBs (hk : ∀ k, fk (fk k) = k) : ∀ bs, rBs fk (rBs fk bs) = bs
  | [] => rfl
  | b :: bs => by simp [rBs, rT_rT hk b.1.1, rBs_rBs hk bs]

theorem rRows_rRows (hk : ∀ k, fk (fk k) = k) : ∀ rows, rRows fk (rRows fk rows) = rows
  | [] => rfl
  | r :: rs => by simp [rRows, rI_rI hk r.1, rVs_rVs hk r.2, rRows_rRows hk rs]

theorem rVs_rVs (hk : ∀ k, fk (fk k) = k) : ∀ vs, rVs fk (rVs fk vs) = vs
  | [] => rfl
  | v :: vs => by simp [rVs, rV_rV hk v, rVs_rVs hk vs]

end

variable (hk : ∀ k, fk (fk k) = k)
include hk

theorem rReq_rReq (r : Requirement) : rReq fk (rReq fk r) = r := by
  cases r <;> simp [rReq, Function.comp_def, rV_rV hk]

theorem rS_rS (s : Source) : rS fk (rS fk s) = s := by
  simp [rS, hk, rReq_rReq hk]

theorem rO_rO (o : Outcome) : rO fk (rO fk o) = o := by
  cases o with
  | val v => simp [rO, rV_rV hk]
  | violation S h => simp [rO, Function.comp_def, rS_rS hk]

theorem rP_rP (π : Place) : rP fk (rP fk π) = π := by
  simp [rP, rF_rF hk]

theorem rV_inj {a b : Value} (h : rV fk a = rV fk b) : a = b := by
  rw [← rV_rV hk a, ← rV_rV hk b, h]

theorem rT_inj {a b : Thunk} (h : rT fk a = rT fk b) : a = b := by
  rw [← rT_rT hk a, ← rT_rT hk b, h]

theorem rI_inj {a b : Instance} (h : rI fk a = rI fk b) : a = b := by
  rw [← rI_rI hk a, ← rI_rI hk b, h]

theorem rF_inj {a b : Frame} (h : rF fk a = rF fk b) : a = b := by
  rw [← rF_rF hk a, ← rF_rF hk b, h]

theorem rO_inj {a b : Outcome} (h : rO fk a = rO fk b) : a = b := by
  rw [← rO_rO hk a, ← rO_rO hk b, h]

theorem rS_inj {a b : Source} (h : rS fk a = rS fk b) : a = b := by
  rw [← rS_rS hk a, ← rS_rS hk b, h]

theorem rP_inj {a b : Place} (h : rP fk a = rP fk b) : a = b := by
  rw [← rP_rP hk a, ← rP_rP hk b, h]

theorem rM_rP (M : Memo) (π : Place) : rM fk M (rP fk π) = (M π).map (rO fk) := by
  simp [rM, rP_rP hk]

end

/-! ## Accessors -/

section

variable (fk : Key → Key)

@[simp] theorem rI_definition (i : Instance) : (rI fk i).definition = i.definition := by
  cases i; simp [rI, Instance.definition]

@[simp] theorem rI_path (i : Instance) : (rI fk i).path = fk i.path := by
  cases i; simp [rI, Instance.path]

@[simp] theorem rI_arguments (i : Instance) :
    (rI fk i).arguments = i.arguments.map fun a => (a.1, rT fk a.2) := by
  cases i; simp [rI, Instance.arguments, rArgs_eq]

theorem find_args (args : List (Nat × Thunk)) (l : Nat) :
    ((args.map fun a => (a.1, rT fk a.2)).find? (·.1 = l)).map (·.2) =
      ((args.find? (·.1 = l)).map (·.2)).map (rT fk) := by
  induction args with
  | nil => simp
  | cons a as ih =>
    by_cases h : a.1 = l
    · simp [h]
    · simpa [List.find?_cons, h] using ih

theorem rI_argument (i : Instance) (l : Nat) :
    (rI fk i).argument l = (i.argument l).map (rT fk) := by
  cases i with
  | mk d p args =>
    simp only [Instance.argument, rI_arguments]
    exact find_args fk args l

@[simp] theorem rF_instance (Φ : Frame) : (rF fk Φ).instance = rI fk Φ.instance := by
  cases Φ; simp [rF, Frame.instance]

@[simp] theorem rF_owner (Φ : Frame) : (rF fk Φ).owner = Φ.owner := by
  cases Φ; simp [rF, Frame.owner]

@[simp] theorem rF_bound (Φ : Frame) :
    (rF fk Φ).bound = Φ.bound.map fun b => ((rT fk b.1.1, b.1.2), b.2) := by
  cases Φ; simp [rF, Frame.bound, rBs_eq]

@[simp] theorem rF_positions (Φ : Frame) : (rF fk Φ).positions = Φ.positions := by
  simp [Frame.positions, Function.comp_def]

@[simp] theorem rF_operators (Φ : Frame) : (rF fk Φ).operators = Φ.operators := by
  simp [Frame.operators, Function.comp_def]

@[simp] theorem rF_enclosing (Φ : Frame) : (rF fk Φ).enclosing = Φ.enclosing := by
  simp [Frame.enclosing]

@[simp] theorem rF_binders (Φ : Frame) : (rF fk Φ).binders = Φ.binders.map (rT fk) := by
  cases Φ; simp [rF, Frame.binders, Frame.bound, rBs_eq, Function.comp_def]

@[simp] theorem rF_extend (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    rF fk (Φ.extend op t j) = (rF fk Φ).extend op (rT fk t) j := by
  cases Φ; simp [rF, Frame.extend, rBs, Frame.instance, Frame.owner, Frame.bound]

@[simp] theorem rI_frame (i : Instance) (l : Nat) : rF fk (i.frame l) = (rI fk i).frame l := by
  simp [rF, Instance.frame, rBs]

@[simp] theorem rI_frameOf (i : Instance) (o : Option Nat) :
    rF fk (i.frameOf o) = (rI fk i).frameOf o := by
  simp [rF, Instance.frameOf, rBs]

@[simp] theorem rI_sizeFrame (i : Instance) : rF fk i.sizeFrame = (rI fk i).sizeFrame := by
  simp [rF, Instance.sizeFrame, rBs]

@[simp] theorem rP_mk (Φ : Frame) (e : Expr) : rP fk ⟨Φ, e⟩ = ⟨rF fk Φ, e⟩ := rfl

@[simp] theorem rO_val (v : Value) : rO fk (.val v) = .val (rV fk v) := rfl

@[simp] theorem rT_ready (v : Value) : rT fk (.ready v) = .ready (rV fk v) := rfl

@[simp] theorem rT_pending (e : Expr) (Φ : Frame) : rT fk (.pending e Φ) = .pending e (rF fk Φ) :=
  rfl

@[simp] theorem rV_list (ts : List Thunk) : rV fk (.list ts) = .list (ts.map (rT fk)) := by
  simp [rV, rTs_eq]

@[simp] theorem rV_inst (i : Instance) : rV fk (.inst i) = .inst (rI fk i) := rfl

@[simp] theorem rV_bool (b : Bool) : rV fk (.bool b) = .bool b := rfl

@[simp] theorem rV_num (q : ℚ) : rV fk (.num q) = .num q := rfl
@[simp] theorem rV_radical (x : Radical) (d : Dimension) : rV fk (.radical x d) = .radical x d := rfl

@[simp] theorem rV_amt (q : ℚ) (m : Meas) : rV fk (.amt q m) = .amt q m := rfl

@[simp] theorem rV_text (s : List Nat) : rV fk (.text s) = .text s := rfl

@[simp] theorem rO_violation (S : List Source) (h : S ≠ []) :
    rO fk (.violation S h) = .violation (S.map (rS fk)) (by simpa using h) := rfl

@[simp] theorem rV_range (a b : Value) : rV fk (.range a b) = .range (rV fk a) (rV fk b) := rfl

@[simp] theorem rV_keyed (rows : List (Instance × List Value)) :
    rV fk (.keyed rows) = .keyed (rows.map fun r => (rI fk r.1, r.2.map (rV fk))) := by
  simp [rV, rRows_eq]

@[simp] theorem rI_mk (d : Nat) (p : Key) (args : List (Nat × Thunk)) :
    rI fk (.mk d p args) = .mk d (fk p) (args.map fun a => (a.1, rT fk a.2)) := by
  simp [rI, rArgs_eq]

theorem view_rV (v : Value) : view (rV fk v) = view v := by
  cases v <;> simp [rV, view]

theorem scOf_rV (v : Value) : scOf (rV fk v) = scOf v := by
  simp [scOf, view_rV]

theorem opCmp_rV (a b : Value) : opCmp (rV fk a) (rV fk b) = opCmp a b := by
  simp [opCmp, scOf_rV]

theorem numOf_rV (v : Value) : numOf (rV fk v) = numOf v := by
  cases v <;> simp [rV, numOf]

theorem asList_rV (v : Value) : (rV fk v).asList? = v.asList?.map (List.map (rT fk)) := by
  cases v <;> simp [rV, Value.asList?, rTs_eq, rRows_eq, Function.comp_def]

theorem isTrue_rV (v : Value) : (rV fk v).IsTrue = v.IsTrue := by
  cases v with
  | bool b => cases b <;> rfl
  | _ => rfl

theorem rigid_rV {v : Value} (h : v.Rigid) : rV fk v = v := by
  induction h with
  | scalar h => rename_i v; cases v <;> simp_all [view, rV]
  | range _ _ iha ihb => simp [iha, ihb]

theorem rigid_of_rV {v : Value} (h : (rV fk v).Rigid) : v.Rigid := by
  generalize hw : rV fk v = w at h
  induction h generalizing v with
  | scalar h =>
    subst hw
    exact .scalar (by rwa [view_rV] at h)
  | range _ _ iha ihb =>
    cases v <;> simp [rV] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact .range (iha rfl) (ihb rfl)

end

end Ren

end Lemma.Ir
