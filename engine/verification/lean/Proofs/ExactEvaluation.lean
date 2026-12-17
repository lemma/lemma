module
public import Proofs.PlacedLaw
public import Proofs.Math.Quadratic

/-! Reconstruction in an answer, including the two named reads in the caller's frame. -/

@[expose] public section

namespace Lemma.Ir.ExactEvaluation

open Quadratic

variable {c : Ctx} {es : List Entry} {Φ : Frame} {x y : Expr} {v w : Value}

def Returns (es : List Entry) (Φ : Frame) (x : Expr) (v : Value) :=
  ∀ o, Memo.ofEntries es ⟨Φ,x⟩ = some o → o = .val v

private theorem fromMemo (answer : IsAnswer c es) {o}
    (read : Memo.ofEntries es ⟨Φ,x⟩ = some o) :
    ∃ rs, Step c (Memo.ofEntries es) ⟨Φ,x⟩ rs o := by
  unfold Memo.ofEntries at read
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp read
  have place := List.find?_some found
  simp only [decide_eq_true_eq] at place
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  exact ⟨e.reads, place ▸ step_full answer atIndex⟩

/-- A primitive reads the authored operands in order, even when its value simplifies. -/
theorem operands {e : Entry} {op : Op} {args : List Expr}
    (answer : IsAnswer c es) (mem : e ∈ es) (pos : e.place = ⟨Φ,.prim op args⟩) :
    e.reads = args.map (fun x => ⟨Φ,x⟩) := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
  have step := step_full answer atIndex
  rw [pos] at step
  generalize e.reads = rs at step ⊢
  generalize e.outcome = o at step
  cases step
  rfl

theorem number (answer : IsAnswer c es) (q : ℚ) :
    Returns es Φ (.number q) (.num q) := by
  intro o read
  obtain ⟨_,step⟩ := fromMemo answer read
  cases step
  rfl

private theorem name {l D m} (answer : IsAnswer c es)
    (defn : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m)
    (body : Returns es (Φ.instance.frame l) m.expr v) : Returns es Φ (.name l) v := by
  intro o read
  obtain ⟨_,step⟩ := fromMemo answer read
  cases step with
  | name hD hm result =>
    cases Option.some.inj (hD.symm.trans defn)
    cases Option.some.inj (hm.symm.trans member)
    exact body o result

/-- A supplied number read by name in a rule keeps the original fraction. -/
theorem supplied {l D m fb d} (answer : IsAnswer c es) (size : Fits d)
    (defn : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (body : m.expr = .given l fb)
    (ty : m.ty = .elem .number) (free : Φ.instance.argument l = none)
    (request : c.req (Φ.instance.path ++ [.label l]) = some (.num d)) :
    Returns es Φ (.name l) (.num d) := by
  apply name answer defn member
  rw [body]
  intro o read
  obtain ⟨_,step⟩ := fromMemo answer read
  cases step with
  | givenBound bound _ => have impossible := free.symm.trans bound; contradiction
  | givenFallback _ absent | givenPresent _ absent => have impossible := absent.symm.trans request; contradiction
  | givenSupplied _ hD hm hr result =>
    cases Option.some.inj (hD.symm.trans defn)
    cases Option.some.inj (hm.symm.trans member)
    cases Option.some.inj (hr.symm.trans request)
    rw [ty] at result
    cases result with
    | wrong bad => exact (bad (.number size)).elim
    | num => rfl

/-- A literal or a free numeric input supplied at this instance's path. -/
inductive Input (c : Ctx) (i : Instance) (d : ℚ) : Expr → Prop where
  | literal : Input c i d (.number d)
  | supplied {l D m fb} (defn : c.prog.definitions[i.definition]? = some D)
      (member : D.member l = some m) (body : m.expr = .given l fb)
      (ty : m.ty = .elem .number) (free : i.argument l = none)
      (request : c.req (i.path ++ [.label l]) = some (.num d)) :
      Input c i d (.name l)

theorem Input.read {i : Instance} {d : ℚ} (input : Input c i d x)
    (answer : IsAnswer c es) (size : Fits d) (label : Nat) :
    Returns es (i.frame label) x (.num d) := by
  cases input with
  | literal => exact number answer d
  | supplied defn member body ty free request =>
    exact ExactEvaluation.supplied answer size defn member body ty free request

private theorem binary {op : Op} {z : Value} (answer : IsAnswer c es)
    (left : Returns es Φ x v) (right : Returns es Φ y w)
    (computation : op.apply c.δ [v,w] = some (.ok z)) :
    Returns es Φ (.prim op [x,y]) z := by
  intro o read
  obtain ⟨_,step⟩ := fromMemo answer read
  cases step with
  | prim gets out =>
    cases gets with
    | cons a tail =>
      cases tail with
      | cons b empty =>
        cases empty
        rw [left _ a,right _ b] at out
        simpa [strict, Outcome.IsVal, Outcome.value?, primOut,computation] using out.symm

private theorem square {d : ℚ} (answer : IsAnswer c es) (input : Returns es Φ x (.num d))
    (computation : squareRoot d = Except.ok v) :
    Returns es Φ (.prim .sqrt [x]) v := by
  have applied : Op.apply c.δ .sqrt [.num d] = some (Except.ok v) := congrArg some computation
  intro o read
  obtain ⟨_,step⟩ := fromMemo answer read
  cases step with
  | prim gets out =>
    cases gets with
    | cons a tail =>
      cases tail
      rw [input _ a] at out
      simpa [strict, Outcome.IsVal, Outcome.value?, primOut,applied] using out.symm

private theorem operations (δ : Precision) {d a : ℚ} (hd : 0 < d) (size : Fits d) (off : Fits a) :
    let y := Value.radical (.single d (root d)) 0
    let x := Value.radical (.single d ⟨a,1⟩) 0
    Op.apply δ .add [y,.num a] = some (.ok x) ∧
    Op.apply δ .sub [x,.num a] = some (.ok y) ∧
    Op.apply δ .mul [y,y] = some (.ok (.num d)) := by
  have zero : Fits 0 := ⟨by simp, by simpa using FUnit.fits_one.2⟩
  have one := FUnit.fits_one
  simp [Op.apply,view,algebraic,resultDim,reduction,arithmetic,inBasis,combine,coefficientsFit,
    productFits,root,add,sub,mul,rational,reducedResult,Radical.within,within,Radical.simplify,
    Quadratic.simplify,make,hd.le,hd.ne',size,off,zero,one]

/-- If the root is rational the offset is added to that fraction. For an irrational
root the offset and root coefficient occupy separate slots. -/
private theorem intermediates (δ : Precision) {d a : ℚ} (hd : 0 ≤ d)
    (size : Fits d) (off : Fits a)
    (room : ∀ r : ℚ, (r : ℝ) = Real.sqrt d → Fits r ∧ Fits (r + a)) :
    ∃ y x : Value, squareRoot d = Except.ok y ∧
      Op.apply δ .add [y,.num a] = some (.ok x) ∧
      Op.apply δ .sub [x,.num a] = some (.ok y) ∧
      Op.apply δ .mul [y,y] = some (.ok (.num d)) := by
  rw [squareRoot, ite_eq_right (not_lt.mpr hd)]
  split
  next h =>
    let r := h.choose
    have hr : (r : ℝ) = Real.sqrt d := h.choose_spec
    obtain ⟨fit,addFit⟩ := room r hr
    have sq : r * r = d := by
      have real : (r : ℝ) * r = d := by
        rw [hr, Real.mul_self_sqrt (by exact_mod_cast hd)]
      exact_mod_cast real
    refine ⟨.num r,.num (r + a),rfl,?_,?_,?_⟩ <;>
      simp [Op.apply,view,exact,make,fit,addFit,sq,size]
  next h =>
    have pos : 0 < d := hd.lt_of_ne (by
      rintro rfl
      exact h ⟨0, by simp⟩)
    exact ⟨_,_,rfl,operations δ pos size off⟩

/-- Every evaluated reference to the reconstruction returns the original fraction.
The two inputs can be different expressions and live in distinct member frames. -/
theorem reconstruction {d a : ℚ} (answer : IsAnswer c es) (size : Fits d) (off : Fits a)
    (hd : 0 ≤ d) (room : ∀ r : ℚ, (r : ℝ) = Real.sqrt d → Fits r ∧ Fits (r + a))
    {D mx my lx ly}
    (defn : c.prog.definitions[Φ.instance.definition]? = some D)
    (memberX : D.member lx = some mx) (memberY : D.member ly = some my)
    (bodyX : mx.expr = .prim .add [.prim .sqrt [x],.number a])
    (bodyY : my.expr = .prim .sqrt [y])
    (inputX : Returns es (Φ.instance.frame lx) x (.num d))
    (inputY : Returns es (Φ.instance.frame ly) y (.num d)) :
    Returns es Φ (.prim .mul [.prim .sub [.name lx,.number a],.name ly]) (.num d) := by
  obtain ⟨_,_,sqrt,plus,minus,times⟩ := intermediates c.δ hd size off room
  have left := binary answer (square answer inputX sqrt) (number answer a) plus
  have right := square answer inputY sqrt
  rw [← bodyX] at left
  rw [← bodyY] at right
  exact binary answer (binary answer (name answer defn memberX left) (number answer a) minus)
    (name answer defn memberY right) times

end Lemma.Ir.ExactEvaluation
