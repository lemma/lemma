module
public import Proofs.Encode.TyExists

/-! The node of the table of expressions that stands for an expression, given the ids of its parts
(`f`): the node is a function of the expression and of the ids of its parts. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The `u32` of a number below `2^32`, zero of another. -/
noncomputable def uw (k : ℕ) : U32 :=
  if h : k < nameLimit then UScalar.ofNatCore k (by simp only [nameLimit] at h; scalar_tac)
  else UScalar.ofNatCore 0 (by scalar_tac)

theorem uw_val {k : ℕ} (h : k < nameLimit) : (uw k).val = k := by
  simp [uw, h]

def opEnc : Op → ir.syntax.Op
  | .add => .Add | .sub => .Sub | .mod => .Mod | .mul => .Mul | .div => .Div | .pow => .Pow
  | .abs => .Abs | .round => .Round | .floor => .Floor | .ceil => .Ceil
  | .sqrt => .Sqrt | .sin => .Sin | .cos => .Cos | .tan => .Tan | .asin => .Asin
  | .acos => .Acos | .atan => .Atan | .log => .Log | .exp => .Exp
  | .lt => .Lt | .le => .Le | .gt => .Gt | .ge => .Ge | .is => .Is | .not => .Not
  | .toNumber => .ToNumber | .toRatio => .ToRatio | .textLength => .TextLength

theorem opIr_enc (o : Op) : opIr (opEnc o) = o := by cases o <;> rfl

def dirEnc : Direction → ir.syntax.Direction
  | .asc => .Asc
  | .desc => .Desc

theorem directionIr_enc (d : Direction) : directionIr (dirEnc d) = d := by cases d <;> rfl

theorem opEnc_inj {o p : Op} (h : opEnc o = opEnc p) : o = p := by
  rw [← opIr_enc o, ← opIr_enc p, h]

theorem dirEnc_inj {o p : Direction} (h : dirEnc o = dirEnc p) : o = p := by
  rw [← directionIr_enc o, ← directionIr_enc p, h]

noncomputable def mkArg (f : Expr → Usize) (a : ℕ × Expr) : ir.program.Argument :=
  ⟨uz a.1, f a.2⟩

noncomputable def mkFactor (f : Expr → Usize) (x : Expr × ℕ × ℕ × ℤ) : ir.program.Factor :=
  ⟨f x.1, uz x.2.1, uz x.2.2.1, iz x.2.2.2⟩

def mkBranch (f : Expr → Usize) (b : Expr × Expr) : ir.program.Branch := ⟨f b.1, f b.2⟩

/-- The node that stands for an expression whose parts have the ids `f`. -/
noncomputable def enc (f : Expr → Usize) : Expr → ir.program.Node
  | .boolean b => .Boolean b
  | .number q => .Number (ratOf q)
  | .text ps => .Text (vecOf (ps.map uw))
  | .given l fb => .Given (uz l) (fb.map f)
  | .self => .SelfInstance
  | .name l => .Name (uz l)
  | .binder k => .Binder (uz k)
  | .project e l ds t => .Project (f e) (uz l) (encSet ds) (encTy t)
  | .apply d n args => .Apply (uz d) (uz n) (vecOf (args.map (mkArg f)))
  | .unit fs => .Unit (vecOf (fs.map (mkFactor f)))
  | .prim o es => .Prim (opEnc o) (vecOf (es.map f))
  | .range a b => .Range (f a) (f b)
  | .lower a => .Lower (f a)
  | .upper a => .Upper (f a)
  | .member a b => .Member (f a) (f b)
  | .and es => .And (vecOf (es.map f))
  | .or es => .Or (vecOf (es.map f))
  | .choose d bs t => .Choose (f d) (vecOf (bs.map (mkBranch f))) (encTy t)
  | .violate g es t => .Violate (uz g) (vecOf (es.map f)) (encTy t)
  | .list es t => .List (vecOf (es.map f)) (encElem t)
  | .append a b => .Append (f a) (f b)
  | .map a b => .Map (f a) (f b)
  | .filter a b => .Filter (f a) (f b)
  | .sort a b d => .Sort (f a) (f b) (dirEnc d)
  | .find a b => .Find (f a) (f b)
  | .any a b => .Any (f a) (f b)
  | .all a b => .All (f a) (f b)
  | .sum a b t => .Sum (f a) (f b) (encElem t)
  | .product a b => .Product (f a) (f b)
  | .top a b => .Top (f a) (f b)
  | .first a => .First (f a)
  | .last a => .Last (f a)
  | .unique a => .Unique (f a)
  | .index a => .Index (f a)
  | .lookup t ks => .Lookup (f t) (vecOf (ks.map f))
  | .sizeOf m u => .SizeOf (uz m) (uz u)

/-- An expression that a node can stand for: its numbers are named, its lists are counted, and so
is the list of its parts. -/
def Good (e : Expr) : Prop := e.Named ∧ e.Counted ∧ e.parts.length ≤ Usize.max

/-! ## The parts of the node -/

theorem ids_vecOf (f : Expr → Usize) {l : List Expr} (h : l.length ≤ Usize.max) :
    ids (vecOf (l.map f)) = l.map (fun x => (f x).val) := by
  have h' : (l.map f).length ≤ Usize.max := by simpa using h
  unfold ids
  rw [vecOf_val_le h', List.map_map]
  rfl

theorem nodeParts_enc (f : Expr → Usize) {e : Expr} (hg : Good e) :
    nodeParts (enc f e) = e.parts.map (fun x => (f x).val) := by
  obtain ⟨hn, hc, hl⟩ := hg
  cases e <;> simp [Expr.parts] at hl <;> simp [enc, nodeParts, Expr.parts]
  case given l fb => cases fb <;> simp
  case apply d n args =>
    rw [vecOf_val_le (by simpa using hl), List.map_map]
    rfl
  case unit fs =>
    rw [vecOf_val_le (by simpa using hl), List.map_map]
    rfl
  case prim o es => exact ids_vecOf f hl
  case and es => exact ids_vecOf f hl
  case or es => exact ids_vecOf f hl
  case violate g es t => exact ids_vecOf f hl
  case list es t => exact ids_vecOf f hl
  case lookup t ks => exact ids_vecOf f (l := ks) (by omega)
  case choose d bs t =>
    rw [vecOf_val_le (by simp; omega), List.map_flatMap]
    rw [List.flatMap_map]
    rfl

end Lemma.Link.Encode
