module

public import Proofs.Query.QueryAStepCover0

/-! sl-run-5: three facts that stop the tightening of `drAS` decided after sl-run-4.

1. **The supplied values are not in the heap under `RequestRep`** (`reqValRep_num_heap_free`): the
   value of a request entry is an index into `rq.values`, a vector of the Rust request that holds
   no cell; `ReqValRep` of a number (likewise a boolean, a text, a list or rows of them) holds in
   every heap. Only the keys (and the paths of the factors of an amount) are cells.
2. **The charge of a leaf of a `given` that the search can pay from `StepAt` is not covered by the
   planner's cells** (`given_charge_gt_cells`): `StepAt` (Specification/Link/Steps.lean, the only
   fact on `eval.steps.step` the search consumes) bounds the cells of a step by
   `16 + 4 * max .. + suppliedCost c π + shapeCost π` (Done) and `16 + suppliedCost c π + shapeCost π`
   (Need), and `suppliedCost` grows with the request while `Occ.cells` does not depend on it: for
   every occurrence and every `given` place there is a request whose one supplied value makes that
   charge exceed the cells of the occurrence.
3. **The local keyed form `3 * rrOne o` is not covered by `Occ.cells o`** (`keyed_cover_fails`):
   at `unique [x]` where `x` is a binder whose operand's elements may force to `100` instances,
   `3 * rrOne o = 321 > 263 = Occ.cells o` (`keyFrames` counts `ei * κ` once, `3 * rrOne` three
   times). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Ir Lemma.Link

/-! ## 1. A number of the request is no cell -/

/-- **`ReqValRep` of a number does not depend on the heap**: the representation of a supplied
number is a `Num` entry of `rq.values`, in every heap, the empty one included. -/
theorem reqValRep_num_heap_free {vals : List eval.request.ReqVal} {heap heap' : eval.heap.Heap}
    {i : Nat} {q : ℚ} (h : ReqValRep vals heap i (.num q)) : ReqValRep vals heap' i (.num q) := by
  cases h with
  | num h hv hq => exact .num h hv hq

/-! ## 2. The charge of `StepAt` at a `given` -/

/-- `suppliedCost` at a `given`: the cost of the request value at its key. -/
theorem suppliedCost_given (c : Ctx) (Φ : Ir.Frame) (l : Nat) (fb : Option Expr) :
    suppliedCost c ⟨Φ, .given l fb⟩ =
      ((c.req (Φ.instance.path ++ [.label l])).map ReqVal.cost).getD 0 := rfl

/-- The cost of an amount with `k` factors `f`: at least `24 k`. -/
theorem amount_cost_ge (n : ℚ) (f : Key × Nat × Nat × Int) (k : Nat) :
    24 * k ≤ (ReqVal.amount n (List.replicate k f)).cost := by
  simp only [ReqVal.cost, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have : 24 ≤ 8 * (f.1.length + 3) := by omega
  have := Nat.mul_le_mul_left k this
  rw [Nat.mul_comm] at this
  omega

/-- The context `c` with one more request value `rv` at the key `key`. -/
def withReq (c : Ctx) (key : Key) (rv : ReqVal) : Ctx :=
  { c with req := fun k => if k = key then some rv else c.req k }

/-- **The charge of a step at a `given` exceeds the planner's cells**: for every occurrence `o`,
every context `c` and every `given` place, the context `c` with one supplied amount at the key of
the place (`k` factors `f`, `24 k > Occ.cells o`; the program, the annotations and the precision
unchanged) makes `16 + suppliedCost`, the least cells `StepAt` allows a step at that place to add,
greater than `Occ.cells o`. `Occ.cells` takes no request. -/
theorem given_charge_gt_cells (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (o : Room.Occ)
    (c : Ctx) (Φ : Ir.Frame) (l : Nat) (fb : Option Expr) (n : ℚ) (f : Key × Nat × Nat × Int) :
    let c' := withReq c (Φ.instance.path ++ [.label l])
      (.amount n (List.replicate (Room.Occ.cells P A N reg o + 1) f))
    c'.prog = c.prog ∧ c'.ann = c.ann ∧ c'.δ = c.δ ∧
      Room.Occ.cells P A N reg o < 16 + suppliedCost c' ⟨Φ, .given l fb⟩ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [suppliedCost_given]
  simp only [withReq, ↓reduceIte, Option.map_some, Option.getD_some]
  have := amount_cost_ge n f (Room.Occ.cells P A N reg o + 1)
  omega

/-! ## 3. `3 * rrOne` at `unique` -/

/-- A program of one definition with a key of one member: `κ = 1`. -/
def keyProg : Program := ⟨[⟨[], [0], []⟩], [], 0⟩

theorem kappa_keyProg : Room.κ keyProg = 1 := rfl

/-- The count of a list of one binder, in an environment whose one operand's elements may force to
`c0.ei` instances: `1 + c0.ei` instances, one element thunk. -/
theorem cnt_list_binder (P : Program) (A : Annotations) (N : Nat) (W : Room.Env) (τ : Elem)
    (al : Ann) (c0 : Room.Cnt) (hW : W.ops = [c0]) :
    Room.cntB P A N false W (.list [.binder 0] τ) al =
      ⟨1, 1 + c0.ei, 1, 1, 1 + c0.ei, 1 + c0.el * c0.fe⟩ := by
  unfold Room.cntB
  have hs : SizeOf.sizeOf (Expr.list [.binder 0] τ) + 1 =
      (SizeOf.sizeOf [Expr.binder 0] + SizeOf.sizeOf τ) + 2 := by
    simp only [Expr.list.sizeOf_spec]; omega
  rw [hs]
  have hb : SizeOf.sizeOf [Expr.binder 0] = (SizeOf.sizeOf ([] : List Expr) +
      SizeOf.sizeOf (Expr.binder 0)) + 1 := by
    simp only [List.cons.sizeOf_spec]; omega
  simp [Room.cntF, Expr.parts, hW]

/-- The environment of the counterexample: one operand whose elements may force to `100`
instances. -/
def keyEnv : Room.Env :=
  { d := 0, ops := [⟨0, 100, 0, 0, 0, 0⟩], low := fun _ _ => Room.Cnt.zero,
    row := fun _ _ => Room.Cnt.zero, arg := fun _ _ => Room.Cnt.zero }

/-- The occurrence: `unique [x]`, `x` the binder of that operand, one frame, the evidence of the
list of length `1` and total `1`. -/
def keyOcc : Room.Occ :=
  ⟨0, keyEnv, keyEnv, .unique (.list [.binder 0] .boolean), .node 0 0 0 0 [.node 0 0 1 1 []], 1,
    [], false⟩

/-- **`3 * rrOne o` exceeds `Occ.cells o` at a `unique`**: `321 > 263`, for every `A`, `N`. -/
theorem keyed_cover_fails (A : Annotations) (N : Nat) :
    Room.Occ.cells keyProg A N false keyOcc < 3 * Room.Occ.rrOne keyProg A N keyOcc := by
  have hk : Room.cntB keyProg A N false keyEnv (.list [.binder 0] .boolean) (.node 0 0 1 1 []) =
      ⟨1, 101, 1, 1, 101, 1⟩ :=
    cnt_list_binder keyProg A N keyEnv .boolean (.node 0 0 1 1 []) ⟨0, 100, 0, 0, 0, 0⟩ rfl
  have hkid : Room.Occ.kidW keyProg A N keyOcc 0 = ⟨1, 101, 1, 1, 101, 1⟩ := by
    simp only [Room.Occ.kidW, Room.kidCnt, keyOcc, Expr.parts, List.getElem?_cons_zero, Ann.parts,
      List.getD_cons_zero]
    exact hk
  have he : keyOcc.e = .unique (.list [.binder 0] .boolean) := rfl
  have hcells : Room.Occ.cells keyProg A N false keyOcc = 263 := by
    simp only [Room.Occ.cells, Room.Occ.keyFrames, he, hkid]
    simp [Room.Λ, Room.s0, Room.shape, keyOcc, keyEnv, Room.Occ.rcC,
      Room.Occ.rdC, Room.rc, Room.rd0, Room.rd1, Room.Occ.R, Room.Occ.L, Room.Occ.al, Room.Occ.sa,
      kappa_keyProg, Ann.total, Ann.parts]
  have hrr : Room.Occ.rrOne keyProg A N keyOcc = 107 := by
    simp only [Room.Occ.rrOne, he, hkid]
    simp [Room.Occ.rdW, Room.rd0, Room.rd1, Room.len, Room.Occ.al, keyOcc,
      kappa_keyProg, Expr.bodyOp?, Ann.length, Ann.parts]
  rw [hcells, hrr]
  omega

end Lemma.Link.QueryAStep
