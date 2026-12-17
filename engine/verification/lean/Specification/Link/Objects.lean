module
public import Specification.Link.Answering
public import Specification.Ir.Soundness

/-! The objects of the model that a cell of the heap stands for, and the objects that the rules of
the Rust intern.

A heap is hash-consed and canonical (`WfHeap`): a key, a value, a thunk, an instance, a frame, and
the parts of a violation have at most one cell each. So the cells a run makes are counted by the
distinct objects they stand for (`SObj`, `ObjRep`), once each, whatever the number of steps that
intern them: `held nodes heap S` is the number of objects of `S` the heap holds, and
`Grow nodes S c heap heap'` says that `heap'` grows over `heap` by at most `c` cells besides the
objects of `S` it newly holds. The refinement of the rule of a place in this form is `StepGrowAt`
(Specification/Link/Steps.lean).

The objects that reading a supplied value may intern (`reqObjs`) follow `eval/given.rs`: the key,
the rows, the leaves, a ratio, the ends of a range, the items of a list, the paths, instances and
frames that an amount names (`instPath`, `factorObjs`), and the violation of each strict node
(`readOut`, `srcsOf`). Their count is in Proofs/Query/RoomCountReqObjs.lean. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Ir.OutcomeChain

/-- The instance that an application in the frame `Φ` makes (`Step.apply`). -/
def appInstW (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)) : Instance :=
  .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position)
    (args.map fun a => (a.1, Thunk.pending a.2 Φ))

end Lemma.Ir.OutcomeChain

namespace Lemma.Link.RoomLedger

open Lemma.Ir Lemma.Link

/-! ## The objects of the ledger -/

/-- **What a cell stands for**, as an object of the Lean model: a key, a value, a thunk, an instance,
a frame, or the parts of a violation: a subject, a source, the sources of a violation (`Stands`;
`raise` interns a subject, a source and a violation, so a step that raises makes such cells). Two cells of a well formed heap that stand for one object are one cell
(`objRep_inj`), so the cells made are counted by the distinct objects they stand for, whatever the
heap. -/
inductive SObj where
  | key (k : Key)
  | val (v : Value)
  | thunk (t : Thunk)
  | inst (I : Instance)
  | frame (Φ : Frame)
  | subj (s : Subject)
  | src (s : Source)
  | srcs (ss : List Source)

/-- The cell `i` stands for the object `o`. -/
def ObjRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (i : Nat) : SObj → Prop
  | .key k => PathRep heap i k
  | .val v => ValueRep nodes heap i v
  | .thunk t => ThunkRep nodes heap i t
  | .inst I => InstanceRep nodes heap i I
  | .frame Φ => FrameRep nodes heap i Φ
  | .subj s => SubjectRep nodes heap i s
  | .src s => SourceRep nodes heap i s
  | .srcs ss => SourcesRep nodes heap i ss


end Lemma.Link.RoomLedger

namespace Lemma.Link

open Lemma.Ir Classical
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- The objects of `S` that the heap holds (a cell stands for each). -/
noncomputable def held (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : List SObj) : Nat :=
  S.countP fun x => decide (∃ j, ObjRep nodes heap j x)

/-- **`heap'` grows over `heap` by at most `c` cells besides the objects of `S` it newly holds**:
`|heap'| + held heap S ≤ |heap| + c + held heap' S`. Summed over a run, the cells of objects of `S`
are paid once, whatever the number of steps. -/
def Grow (nodes : List ir.program.Node) (S : List SObj) (c : Nat) (heap heap' : eval.heap.Heap) :
    Prop :=
  heap'.cells.val.length + held nodes heap S ≤ heap.cells.val.length + c + held nodes heap' S

/-! ## The objects of a raise and of the outcome of a rule

`raise` (outcomes.rs, `Ctx.raise`) interns three cells: the subject of the frame (`subject`), the
source of the subject and the requirement (`source`; the parts of the requirement go to the side
tables of the heap, not to cells), and the violation of that one source. A requirement that holds
values holds ids of cells the heap has, except the step of `StepPositive`, which
`cause_requirement` interns first (`value_of_operand`). A rule that combines the violations of its
operands (`strict`, `junction`, `combined`) interns the violation of their sources; a rule whose
outcome is a value interns that value. -/

/-- **What the requirement of a raise interns besides its source**: the value of the step of
`StepPositive` (`cause_requirement`, `value_of_operand`); nothing for any other requirement. -/
def reqInterns : Requirement → List SObj
  | .stepPositive v => [.val v]
  | _ => []

/-- **The objects of a raise of the requirement `r` in the frame `Φ`** (`raise`): the subject, the
source, the violation of the source, and what the requirement interns. -/
def raiseObjs (c : Ctx) (Φ : Frame) (r : Requirement) : List SObj :=
  [.subj (c.subject Φ), .src ⟨c.subject Φ, r⟩, .srcs [⟨c.subject Φ, r⟩]] ++ reqInterns r

/-- The heap stores each rational component of an exact scalar by its own ID.
Shared coefficients denote the same object even across different operands. -/
def scalarParts : Radical → List SObj
  | .single d a => [.val (.num a.constant), .val (.num a.coefficient), .val (.num d)]
  | .pair d e a => [.val (.num a.constant.constant), .val (.num a.constant.coefficient),
      .val (.num d), .val (.num a.coefficient.constant), .val (.num a.coefficient.coefficient),
      .val (.num e)]

def operandObjs (v : Value) : List SObj :=
  .val v :: match v with
    | .radical a _ => scalarParts a
    | _ => []

/-- **The objects of the outcome `o` of a rule of the frame `Φ`**: a value; the violation of the
sources of the operands; or, when it is the violation of one source about the frame, a raise. -/
noncomputable def outObjs (c : Ctx) (Φ : Frame) : Outcome → List SObj
  | .val v => operandObjs v
  | .violation [s] _ => if s.subject = c.subject Φ then raiseObjs c Φ s.requirement else [.srcs [s]]
  | .violation S _ => [.srcs S]

/-- **The outcome of the rule of `π` from the memo `M`**, if the rule has one (`Step`, unique by
`Step.det`). -/
noncomputable def stepOut (c : Ctx) (M : Memo) (π : Place) : Option Outcome :=
  if h : ∃ rs o, Step c M π rs o then some h.choose_spec.choose else none

/-- **The objects of the outcome of the rule of `π`**, nothing when the memo does not give it. -/
noncomputable def stepObjs (c : Ctx) (M : Memo) (π : Place) : List SObj :=
  match stepOut c M π with
  | some o => outObjs c π.frame o
  | none => []

end Lemma.Link

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.OutcomeChain Lemma.Link.RoomLedger

/-! ## The instances at the paths that an amount names -/

/-- The definition of the rows of the member `l` of the definition `d`: `dd` of a type
`.list (.inst {dd})` or `.list (.row dd)`. -/
noncomputable def rowDef (c : Ctx) (d l : Nat) : Option Nat :=
  if h : ∃ D m dd, c.prog.definitions[d]? = some D ∧ D.member l = some m ∧
      (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) then
    some h.choose_spec.choose_spec.choose
  else none

/-- The instance at the rest of a path from the instance `i`: an application of the definition of
`i` makes its instance in the frame of its owner (`Step.apply`); a row is the instance the
request makes (`ReadsSup.rowsInst`, `rowsRow`). -/
noncomputable def instWalk (c : Ctx) : Instance → Key → Option Instance
  | i, [] => some i
  | i, .application n :: rest =>
    match c.evidence.application i.definition n with
    | some (l, .apply f n' args) => instWalk c (appInstW (i.frameOf l) f n' args) rest
    | _ => none
  | i, .label l :: .position k :: rest =>
    (rowDef c i.definition l).bind fun dd => instWalk c (.mk dd (i.path ++ [.label l, .position k]) []) rest
  | _, _ => none

/-- The instance at a path (`InstanceAt`). -/
noncomputable def instPath (c : Ctx) (q : Key) : Option Instance :=
  instWalk c (.mk c.prog.root [] []) q

/-- The frame that `instance_at` makes at the segment after the prefix `p`: the frame of the owner
of an application (`make_frame`), the frame of the member of a row (`member_place`). -/
noncomputable def segObj (c : Ctx) (p : Key) : Option Segment → Option SObj
  | some (.application n) => (instPath c p).bind fun i =>
      (c.evidence.application i.definition n).map fun x => .frame (i.frameOf x.1)
  | some (.label l) => (instPath c p).map fun i => .frame (i.frame l)
  | _ => none

/-- **The objects of reading the path `q` of a factor**: its prefixes, the root instance, the
frames on the way, the instance at `q` as a value and its size frame. -/
noncomputable def factorObjs (c : Ctx) (q : Key) : List SObj :=
  q.inits.map SObj.key ++ [SObj.inst (.mk c.prog.root [] [])] ++
    (List.range q.length).filterMap (fun j => segObj c (q.take j) q[j]?) ++
    match instPath c q with
    | some j => [SObj.val (.inst j), SObj.frame j.sizeFrame]
    | none => []

/-! ## The values a reading gives -/

/-- The value of a supplied amount from the values of the sizes of its units (the value branch of
`suppliedOut`, which does not depend on the frame: `suppliedOut_val`). -/
noncomputable def suppliedVal (c : Ctx) (names : List (Nat × Nat)) (n : ℚ) (exps : List Int) (dim : Dimension)
    (vs : List Value) : Option Value :=
  (suppliedOut c c.rootInstance.sizeFrame names n exps dim vs).bind Outcome.value?

/-- The value of an amount whose paths are all instances, with the sizes of the units in `M`
(`ReadsSup.amount`, when every outcome is a value). -/
noncomputable def amountVal (c : Ctx) (M : Memo) (n : ℚ) (fs : List (Key × Nat × Nat × Int)) :
    Option Value :=
  (fs.mapM fun f => instPath c f.1).bind fun js =>
    ((js.zip fs).mapM fun (p : Instance × (Key × Nat × Nat × Int)) =>
      match M ⟨p.1.sizeFrame, .sizeOf p.2.2.1 p.2.2.2.1⟩ with
      | some (.val v) => some v
      | _ => none).bind fun vs =>
    suppliedVal c (fs.map fun (f : Key × Nat × Nat × Int) => (f.2.1, f.2.2.1)) n
      (fs.map fun (f : Key × Nat × Nat × Int) => f.2.2.2)
      (c.prog.factorsDim fs) vs

/-- The values of reading a ratio (`ReadsSup.ratio`, `reads_ratio`): its number, the size of its
unit, the product and the amount. -/
noncomputable def ratioObjs (c : Ctx) (n : ℚ) (u : RatioUnit) : List SObj :=
  [SObj.val (.num n), SObj.val (.num u.size)] ++
    match Op.apply c.δ .mul [.num n, .num u.size] with
    | some (.ok (.num q)) => [SObj.val (.num q), SObj.val (.amt q .ratio)]
    | some (.ok v) => [SObj.val v]
    | _ => []

/-- The rows `n` of a list at `key` of the definition `rd` (`ReadsSup.rowsInst`, `rowsRow`). -/
def rowInst (rd : Nat) (key : Key) (j : Nat) : Instance := .mk rd (key ++ [.position (j + 1)]) []

/-- The objects of the rows (`rows_list`): per row its path, instance, value and ready thunk, and
the list. -/
def rowsObjs (rd : Nat) (key : Key) (n : Nat) : List SObj :=
  ((List.range n).flatMap fun j =>
    [SObj.key (key ++ [.position (j + 1)]), SObj.inst (rowInst rd key j),
      SObj.val (.inst (rowInst rd key j)), SObj.thunk (.ready (.inst (rowInst rd key j)))]) ++
    [SObj.val (.list ((List.range n).map fun j => Thunk.ready (.inst (rowInst rd key j))))]

mutual

/-- **The value that reading a supplied value inside a range or a list gives, if it is one**
(`ReadsSup`, with the shape right). Rows are read only at the top of a member (`reads_top`,
`rows_list`); inside a range or a list they have not the shape (`shape_top`, `shape_elem`), so
they are no value there. -/
noncomputable def supVal (c : Ctx) (M : Memo) : ReqVal → Option Value
  | .bool b => some (.bool b)
  | .num q => some (.num q)
  | .text s => some (.text s)
  | .amount n fs => amountVal c M n fs
  | .ratio n u => match Op.apply c.δ .mul [.num n, .num u.size] with
    | some (.ok (.num q)) => some (.amt q .ratio)
    | _ => none
  | .range a b => (supVal c M a).bind fun va =>
      (supVal c M b).map fun vb => orderedRange va vb
  | .list items => (supVals c M items).map fun vs => .list (vs.map Thunk.ready)
  | .rows _ => none

noncomputable def supVals (c : Ctx) (M : Memo) : List ReqVal → Option (List Value)
  | [] => some []
  | x :: xs => (supVal c M x).bind fun v => (supVals c M xs).map (v :: ·)

end

/-! ## The violations a reading interns

A range, a list and an amount are strict (`strict`, outcomes.rs): when an operand is no
value, the Rust interns one violation cell of the sources of its operands (`combined`,
outcomes.rs, `Draft::Violation`), which is the outcome of the node (`Outcome.combined`). An
amount whose operands are all values may instead raise (`supplied_out`, `raise`), and then the
violation is that of the raise. So the violation object of such a node is the `.srcs` of its own
outcome, when that is a violation (one per violated item and one for the list). The
outcome is the one `ReadsSup` gives (unique, `ReadsSup.det`), read in the frame of the `given`. -/

/-- Where the value at a key is read: the frame of the `given`, the label of the member and its
type. The definition of the rows of the member, when it has one, is `rowDef` of the definition of
the instance of the frame and the label (`ReadAt.rowDef`). -/
structure ReadAt where
  frame : Frame
  label : Nat
  ty : Ty

/-- The definition of the rows of the member that `a` reads, when its type is a list of rows
(`rowDef`). -/
noncomputable def ReadAt.rowDef (c : Ctx) (a : ReadAt) : Option Nat :=
  RoomCount.rowDef c a.frame.instance.definition a.label

/-- **The outcome of reading a supplied value** of the type `T` in the frame `Φ` of the `given` of
the member `l` of type `Tm` (`ReadsSup`, unique by `ReadsSup.det`). -/
noncomputable def readOut (c : Ctx) (M : Memo) (Φ : Frame) (l : Nat) (Tm T : Ty) (rv : ReqVal) :
    Option Outcome :=
  if h : ∃ rs o, ReadsSup c M Φ Φ.instance l Tm T rv rs o then some h.choose_spec.choose else none

/-- The violation object of an outcome, if it is a violation. -/
def srcsOf : Option Outcome → List SObj
  | some (.violation S _) => [SObj.srcs S]
  | _ => []

/-- The type the ends of a range are read at (`ReadsSup.range`). -/
def endTy : Ty → Ty
  | .elem (.range r) => .elem r.elem
  | T => T

/-- The type the items of a list are read at (`ReadsSup.list`, `ReadsItems`). -/
def itemTy : Ty → Ty
  | .list e => .elem e
  | T => T

mutual

/-- **The objects reading a supplied value of the type `T` may intern** (`given.rs`, the list of
and the violation of each strict node). Rows are made only when the member
has a definition of its rows (`rows_list` runs only after `shape_top` accepted a type
`.list (.inst {dd})` or `.list (.row dd)`); otherwise the reading raises `shape` (`wrong`), whose
objects are those of the raise. -/
noncomputable def supObjs (c : Ctx) (M : Memo) (a : ReadAt) (T : Ty) (key : Key) :
    ReqVal → List SObj
  | .bool b => [SObj.val (.bool b)]
  | .num q => [SObj.val (.num q)]
  | .text s => [SObj.val (.text s)]
  | .amount n fs => (fs.flatMap fun f => factorObjs c f.1) ++
      (readOut c M a.frame a.label a.ty T (.amount n fs)).toList.flatMap (outObjs c a.frame)
  | .ratio n u => ratioObjs c n u
  | .range x y => supObjs c M a (endTy T) key x ++ supObjs c M a (endTy T) key y ++
      ((supVal c M (.range x y)).toList.flatMap operandObjs) ++
      srcsOf (readOut c M a.frame a.label a.ty T (.range x y))
  | .list items => supObjsL c M a (itemTy T) key items ++
      ((supVal c M (.list items)).toList.flatMap operandObjs) ++
      srcsOf (readOut c M a.frame a.label a.ty T (.list items))
  | .rows n => match a.rowDef c with
    | some dd => rowsObjs dd key n
    | none => []

/-- The objects of the items of a list: of each, and the ready thunk of its value. -/
noncomputable def supObjsL (c : Ctx) (M : Memo) (a : ReadAt) (T : Ty) (key : Key) :
    List ReqVal → List SObj
  | [] => []
  | x :: xs => supObjs c M a T key x ++
      ((supVal c M x).toList.map fun v => SObj.thunk (.ready v)) ++
      supObjsL c M a T key xs

end

/-- **The objects of reading the value at `key`**: the key and the objects of its value, read at
the type of the member. -/
noncomputable def reqObjs (c : Ctx) (M : Memo) (a : ReadAt) (key : Key) : List SObj :=
  match c.req key with
  | some rv => SObj.key key :: supObjs c M a a.ty key rv
  | none => []

end Lemma.Link.RoomCount
