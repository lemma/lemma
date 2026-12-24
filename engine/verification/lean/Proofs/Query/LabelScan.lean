module
public import Specification.Ir.LabelFree
public import Proofs.Query.ConditionFlags

/-! A certificate for one input label is propagated in memo order.
    A false bit keeps the row as a possible source. -/

@[expose] public section

namespace Lemma.Ir.LabelFree

variable {c : Ctx} {es : List Entry} {π : Place} {field : Nat × Bool}
    {M : Memo} {rs : List Place} {o : Outcome} {prior : Place → Bool}

def visit (P : Program) (field : Nat × Bool) (prior : Place → Bool) (π : Place) : Bool :=
  match π.expr with
  | .number _ | .boolean _ | .text _ => true
  | .given j none =>
    match P.definitions[π.frame.instance.definition]?.bind (·.member j) with
    | none => false
    | some m => decide ((j,π.frame.instance.path.isEmpty) ≠ field) &&
      (π.frame.instance.argument j).isNone && decide (m.ty = .elem .boolean ∨ m.ty = .elem .number)
  | .name j =>
    match P.definitions[π.frame.instance.definition]?.bind (·.member j) with
    | none => false
    | some m => prior ⟨π.frame.instance.frame j,m.expr⟩
  | .prim _ args | .violate _ args _ => args.all fun a => prior ⟨π.frame,a⟩
  | .isVeto x => prior ⟨π.frame,x⟩
  | _ => false

theorem visit_spec (step : Step c M π rs o)
    (read : ∀ q ∈ rs, prior q = true ↔ LabelFree c.prog field q) :
    visit c.prog field prior π = true ↔ LabelFree c.prog field π := by
  have child : ∀ {q}, InspectionScan.Edge c.prog π q →
      (prior q = true ↔ LabelFree c.prog field q) := fun edge => read _ (edge.read step)
  constructor
  · intro yes
    obtain ⟨Φ,e⟩ := π
    unfold visit at yes
    dsimp only at yes
    split at yes
    · exact .number
    · exact .boolean
    · exact .text
    · split at yes
      · contradiction
      · rename_i m bind
        obtain ⟨D,hd,hm⟩ := Option.bind_eq_some_iff.mp bind
        simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at yes
        exact .input hd hm yes.1.2 yes.2 yes.1.1
    · split at yes
      · contradiction
      · rename_i m bind
        obtain ⟨D,hd,hm⟩ := Option.bind_eq_some_iff.mp bind
        exact .name hd hm ((child (.name hd hm)).mp yes)
    · exact .prim fun a ha => (child (.strict ha)).mp (List.all_eq_true.mp yes a ha)
    · exact .stated fun a ha => (child (.stated ha)).mp (List.all_eq_true.mp yes a ha)
    · exact .inspect ((child .inspect).mp yes)
    · contradiction
  · intro free
    cases free with
    | input hd hm arg scalar different => simp [visit,hd,hm,arg,scalar,different]
    | number | boolean | text => rfl
    | «name» hd hm next => simp [visit,hd,hm,(child (.name hd hm)).mpr next]
    | prim all => exact List.all_eq_true.mpr fun a ha => (child (.strict ha)).mpr (all a ha)
    | stated all => exact List.all_eq_true.mpr fun a ha => (child (.stated ha)).mpr (all a ha)
    | inspect next => exact (child .inspect).mpr next

theorem visit_at {i : Nat} {e : Entry} (answer : IsAnswer c es) (get : es[i]? = some e)
    (earlier : ∀ j < i, ∀ row, es[j]? = some row →
      (prior row.place = true ↔ LabelFree c.prog field row.place)) :
    visit c.prog field prior e.place = true ↔ LabelFree c.prog field e.place := by
  refine visit_spec (answer.2 i e get) ?_
  intro q read
  obtain ⟨j,row,lt,atRow,rfl⟩ := read_earlier answer get read
  exact earlier j lt row atRow

variable [DecidableEq Place]

def mark (P : Program) (field : Nat × Bool) (flags : List Place) (e : Entry) : List Place :=
  if visit P field (fun q => decide (q ∈ flags)) e.place then e.place :: flags else flags

def flags (P : Program) (es : List Entry) (field : Nat × Bool) := es.foldl (mark P field) []

theorem marked_prefix (answer : IsAnswer c es) (field : Nat × Bool) (n : Nat) (bound : n ≤ es.length) :
    (flags c.prog (es.take n) field).length ≤ n ∧
    ∀ q, q ∈ flags c.prog (es.take n) field ↔ HasEntry (es.take n) q ∧ LabelFree c.prog field q := by
  classical
  refine IsAnswer.marked_prefix answer (mark c.prog field) (LabelFree c.prog field) ?_ n bound
  intro i e bits get earlier
  have test := visit_spec (field := field) (prior := fun q => decide (q ∈ bits))
    (answer.2 i e get) (fun q mem => decide_eq_true_iff.trans (earlier q mem))
  unfold mark
  simp only [test]

theorem flags_spec (answer : IsAnswer c es) (field : Nat × Bool) :
    (flags c.prog es field).length ≤ es.length ∧
    ∀ q, q ∈ flags c.prog es field ↔ HasEntry es q ∧ LabelFree c.prog field q := by
  simpa only [List.take_length] using marked_prefix answer field es.length le_rfl

def source (P : Program) (es : List Entry) (field : Nat × Bool) (π : Place) : Bool :=
  !decide (π ∈ flags P es field)

theorem detects (answer : IsAnswer c es) (entry : HasEntry es π) :
    source c.prog es field π = true ↔ ¬ LabelFree c.prog field π := by
  simp [source,(flags_spec answer field).2,entry]

end Lemma.Ir.LabelFree
