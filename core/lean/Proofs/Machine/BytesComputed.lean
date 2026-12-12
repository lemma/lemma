module
public import Proofs.Machine.BytesMaterial

/-! Creation of the sets moved into a computed record. The accumulator
invariants follow the generated binds and loop bodies on successful returns.
A join copies or allocates its parts even if one of its arguments is a
singleton. It needs no assumption about the inputs' spare slots. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.eval.query.world Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

def RecordSets (check : IdSet → Prop) (r : Record) : Prop :=
  RepSets check r.rep ∧ check r.elems ∧ check r.families ∧ check r.reads

namespace Creator

def BuiltElems (el : Elems) : Prop := Built el.elems ∧ Built el.families

/-- Only the allocation path to an actual return is relevant. Termination
and absence of failure follow independently from the evaluation ledger. -/
def Produces {α : Type} (x : Result α) (P : α → Prop) : Prop :=
  ∀ y, x = ok y → P y

theorem through {α β : Type} {x : Result α} {f : α → Result β} {Q : β → Prop}
    (P : α → Prop) (head : Produces x P) (tail : ∀ a, P a → Produces (f a) Q) :
    Produces (Std.bind x f) Q := by
  intro b call
  obtain ⟨a,first,last⟩ := (bind_eq_ok ..).mp call
  exact tail a (head a first) b last

theorem returned {α : Type} {a : α} {P : α → Prop} (h : P a) : Produces (ok a) P := by
  intro b eq
  cases Result.ok_injective eq
  exact h

theorem failed {α : Type} {e} {P : α → Prop} : Produces (fail e) P := by
  intro b eq
  exact (fail_not_ok eq).elim

theorem loopBuilt {α β : Type} {f : α → Result (ControlFlow α β)} {x : α} {Q : β → Prop}
    (I : α → Prop) (start : I x)
    (step : ∀ a, I a → Produces (f a) (fun r => match r with
        | .cont u => I u
        | .done b => Q b)) :
    Produces (loop f x) Q := fun _ eq =>
  QueryCanon.loop_ok_inv I Q (fun a h r call => step a h r call) start eq

theorem insert {s : IdSet} {i} (start : Built s) :
    Produces (s.insert i) (fun z => Built z.2) :=
  fun _ eq => start.more (single eq)

theorem insertAll {s : IdSet} {other} (start : Built s) :
    Produces (s.insert_all other) (fun z => Built z.2) :=
  fun _ eq => start.more (join eq)

theorem fresh : Produces IdSet.new Built := fun _ eq => builtNew eq

theorem copied {s : IdSet} : Produces s.copy Built := fun _ eq => copyBuilt eq

theorem duplicate {r : Rep} : Produces r.copy (RepSets Built) := fun _ eq => repStart eq

def Output : core.result.Result Record eval.outcome.Place → Prop
  | .Ok r => RecordSets Built r
  | .Err _ => True

theorem residual {e} :
    Produces (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Record (core.convert.FromSame eval.outcome.Place) e) Output := by
  cases e with
  | Ok x => cases x
  | Err p =>
    rw [QueryWorld.from_residual_err']
    apply returned
    exact trivial

theorem moved {r e f d g} (rep : RepSets Built r) (elems : Built e) (families : Built f)
    (reads : Built d) : Output (.Ok ⟨r,e,f,d,g⟩) := ⟨rep,elems,families,reads⟩

theorem gathered {e f} (elems : Built e) (families : Built f) :
    BuiltElems ⟨e,f⟩ := ⟨elems,families⟩

theorem elementsOf {el} (h : BuiltElems el) : Built el.elems := h.1

theorem familiesOf {el} (h : BuiltElems el) : Built el.families := h.2

/- Compute the postcondition for the accumulators in a generated bind.
The world, heap and immutable operands have separate ledger proofs. -/
open Lean Meta Elab Tactic in
elab "creator_bind" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Produces do failure
  let lhs := target.getAppArgs[1]!.headBeta
  unless lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind do failure
  let args := lhs.getAppArgs
  let type ← inferType args[args.size - 2]!
  let domain := type.appArg!
  withLocalDeclD `value domain fun x => do
    let rec fields (ty v : Expr) : MetaM (List Expr) := do
      if let .app (.app (.const ``Prod _) a) b := ty then
        return (← fields a (← mkAppM ``Prod.fst #[v])) ++
               (← fields b (← mkAppM ``Prod.snd #[v]))
      if ty.isConstOf ``IdSet then return [mkApp (mkConst ``Built) v]
      if ty.isConstOf ``Elems then return [mkApp (mkConst ``BuiltElems) v]
      if ty.isConstOf ``Rep then return [mkApp2 (mkConst ``RepSets) (mkConst ``Built) v]
      if ty.isConstOf ``Parts then return [mkApp2 (mkConst ``PartSets) (mkConst ``Built) v]
      return []
    let props ← if domain.isAppOf ``core.result.Result && domain.getAppArgs[0]!.isConstOf ``Record
      then pure [mkApp (mkConst ``Output) x] else fields domain x
    let pred ← mkLambdaFVars #[x] (match props.reverse with
      | [] => mkConst ``True
      | p :: ps => ps.foldl (fun b a => mkApp2 (mkConst ``And) a b) p)
    let proof := mkApp6 (mkConst ``through) domain target.getAppArgs[0]!
      args[args.size - 2]! args.back! target.getAppArgs[2]! pred
    replaceMainGoal (← (← getMainGoal).apply proof)

theorem unusedResult {α : Type} {x : Result α} : Produces x (fun _ => True) :=
  fun _ _ => trivial

theorem elemsAdd {e : Elems} {r} (start : BuiltElems e) : Produces (e.add r) BuiltElems := by
  unfold Elems.add
  obtain ⟨a,b⟩ := start
  creator_bind
  · apply insertAll
    assumption
  intro x hx
  dsimp only [uncurry]
  creator_bind
  · apply insertAll
    assumption
  intro y hy
  dsimp only [uncurry]
  apply returned
  exact ⟨hx,hy⟩

/- Only the named producers may discharge a helper call. The continuation
receives exactly the conjunction of accumulator histories that it returns. -/
open Lean Elab Tactic in
elab "creator_call" "[" ts:term,* "]" : tactic => do
  for t in ts.getElems do
    try
      evalTactic (← `(tactic| (with_reducible apply $t)))
      return
    catch _ => pure ()
  failure

syntax "build_sets" "[" term,* "]" : tactic
macro_rules
  | `(tactic| build_sets [$ts,*]) => `(tactic| repeat' (first
      | (with_reducible apply unusedResult)
      | (with_reducible apply returned)
      | (with_reducible apply failed)
      | (creator_bind; rotate_left; intro; try simp only [and_imp])
      | assumption
      | creator_call [$ts,*]
      | (with_reducible apply And.intro)
      | (dsimp only [uncurry])
      | split
      | intro))

theorem emptyParts : Produces Parts.empty (PartSets Built) := by
  unfold Parts.empty PartSets
  build_sets [fresh]

theorem top {p} : Produces (Parts.at_top p) (PartSets Built) := by
  unfold Parts.at_top PartSets
  build_sets [fresh, copied]

theorem union {s t} : Produces (IdSet.union s t) Built := by
  unfold IdSet.union
  build_sets [copied, insertAll]

theorem combine {p q} : Produces (Parts.join p q) (PartSets Built) := by
  unfold Parts.join PartSets
  build_sets [union]

theorem joinRep {r s} : Produces (Rep.join r s) (RepSets Built) := by
  cases r <;> cases s <;> simp only [Rep.join]
  all_goals build_sets [top, emptyParts, combine]
  exact trivial

theorem addRep {heap r out} : Produces (Rep.add heap r out) (RepSets Built) := by
  intro t eq
  unfold Rep.add at eq
  obtain ⟨one,_,eq⟩ := (bind_eq_ok ..).mp eq
  exact joinRep _ eq

theorem found_elements_loop {self heap el cs k}
    (elStart : BuiltElems el) :
    Produces (World.found_elements_loop self heap el cs k)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.found_elements_loop
  refine loopBuilt (fun z => BuiltElems z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.found_elements_loop.body]
  build_sets [elemsAdd]

theorem found_elements {self heap pi list cond el}
    (elStart : BuiltElems el) :
    Produces (World.found_elements self heap pi list cond el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.found_elements
  build_sets [found_elements_loop]

theorem find_elements_loop {self heap i i1 el c ls k}
    (elStart : BuiltElems el) :
    Produces (World.find_elements_loop self heap i i1 el c ls k)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.find_elements_loop
  refine loopBuilt (fun z => BuiltElems z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.find_elements_loop.body]
  build_sets [found_elements]

theorem find_elements {self heap pi el}
    (elStart : BuiltElems el) :
    Produces (World.find_elements self heap pi el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.find_elements
  build_sets [find_elements_loop]

theorem end_elements_loop0 {self heap el ls k}
    (elStart : BuiltElems el) :
    Produces (World.end_elements_loop0 self heap el ls k)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.end_elements_loop0
  refine loopBuilt (fun z => BuiltElems z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.end_elements_loop0.body]
  build_sets [elemsAdd]

theorem end_elements_loop1 {self heap el ls k}
    (elStart : BuiltElems el) :
    Produces (World.end_elements_loop1 self heap el ls k)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.end_elements_loop1
  refine loopBuilt (fun z => BuiltElems z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.end_elements_loop1.body]
  build_sets [elemsAdd]

theorem end_elements {self heap pi el}
    (elStart : BuiltElems el) :
    Produces (World.end_elements self heap pi el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.end_elements
  build_sets [end_elements_loop0, end_elements_loop1]

theorem picked_elements_loop {self heap el is k}
    (elStart : BuiltElems el) :
    Produces (World.picked_elements_loop self heap el is k)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.picked_elements_loop
  refine loopBuilt (fun z => BuiltElems z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.picked_elements_loop.body]
  build_sets [elemsAdd]

theorem picked_elements {self heap pi el}
    (elStart : BuiltElems el) :
    Produces (World.picked_elements self heap pi el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.picked_elements
  build_sets [picked_elements_loop]

theorem member_elements_loop {self heap reads el v v1 v2 v3 i a t r l js k}
    (elStart : BuiltElems el) :
    Produces (World.member_elements_loop self heap reads el v v1 v2 v3 i a t r l js k)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.member_elements_loop
  refine loopBuilt (fun z => BuiltElems z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.member_elements_loop.body]
  build_sets [elemsAdd]

theorem member_elements {self heap pi reads el}
    (elStart : BuiltElems el) :
    Produces (World.member_elements self heap pi reads el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.member_elements
  build_sets [member_elements_loop]

theorem pass_elements_loop {self heap pi reads el p a t r k}
    (elStart : BuiltElems el) :
    Produces (World.pass_elements_loop self heap pi reads el p a t r k)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.pass_elements_loop
  refine loopBuilt (fun z => BuiltElems z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.pass_elements_loop.body]
  build_sets [elemsAdd]

theorem pass_elements {self heap pi reads el}
    (elStart : BuiltElems el) :
    Produces (World.pass_elements self heap pi reads el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.pass_elements
  build_sets [pass_elements_loop]

theorem add_elements_loop {heap v el n j}
    (elStart : BuiltElems el) :
    Produces (eval.query.world.add_elements_loop heap v el n j)
      (fun z => BuiltElems z.2) := by
  unfold eval.query.world.add_elements_loop
  refine loopBuilt (fun z => BuiltElems z.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [eval.query.world.add_elements_loop.body]
  build_sets [insert, gathered, elementsOf, familiesOf]

theorem add_elements {heap v el}
    (elStart : BuiltElems el) :
    Produces (eval.query.world.add_elements heap v el)
      (fun z => BuiltElems z.2) := by
  unfold eval.query.world.add_elements
  build_sets [add_elements_loop]

theorem add_list_elements_loop {heap el ls k}
    (elStart : BuiltElems el) :
    Produces (eval.query.world.add_list_elements_loop heap el ls k)
      (fun z => BuiltElems z.2) := by
  unfold eval.query.world.add_list_elements_loop
  refine loopBuilt (fun z => BuiltElems z.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [eval.query.world.add_list_elements_loop.body]
  build_sets [add_elements]

theorem add_list_elements {heap rep el}
    (elStart : BuiltElems el) :
    Produces (eval.query.world.add_list_elements heap rep el)
      (fun z => BuiltElems z.2) := by
  unfold eval.query.world.add_list_elements
  build_sets [add_list_elements_loop]

theorem elements {self heap pi rep reads el}
    (elStart : BuiltElems el) :
    Produces (World.elements self heap pi rep reads el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.elements
  build_sets [find_elements, end_elements, picked_elements, member_elements, pass_elements, add_list_elements]

theorem key_reads_loop0_loop0 {self heap reads p a t r fs j n q}
    (readsStart : Built reads) :
    Produces (World.key_reads_loop0_loop0 self heap reads p a t r fs j n q)
      (fun z => Built z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
  unfold World.key_reads_loop0_loop0
  refine loopBuilt (fun z => Built z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.key_reads_loop0_loop0.body]
  build_sets [insert]

theorem key_reads_loop0 {p a t r k i i1 pt v v1 v2 v3 v4 v5 i2 i3 kt kt1 r1 dt kt2 v6 heap reads p1 a1 t1 r2 fs j}
    (readsStart : Built reads) :
    Produces (World.key_reads_loop0 p a t r k i i1 pt v v1 v2 v3 v4 v5 i2 i3 kt kt1 r1 dt kt2 v6 heap reads p1 a1 t1 r2 fs j)
      (fun z => Built z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
  unfold World.key_reads_loop0
  refine loopBuilt (fun z => Built z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.key_reads_loop0.body]
  build_sets [key_reads_loop0_loop0]

theorem key_reads {self heap t reads}
    (readsStart : Built reads) :
    Produces (World.key_reads self heap t reads)
      (fun z => Built z.2.2.2) := by
  unfold World.key_reads
  build_sets [insert, key_reads_loop0]

theorem key_rules_loop0 {self heap reads is k}
    (readsStart : Built reads) :
    Produces (World.key_rules_loop0 self heap reads is k)
      (fun z => Built z.2.2.2) := by
  unfold World.key_rules_loop0
  refine loopBuilt (fun z => Built z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.key_rules_loop0.body]
  build_sets [key_reads]

theorem key_rules_loop1 {self heap reads is k}
    (readsStart : Built reads) :
    Produces (World.key_rules_loop1 self heap reads is k)
      (fun z => Built z.2.2.2) := by
  unfold World.key_rules_loop1
  refine loopBuilt (fun z => Built z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.key_rules_loop1.body]
  build_sets [key_reads]

theorem key_rules {self heap pi reads}
    (readsStart : Built reads) :
    Produces (World.key_rules self heap pi reads)
      (fun z => Built z.2.2.2) := by
  unfold World.key_rules
  build_sets [key_rules_loop0, key_rules_loop1]

set_option maxHeartbeats 900000 in
theorem body_rules {self heap pi rep reads el}
    (repStart : RepSets Built rep) (readsStart : Built reads) (elStart : BuiltElems el) :
    Produces (World.body_rules self heap pi rep reads el)
      (fun z => RepSets Built z.2.2.2.1 ∧ Built z.2.2.2.2.1 ∧ BuiltElems z.2.2.2.2.2) := by
  unfold World.body_rules
  build_sets [insert, joinRep, emptyParts, gathered, elementsOf, familiesOf]

theorem by_elements_loop {p a t r k i i1 pt v v1 v2 v3 v4 v5 i2 i3 kt kt1 r1 dt kt2 v6 heap list rep reads i4}
    (repStart : RepSets Built rep) (readsStart : Built reads) :
    Produces (World.by_elements_loop p a t r k i i1 pt v v1 v2 v3 v4 v5 i2 i3 kt kt1 r1 dt kt2 v6 heap list rep reads i4)
      (fun z => RepSets Built z.2.2.2.1 ∧ Built z.2.2.2.2) := by
  unfold World.by_elements_loop
  refine loopBuilt (fun z => RepSets Built z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧ Built z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ?_ ?_
  · exact ⟨repStart,readsStart⟩
  intro z hz
  simp only [World.by_elements_loop.body]
  obtain ⟨a,b⟩ := hz
  build_sets [insert, joinRep]

theorem by_elements {self heap list rep reads}
    (repStart : RepSets Built rep) (readsStart : Built reads) :
    Produces (World.by_elements self heap list rep reads)
      (fun z => RepSets Built z.2.2.2.1 ∧ Built z.2.2.2.2) := by
  unfold World.by_elements
  build_sets [by_elements_loop]

theorem pick_rules {self heap pi rep reads}
    (repStart : RepSets Built rep) (readsStart : Built reads) :
    Produces (World.pick_rules self heap pi rep reads)
      (fun z => RepSets Built z.2.2.2.1 ∧ Built z.2.2.2.2) := by
  unfold World.pick_rules
  build_sets [joinRep, emptyParts, by_elements]

theorem element_rules {self heap pi rep reads}
    (repStart : RepSets Built rep) (readsStart : Built reads) :
    Produces (World.element_rules self heap pi rep reads)
      (fun z => RepSets Built z.2.2.2.1 ∧ Built z.2.2.2.2) := by
  unfold World.element_rules
  build_sets [joinRep, emptyParts, by_elements]

theorem supplied_rules_loop {heap rep el outs k}
    (repStart : RepSets Built rep) (elStart : BuiltElems el) :
    Produces (World.supplied_rules_loop heap rep el outs k)
      (fun z => RepSets Built z.2.1 ∧ BuiltElems z.2.2) := by
  unfold World.supplied_rules_loop
  refine loopBuilt (fun z => RepSets Built z.2.1 ∧ BuiltElems z.2.2.1) ?_ ?_
  · exact ⟨repStart,elStart⟩
  intro z hz
  simp only [World.supplied_rules_loop.body]
  obtain ⟨a,b⟩ := hz
  build_sets [addRep, add_elements]

theorem supplied_rules {self heap pi rep el}
    (repStart : RepSets Built rep) (elStart : BuiltElems el) :
    Produces (World.supplied_rules self heap pi rep el)
      (fun z => RepSets Built z.2.2.1 ∧ BuiltElems z.2.2.2) := by
  unfold World.supplied_rules
  build_sets [joinRep, emptyParts, supplied_rules_loop]

theorem fallback_elements {self heap frame fb el}
    (elStart : BuiltElems el) :
    Produces (World.fallback_elements self heap frame fb el)
      (fun z => BuiltElems z.2.2.2) := by
  unfold World.fallback_elements
  build_sets [elemsAdd]

theorem unit_reads_all_loop {self heap fs reads k}
    (readsStart : Built reads) :
    Produces (World.unit_reads_all_loop self heap fs reads k)
      (fun z => Built z.2.2.2) := by
  unfold World.unit_reads_all_loop
  refine loopBuilt (fun z => Built z.2.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.unit_reads_all_loop.body]
  build_sets [insertAll]

theorem unit_reads_all {self heap fs reads}
    (readsStart : Built reads) :
    Produces (World.unit_reads_all self heap fs reads)
      (fun z => Built z.2.2.2) := by
  unfold World.unit_reads_all
  build_sets [unit_reads_all_loop]

theorem request_reads {self heap «at» ty rv reads}
    (readsStart : Built reads) :
    Produces (World.request_reads self heap «at» ty rv reads)
      (fun z => Built z.2.2.2) := by
  unfold World.request_reads
  build_sets [unit_reads_all]

theorem given_reads {self heap «at» ty supplied reads el}
    (readsStart : Built reads) (elStart : BuiltElems el) :
    Produces (World.given_reads self heap «at» ty supplied reads el)
      (fun z => Built z.2.2.2.1 ∧ BuiltElems z.2.2.2.2) := by
  unfold World.given_reads
  build_sets [fallback_elements, request_reads]

theorem given_rows {ctx heap supplied ty step el}
    (elStart : BuiltElems el) :
    Produces (eval.query.world.given_rows ctx heap supplied ty step el)
      (fun z => BuiltElems z.2) := by
  unfold eval.query.world.given_rows
  build_sets [add_list_elements]

theorem given_rules {self heap pi step rep reads el}
    (repStart : RepSets Built rep) (readsStart : Built reads) (elStart : BuiltElems el) :
    Produces (World.given_rules self heap pi step rep reads el)
      (fun z => RepSets Built z.2.2.2.1 ∧ Built z.2.2.2.2.1 ∧ BuiltElems z.2.2.2.2.2) := by
  unfold World.given_rules
  build_sets [supplied_rules, given_reads, given_rows]

theorem compute_loop {self v reads i}
    (readsStart : Built reads) :
    Produces (World.compute_loop self v reads i)
      (fun z => Built z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
  unfold World.compute_loop
  refine loopBuilt (fun z => Built z.2.1) ?_ ?_
  · assumption
  intro z hz
  simp only [World.compute_loop.body]
  build_sets [insert]

set_option maxHeartbeats 1200000 in
theorem compute {self heap pi} :
    Produces (World.compute self heap pi)
      (fun z => Output z.1) := by
  unfold World.compute
  build_sets [residual, moved, gathered, elementsOf, familiesOf, insert, duplicate, fresh, elements, key_rules, body_rules, pick_rules, element_rules, given_rules, compute_loop]

end Creator

end Lemma.Machine.GlobalBytes
