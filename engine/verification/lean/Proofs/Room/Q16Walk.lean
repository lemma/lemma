module
public import Proofs.Room.Q15Loops

/-! `plan::room` (`query_room`), the walk of `walk_root` by segments: the state of its loop
(`WS`), what holds when the item of an occurrence is fresh at the top of the stack (`FreshI`), after
its first `j` children (`MidI`), and after it is popped (`PopI`). A segment (`SegOK`) runs the loop
from a fresh item to its pop; the walk of an occurrence is its children's segments one after the
other, then the pop. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The state of the loop of `walk_root`. -/
structure WS where
  out : plan.room.Folds
  ops_w : alloc.vec.Vec plan.room.Cnt
  ops_c : alloc.vec.Vec plan.room.Cnt
  abs : alloc.vec.Vec plan.room.Abs
  saved : alloc.vec.Vec plan.room.Abs
  kids : alloc.vec.Vec plan.occurrences.Occurrence
  vals_w : alloc.vec.Vec plan.room.Cnt
  vals_c : alloc.vec.Vec plan.room.Cnt
  stack : alloc.vec.Vec plan.room.Visit
  top : Usize

abbrev WSt := plan.room.Folds × alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt ×
  alloc.vec.Vec plan.room.Abs × alloc.vec.Vec plan.room.Abs ×
  alloc.vec.Vec plan.occurrences.Occurrence × alloc.vec.Vec plan.room.Cnt ×
  alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Visit × Usize

def WS.tup (s : WS) : WSt :=
  (s.out, s.ops_w, s.ops_c, s.abs, s.saved, s.kids, s.vals_w, s.vals_c, s.stack, s.top)

/-- The body of the loop of `walk_root` for the program `rp`, the annotations `ra`, the walk `w`
and the definition `d`. -/
def WB (rp : ir.program.Program) (ra : ir.annotations.Annotations) (w : plan.room.Walk)
    (d : Usize) : WSt → Result (ControlFlow WSt plan.room.Folds) :=
  fun (out1, ops_w1, ops_c1, abs1, saved1, kids1, vals_w1, vals_c1, stack1, top1) =>
    plan.room.walk_root_loop0.body w.program.exprs.nodes w.program.exprs.slots
      w.program.definitions w.program.measures w.program.root w.annotations w.rows w.low w.row
      w.arg w.reg w.keys w.e1 w.mem w.mem_max w.sup rp.exprs.nodes rp.exprs.slots rp.definitions
      rp.measures rp.root ra rp.exprs.nodes rp.exprs.nodes rp.exprs.slots rp.definitions
      rp.measures rp.root ra w.rows d w.low w.row w.arg out1 ops_w1 ops_c1 abs1 saved1 kids1
      vals_w1 vals_c1 stack1 top1

theorem loop_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (post : β → Prop)
    (Q : α → Prop) (h : body x ⦃ r => ∃ y, r = .cont y ∧ Q y ⦄)
    (k : ∀ y, Q y → loop body y ⦃ post ⦄) : loop body x ⦃ post ⦄ := by
  unfold loop
  apply spec_bind h
  rintro r ⟨y, rfl, hy⟩
  exact k y hy

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) [policy : ReadPolicy P]
  (A : Annotations) (N : Nat) (reg : Bool) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)
  (E0 : Env)

/-- The item `V` of the occurrence `o` is fresh at the top of the stack, below it `pre`; `anc` are
the expressions of the items below. -/
structure FreshI (anc : List Expr) (o : Occ) (X : FoldsN) (s : WS) (pre : List plan.room.Visit)
    (V : plan.room.Visit) : Prop where
  st : s.stack.val.take s.top.val = pre ++ [V]
  topl : s.top.val ≤ s.stack.val.length
  stl : s.stack.val.length ≤ 2 ^ 28
  depth : s.top.val = anc.length + 1
  occ : KRep rp ra V.occ o
  has : P.HasExpr o.e
  count : V.count.val = (kidOccs P A N reg o).length
  next : V.next.val = 0
  pushed : V.pushed = false
  prod : V.prod = o.prod
  vals : V.vals.val = s.vals_w.val.length
  valc : s.vals_c.val.length = s.vals_w.val.length
  kidl : V.kids.val + V.count.val = s.kids.val.length
  kids : List.Forall₂ (KRep rp ra) (s.kids.val.drop V.kids.val) (kidOccs P A N reg o)
  W : o.W = { E0 with ops := o.W.ops }
  C : o.C = { E0 with ops := o.C.ops }
  opw : OpsRep s.ops_w.val o.W.ops
  opc : OpsRep s.ops_c.val o.C.ops
  abs : AbsRep s.abs.val o.abs
  opwl : s.ops_w.val.length ≤ anc.length
  opcl : s.ops_c.val.length ≤ anc.length
  absl : s.abs.val.length ≤ anc.length
  savedl : s.saved.val.length ≤ s.abs.val.length * s.abs.val.length
  kidsl : s.kids.val.length ≤ pathSlots anc + o.e.parts.length
  valsl : s.vals_w.val.length ≤ pathSlots anc
  chain : (anc ++ [o.e]).IsChain (fun a b => b ∈ a.parts)
  hasA : ∀ e ∈ anc, P.HasExpr e
  folds : FoldsRep P s.out n X
  opsl : s.ops_c.val.length = s.ops_w.val.length
  scope : Platform64 ∨ ScopeFits o.e s.abs.val.length

/-- After the pop of the item `V` of `o` from the state `s`: the state `t`. -/
structure PopI (o : Occ) (X : FoldsN) (s : WS) (pre : List plan.room.Visit) (V : plan.room.Visit)
    (t : WS) : Prop where
  top : t.top.val + 1 = s.top.val
  st : t.stack.val.take t.top.val = pre
  topl : t.top.val ≤ t.stack.val.length
  stl : t.stack.val.length ≤ 2 ^ 28
  opw : t.ops_w.val = s.ops_w.val
  opc : t.ops_c.val = s.ops_c.val
  abs : t.abs.val = s.abs.val
  saved : t.saved.val = s.saved.val
  kids : t.kids.val = s.kids.val.take V.kids.val
  root0 : t.top.val = 0 → t.vals_w.val = s.vals_w.val ∧ t.vals_c.val = s.vals_c.val ∧
    t.out.root.val = cl (o.rrOne P A N + (cnt P A N o.W o.e o.a).fa)
  vals : t.top.val ≠ 0 → ∃ vw vc, t.vals_w.val = s.vals_w.val ++ [vw] ∧
    t.vals_c.val = s.vals_c.val ++ [vc] ∧ CntRep vw (cnt P A N o.W o.e o.a) ∧
    CntRep vc (cntB P A N true o.C o.e o.a) ∧ t.out.root = s.out.root
  folds : FoldsRep P t.out n (stepL P A N reg n M e1 mm X (occO P A N reg o))

/-- The item of `o`, fresh in `s0`, after its first `j` children: the state `s`. -/
structure MidI (anc : List Expr) (o : Occ) (X : FoldsN) (s0 : WS) (pre : List plan.room.Visit)
    (V : plan.room.Visit) (j : Nat) (s : WS) : Prop where
  fresh : FreshI rp ra P A N reg n E0 anc o X s0 pre V
  jle : j ≤ V.count.val
  top : s.top = s0.top
  item : ∃ V' : plan.room.Visit, s.stack.val.take s.top.val = pre ++ [V'] ∧ V'.occ = V.occ ∧
    V'.kids = V.kids ∧ V'.count = V.count ∧ V'.vals = V.vals ∧ V'.prod = V.prod ∧
    V'.next.val = j ∧ V'.pushed = (pushesL o.e o.a && decide (2 ≤ j)) ∧
    (V'.pushed = true → V'.saved.val = s0.saved.val.length)
  topl : s.top.val ≤ s.stack.val.length
  stl : s.stack.val.length ≤ 2 ^ 28
  kids : s.kids.val = s0.kids.val
  valsl : s.vals_w.val.length = s0.vals_w.val.length + j
  valcl : s.vals_c.val.length = s0.vals_w.val.length + j
  valsp : s.vals_w.val.take s0.vals_w.val.length = s0.vals_w.val
  valcp : s.vals_c.val.take s0.vals_w.val.length = s0.vals_c.val
  ent : ∀ i < j, ∀ c, (kidOccs P A N reg o)[i]? = some c →
    ∃ (h1 : s0.vals_w.val.length + i < s.vals_w.val.length)
      (h2 : s0.vals_w.val.length + i < s.vals_c.val.length),
      CntRep s.vals_w.val[s0.vals_w.val.length + i] (cnt P A N c.W c.e c.a) ∧
      CntRep s.vals_c.val[s0.vals_w.val.length + i] (cntB P A N true c.C c.e c.a)
  plain : (pushesL o.e o.a && decide (2 ≤ j)) = false →
    s.ops_w.val = s0.ops_w.val ∧ s.ops_c.val = s0.ops_c.val ∧ s.abs.val = s0.abs.val ∧
      s.saved.val = s0.saved.val
  pushd : (pushesL o.e o.a && decide (2 ≤ j)) = true →
    ∃ cw cc, s.ops_w.val = s0.ops_w.val ++ [cw] ∧ s.ops_c.val = s0.ops_c.val ++ [cc] ∧
      CntRep cw (kidCnt P A N false o.W o.e o.a 0) ∧ CntRep cc (kidCnt P A N true o.C o.e o.a 0) ∧
      s.saved.val = s0.saved.val ++ s0.abs.val ∧ s.abs.val.length = s0.abs.val.length + 1
  folds : FoldsRep P s.out n
    (stepL P A N reg n M e1 mm X (((kidOccs P A N reg o).take j).flatMap (occO P A N reg)))
  root : s.out.root = s0.out.root

/-- The segment of `o`: from its fresh item to its pop. -/
def SegOK (w : plan.room.Walk) (d : Usize) (o : Occ) : Prop :=
  ∀ (anc : List Expr) (X : FoldsN) (s : WS) (pre : List plan.room.Visit) (V : plan.room.Visit)
    (post : plan.room.Folds → Prop),
    FreshI rp ra P A N reg n E0 anc o X s pre V →
    (∀ t : WS, PopI P A N reg n M e1 mm o X s pre V t → loop (WB rp ra w d) t.tup ⦃ post ⦄) →
    loop (WB rp ra w d) s.tup ⦃ post ⦄

theorem fresh_mid (anc : List Expr) (o : Occ) (X : FoldsN) (s : WS) (pre : List plan.room.Visit)
    (V : plan.room.Visit) (h : FreshI rp ra P A N reg n E0 anc o X s pre V) :
    MidI rp ra P A N reg n M e1 mm E0 anc o X s pre V 0 s := by
  refine ⟨h, by omega, rfl, ⟨V, h.st, rfl, rfl, rfl, rfl, rfl, h.next, ?_, ?_⟩, h.topl, h.stl, rfl,
    by simp, by simp [h.valc], by simp, by rw [← h.valc]; simp, fun i hi => absurd hi (by omega),
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hp => ?_, ?_, rfl⟩
  · rw [h.pushed]; simp
  · intro hp; rw [h.pushed] at hp; cases hp
  · simp at hp
  · simpa [stepL] using h.folds

end Lemma.Link.RoomQ
