module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q5Node
public import Proofs.Plan.OccWalk

/-! `plan::room` (`query_room`), the walk of `count_of`: what its stack stands for. The items of the
stack up to `top` are the expressions from the root down to the one being counted (`LFr`), each
linked to the one below it (`Link`); the counts of the parts done stand in `vals`, the parts of
each item in `ids`, the operands of the enclosing list operators in `ops`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- `is_map`. -/
def isMapE : Expr → Bool
  | .map _ _ => true
  | _ => false

/-- `is_list`. -/
def isListE : Expr → Bool
  | .list _ _ => true
  | _ => false

theorem is_map_spec {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) :
    plan.room.is_map n = ok (isMapE e) := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;> rfl

theorem is_list_spec {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) :
    plan.room.is_list n = ok (isListE e) := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;> rfl

/-- `is_map` of a node. -/
def isMapN : ir.program.Node → Bool
  | .Map _ _ => true
  | _ => false

theorem is_map_node (n : ir.program.Node) : plan.room.is_map n = ok (isMapN n) := by
  cases n <;> rfl

theorem isMapN_eq {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) :
    isMapN n = isMapE e := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;> rfl

theorem counts_body_spec {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) :
    plan.room.counts_body n = ok (bodyE e) := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;> rfl

/-- `counts_body` of a node. -/
def bodyN : ir.program.Node → Bool
  | .Map _ _ | .Product _ _ => true
  | _ => false

theorem counts_body_node (n : ir.program.Node) : plan.room.counts_body n = ok (bodyN n) := by
  cases n <;> rfl

theorem bodyN_eq {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) :
    bodyN n = bodyE e := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;> rfl

/-- A `map` or a `product`. -/
theorem bodyE_cases {e : Expr} (h : bodyE e = true) : ∃ l b, e = .map l b ∨ e = .product l b := by
  cases e <;> simp [bodyE] at h
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr rfl⟩

/-- `count_parts`: the parts that the walk of a count takes of a node, the body of a `map` or a
`product` again in a concrete count. -/
def xnp (c : Bool) (n : ir.program.Node) : List Nat :=
  if c && bodyN n then nodeParts n ++ (nodeParts n).drop 1 else nodeParts n

/-- The parts that the walk of a count takes of an expression. -/
def xparts (c : Bool) (e : Expr) : List Expr :=
  if c && bodyE e then e.parts ++ e.parts.drop 1 else e.parts

/-- The evidence of the part `k`: the body taken again has the evidence of the body. -/
def xidx (e : Expr) (k : Nat) : Nat := if bodyE e && decide (k = 2) then 1 else k

/-- Whether the part `k` is counted concretely: not the body taken again. -/
def xc (c : Bool) (e : Expr) (k : Nat) : Bool := c && !(bodyE e && decide (k = 2))

theorem xparts_rep {nodes : List ir.program.Node} {id : Nat} {e : Expr}
    (he : ExprRep nodes id e) {n : ir.program.Node} (hn : nodes[id]? = some n) (c : Bool) :
    List.Forall₂ (ExprRep nodes) (xnp c n) (xparts c e) := by
  have h := ExprRep.parts_rep he hn
  unfold xnp xparts
  rw [bodyN_eq he hn]
  split
  · exact List.rel_append h (List.forall₂_drop 1 h)
  · exact h

theorem mem_xparts {c : Bool} {e p : Expr} (h : p ∈ xparts c e) : p ∈ e.parts := by
  unfold xparts at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact h
    · exact List.mem_of_mem_drop h
  · exact h

theorem xparts_map {c : Bool} {e : Expr} (h : c = true ∧ bodyE e = true) :
    ∃ l b, (e = .map l b ∨ e = .product l b) ∧ xparts c e = [l, b, b] := by
  obtain ⟨hc, hm⟩ := h
  cases e <;> simp [bodyE] at hm
  · rename_i l b
    exact ⟨l, b, Or.inl rfl, by simp [xparts, hc, bodyE, Expr.parts]⟩
  · rename_i l b
    exact ⟨l, b, Or.inr rfl, by simp [xparts, hc, bodyE, Expr.parts]⟩

theorem xparts_len_28 {c : Bool} {e : Expr} (h : e.parts.length ≤ 2 ^ 28) :
    (xparts c e).length ≤ 2 ^ 28 := by
  by_cases hm : c = true ∧ bodyE e = true
  · obtain ⟨l, b, -, hx⟩ := xparts_map hm
    rw [hx]; simp
  · unfold xparts
    have : (c && bodyE e) = false := by
      cases hc : c <;> cases hme : bodyE e <;> simp_all
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact h

theorem parts_le_xparts (c : Bool) (e : Expr) : e.parts.length ≤ (xparts c e).length := by
  unfold xparts; split <;> simp

theorem xnp_len (c : Bool) (n : ir.program.Node) : (xnp c n).length ≤ (nodeParts n).length + 1 := by
  unfold xnp
  split
  · rename_i h
    cases n <;> simp [bodyN] at h <;> simp [nodeParts]
  · simp

theorem xnp_sub {c : Bool} {n : ir.program.Node} {k : Nat} (h : k ∈ xnp c n) : k ∈ nodeParts n := by
  unfold xnp at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact h
    · exact List.mem_of_mem_drop h
  · exact h

/-- An item of the walk of the Lean: the operands in scope, the expression, its evidence, the node
of the Rust, and whether it is counted concretely. -/
structure LFr where
  ops : List Cnt
  e : Expr
  x : Ann
  n : ir.program.Node
  c : Bool

/-- The environment of an item. -/
def envOf (E0 : Env) (L : LFr) : Env := { E0 with ops := L.ops }

variable (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E0 : Env)

/-- The count that the walk keeps for the part `k` of an item: the count of the part where the
count of the expression reads it, zero otherwise. -/
noncomputable def want (L : LFr) (k : Nat) : Cnt :=
  if needsL L.e k then kidB P A N L.c (envOf E0 L) L.e L.x k else Cnt.zero

/-- The operands in scope of the parts of an item from its next part on: its operand pushed when
it is a `map` or a `product` whose body has been started. -/
noncomputable def opsAfter (f : plan.room.Part) (L : LFr) : List Cnt :=
  if f.pushed then partB P A N L.c (envOf E0 L) L.e L.x 0 :: L.ops else L.ops

/-- An item of the stack of the Rust stands for an item of the Lean. `B` is the number of the
operands the walk starts with. -/
structure FrOk (rp : ir.program.Program) (ra : ir.annotations.Annotations) (B : Nat)
    (f : plan.room.Part) (L : LFr) : Prop where
  node : rp.exprs.nodes.val[f.expr.val]? = some L.n
  expr : ExprRep rp.exprs.nodes.val f.expr.val L.e
  ann : AnnRefRep ra f.ann L.x
  has : P.HasExpr L.e
  count : f.count.val = (xparts L.c L.e).length
  next : f.next.val ≤ f.count.val
  pushed : f.pushed = (bodyE L.e && decide (2 ≤ f.next.val))
  vs : f.vals.val ≤ f.start.val
  opsl : L.ops.length ≤ B + f.start.val
  conc : f.conc = L.c

/-- The item `q` is the part of `p` being counted. -/
def Linked (p q : plan.room.Part × LFr) : Prop :=
  1 ≤ p.1.next.val ∧ needsL p.2.e (p.1.next.val - 1) = true ∧
    (xparts p.2.c p.2.e)[p.1.next.val - 1]? = some q.2.e ∧
    q.2.x = p.2.x.parts.getD (xidx p.2.e (p.1.next.val - 1)) default ∧
    q.2.ops = opsAfter P A N E0 p.1 p.2 ∧
    q.1.start.val = p.1.start.val + p.1.count.val ∧
    q.1.vals.val = p.1.vals.val + (p.1.next.val - 1) ∧
    q.2.c = xc p.2.c p.2.e (p.1.next.val - 1)

/-- What an item below another holds of `ids` and `vals` lies below. -/
def Before (p q : plan.room.Part × LFr) : Prop :=
  p.1.start.val + p.1.count.val ≤ q.1.start.val ∧ p.1.vals.val + (p.1.next.val - 1) ≤ q.1.vals.val

/-- The counts of the first `done` parts of an item. -/
def ValsOk (vals : List plan.room.Cnt) (f : plan.room.Part) (L : LFr) (done : Nat) : Prop :=
  ∀ k < done, ∃ h : f.vals.val + k < vals.length, CntRep vals[f.vals.val + k] (want P A N E0 L k)

/-- The parts of an item. -/
def IdsOk (ids : List Usize) (f : plan.room.Part) (L : LFr) : Prop :=
  ((ids.drop f.start.val).take f.count.val).map (·.val) = xnp L.c L.n

/-! ## The depth of the walk -/

/-- The parts that the walk takes of a node of the table, none where there is no node. -/
def partsAt (nodes : List ir.program.Node) (i : Nat) (c : Bool) : List Nat :=
  match nodes[i]? with
  | some n => xnp c n
  | none => []

/-- What is left of an item: the parts from the next on, each weighed twice, and the item. -/
def frameM (nodes : List ir.program.Node) (f : plan.room.Part) : Nat :=
  1 + (((partsAt nodes f.expr.val f.conc).drop f.next.val).map fun u => 2 * wt u).sum

/-- The parts of an item of the walk are of an expression of the program: no more than `2^28`. -/
theorem hasExpr_parts_28 {P : Program} (hrep : Walkable P) {e : Expr} (h : P.HasExpr e) :
    e.parts.length ≤ 2 ^ 28 := by
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := hrep.2.2.1
  exact hp e h

/-- Expressions of the program, each a part of the one before: no more than `2^28`. -/
theorem chain_length_le {P : Program} (hrep : Walkable P) (L : List Expr)
    (hc : L.IsChain (fun a b => b ∈ a.parts)) (hH : ∀ e ∈ L, P.HasExpr e) : L.length ≤ 2 ^ 28 := by
  obtain ⟨-, -, -, -, -, -, -, -, es, hes, -, hes28⟩ := hrep.2.2.1
  have : Trans (fun a b : Expr => SizeOf.sizeOf b < SizeOf.sizeOf a)
      (fun a b : Expr => SizeOf.sizeOf b < SizeOf.sizeOf a)
      (fun a b : Expr => SizeOf.sizeOf b < SizeOf.sizeOf a) := ⟨fun h1 h2 => lt_trans h2 h1⟩
  have hc' : L.IsChain (fun a b : Expr => SizeOf.sizeOf b < SizeOf.sizeOf a) :=
    hc.imp fun a b h => Expr.sizeOf_lt_of_mem_parts h
  have hp := hc'.pairwise
  have hnd : L.Nodup := hp.imp fun h heq => by subst heq; omega
  have hsub : L ⊆ es := fun e he => hes e (hH e he)
  have := (hnd.subperm hsub).length_le
  omega

theorem pathSlots_bound {P : Program} (h : Platform64 ∨ NarrowWalk P) (xs : List Expr)
    (hc : xs.IsChain (fun a b => b ∈ a.parts)) (hh : ∀ e ∈ xs, P.HasExpr e)
    (hl : xs.length ≤ 2 ^ 28) (hp : ∀ e ∈ xs, e.parts.length ≤ 2 ^ 28) :
    4 * pathSlots xs ≤ Usize.max := by
  rcases h with hw | hn
  · have hs : pathSlots xs ≤ xs.length * 2 ^ 28 := by
      clear hc hh hl
      induction xs with
      | nil => simp [pathSlots]
      | cons e es ih =>
        have ht := ih (fun p h => hp p (by simp [h]))
        have hh := hp e (by simp)
        change e.parts.length + pathSlots es ≤ (es.length + 1) * _
        rw [Nat.add_mul]
        omega
    rw [pl2_usize_max_64 hw]
    omega
  · have := hn.path xs hc hh
    unfold largest at this
    have : 4294967295 ≤ Usize.max := by scalar_tac
    omega

/-! ## The invariant of the walk -/

/-- The first item of the walk is the expression counted, with its evidence and the operands the
walk starts with, and nothing before it in `ids` and `vals`. -/
def HeadOk (Z : List (plan.room.Part × LFr)) (e0 : Expr) (x0 : Ann) (c0 : Bool) : Prop :=
  ∃ h ∈ Z.head?, h.1.start.val = 0 ∧ h.1.vals.val = 0 ∧ h.2.e = e0 ∧ h.2.x = x0 ∧ h.2.ops = E0.ops ∧
    h.2.c = c0

/-- The state of the walk of `count_of`: done with the count of the expression in `res`, or the
items `pre` below the item `ft` being counted. -/
def CInv (rp : ir.program.Program) (ra : ir.annotations.Annotations) (B : Nat) (e0 : Expr)
    (x0 : Ann) (ops : alloc.vec.Vec plan.room.Cnt) (ids : alloc.vec.Vec Usize)
    (vals : alloc.vec.Vec plan.room.Cnt) (stack : alloc.vec.Vec plan.room.Part) (top : Usize)
    (res : plan.room.Cnt) : Prop :=
  (top.val = 0 ∧ CntRep res (cntB P A N conc E0 e0 x0)) ∨
  (0 < top.val ∧ ∃ (pre : List (plan.room.Part × LFr)) (ft : plan.room.Part) (Lt : LFr),
    stack.val.take top.val = pre.map (·.1) ++ [ft] ∧
    (∀ p ∈ pre ++ [(ft, Lt)], FrOk P rp ra B p.1 p.2 ∧ IdsOk ids.val p.1 p.2) ∧
    (∀ p ∈ pre, ValsOk P A N E0 vals.val p.1 p.2 (p.1.next.val - 1)) ∧
    ValsOk P A N E0 vals.val ft Lt ft.next.val ∧
    (pre ++ [(ft, Lt)]).IsChain (Linked P A N E0) ∧ (pre ++ [(ft, Lt)]).Pairwise Before ∧
    HeadOk E0 (pre ++ [(ft, Lt)]) e0 x0 conc ∧
    ids.val.length = ft.start.val + ft.count.val ∧ vals.val.length = ft.vals.val + ft.next.val ∧
    OpsRep ops.val (opsAfter P A N E0 ft Lt) ∧ top.val ≤ stack.val.length ∧
    stack.val.length ≤ 2 ^ 28)

/-! ## Facts of the items -/

theorem linked_parts {p q : plan.room.Part × LFr} (h : Linked P A N E0 p q) :
    q.2.e ∈ p.2.e.parts := mem_xparts (List.mem_of_getElem? h.2.2.1)

/-- Items linked one to the next: at most `2^28`. -/
theorem items_length_le {rp : ir.program.Program} {ra : ir.annotations.Annotations} {B : Nat}
    (hrep : Walkable P) (Z : List (plan.room.Part × LFr))
    (hc : Z.IsChain (Linked P A N E0)) (hf : ∀ p ∈ Z, FrOk P rp ra B p.1 p.2) :
    Z.length ≤ 2 ^ 28 := by
  have hc' : (Z.map (·.2.e)).IsChain (fun a b => b ∈ a.parts) :=
    List.isChain_map_of_isChain _ (fun p q h => linked_parts P A N E0 h) hc
  have := chain_length_le hrep _ hc' (by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (hf p hp).has)
  simpa using this

/-- Each slot before the last item is a part of an ancestor. The concrete
count walk can visit a body twice. -/
theorem items_start_le {rp : ir.program.Program} {ra : ir.annotations.Annotations} {B : Nat} :
    ∀ (Z : List (plan.room.Part × LFr)) (z : plan.room.Part × LFr),
      (Z ++ [z]).IsChain (Linked P A N E0) → (∀ p ∈ Z ++ [z], FrOk P rp ra B p.1 p.2) →
      ∀ h ∈ (Z ++ [z]).head?,
        z.1.start.val ≤ h.1.start.val + 2 * pathSlots (Z.map (·.2.e)) := by
  intro Z
  induction Z with
  | nil => intro z _ _ h hh; simp at hh; subst hh; simp [pathSlots]
  | cons a Z ih =>
    intro z hc hf h hh
    simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hh
    subst hh
    have hcnt := (hf a (by simp)).count
    have hparts : a.1.count.val ≤ 2 * a.2.e.parts.length := by
      rw [hcnt]
      unfold xparts
      split
      · simp only [List.length_append, List.length_drop]; omega
      · omega
    change z.1.start.val ≤ a.1.start.val + 2 * (a.2.e.parts.length + pathSlots (Z.map (·.2.e)))
    cases Z with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.isChain_cons_cons] at hc
      have := hc.1.2.2.2.2.2.1
      omega
    | cons b Z =>
      have hc' : (b :: Z ++ [z]).IsChain (Linked P A N E0) := by
        simp only [List.cons_append] at hc ⊢; exact hc.tail
      have hl : Linked P A N E0 a b := by
        simp only [List.cons_append, List.isChain_cons_cons] at hc; exact hc.1
      have := ih z hc' (fun p hp => hf p (by simp only [List.cons_append, List.mem_cons] at hp ⊢; tauto))
        b (by simp)
      have h3 := hl.2.2.2.2.2.1
      omega

/-- The operands in scope after an item: at most one more than before it. -/
theorem opsAfter_length (f : plan.room.Part) (L : LFr) :
    (opsAfter P A N E0 f L).length ≤ L.ops.length + 1 := by
  unfold opsAfter; split <;> simp

theorem envOf_head (L : LFr) (h : L.ops = E0.ops) : envOf E0 L = E0 := by
  unfold envOf; rw [h]

theorem kidB_eq_partB (E : Env) (e : Expr) (a : Ann) (i : Nat)
    (h : ¬ (bodyE e = true ∧ (i = 1 ∨ i = 2))) : kidB P A N conc E e a i = partB P A N conc E e a i := by
  cases e <;> simp only [kidB]
  case map l b =>
    simp only [bodyE, true_and] at h
    have h1 : i ≠ 1 := fun h' => h (Or.inl h')
    have h2 : i ≠ 2 := fun h' => h (Or.inr h')
    simp [h1, h2]
  case product l b =>
    simp only [bodyE, true_and] at h
    have h1 : i ≠ 1 := fun h' => h (Or.inl h')
    have h2 : i ≠ 2 := fun h' => h (Or.inr h')
    simp [h1, h2]

/-- What the count of an item reads of the part being counted is the count of the item above. -/
theorem linked_value (p q : plan.room.Part × LFr) (h : Linked P A N E0 p q)
    (hp : p.1.pushed = (bodyE p.2.e && decide (2 ≤ p.1.next.val))) :
    kidB P A N p.2.c (envOf E0 p.2) p.2.e p.2.x (p.1.next.val - 1) =
      cntB P A N q.2.c (envOf E0 q.2) q.2.e q.2.x := by
  obtain ⟨h1, -, hpart, hx, hops, -, -, hc⟩ := h
  obtain ⟨fp, Lp⟩ := p
  obtain ⟨fq, Lq⟩ := q
  simp only at h1 hpart hx hops hc hp ⊢
  cases hm : bodyE Lp.e
  · have hxp : xparts Lp.c Lp.e = Lp.e.parts := by simp [xparts, hm]
    have hpu : fp.pushed = false := by rw [hp, hm]; rfl
    rw [kidB_eq_partB P A N _ _ _ _ _ (by simp [hm])]
    unfold opsAfter at hops
    simp only [hpu, Bool.false_eq_true, ↓reduceIte] at hops
    rw [hxp] at hpart
    have hc' : Lq.c = Lp.c := by rw [hc]; simp [xc, hm]
    have hx' : Lq.x = Lp.x.parts.getD (fp.next.val - 1) default := by rw [hx]; simp [xidx, hm]
    unfold partB
    rw [hpart, hx', hc']
    unfold envOf; rw [hops]
  · obtain ⟨l, b, he | he⟩ := bodyE_cases hm <;>
    (have hlen : (xparts Lp.c Lp.e).length ≤ 3 := by
       rw [he]; unfold xparts; split <;> simp [Expr.parts]
     have hlt := (List.getElem?_eq_some_iff.mp hpart).1
     unfold opsAfter at hops
     have hk : fp.next.val - 1 = 0 ∨ fp.next.val - 1 = 1 ∨ fp.next.val - 1 = 2 := by omega
     rcases hk with hk | hk | hk
     · have hpu : fp.pushed = false := by rw [hp, hm]; simp; omega
       simp only [hpu, Bool.false_eq_true, ↓reduceIte] at hops
       rw [hk] at hpart hx hc ⊢
       have hq : Lq.e = l := by
         rw [he] at hpart; unfold xparts at hpart
         split at hpart <;> simp [Expr.parts] at hpart <;> exact hpart.symm
       have hc' : Lq.c = Lp.c := by rw [hc]; simp [xc]
       have hx' : Lq.x = Lp.x.parts.getD 0 default := by rw [hx]; simp [xidx]
       rw [he]
       simp only [kidB, partB, Expr.parts, show (0 : Nat) ≠ 1 by decide,
         show (0 : Nat) ≠ 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
       rw [hq, hx', hc']
       unfold envOf; rw [hops]
     · have hpu : fp.pushed = true := by rw [hp, hm]; simp; omega
       simp only [hpu, ↓reduceIte] at hops
       rw [hk] at hpart hx hc ⊢
       have hq : Lq.e = b := by
         rw [he] at hpart; unfold xparts at hpart
         split at hpart <;> simp [Expr.parts] at hpart <;> exact hpart.symm
       have hc' : Lq.c = Lp.c := by rw [hc]; simp [xc]
       have hx' : Lq.x = Lp.x.parts.getD 1 default := by rw [hx]; simp [xidx]
       rw [he]
       simp only [kidB, ↓reduceIte]
       rw [hq, hx', hc']
       congr 1
       unfold envOf Env.push
       rw [hops, he]
       rfl
     · have hpu : fp.pushed = true := by rw [hp, hm]; simp; omega
       simp only [hpu, ↓reduceIte] at hops
       rw [hk] at hpart hx hc ⊢
       have hcp : Lp.c = true := by
         by_contra hcn
         have : xparts Lp.c Lp.e = Lp.e.parts := by simp [xparts, hcn]
         rw [this, he] at hlt; simp [Expr.parts] at hlt; omega
       have hq : Lq.e = b := by
         rw [he, hcp] at hpart
         simp [xparts, bodyE, Expr.parts] at hpart; exact hpart.symm
       have hc' : Lq.c = false := by rw [hc, he]; simp [xc, bodyE]
       have hx' : Lq.x = Lp.x.parts.getD 1 default := by rw [hx, he]; simp [xidx, bodyE]
       rw [he]
       simp only [kidB, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
       rw [hq, hx', hc']
       congr 1
       unfold envOf Env.push
       rw [hops, he]
       rfl)

/-! ## The measure of the walk -/

theorem frameM_pos (nodes : List ir.program.Node) (f : plan.room.Part) : 1 ≤ frameM nodes f := by
  unfold frameM; omega

/-- Taking the part `i` of an item: its measure less twice the weight of the part. -/
theorem frameM_next (nodes : List ir.program.Node) (f f' : plan.room.Part) (c : Nat)
    (he : f'.expr = f.expr) (hcn : f'.conc = f.conc) (hn : f'.next.val = f.next.val + 1)
    (hc : (partsAt nodes f.expr.val f.conc)[f.next.val]? = some c) :
    frameM nodes f = frameM nodes f' + 2 * wt c := by
  unfold frameM
  have hlt := (List.getElem?_eq_some_iff.mp hc).1
  rw [he, hcn, hn, List.drop_eq_getElem_cons hlt]
  have : (partsAt nodes f.expr.val f.conc)[f.next.val] = c := (List.getElem?_eq_some_iff.mp hc).2
  rw [this]
  simp only [List.map_cons, List.sum_cons]
  omega

/-- A new item for the part `c`: less than twice its weight. -/
theorem frameM_new (nodes : List ir.program.Node) (hwf : WfExprs nodes) (g : plan.room.Part)
    (c : Nat) (nc : ir.program.Node) (hg : g.expr.val = c) (hg0 : g.next.val = 0)
    (hnc : nodes[c]? = some nc) (hl : (xnp g.conc nc).length ≤ Usize.max) :
    frameM nodes g < 2 * wt c := by
  unfold frameM partsAt
  rw [hg, hg0, hnc]
  simp only [List.drop_zero]
  have h := wt_sum_lt c (xnp g.conc nc) (fun k hk => hwf.1 c nc hnc k (xnp_sub hk)) hl
  have : ((xnp g.conc nc).map fun u => 2 * wt u).sum = 2 * ((xnp g.conc nc).map wt).sum := by
    rw [← List.sum_map_mul_left]
  omega

/-! ## What changes and what stays -/

theorem idsOk_append (ids more : List Usize) (f : plan.room.Part) (L : LFr) (h : IdsOk ids f L)
    (hl : f.start.val + f.count.val ≤ ids.length) : IdsOk (ids ++ more) f L := by
  unfold IdsOk at h ⊢
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact h

theorem idsOk_take (ids : List Usize) (m : Nat) (f : plan.room.Part) (L : LFr) (h : IdsOk ids f L)
    (hl : f.start.val + f.count.val ≤ m) : IdsOk (ids.take m) f L := by
  unfold IdsOk at h ⊢
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact h

theorem valsOk_append (vals more : List plan.room.Cnt) (f : plan.room.Part) (L : LFr) (d : Nat)
    (h : ValsOk P A N E0 vals f L d) : ValsOk P A N E0 (vals ++ more) f L d := by
  intro k hk
  obtain ⟨h1, h2⟩ := h k hk
  exact ⟨by simp; omega, by rw [List.getElem_append_left h1]; exact h2⟩

theorem valsOk_take (vals : List plan.room.Cnt) (m : Nat) (f : plan.room.Part) (L : LFr) (d : Nat)
    (h : ValsOk P A N E0 vals f L d) (hm : f.vals.val + d ≤ m) :
    ValsOk P A N E0 (vals.take m) f L d := by
  intro k hk
  obtain ⟨h1, h2⟩ := h k hk
  exact ⟨by simp; omega, by rw [List.getElem_take]; exact h2⟩

theorem valsOk_congr (vals : List plan.room.Cnt) (f f' : plan.room.Part) (L : LFr) (d d' : Nat)
    (h : ValsOk P A N E0 vals f L d) (hv : f'.vals = f.vals) (hd : d' ≤ d) :
    ValsOk P A N E0 vals f' L d' := by
  intro k hk
  rw [hv]
  exact h k (by omega)

/-- The last item replaced by one with the same place in `ids` and `vals` and the same item of the
Lean. -/
theorem chain_last (pre : List (plan.room.Part × LFr)) (x y : plan.room.Part × LFr)
    (h : (pre ++ [x]).IsChain (Linked P A N E0)) (hs : y.1.start = x.1.start)
    (hv : y.1.vals = x.1.vals) (hL : y.2 = x.2) : (pre ++ [y]).IsChain (Linked P A N E0) := by
  rw [List.isChain_append] at h ⊢
  refine ⟨h.1, List.isChain_singleton _, ?_⟩
  intro a ha b hb
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst hb
  have := h.2.2 a ha x (by simp)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := this
  exact ⟨h1, h2, hL ▸ h3, hL ▸ h4, hL ▸ h5, hs ▸ h6, hv ▸ h7, hL ▸ h8⟩

theorem pairwise_last (pre : List (plan.room.Part × LFr)) (x y : plan.room.Part × LFr)
    (h : (pre ++ [x]).Pairwise Before) (hs : y.1.start = x.1.start) (hv : y.1.vals = x.1.vals) :
    (pre ++ [y]).Pairwise Before := by
  rw [List.pairwise_append] at h ⊢
  refine ⟨h.1, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  have := h.2.2 a ha x (by simp)
  exact ⟨hs ▸ this.1, hv ▸ this.2⟩

theorem headOk_last (pre : List (plan.room.Part × LFr)) (x y : plan.room.Part × LFr) (e0 : Expr)
    (x0 : Ann) {c0 : Bool} (h : HeadOk E0 (pre ++ [x]) e0 x0 c0) (hs : y.1.start = x.1.start)
    (hv : y.1.vals = x.1.vals) (hL : y.2 = x.2) : HeadOk E0 (pre ++ [y]) e0 x0 c0 := by
  cases pre with
  | nil =>
    obtain ⟨h0, hh, h1, h2, h3, h4, h5, h6⟩ := h
    simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hh
    subst hh
    exact ⟨y, by simp, hs ▸ h1, hv ▸ h2, hL ▸ h3, hL ▸ h4, hL ▸ h5, hL ▸ h6⟩
  | cons a pre => simpa [HeadOk] using h

theorem headOk_append (Z more : List (plan.room.Part × LFr)) (e0 : Expr) (x0 : Ann) {c0 : Bool}
    (h : HeadOk E0 Z e0 x0 c0) : HeadOk E0 (Z ++ more) e0 x0 c0 := by
  obtain ⟨hd, hh, rest⟩ := h
  cases Z with
  | nil => simp at hh
  | cons a Z => exact ⟨hd, by simpa using hh, rest⟩

/-! ## The stack -/

theorem stack_top {α : Type} (st : List α) (pre : List α) (ft : α) (k : Nat)
    (h : st.take (k + 1) = pre ++ [ft]) (hk : k < st.length) :
    st[k]? = some ft ∧ st.take k = pre ∧ pre.length = k ∧ k < st.length := by
  have hl := congrArg List.length h
  simp only [List.length_take, List.length_append, List.length_singleton] at hl
  have hpl : pre.length = k := by omega
  have ht : st.take (k + 1) = st.take k ++ [st[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
  rw [ht] at h
  have := List.append_inj h (by simp; omega)
  refine ⟨?_, this.1, hpl, hk⟩
  rw [List.getElem?_eq_getElem hk]
  simpa using this.2

theorem stack_set_take {α : Type} (st : List α) (pre : List α) (ft x : α) (k : Nat)
    (h : st.take (k + 1) = pre ++ [ft]) (hk : k < st.length) :
    (st.set k x).take (k + 1) = pre ++ [x] := by
  obtain ⟨-, h2, -, -⟩ := stack_top st pre ft k h hk
  rw [take_set_succ st k x hk, h2]

end Lemma.Link.RoomQ
