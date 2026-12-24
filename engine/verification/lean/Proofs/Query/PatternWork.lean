module
public import Proofs.Query.PathRounds

@[expose] public section

namespace Lemma.Ir.PatternWitness

/-- A missing rule cannot fire. An empty prerequisite list fires immediately.
Repeated operands keep distinct edges in the reverse index. -/
def Facts.requires (f : Facts) (P : Program) (g : Place) (b : Bool)
    (has : Place → Bool) (π : Place) : Option (List Place) :=
  if !has π || f.blocked g b π then some [] else
    match π.expr with
    | .prim _ args => some (args.map fun a => ⟨π.frame,a⟩)
    | .name l =>
      (P.definitions[π.frame.instance.definition]?.bind (·.member l)).map
        fun m => [⟨π.frame.instance.frame l,m.expr⟩]
    | .choose d [(test,body)] _ =>
      let guard : Place := ⟨π.frame,test⟩
      if has guard then none else
        if f.aligned g guard then some [⟨π.frame,if b then body else d⟩]
        else some [⟨π.frame,body⟩,⟨π.frame,d⟩]
    | _ => none

namespace Work

variable [DecidableEq Place]

def pending (done : List Place) : Option (List Place) → Nat
  | none => 1
  | some children => children.countP fun x => decide (x ∉ done)

theorem ready (f : Facts) (P : Program) (g : Place) (b : Bool)
    (has : Place → Bool) (π : Place) (done : List Place) :
    pending done (f.requires P g b has π) = 0 ↔ f.step P g b has done π = true := by
  have zero : ∀ xs : List Place, pending done (some xs) = 0 ↔ ∀ x ∈ xs, x ∈ done := by
    intro xs
    induction xs with
    | nil => simp [pending]
    | cons x xs ih =>
      unfold pending at *
      by_cases h : x ∈ done <;> simp [h]
  rcases π with ⟨Φ,e⟩
  unfold Facts.requires Facts.step
  dsimp only
  split
  · rename_i h
    simp [h,pending]
  · rename_i h
    rw [Bool.or_eq_true, or_iff_right h]
    split
    · simp [zero]
    · rename_i l
      cases hm : P.definitions[Φ.instance.definition]?.bind (·.member l) <;> simp [hm,zero]; simp [pending]
    · rename_i d test body ty
      cases ht : has ⟨Φ,test⟩ <;> cases ha : f.aligned g ⟨Φ,test⟩ <;> cases b <;>
        simp [ht,ha,zero] <;> simp [pending]
    · simp [pending]

def edges (r : Option (List Place)) := r.getD []

theorem release {x : Place} {done : List Place} (fresh : x ∉ done)
    (r : Option (List Place)) :
    pending done r = pending (x :: done) r + (edges r).count x := by
  cases r with
  | none => simp [pending,edges]
  | some children =>
    simp only [pending,edges,Option.getD_some]
    induction children with
    | nil => simp
    | cons a xs ih =>
      by_cases h : a = x
      · subst a
        rw [List.countP_cons,List.countP_cons,ih]
        simp [fresh]
        omega
      · rw [List.countP_cons,List.countP_cons,ih,List.count_cons]
        simp [h]
        omega

/-- Each row of the index has one notification per occurrence, even
when several arguments refer to the same place. -/
def Indexed (needs : Place → Option (List Place)) (users : Place → List Place)
    (places : List Place) : Prop :=
  ∀ x y, (users x).count y = if y ∈ places then (edges (needs y)).count x else 0

structure Queue where
  left : Place → Nat
  waiting : List Place

def Queue.notify (q : Queue) (y : Place) : Queue :=
  ⟨Function.update q.left y (q.left y - 1),
    if q.left y = 1 then y :: q.waiting else q.waiting⟩

theorem count_after (xs : List Place) (q : Queue) (y : Place) :
    (xs.foldl Queue.notify q).left y = q.left y - xs.count y := by
  induction xs generalizing q with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.count_cons]
    by_cases h : a = y
    · subst a
      simp [Queue.notify]
      omega
    · simp [Queue.notify,h,Ne.symm h]

theorem waiting_after (xs : List Place) (q : Queue) (y : Place) :
    (xs.foldl Queue.notify q).waiting.count y = q.waiting.count y +
      if 0 < q.left y ∧ q.left y ≤ xs.count y then 1 else 0 := by
  induction xs generalizing q with
  | nil => simp; omega
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.count_cons]
    by_cases h : a = y
    · subst a
      simp only [Queue.notify,Function.update_self,beq_self_eq_true,↓reduceIte]
      by_cases hy : q.left y = 1 <;> simp [hy]; split_ifs <;> omega
    · simp only [Queue.notify,Function.update_of_ne (Ne.symm h)]
      split <;> simp [h]

variable {needs : Place → Option (List Place)} {users : Place → List Place}
  {places done : List Place} {left : Place → Nat} {x : Place} {xs : List Place}

structure Valid (needs : Place → Option (List Place)) (slack : Place → Nat) (places done : List Place)
    (q : Queue) : Prop where
  counts : ∀ y, q.left y = if y ∈ places then pending done (needs y) - slack y else 1
  issued : ∀ y, q.waiting.count y + done.count y = if q.left y = 0 then 1 else 0

def start (needs : Place → Option (List Place)) (slack : Place → Nat) (places : List Place) : Queue :=
  ⟨fun y => if y ∈ places then pending [] (needs y) - slack y else 1,
   places.filter fun y => decide (pending [] (needs y) - slack y = 0)⟩

variable {slack : Place → Nat}

theorem initial (nd : places.Nodup) : Valid needs slack places [] (start needs slack places) := by
  refine ⟨fun _ => rfl,fun y => ?_⟩
  have one := List.nodup_iff_count_le_one.mp
    (nd.filter (fun y => decide (pending [] (needs y) - slack y = 0))) y
  have pos := List.count_pos_iff (a := y)
    (l := places.filter (fun y => decide (pending [] (needs y) - slack y = 0)))
  simp only [List.mem_filter,decide_eq_true_eq] at pos
  simp only [start,List.count_nil,Nat.add_zero]
  by_cases h : y ∈ places ∧ pending [] (needs y) - slack y = 0
  · have lower := pos.mpr h
    simp only [ite_eq_left h.1,h.2,↓reduceIte]
    exact Nat.le_antisymm one lower
  · have nz := mt pos.mp h
    have eq := Nat.eq_zero_of_not_pos nz
    rw [eq]
    split_ifs <;> first | rfl | contradiction | exact (h (by constructor <;> assumption)).elim

theorem Valid.next (v : Valid needs slack places done ⟨left,x :: xs⟩) :
    x ∈ places ∧ x ∉ done ∧ pending done (needs x) - slack x = 0 := by
  have issue := v.issued x
  have count := v.counts x
  simp only [List.count_cons_self] at issue
  dsimp only at count
  by_cases hx : x ∈ places
  · rw [ite_eq_left hx] at count
    refine ⟨hx,fun h => ?_,?_⟩
    · have := List.count_pos_iff.mpr h
      split at issue <;> omega
    · split at issue <;> omega
  · rw [ite_eq_right hx] at count
    split at issue <;> omega

theorem Valid.advance (v : Valid needs slack places done ⟨left,x :: xs⟩)
    (index : Indexed needs users places) :
    Valid needs slack places (x :: done) ((users x).foldl Queue.notify ⟨left,xs⟩) := by
  constructor
  · intro y
    rw [count_after,index]
    dsimp only
    have count := v.counts y
    dsimp only at count
    rw [count]
    by_cases h : y ∈ places
    · simp only [ite_eq_left h,release v.next.2.1 (needs y)]
      omega
    · simp [h]
  · intro y
    rw [count_after,waiting_after]
    have h := v.issued y
    simp only [List.count_cons] at h ⊢
    split_ifs at * <;> omega

end Work
end Lemma.Ir.PatternWitness
