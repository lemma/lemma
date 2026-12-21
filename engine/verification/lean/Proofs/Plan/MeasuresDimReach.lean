module
public import Proofs.Plan.MeasuresDimLoops

/-! `reachable_measures`: the measures a measure is declared from, directly or through
others, and itself: closed under the factors that are measures of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- The factor `j` of the measure `x`, if it is a measure of the program, is in `l`. -/
def Covered (P : Program) (l : List Usize) (x j : Nat) : Prop :=
  ∀ fs y, P.measures[x]? = some (.derived fs) → fs[j]? = some y → y.1 < P.measures.length →
    ∃ z ∈ l, z.val = y.1

theorem Covered.mono {P : Program} {l l' : List Usize} {x j : Nat} (h : Covered P l x j)
    (hl : l ⊆ l') : Covered P l' x j := by
  intro fs y h1 h2 h3
  obtain ⟨z, hz, hzy⟩ := h fs y h1 h2 h3
  exact ⟨z, hl hz, hzy⟩

/-- The list is of distinct measures of the program. -/
def Nd (n : Nat) (l : List Usize) : Prop := (l.map (·.val)).Nodup ∧ ∀ x ∈ l, x.val < n

/-- The measures `l` and the factors of each that are measures of the program. -/
def Closed (P : Program) (l : List Usize) : Prop :=
  ∀ x ∈ l, ∀ j < fcount P x.val, Covered P l x.val j

theorem mo_tg_last {r : Nat → Nat → Prop} {a c : Nat} (h : Relation.TransGen r a c) :
    ∃ b, Relation.ReflTransGen r a b ∧ r b c := by
  induction h with
  | single hr => exact ⟨a, Relation.ReflTransGen.refl, hr⟩
  | tail hab hbc _ => exact ⟨_, hab.to_reflTransGen, hbc⟩

/-- A closed work list contains every declared measure reachable from its
root. An undeclared factor cannot be an intermediate vertex. -/
theorem Closed.reaches {P : Program} {ids : List Usize} (closed : Closed P ids)
    {root : Usize} (start : root ∈ ids) {b : Nat}
    (path : Relation.ReflTransGen P.MadeOf root.val b) (valid : b < P.measures.length) :
    ∃ x ∈ ids, x.val = b := by
  induction path with
  | refl => exact ⟨root,start,rfl⟩
  | @tail b c _ edge ih =>
    obtain ⟨fs,decl,t,mem,eq⟩ := edge
    obtain ⟨x,hx,rfl⟩ := ih (List.getElem?_eq_some_iff.mp decl).1
    obtain ⟨j,hj,hjt⟩ := List.getElem_of_mem mem
    rw [← eq] at valid ⊢
    exact closed x hx j (by simpa [fcount,decl] using hj) fs t decl
      (by rw [List.getElem?_eq_getElem hj,hjt]) valid

/-- A cycle through the root exists exactly when some reached declaration
contains a direct factor naming that root. Other cycles do not count. -/
theorem Closed.cycle {P : Program} {ids : List Usize} (closed : Closed P ids)
    {root : Usize} (start : root ∈ ids)
    (reachable : ∀ x ∈ ids, Relation.ReflTransGen P.MadeOf root.val x.val) :
    Relation.TransGen P.MadeOf root.val root.val ↔ ∃ x ∈ ids, P.MadeOf x.val root.val := by
  constructor
  · intro cycle
    obtain ⟨b,path,edge⟩ := mo_tg_last cycle
    obtain ⟨x,hx,rfl⟩ := closed.reaches start path (List.getElem?_eq_some_iff.mp edge.choose_spec.1).1
    exact ⟨x,hx,edge⟩
  · rintro ⟨x,hx,edge⟩
    exact Relation.TransGen.tail' (reachable x hx) edge

/-- Validation can stop on the first edge back to the root. Reporting and
dimension calculation require the whole reachable set even on a cycle. -/
structure MeasureWalk (P : Program) (root : Usize) (complete : Bool)
    (ids : List Usize) (cycle : Bool) : Prop where
  start : root ∈ ids
  distinct : Nd P.measures.length ids
  reachable : ∀ x ∈ ids, Relation.ReflTransGen P.MadeOf root.val x.val
  closed : (complete = true ∨ cycle = false) → Closed P ids
  returns : cycle = true ↔ Relation.TransGen P.MadeOf root.val root.val

/-- For each inspected factor, its declaration is queued if valid and an
edge to the root has been recorded even if that root was already queued. -/
def Inspected (P : Program) (root : Usize) (ids : List Usize) (cycle : Bool)
    (x : Usize) (k : Nat) : Prop :=
  ∀ fs y, P.measures[x.val]? = some (.derived fs) → fs[k]? = some y →
    (y.1 < P.measures.length → ∃ z ∈ ids, z.val = y.1) ∧ (y.1 = root.val → cycle = true)

structure WalkPrefix (P : Program) (root : Usize) (ids : List Usize) (cycle : Bool)
    (i j : Nat) : Prop where
  start : root ∈ ids
  distinct : Nd P.measures.length ids
  reachable : ∀ x ∈ ids, Relation.ReflTransGen P.MadeOf root.val x.val
  sound : cycle = true → Relation.TransGen P.MadeOf root.val root.val
  index : i ≤ ids.length
  past : ∀ x ∈ ids.take i, ∀ k < fcount P x.val, Inspected P root ids cycle x k
  current : ∀ x, ids[i]? = some x → ∀ k < j, Inspected P root ids cycle x k

namespace WalkPrefix

variable {P : Program} {root x f : Usize} {ids next : List Usize} {cycle flag : Bool} {i j : Nat}

theorem finish (h : WalkPrefix P root ids cycle i j) {complete : Bool}
    (last : (complete = true ∨ cycle = false) → ids.length ≤ i) :
    MeasureWalk P root complete ids cycle := by
  have scanned : (complete = true ∨ cycle = false) →
      ∀ a ∈ ids, ∀ k < fcount P a.val, Inspected P root ids cycle a k := by
    intro full
    simpa [List.take_of_length_le (last full)] using h.past
  have closed : (complete = true ∨ cycle = false) → Closed P ids := by
    intro full a ha k hk fs y decl mem
    exact (scanned full a ha k hk fs y decl mem).1
  refine ⟨h.start,h.distinct,h.reachable,closed,h.sound,?_⟩
  intro path
  by_cases done : cycle = false
  · obtain ⟨a,ha,fs,decl,t,mem,eq⟩ :=
      ((closed (.inr done)).cycle h.start h.reachable).mp path
    obtain ⟨k,hk,hkt⟩ := List.getElem_of_mem mem
    exact (scanned (.inr done) a ha k (by simpa [fcount,decl] using hk)
      fs t decl (by rw [List.getElem?_eq_getElem hk,hkt])).2 eq
  · exact Bool.eq_true_of_not_eq_false done

theorem advance (h : WalkPrefix P root ids cycle i j) (atIndex : ids[i]? = some x)
    (endRow : fcount P x.val ≤ j) :
    WalkPrefix P root ids cycle (i+1) 0 := by
  refine ⟨h.start,h.distinct,h.reachable,h.sound,(List.getElem?_eq_some_iff.mp atIndex).1,?_,?_⟩
  · intro a ha k hk
    rw [List.take_add_one,atIndex] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.past a ha k hk
    · simp at ha
      subst a
      exact h.current x atIndex k (by omega)
  · intro a _ k hk; omega

theorem factor (h : WalkPrefix P root ids cycle i j) (atIndex : ids[i]? = some x)
    {fs : List (Nat × Int)} {t : Nat × Int} (decl : P.measures[x.val]? = some (.derived fs))
    (factorAt : fs[j]? = some t) (eq : f.val = t.1)
    (added : next = ids ∨ next = ids ++ [f] ∧ f ∉ ids ∧ f.val < P.measures.length)
    (has : f.val < P.measures.length → f ∈ next)
    (marked : flag = true ↔ cycle = true ∨ f = root) :
    WalkPrefix P root next flag i (j+1) := by
  have edge : P.MadeOf x.val f.val := ⟨fs,decl,t,List.mem_of_getElem? factorAt,eq.symm⟩
  have path := h.reachable x (List.mem_of_getElem? atIndex)
  have pre : ids <+: next := by
    rcases added with rfl | ⟨rfl,_⟩
    · exact List.prefix_refl _
    · exact List.prefix_append _ _
  have prev : ∀ a k, Inspected P root ids cycle a k → Inspected P root next flag a k := by
    intro a k hold g u d m
    obtain ⟨valid,back⟩ := hold g u d m
    refine ⟨?_,fun same => marked.mpr (.inl (back same))⟩
    intro lt
    obtain ⟨b,hb,hv⟩ := valid lt
    exact ⟨b,pre.subset hb,hv⟩
  refine ⟨pre.subset h.start,?_,?_,?_,h.index.trans pre.length_le,?_,?_⟩
  · rcases added with rfl | ⟨rfl,unused,valid⟩
    · exact h.distinct
    constructor
    · rw [List.map_append,List.map_singleton]
      refine List.Nodup.append h.distinct.1 (List.nodup_singleton _) ?_
      intro n hn hf
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
      have same : a = f := UScalar.eq_of_val_eq (List.mem_singleton.mp hf)
      exact unused (same ▸ ha)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h.distinct.2 a ha
      · exact List.mem_singleton.mp ha ▸ valid
  · intro a ha
    rcases added with rfl | ⟨rfl,_⟩
    · exact h.reachable a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.reachable a ha
    · rw [List.mem_singleton.mp ha]
      exact path.tail edge
  · intro seen
    rcases marked.mp seen with yes | rfl
    · exact h.sound yes
    · exact Relation.TransGen.tail' path edge
  · intro a ha k hk
    obtain ⟨tail,ht⟩ := pre
    rw [←ht,List.take_append_of_le_length h.index] at ha
    exact prev a k (h.past a ha k hk)
  · intro a ha k hk
    have same : a = x := by
      obtain ⟨tail,ht⟩ := pre
      rw [← ht,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atIndex).1,atIndex] at ha
      exact (Option.some.inj ha).symm
    subst a
    by_cases earlier : k < j
    · exact prev x k (h.current x atIndex k earlier)
    have : k = j := by omega
    subst k
    intro g u d m
    rw [decl] at d
    have := MeasureDecl.derived.inj (Option.some.inj d)
    subst g
    rw [factorAt] at m
    have := Option.some.inj m
    subst u
    rw [←eq]
    exact ⟨fun valid => ⟨f,has valid,rfl⟩,fun back => marked.mpr (.inr (UScalar.eq_of_val_eq back))⟩

end WalkPrefix
theorem DimRoom.queue {n : Nat} (room : DimRoom n) (names : n < nameLimit) : n ≤ nodeLimit := by
  refine le_min names.le ?_
  have max : n ≤ Usize.max / 128 + 1 := room.2.2.trans (Nat.min_le_right _ _)
  rcases System.Platform.numBits_eq with h | h <;>
    simp [wordLimit,Usize.max,Usize.numBits,UScalarTy.numBits,h] at max ⊢ <;> omega

theorem Nd.extra {n : Nat} {xs : List Usize} (h : Nd n xs)
    {f : Usize} (valid : f.val < n) (fresh : f ∉ xs) : xs.length < n := by
  have bound : (f :: xs).length ≤ n := by
    apply nd_len
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,h.1⟩
      intro existsId
      obtain ⟨z,hz,hzf⟩ := List.mem_map.mp existsId
      exact fresh (UScalar.eq_of_val_eq hzf ▸ hz)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact valid
      · exact h.2 a ha
  simpa using bound

theorem WalkPrefix.initial {P : Program} {root : Usize} (valid : root.val < P.measures.length) :
    WalkPrefix P root [root] false 0 0 := by
  refine ⟨by simp,⟨by simp,by simpa using valid⟩,?_,by simp,by simp,by simp,by simp⟩
  intro x hx
  rw [List.mem_singleton.mp hx]

end Lemma.Link.Meas
