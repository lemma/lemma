module
public import Proofs.Math.NumericGraph

/-! A postorder traversal of a shared numeric graph. The stack records
whether the node is being entered or its children have been visited. -/

@[expose] public section

namespace Lemma.Ir.NumericGraph.Traversal

abbrev Work := List (Nat × Bool)

def pending : Work → Finset Nat
  | [] => ∅
  | (i,true) :: w => insert i (pending w)
  | (_,false) :: w => pending w

def children (n : Node) : Work := n.children.map (fun j => (j,false))

inductive Prefix (g : Graph) (root : Nat) : Nat → Finset Nat → Work → Prop
  | start (inside : root < g.length) : Prefix g root 0 ∅ [(root,false)]
  | hit {k done i finish w} (prev : Prefix g root k done ((i,finish) :: w)) (known : i ∈ done) :
      Prefix g root (k+1) done w
  | visit {k done i w n} (prev : Prefix g root k done ((i,false) :: w)) (fresh : i ∉ done)
      (node : g[i]? = some n) :
      Prefix g root (k+1) done (children n ++ (i,true) :: w)
  | finish {k done i w} (prev : Prefix g root k done ((i,true) :: w)) (fresh : i ∉ done) :
      Prefix g root (k+1) (insert i done) w

/-- Every suspended parent is strictly later in the graph than its active child.
An unvisited sibling may be a duplicate of the current operand. -/
def Ordered : Work → Prop
  | [] => True
  | (i,_) :: w => (∀ j ∈ pending w, i < j) ∧ Ordered w

variable {root : Nat} {g : Graph} {vs : List ℝ} {k : Nat} {done : Finset Nat} {w : Work}

theorem Prefix.ordered (trace : Prefix g root k done w) (valid : Denotes g vs) : Ordered w := by
  induction trace with
  | start => simp [Ordered,pending]
  | hit _ _ ih | finish _ _ ih => exact ih.2
  | @visit k done i w n _ _ node ih =>
    have descent := fun j (mem : j ∈ n.children) => valid.earlier node mem
    unfold children
    generalize n.children = js at descent ⊢
    induction js with
    | nil => exact ih
    | cons j js tail =>
      have lt := descent j (by simp)
      refine ⟨?_,tail (fun u hu => descent u (by simp [hu]))⟩
      intro u hu
      have drop (xs : List Nat) :
          pending (xs.map (fun t => (t,false)) ++ (i,true) :: w) = insert i (pending w) := by
        induction xs <;> simp_all only [List.map_nil,List.nil_append,List.map_cons,
          List.cons_append,pending]
      change u ∈ pending (js.map (fun t => (t,false)) ++ (i,true) :: w) at hu
      rw [drop,Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact lt
      · exact lt.trans (ih.1 _ hu)

theorem pending_children (n : Node) (w : Work) :
    pending (children n ++ w) = pending w := by
  cases n <;> rfl

def issued (done : Finset Nat) (w : Work) := done ∪ pending w

theorem issued_finish (done : Finset Nat) (w : Work) (i : Nat) :
    issued done ((i,true) :: w) = insert i (issued done w) := by
  ext
  simp [issued,pending]

theorem Prefix.charge (trace : Prefix g root k done w) (valid : Denotes g vs) :
    issued done w ⊆ Finset.range g.length ∧
    k + w.length ≤ 1 + 3 * (issued done w).card := by
  induction trace with
  | start => simp [issued,pending]
  | @hit k done i finish w _ known ih =>
    have eq : issued done ((i,finish) :: w) = issued done w := by
      cases finish
      · rfl
      · rw [issued_finish,Finset.insert_eq_of_mem (by exact Finset.mem_union.mpr (.inl known))]
    rw [eq,List.length_cons] at ih
    exact ⟨ih.1,by omega⟩
  | @finish k done i w _ _ ih =>
    have eq : issued (insert i done) w = issued done ((i,true) :: w) := by
      rw [issued_finish]
      ext
      simp [issued]
    rw [eq]
    rw [List.length_cons] at ih
    exact ⟨ih.1,by omega⟩
  | @visit k done i w n prev fresh node ih =>
    have lt := (prev.ordered valid).1
    have unseen : i ∉ issued done w := by
      intro hi
      rcases Finset.mem_union.mp hi with h | h
      · exact fresh h
      · exact (Nat.lt_irrefl i) (lt i h)
    have eq : issued done (children n ++ (i,true) :: w) = insert i (issued done w) := by
      unfold issued
      rw [pending_children]
      exact issued_finish done w i
    rw [eq,Finset.card_insert_of_notMem unseen,List.length_append,List.length_cons]
    change issued done w ⊆ _ ∧ k + (w.length + 1) ≤ 1 + 3 * (issued done w).card at ih
    have arity : (children n).length ≤ 2 := by cases n <;> simp [children,Node.children]
    exact ⟨Finset.insert_subset (Finset.mem_range.mpr
      (List.getElem?_eq_some_iff.mp node).choose) ih.1,by omega⟩

/-- Each node contributes at most one finish and two child visits. This
also bounds every prefix ending early on unavailable precision. -/
theorem Prefix.linear (trace : Prefix g root k done w) (valid : Denotes g vs) :
    done.card ≤ g.length ∧ k + w.length ≤ 1 + 3 * g.length := by
  obtain ⟨sub,charge⟩ := trace.charge valid
  have cap := Finset.card_le_card sub
  rw [Finset.card_range] at cap
  exact ⟨(Finset.card_le_card (Finset.subset_union_left (s₁ := done))).trans cap,by omega⟩

/-- Later frames can rely on the results of all earlier frames on the stack. -/
def Ready (g : Graph) (done : Finset Nat) : Work → Prop
  | [] => True
  | (i,finish) :: w =>
      (∃ n, g[i]? = some n ∧ (finish = true → ∀ j ∈ n.children, j ∈ done)) ∧
        Ready g (insert i done) w

theorem Ready.mono {more : Finset Nat} (h : Ready g done w) (sub : done ⊆ more) :
    Ready g more w := by
  induction w generalizing done more with
  | nil => trivial
  | cons item w ih =>
    obtain ⟨i,f⟩ := item
    obtain ⟨⟨n,pos,deps⟩,tail⟩ := h
    exact ⟨⟨n,pos,fun yes j hj => sub (deps yes j hj)⟩,
      ih tail (Finset.insert_subset_insert i sub)⟩

theorem Ready.visit {i : Nat} {n : Node} (valid : Denotes g vs) (pos : g[i]? = some n)
    (tail : Ready g (insert i done) w) :
    Ready g done (children n ++ (i,true) :: w) := by
  have add (js : List Nat) (lt : ∀ j ∈ js, j < i)
      (enough : ∀ j ∈ n.children, j ∈ done ∨ j ∈ js) :
      Ready g done (js.map (fun j => (j,false)) ++ (i,true) :: w) := by
    induction js generalizing done with
    | nil =>
      exact ⟨⟨n,pos,fun _ j hj => (enough j hj).resolve_right (by simp)⟩,tail⟩
    | cons j js ih =>
      have bound := (lt j (by simp)).trans (List.getElem?_eq_some_iff.mp pos).choose
      refine ⟨⟨_,List.getElem?_eq_getElem bound,by simp⟩,?_⟩
      apply ih (tail.mono (Finset.insert_subset_insert i (Finset.subset_insert _ _)))
        (fun u hu => lt u (by simp [hu]))
      intro u hu
      rcases enough u hu with h | h
      · exact .inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (by simp)
        · exact .inr h
  exact add n.children (fun _ hj => valid.earlier pos hj) (fun _ hj => .inr hj)

theorem Prefix.ready (trace : Prefix g root k done w) (valid : Denotes g vs) : Ready g done w := by
  induction trace with
  | start root => exact ⟨⟨_,List.getElem?_eq_getElem root,by simp⟩,trivial⟩
  | hit _ known ih => simpa only [Finset.insert_eq_of_mem known] using ih.2
  | visit _ _ node ih => exact Ready.visit valid node ih.2
  | finish _ _ ih => exact ih.2

theorem Prefix.operands {i : Nat} {n : Node} (trace : Prefix g root k done ((i,true) :: w))
    (valid : Denotes g vs) (node : g[i]? = some n) : ∀ j ∈ n.children, j ∈ done := by
  obtain ⟨_,other,deps⟩ := (trace.ready valid).1
  cases Option.some.inj (other.symm.trans node)
  exact deps rfl

theorem Prefix.active (trace : Prefix g root k done w) (valid : Denotes g vs) :
    ∀ j ∈ pending w, j ∉ done := by
  induction trace with
  | start => simp
  | @hit k done i finish w _ _ ih =>
    cases finish
    · exact ih
    · exact fun j hj => ih j (Finset.mem_insert_of_mem hj)
  | visit _ fresh _ ih =>
    rw [pending_children,pending]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact fresh
    · exact ih j mem
  | finish prev _ ih =>
    intro j hj mem
    rcases Finset.mem_insert.mp mem with rfl | known
    · exact (Nat.lt_irrefl _) ((prev.ordered valid).1 _ hj)
    · exact ih j (Finset.mem_insert_of_mem hj) known

theorem Prefix.last (trace : Prefix g root k done w) :
    (w = [(root,false)] ∧ done = ∅) ∨ w = [] ∨ w.getLast? = some (root,true) := by
  induction trace with
  | start => exact .inl ⟨rfl,rfl⟩
  | @hit k done i finish w _ known ih =>
    cases w <;> simp_all
  | @finish k done i w _ _ ih =>
    cases w <;> simp_all
  | @visit k done j w n _ _ _ ih =>
    right
    right
    cases w <;> cases n <;> simp_all [children,Node.children]

/-- Only the root's finishing event can empty the stack. Its range is
therefore the last result written, including when both children coincide. -/
theorem Prefix.last_write {i : Nat} {f : Bool} (trace : Prefix g root k done [(i,f)])
    (valid : Denotes g vs) (pop : i ∈ done ∨ f = true) :
    i = root ∧ f = true ∧ i ∉ done := by
  rcases trace.last with ⟨eq,empty⟩ | impossible | last
  · simp_all
  · contradiction
  · simp only [List.getLast?_singleton,Option.some.injEq,Prod.mk.injEq] at last
    exact ⟨last.1,last.2,trace.active valid i (by simp [last.2,pending])⟩

inductive Reachable (g : Graph) (root : Nat) : Nat → Prop
  | rootNode : Reachable g root root
  | operand {i j : Nat} {n : Node} (parent : Reachable g root i)
      (node : g[i]? = some n) (edge : j ∈ n.children) : Reachable g root j

theorem Prefix.origin (trace : Prefix g root k done w) :
    (∀ i ∈ done, Reachable g root i) ∧ (∀ item ∈ w, Reachable g root item.1) := by
  induction trace with
  | start => simp [Reachable.rootNode]
  | hit _ _ ih => exact ⟨ih.1,fun t mem => ih.2 t (List.mem_cons_of_mem _ mem)⟩
  | @visit k done i w n _ _ node ih =>
    have parent : Reachable g root i := ih.2 (i,false) (by simp)
    refine ⟨ih.1,?_⟩
    intro t mem
    rcases List.mem_append.mp mem with child | other
    · obtain ⟨j,edge,rfl⟩ := List.mem_map.mp child
      exact parent.operand node edge
    · rcases List.mem_cons.mp other with rfl | rest
      · exact parent
      · exact ih.2 t (List.mem_cons_of_mem _ rest)
  | finish _ _ ih =>
    refine ⟨?_,fun t mem => ih.2 t (List.mem_cons_of_mem _ mem)⟩
    intro j mem
    rcases Finset.mem_insert.mp mem with rfl | old
    · exact ih.2 (j,true) (by simp)
    · exact ih.1 j old

theorem Prefix.closed (trace : Prefix g root k done w) (valid : Denotes g vs) :
    ∀ i ∈ done, ∀ n, g[i]? = some n → ∀ j ∈ n.children, j ∈ done := by
  induction trace with
  | start => simp
  | hit _ _ ih | visit _ _ _ ih => exact ih
  | finish prev _ ih =>
    intro i mem n node j edge
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp mem with rfl | old
    · exact prev.operands valid node j edge
    · exact ih i old n node j edge

/-- Completing a traversal includes every reachable node and excludes all
other nodes, regardless of earlier requests made against the same heap. -/
theorem Prefix.exact (trace : Prefix g root k done []) (valid : Denotes g vs) :
    ∀ i, i ∈ done ↔ Reachable g root i := by
  have rootSeen : root ∈ done := by
    generalize stack : ([] : Work) = w at trace
    induction trace with
    | start => contradiction
    | hit prev known _ =>
      cases stack
      exact absurd known (prev.last_write valid (.inl known)).2.2
    | visit => simp at stack
    | finish prev _ _ =>
      cases stack
      rw [← (prev.last_write valid (.inr rfl)).1]
      simp
  intro i
  refine ⟨trace.origin.1 i,?_⟩
  intro reach
  induction reach with
  | rootNode => exact rootSeen
  | operand _ node edge ih => exact trace.closed valid _ ih _ node _ edge

theorem Reachable.inside (reach : Reachable g root k) (valid : Denotes g vs)
    (start : root < g.length) : k < g.length := by
  induction reach with
  | rootNode => exact start
  | operand _ node edge ih => exact lt_trans (valid.earlier node edge) ih

/-- The traversal can always finish within the original work budget, including
when the same node is requested by several parents. -/
theorem Prefix.complete (trace : Prefix g root k done w) (valid : Denotes g vs)
    (start : root < g.length) :
    ∃ steps seen, k ≤ steps ∧ steps ≤ 1 + 3 * g.length ∧ done ⊆ seen ∧
      Prefix g root steps seen [] ∧ ∀ i, i ∈ seen ↔ Reachable g root i := by
  suffices aux : ∀ fuel : Nat, ∀ {k done w}, Prefix g root k done w →
      1 + 3 * g.length ≤ k + fuel →
      ∃ steps seen, k ≤ steps ∧ steps ≤ 1 + 3 * g.length ∧ done ⊆ seen ∧
        Prefix g root steps seen [] ∧ ∀ i, i ∈ seen ↔ Reachable g root i from
    aux (1 + 3 * g.length) trace (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro k done w prev bound
    have room := (prev.linear valid).2
    have empty : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact ⟨k,done,le_rfl,by omega,Finset.Subset.refl _,prev,prev.exact valid⟩
  | succ fuel ih =>
    intro k done w prev bound
    cases w with
    | nil => exact ⟨k,done,le_rfl,by simpa using (prev.linear valid).2,
        Finset.Subset.refl _,prev,prev.exact valid⟩
    | cons item rest =>
      obtain ⟨i,flag⟩ := item
      have advance : ∃ next work, done ⊆ next ∧ Prefix g root (k+1) next work := by
        by_cases hit : i ∈ done
        · exact ⟨_,_,Finset.Subset.refl _,prev.hit hit⟩
        cases flag with
        | true => exact ⟨_,_,Finset.subset_insert _ _,prev.finish hit⟩
        | false =>
          have pos : i < g.length := (prev.origin.2 (i,false) (by simp)).inside valid start
          exact ⟨_,_,Finset.Subset.refl _,prev.visit hit (List.getElem?_eq_getElem pos)⟩
      obtain ⟨next,work,sub,nextTrace⟩ := advance
      obtain ⟨steps,seen,lo,hi,sub',last,exactSet⟩ := ih nextTrace (by omega)
      exact ⟨steps,seen,by omega,hi,sub.trans sub',last,exactSet⟩

end Lemma.Ir.NumericGraph.Traversal
