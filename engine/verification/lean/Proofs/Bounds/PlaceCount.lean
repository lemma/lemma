module
public import Proofs.QueryRankStepBasicUnit
public import Proofs.QueryFinitePatternBase
public import Proofs.FinitePlaces
public import Proofs.Machine.Stops
public import Proofs.PlacedLaw
public import Proofs.PlacedIn

/-! Count the frames in the existing finite cover. Only the body of an
iteration receives the element multiplier. Repeated occurrences and duplicate
frames may coincide in the memo, so summing their counts is conservative. -/

@[expose] public section

namespace Lemma.Ir.BoundProof
open Classical

variable {M : Memo} {n : Nat}

/-- The element count needed by the cover, also for keyed lists. -/
def ListWidth (M : Memo) (n : Nat) : Prop :=
  ∀ π o, M π = some o → o.listLen ≤ n

theorem ListWidth.body (width : ListWidth M n) (op l : Expr) (S : Finset Frame) :
    (bodyFrames M op l S).card ≤ S.card * n := by
  refine Finset.card_biUnion_le_card_mul _ _ _ fun Φ _ => ?_
  split
  · rename_i v got
    split
    · rename_i ts list
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_mapIdx]
      simpa only [Lemma.Machine.listLen_val, list, Option.map_some, Option.getD_some] using
        width _ _ got
    · simp
  · simp

private theorem sum_flat {α β : Type} (f : α → List β) (g : β → Nat) (xs : List α) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

/-- Count a chosen class of syntax nodes. Asking for children outside
any enclosing binder identifies the child that adds a new binder. -/
def copies (n : Nat) (weight : Expr → Nat) : Nat → Ann → Expr → Nat
  | 0, _, _ => 0
  | k+1, a, e => weight e + ((e.children false a).map fun child =>
      (if child.2.2 then n else 1) * copies n weight k child.2.1 child.1).sum

private abbrev Node := Expr × Bool × Ann × Finset Frame

private def count (weight : Expr → Nat) (x : Node) : Nat := x.2.2.2.card * weight x.1

private theorem plain {weight : Expr → Nat} {k : Nat}
    (ih : ∀ S b a e, ((Expr.occS M k S b a e).map (count weight)).sum ≤
      S.card * copies n weight k a e) (S : Finset Frame) (b : Bool) (xs : List (Expr × Ann)) :
    (xs.map fun x => ((Expr.occS M k S b x.2 x.1).map (count weight)).sum).sum ≤
      S.card * (xs.map fun x => copies n weight k x.2 x.1).sum := by
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun x _ => ih _ _ _ _

private theorem occurrence_count (width : ListWidth M n) (weight : Expr → Nat) (k : Nat) :
    ∀ S b a e, ((Expr.occS M k S b a e).map (count weight)).sum ≤
      S.card * copies n weight k a e := by
  induction k with
  | zero => intros; simp [Expr.occS, copies]
  | succ k ih =>
    intro S b a e
    rw [Expr.occS, List.map_cons, List.sum_cons, copies, Nat.mul_add, sum_flat]
    refine Nat.add_le_add (Nat.le_refl _) ?_
    unfold Expr.kids Lemma.Ir.Expr.children
    cases he : e.bodyOp? with
    | none =>
      simpa only [List.map_map, Function.comp_def, Bool.false_eq_true, ite_false, Nat.one_mul]
        using plain ih S b (e.parts.zip a.parts)
    | some op =>
      dsimp only
      split
      · rename_i l body al ab es anns
        rw [es, anns]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, Bool.false_eq_true, ite_false, ite_true, Nat.one_mul, Nat.mul_add]
        refine Nat.add_le_add (ih _ _ _ _) ((ih _ _ _ _).trans ?_)
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (width.body _ _ _)
      · rename_i no
        split
        · exact False.elim (no _ _ _ _ (by assumption) (by assumption))
        · simpa only [List.map_map, Function.comp_def, Bool.false_eq_true, ite_false, Nat.one_mul]
            using plain ih S b (e.parts.zip a.parts)

variable {P : Program} {A : Annotations} {I : Nat → Finset Instance} {instances : Nat → Nat}

/-- A weighted count of all expressions under a bound on the number of
instances of each definition. The root and each binder have distinct factors. -/
noncomputable def syntaxCount (P : Program) (A : Annotations) (n : Nat)
    (instances : Nat → Nat) (weight : Expr → Nat) : Nat :=
  (P.definitions.zipIdx.map fun p => ((p.1.rootsOf A p.2).map fun ro =>
    instances p.2 * copies n weight (SizeOf.sizeOf ro.2.1 + 1) ro.2.2 ro.2.1).sum).sum

private theorem nodes_le (width : ListWidth M n) (weight : Expr → Nat)
    (bound : ∀ d D, P.definitions[d]? = some D → (I d).card ≤ instances d) :
    ((allNodes P A M I).map (count weight)).sum ≤ syntaxCount P A n instances weight := by
  unfold allNodes syntaxCount
  rw [sum_flat]
  refine List.sum_le_sum fun p hp => ?_
  rw [sum_flat]
  refine List.sum_le_sum fun ro _ => ?_
  refine (occurrence_count width weight _ _ _ _ _).trans (Nat.mul_le_mul_right _ ?_)
  exact Finset.card_image_le.trans (bound p.2 p.1 (List.mem_zipIdx_iff_getElem?.mp hp))

def calls (d : Nat) : Expr → Nat
  | .apply f _ _ => if f = d then 1 else 0
  | _ => 0

private theorem apps_le (d : Nat) (xs : List Node) :
    (appInsts (applyInst d) d xs).card ≤ (xs.map (count (calls d))).sum := by
  induction xs with
  | nil => simp [appInsts]
  | cons x xs ih =>
    rw [appInsts, List.map_cons, List.sum_cons]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ih)
    unfold nodeInsts count
    split
    · split
      · rename_i eq h
        rw [eq, calls, ite_eq_left h, Nat.mul_one]
        exact Finset.card_image_le
      · simp
    · simp

/-- The non-expression unit origins are counted once per instance. -/
def unitCount (P : Program) (instances : Nat → Nat) : Nat :=
  (P.definitions.zipIdx.map fun p =>
    instances p.2 * (p.1.tables.map fun t => t.rows.length).sum).sum

private theorem unit_le
    (bound : ∀ d D, P.definitions[d]? = some D → (I d).card ≤ instances d) :
    (sizeOfPlaces P I).length ≤ unitCount P instances := by
  unfold sizeOfPlaces unitCount
  rw [List.length_flatMap]
  refine List.sum_le_sum fun p hp => ?_
  simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat,
    Finset.length_toList]
  exact Nat.mul_le_mul_right _ (bound p.2 p.1 (List.mem_zipIdx_iff_getElem?.mp hp))

private theorem roots_le (width : ListWidth M n)
    (bound : ∀ d D, P.definitions[d]? = some D → (I d).card ≤ instances d) :
    (rootPlaces P A M I).length ≤ syntaxCount P A n instances (fun _ => 1) := by
  refine le_trans (le_of_eq ?_) (nodes_le width (fun _ => 1) bound)
  simp only [rootPlaces, allNodes, List.length_flatMap, List.length_map, Finset.length_toList,
    sum_flat]
  rw [show count (fun _ => 1) = fun x => x.2.2.2.card by funext x; simp [count]]

variable {c : Ctx}

/-- Count only supplied rows. Scalar request paths add no instances. -/
noncomputable def requestRows (c : Ctx) : Nat :=
  ∑ᶠ k ∈ {k | c.req k ≠ none}, match c.req k with
    | some (.rows r) => r
    | _ => 0

private theorem rows_le (intake : c.Intake) (d : Nat)
    (bound : ∀ p, (I p).card ≤ instances p) :
    (inputRows intake I d).card ≤
      ∑ p ∈ Finset.range c.prog.definitions.length, instances p * requestRows c := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
  refine (Finset.card_biUnion_le_card_mul _ _ (requestRows c) ?_).trans
    (Nat.mul_le_mul_right _ (bound p))
  intro i _
  rw [requestRows, finsum_mem_eq_finite_toFinset_sum _ intake.finite]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
  split
  · rename_i r l got last
    rw [got]
    exact Finset.card_image_le.trans (Finset.card_range _).le
  · simp

open QueryFinitePattern QueryDepthW.Rank

/-- Only a supplied row constructor can increase the depth of a path. -/
noncomputable def rowLimit (c : Ctx) : Nat :=
  sSup {n | ∃ k r, c.req k = some (.rows r) ∧ n = Key.rows k + 1}

private theorem row_limit {es : List Entry} (intake : c.Intake)
    (made : ∀ e ∈ es, Made c es e.place.frame.instance) :
    ∀ i, Made c es i → Key.rows i.path ≤ rowLimit c := by
  intro i hi
  cases hi with
  | root => exact Nat.zero_le _
  | @apply a Φ d site args ha place =>
    change Key.rows (Φ.instance.path ++ [.application site] ++ Φ.positions.map .position) ≤ _
    rw [RKB.rows_app]
    exact row_limit intake made Φ.instance (by simpa only [place] using made a ha)
  | @row a Φ l fb d n j D m _ ha place _ hD _ _ rows lt =>
    change Key.rows (Φ.instance.path ++ [.label l,.position (j+1)]) ≤ _
    rw [finP_rows_row]
    refine le_csSup ?_ ⟨_,_,rows,by rw [finP_rows_label]⟩
    refine (intake.finite.image (fun k => Key.rows k + 1)).bddAbove.mono ?_
    rintro x ⟨k,r,got,rfl⟩
    exact ⟨k,by change c.req _ ≠ none; rw [got]; simp,rfl⟩
termination_by i => i.path.length
decreasing_by simp [applyInst,Instance.path]

/-- Separate the definitions that can own a row of this type. -/
def rowEdge (P : Program) (p d : Nat) : Prop :=
  ∃ D m l, P.definitions[p]? = some D ∧ D.member l = some m ∧
    (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d))

/-- Each row consumes one level. Applications stay on the same level
and strictly decrease the plan's definition order. -/
noncomputable def instanceCount (c : Ctx) (A : Annotations) (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, depth, d =>
    let rows := fun p => if 0 < depth ∧ rowEdge c.prog p d then
      instanceCount c A n k (depth-1) p else 0
    (if d = c.prog.root then 1 else 0) +
      (∑ p ∈ Finset.range c.prog.definitions.length, rows p * requestRows c) +
      syntaxCount c.prog A n (instanceCount c A n k depth) (calls d)

private noncomputable def atDepth (es : List Entry) (depth d : Nat) : Finset Instance :=
  (answerInstances es d).filter fun i => Key.rows i.path ≤ depth

private theorem instance_count {es : List Entry} (setup : Setup c A)
    (answer : IsAnswer c es)
    (reachable : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (width : ListWidth (Memo.ofEntries es) n) (k depth d : Nat) {D : Definition}
    (hd : c.prog.definitions[d]? = some D)
    (order : (depth+1) * c.prog.definitions.length ≤ c.prog.dnum A d + k) :
    (atDepth es depth d).card ≤ instanceCount c A n k depth d := by
  have scope := setup.structural.scope
  revert depth d D
  induction k with
  | zero =>
    intro depth d D hd order
    have := c.prog.dnum_lt_length scope (List.getElem?_eq_some_iff.mp hd).1
    rw [Nat.add_mul,one_mul] at order
    omega
  | succ k ih =>
    intro depth d D hd order
    let rows := fun p => if 0 < depth ∧ rowEdge c.prog p d then atDepth es (depth-1) p else ∅
    let apps := fun p => if c.prog.dnum A d < c.prog.dnum A p then atDepth es depth p else ∅
    have sub : atDepth es depth d ⊆
        ((if d = c.prog.root then {c.rootInstance} else ∅) ∪ inputRows setup.intake rows d ∪
          appInsts (applyInst d) d (allNodes c.prog A (Memo.ofEntries es) apps)) := by
      intro i hi
      obtain ⟨mem,cap⟩ := Finset.mem_filter.mp hi
      obtain ⟨defn,e,he,eq⟩ := mem_answerInstances.mp mem
      have produced : Made c es i := eq ▸ answer_made setup answer reachable e he
      cases produced with
      | root =>
        change c.prog.root = d at defn
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [defn]))
      | @row a Φ l fb f n j D' m _ ha place _ hD hm ty req lt =>
        change f = d at defn
        subst f
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine inputRows_mem setup.intake d (List.getElem?_eq_some_iff.mp hD).1 ?_ req lt
        change Key.rows (Φ.instance.path ++ [.label l,.position (j+1)]) ≤ depth at cap
        rw [finP_rows_row] at cap
        have edge : rowEdge c.prog Φ.instance.definition d := ⟨_,_,_,hD,hm,ty⟩
        unfold rows
        rw [ite_eq_left (And.intro (by omega : 0 < depth) edge)]
        exact Finset.mem_filter.mpr ⟨mem_answerInstances.mpr ⟨rfl,a,ha,by rw [place]⟩,by omega⟩
      | @apply a Φ f site args ha place =>
        change f = d at defn
        subst f
        apply Finset.mem_union_right
        rcases answer_cover setup answer reachable a ha with root | size
        · rw [place] at root
          obtain ⟨p,D',ro,ν,hp,hr,hn,Ψ,hΨ,eq⟩ := mem_rootPlaces.mp root
          obtain ⟨rfl,expr⟩ := Place.mk.inj eq
          obtain ⟨o,ho,oe⟩ := rootNodes_occ _ _ _ _ hn
          have higher := apply_lt scope hp (List.mem_map_of_mem hr : ro.2 ∈ D'.roots A p)
            ho (oe.trans expr.symm)
          change Key.rows (Φ.instance.path ++ [.application site] ++ Φ.positions.map .position) ≤ depth at cap
          rw [RKB.rows_app] at cap
          have sub : ∀ i ∈ answerInstances es p, Key.rows i.path ≤ depth → i ∈ apps p := by
            intro i hi le
            unfold apps
            rw [ite_eq_left higher]
            exact Finset.mem_filter.mpr ⟨hi,le⟩
          obtain ⟨μ,hm,em,hf⟩ := rootNodes_mono (B := fun i => Key.rows i.path ≤ depth)
            (fun _ _ h => h) sub cap hn hΨ
          refine (mem_appInsts _).mpr ⟨μ,?_,?_⟩
          · exact List.mem_flatMap.mpr ⟨(D',p),List.mem_zipIdx_iff_getElem?.mpr hp,
              List.mem_flatMap.mpr ⟨ro,hr,hm⟩⟩
          · unfold nodeInsts
            rw [em,← expr]
            simp only [ite_true]
            exact Finset.mem_image_of_mem _ hf
        · obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := mem_sizeOfPlaces.mp size
          rw [place] at eq
          cases eq
    rw [instanceCount]
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (rows_le setup.intake d ?_)))
      ((apps_le d _).trans (nodes_le width (calls d) ?_))))
    · split <;> simp
    · intro p
      unfold rows
      split
      · rename_i h
        obtain ⟨pos,D',m,l,hp,_⟩ := h
        apply ih _ _ hp
        rw [Nat.sub_add_cancel pos]
        rw [Nat.add_mul,one_mul] at order
        have := c.prog.dnum_lt_length scope (List.getElem?_eq_some_iff.mp hd).1
        omega
      · simp
    · intro p D' hp
      unfold apps
      split
      · apply ih _ _ hp
        omega
      · simp

/-- A bound on distinct memo keys. Neither the staged count nor its
evaluation needs a concrete memo. -/
noncomputable def placeCount (c : Ctx) (A : Annotations) (n : Nat) : Nat :=
  let depth := rowLimit c
  let instances := instanceCount c A n ((depth + 1) * c.prog.definitions.length) depth
  syntaxCount c.prog A n instances (fun _ => 1) + unitCount c.prog instances

theorem answer_count {es : List Entry} (setup : Setup c A) (answer : IsAnswer c es)
    (reachable : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (width : ListWidth (Memo.ofEntries es) n) :
    es.length ≤ placeCount c A n := by
  let k := (rowLimit c + 1) * c.prog.definitions.length
  let I := answerInstances es
  let G := Memo.ofEntries es
  have bound : ∀ d D, c.prog.definitions[d]? = some D → (I d).card ≤
      instanceCount c A n k (rowLimit c) d := by
    intro d D hd
    refine le_trans (Finset.card_le_card ?_) (instance_count setup answer reachable width k
      (rowLimit c) d hd (Nat.le_add_left _ _))
    intro i hi
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    obtain ⟨_,e,he,rfl⟩ := mem_answerInstances.mp hi
    have made := answer_made setup answer reachable
    exact row_limit setup.intake made _ (made e he)
  let places := rootPlaces c.prog A G I ++ sizeOfPlaces c.prog I
  have sub : (es.map (·.place)).toFinset ⊆ places.toFinset := by
    intro π h
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (List.mem_append.mpr (answer_cover setup answer reachable e mem))
  have card := (Finset.card_le_card sub).trans (List.toFinset_card_le places)
  rw [List.toFinset_card_of_nodup answer.1, List.length_map] at card
  refine card.trans ?_
  unfold places
  rw [List.length_append]
  exact Nat.add_le_add (roots_le width bound) (unit_le bound)

end Lemma.Ir.BoundProof
