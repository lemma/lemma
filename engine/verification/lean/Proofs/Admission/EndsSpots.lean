module
public import Proofs.Admission.EndsTargets
public import Proofs.Admission.EndsAnnotations
public import Proofs.Admission.Record

/-! The walk over the members and the sizes of the units returns for every program. It visits the
spots of the artifact in their order, marks the entries of the evidence that it finds, and adds the
sizes of the trees. It ends early only at an entry whose root is no node. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec ControlFlow plan.admission.evidence

/-! ### The spots of an artifact -/

/-- A place of the program with an expression, for which the evidence may have an entry. -/
inductive Spot where
  | member (definition label expr : Nat)
  | size (definition measure unit expr : Nat)

namespace Spot

def expr : Spot → Nat
  | .member _ _ e => e
  | .size _ _ _ e => e

def memberKey : Spot → Option (Nat × Nat × Nat)
  | .member d l _ => some (d,l,0)
  | .size .. => none

def sizeKey : Spot → Option (Nat × Nat × Nat)
  | .member .. => none
  | .size d m u _ => some (d,m,u)

/-- The root of the entry for the spot. -/
def root (t : Artifact) : Spot → Option Nat
  | .member d l _ => t.memberRoot d l
  | .size d m u _ => t.sizeRoot d m u

end Spot

def memberSpots (d : Nat) (ms : List Stored.Member) : List Spot :=
  ms.map fun m => .member d m.label m.expr

def rowSpots (d measure : Nat) (rs : List Stored.UnitRow) : List Spot :=
  rs.map fun r => .size d measure r.name r.size

def tableSpots (d : Nat) (ts : List Stored.Table) : List Spot :=
  ts.flatMap fun T => rowSpots d T.measure T.rows

def definitionSpots (d : Nat) (D : Stored.Definition) : List Spot :=
  memberSpots d D.members ++ tableSpots d D.tables

def spots (t : Artifact) : List Spot :=
  t.definitions.zipIdx.flatMap fun p => definitionSpots p.2 p.1

theorem definitionSpots_expr (d : Nat) (D : Stored.Definition) :
    (definitionSpots d D).map Spot.expr =
      D.members.map (·.expr) ++ D.tables.flatMap fun T => T.rows.map (·.size) := by
  simp [definitionSpots,memberSpots,tableSpots,rowSpots,List.map_flatMap,Function.comp_def,Spot.expr]

theorem roots_spots (t : Artifact) : t.roots = (spots t).map Spot.expr := by
  unfold Artifact.roots spots
  rw [List.map_flatMap]
  simp only [definitionSpots_expr]
  conv_lhs => rw [← List.zipIdx_map_fst 0 t.definitions,List.flatMap_map]

private theorem sum_flatMap {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem trees_spots (t : Artifact) :
    t.trees = ((spots t).map fun s => t.treeSize (s.root t)).sum := by
  unfold Artifact.trees spots
  rw [List.map_flatMap,sum_flatMap]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [definitionSpots,memberSpots,tableSpots,rowSpots,List.map_append,List.sum_append,
    List.map_map,List.map_flatMap,sum_flatMap]
  rfl

theorem mem_spots {t : Artifact} {x : Spot} : x ∈ spots t ↔
    ∃ d D, t.definitions[d]? = some D ∧ x ∈ definitionSpots d D := by
  unfold spots
  simp only [List.mem_flatMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨D,d,h⟩ => ⟨d,D,h⟩,fun ⟨d,D,h⟩ => ⟨D,d,h⟩⟩

theorem memberKey_spots {t : Artifact} {d l : Nat} :
    (d,l,0) ∈ (spots t).filterMap Spot.memberKey ↔
      ∃ D, t.definitions[d]? = some D ∧ ∃ m ∈ D.members, m.label = l := by
  simp only [List.mem_filterMap,mem_spots,definitionSpots,memberSpots,tableSpots,rowSpots,
    List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨x,⟨d',D,get,⟨m,hm,rfl⟩ | ⟨T,hT,r,hr,rfl⟩⟩,key⟩
    · simp only [Spot.memberKey,Option.some.injEq,Prod.mk.injEq] at key
      obtain ⟨rfl,rfl,_⟩ := key
      exact ⟨D,get,m,hm,rfl⟩
    · simp [Spot.memberKey] at key
  · rintro ⟨D,get,m,hm,rfl⟩
    exact ⟨_,⟨d,D,get,.inl ⟨m,hm,rfl⟩⟩,rfl⟩

theorem sizeKey_spots {t : Artifact} {d m u : Nat} :
    (d,m,u) ∈ (spots t).filterMap Spot.sizeKey ↔
      ∃ D, t.definitions[d]? = some D ∧ ∃ T ∈ D.tables, T.measure = m ∧ ∃ r ∈ T.rows, r.name = u := by
  simp only [List.mem_filterMap,mem_spots,definitionSpots,memberSpots,tableSpots,rowSpots,
    List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨x,⟨d',D,get,⟨m,hm,rfl⟩ | ⟨T,hT,r,hr,rfl⟩⟩,key⟩
    · simp [Spot.sizeKey] at key
    · simp only [Spot.sizeKey,Option.some.injEq,Prod.mk.injEq] at key
      obtain ⟨rfl,rfl,rfl⟩ := key
      exact ⟨D,get,T,hT,rfl,r,hr,rfl⟩
  · rintro ⟨D,get,T,hT,rfl,r,hr,rfl⟩
    exact ⟨_,⟨d,D,get,.inr ⟨T,hT,r,hr,rfl⟩⟩,rfl⟩

/-! ### The tables that the walk reads -/

def memberKeys (a : ir.annotations.Annotations) : List TargetKey :=
  a.members.val.map fun e => (e.definition,e.label,0#usize)

def sizeKeys (a : ir.annotations.Annotations) : List TargetKey :=
  a.sizes.val.map fun e => (e.definition,e.measure,e.unit)

def rankKeys (a : ir.annotations.Annotations) : List TargetKey :=
  a.unit_ranks.val.map fun e => (e.definition,e.measure,e.unit)

/-- What the checks before the walk have shown. -/
structure Tables (t : Artifact) (a : ir.annotations.Annotations) (sizes exprs : List U64) : Prop
    where
  members : t.members = a.members.val.map fun e =>
    { definition := e.definition.val, label := e.label.val, root := e.root.val }
  entries : t.sizes = a.sizes.val.map fun e =>
    { definition := e.definition.val, measure := e.measure.val, unit := e.unit.val,
      root := e.root.val }
  trees : Capped sizes t.annSizes
  exprs : Capped exprs t.exprSizes
  memberOnce : (memberKeys a).Nodup
  sizeOnce : (sizeKeys a).Nodup
  rankOnce : (rankKeys a).Nodup

variable {t : Artifact} {a : ir.annotations.Annotations} {sizes exprs : Slice U64}

private theorem find_once {α β : Type} {xs : List α} {f : α → β} (once : (xs.map f).Nodup)
    {j : Nat} {x : α} (get : xs[j]? = some x) (p : α → Bool) (is : ∀ y, p y = true ↔ f y = f x) :
    xs.find? p = some x := by
  have mem := List.mem_of_getElem? get
  cases found : xs.find? p with
  | none => exact absurd ((is x).mpr rfl) (List.find?_eq_none.mp found x mem)
  | some y =>
    have same := (is y).mp (List.find?_some found)
    rw [List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some found) mem same]

theorem Tables.member_found (h : Tables t a sizes.val exprs.val) {d l j : Usize}
    (get : (memberKeys a)[j.val]? = some (d,l,0#usize)) :
    ∃ e, a.members.val[j.val]? = some e ∧ t.memberRoot d.val l.val = some e.root.val := by
  rw [memberKeys,List.getElem?_map,Option.map_eq_some_iff] at get
  obtain ⟨e,get,key⟩ := get
  refine ⟨e,get,?_⟩
  simp only [Prod.mk.injEq,and_true] at key
  obtain ⟨rfl,rfl⟩ := key
  unfold Artifact.memberRoot
  rw [h.members,List.find?_map,find_once h.memberOnce get]
  · rfl
  · intro y
    simp only [Function.comp_apply,Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq,and_true]
    exact ⟨fun eq => ⟨UScalar.eq_of_val_eq eq.1,UScalar.eq_of_val_eq eq.2⟩,
      fun eq => ⟨congrArg _ eq.1,congrArg _ eq.2⟩⟩

theorem Tables.member_missing (h : Tables t a sizes.val exprs.val) {d l : Usize}
    (absent : (d,l,0#usize) ∉ memberKeys a) : t.memberRoot d.val l.val = none := by
  unfold Artifact.memberRoot
  rw [Option.map_eq_none_iff,List.find?_eq_none,h.members]
  intro x mem yes
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  simp only [Bool.and_eq_true,beq_iff_eq] at yes
  exact absent (List.mem_map.mpr ⟨e,he,by
    rw [UScalar.eq_of_val_eq yes.1,UScalar.eq_of_val_eq yes.2]⟩)

theorem Tables.size_found (h : Tables t a sizes.val exprs.val) {d m u j : Usize}
    (get : (sizeKeys a)[j.val]? = some (d,m,u)) :
    ∃ e, a.sizes.val[j.val]? = some e ∧ t.sizeRoot d.val m.val u.val = some e.root.val := by
  rw [sizeKeys,List.getElem?_map,Option.map_eq_some_iff] at get
  obtain ⟨e,get,key⟩ := get
  refine ⟨e,get,?_⟩
  simp only [Prod.mk.injEq] at key
  obtain ⟨rfl,rfl,rfl⟩ := key
  unfold Artifact.sizeRoot
  rw [h.entries,List.find?_map,find_once h.sizeOnce get]
  · rfl
  · intro y
    simp only [Function.comp_apply,Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq,and_assoc]
    exact ⟨fun eq => ⟨UScalar.eq_of_val_eq eq.1,UScalar.eq_of_val_eq eq.2.1,
      UScalar.eq_of_val_eq eq.2.2⟩,fun eq => ⟨congrArg _ eq.1,congrArg _ eq.2.1,congrArg _ eq.2.2⟩⟩

theorem Tables.size_missing (h : Tables t a sizes.val exprs.val) {d m u : Usize}
    (absent : (d,m,u) ∉ sizeKeys a) : t.sizeRoot d.val m.val u.val = none := by
  unfold Artifact.sizeRoot
  rw [Option.map_eq_none_iff,List.find?_eq_none,h.entries]
  intro x mem yes
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  simp only [Bool.and_eq_true,beq_iff_eq] at yes
  exact absent (List.mem_map.mpr ⟨e,he,by
    rw [UScalar.eq_of_val_eq yes.1.1,UScalar.eq_of_val_eq yes.1.2,UScalar.eq_of_val_eq yes.2]⟩)

/-- An entry that a spot finds and whose root is no node is a defect of the artifact. -/
theorem root_defect {x : Spot} {i : Nat} (found : x.root t = some i) (big : t.annNodes.length ≤ i) :
    ¬ t.AtSpots := by
  intro ok
  cases x with
  | member d l e =>
    simp only [Spot.root,Artifact.memberRoot,Option.map_eq_some_iff] at found
    obtain ⟨y,hy,rfl⟩ := found
    have := (ok.1 y (List.mem_of_find?_eq_some hy)).1
    omega
  | size d m u e =>
    simp only [Spot.root,Artifact.sizeRoot,Option.map_eq_some_iff] at found
    obtain ⟨y,hy,rfl⟩ := found
    have := (ok.2.1 y (List.mem_of_find?_eq_some hy)).1
    omega

/-! ### The numbers of the walk -/

/-- The numbers after the spots `vs`: the sums up to what 64 bits hold, and an expression that is no
node if there is one. -/
structure Numbers (t : Artifact) (u : Uses) (vs : List Spot) : Prop where
  occurrences : u.occurrences.val =
    min ((vs.map fun s => t.exprSizes.getD s.expr 0).sum) (2 ^ 64 - 1)
  trees : u.trees.val = min ((vs.map fun s => t.treeSize (s.root t)).sum) (2 ^ 64 - 1)
  roots : match u.invalid with
    | none => ∀ s ∈ vs, s.expr < t.nodes.length
    | some e => (∃ s ∈ vs, s.expr = e.val) ∧ t.nodes.length ≤ e.val
  inside : ∀ s ∈ vs, ∀ i, s.root t = some i → i < t.annNodes.length

theorem exprSizes_length (t : Artifact) : t.exprSizes.length = t.nodes.length := by
  rw [Artifact.exprSizes,sizesOf_length,List.length_map]

theorem annSizes_length (t : Artifact) : t.annSizes.length = t.annNodes.length := by
  rw [Artifact.annSizes,sizesOf_length,List.length_map]

private theorem cap_add {a b c cap : Nat} (h : a = min b cap) :
    min (a + c) cap = min (b + c) cap := by omega

/-- The count of the occurrences after one expression. -/
private def countStep (u : Uses) (expr : Usize) (o : Option U64) : Result (U64 × Option Usize) :=
  match o with
  | none => do
    let b := core.option.Option.is_none u.invalid
    let o2 ← if b then ok (some expr) else ok u.invalid
    ok (u.occurrences,o2)
  | some total => ok (total,u.invalid)

/-- The step of the walk that adds the numbers of one spot. -/
theorem record_ends (tab : Tables t a sizes.val exprs.val) {u : Uses} {vs : List Spot}
    (h : Numbers t u vs) (x : Spot) (expr : Usize) (atExpr : x.expr = expr.val)
    (root : Option Usize) (atRoot : x.root t = root.map (·.val)) :
    u.record sizes exprs expr root ⦃ r =>
      r.2.members = u.members ∧ r.2.units = u.units ∧ r.2.ranks = u.ranks ∧
      if r.1 then Numbers t r.2 (vs ++ [x]) else ¬ t.AtSpots ⦄ := by
  have exprLen : exprs.val.length = t.nodes.length := by
    rw [tab.exprs.length,exprSizes_length]
  have annLen : sizes.val.length = t.annNodes.length := by
    rw [tab.trees.length,annSizes_length]
  obtain ⟨o,add,sum⟩ := spec_imp_exists (add_child_spec exprs u.occurrences expr)
  have total : ∃ (occ : U64) (bad : Option Usize), countStep u expr o = ok (occ,bad) ∧
      occ.val = min (((vs ++ [x]).map fun s => t.exprSizes.getD s.expr 0).sum) (2 ^ 64 - 1) ∧
      match bad with
      | none => ∀ s ∈ vs ++ [x], s.expr < t.nodes.length
      | some e => (∃ s ∈ vs ++ [x], s.expr = e.val) ∧ t.nodes.length ≤ e.val := by
    have old := h.occurrences
    have roots := h.roots
    have more : ((vs ++ [x]).map fun s => t.exprSizes.getD s.expr 0).sum =
        (vs.map fun s => t.exprSizes.getD s.expr 0).sum + t.exprSizes.getD expr.val 0 := by
      simp [atExpr]
    rw [more]
    cases get : exprs.val[expr.val]? with
    | none =>
      rw [get] at sum
      subst sum
      have big := List.getElem?_eq_none_iff.mp get
      have zero : t.exprSizes.getD expr.val 0 = 0 := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [exprSizes_length]; omega)]
        rfl
      rw [zero]
      cases bad : u.invalid with
      | none =>
        refine ⟨u.occurrences,some expr,by simp [countStep,bad,core.option.Option.is_none],by omega,
          ⟨x,by simp,atExpr⟩,by omega⟩
      | some e =>
        rw [bad] at roots
        obtain ⟨⟨y,mem,eq⟩,large⟩ := roots
        exact ⟨u.occurrences,some e,by simp [countStep,bad,core.option.Option.is_none],by omega,
          ⟨y,List.mem_append_left _ mem,eq⟩,large⟩
    | some n =>
      rw [get] at sum
      obtain ⟨k,rfl,eq⟩ := sum
      have value := tab.exprs.get get
      have small := (List.getElem?_eq_some_iff.mp get).choose
      refine ⟨k,u.invalid,by simp [countStep],by omega,?_⟩
      cases bad : u.invalid with
      | none =>
        rw [bad] at roots
        intro s mem
        rcases List.mem_append.mp mem with mem | mem
        · exact roots s mem
        · obtain rfl := List.mem_singleton.mp mem
          omega
      | some e =>
        rw [bad] at roots
        obtain ⟨⟨y,mem,eq⟩,large⟩ := roots
        exact ⟨⟨y,List.mem_append_left _ mem,eq⟩,large⟩
  obtain ⟨occ,bad,run,occSum,occRoots⟩ := total
  have trees := h.trees
  have more : ((vs ++ [x]).map fun s => t.treeSize (s.root t)).sum =
      (vs.map fun s => t.treeSize (s.root t)).sum + t.treeSize (x.root t) := by simp
  unfold Uses.record
  rw [add,bind_ok]
  change (countStep u expr o >>= _) ⦃ _ ⦄
  rw [run,bind_tc_ok]
  simp only [uncurry]
  cases root with
  | none =>
    simp only [lift,bind_ok,spec_ok]
    refine ⟨by trivial,by trivial,by trivial,?_⟩
    simp only [ite_true]
    refine ⟨occSum,?_,occRoots,?_⟩
    · show (core.num.U64.saturating_add u.trees 1#u64).val = _
      have one : t.treeSize (x.root t) = 1 := by rw [atRoot]; rfl
      rw [more,one]
      exact (sat_one u.trees).trans (cap_add trees)
    · intro s mem i found
      rcases List.mem_append.mp mem with mem | mem
      · exact h.inside s mem i found
      · obtain rfl := List.mem_singleton.mp mem
        rw [atRoot] at found
        cases found
  | some id =>
    obtain ⟨o,add,sum⟩ := spec_imp_exists (add_child_spec sizes u.trees id)
    simp only [add,bind_ok]
    cases get : sizes.val[id.val]? with
    | none =>
      rw [get] at sum
      subst sum
      simp only [spec_ok]
      refine ⟨by trivial,by trivial,by trivial,?_⟩
      have big := List.getElem?_eq_none_iff.mp get
      exact root_defect (x := x) (i := id.val) atRoot (by omega)
    | some n =>
      rw [get] at sum
      obtain ⟨k,rfl,eq⟩ := sum
      have value := tab.trees.get get
      have small := (List.getElem?_eq_some_iff.mp get).choose
      simp only [spec_ok]
      refine ⟨by trivial,by trivial,by trivial,?_⟩
      simp only [ite_true]
      refine ⟨occSum,?_,occRoots,?_⟩
      · show k.val = _
        have one : t.treeSize (x.root t) = t.annSizes.getD id.val 0 := by rw [atRoot]; rfl
        rw [more,one]
        omega
      · intro s mem i found
        rcases List.mem_append.mp mem with mem | mem
        · exact h.inside s mem i found
        · obtain rfl := List.mem_singleton.mp mem
          rw [atRoot] at found
          obtain rfl : id.val = i := Option.some.inj found
          omega

/-! ### The walk -/

/-- What holds after the walk has visited the spots `vs`. -/
structure Walk (t : Artifact) (a : ir.annotations.Annotations) (u : Uses) (vs : List Spot) : Prop
    where
  members : Marks u.members (memberKeys a) (vs.filterMap Spot.memberKey)
  units : Marks u.units (sizeKeys a) (vs.filterMap Spot.sizeKey)
  ranks : Marks u.ranks (rankKeys a) (vs.filterMap Spot.sizeKey)
  numbers : Numbers t u vs

/-- The walk visits the spots of a list one element after the other. An element ends the walk only
where an entry is at no spot. -/
theorem walk_loop {T S R : Type} (xs : alloc.vec.Vec T) (place : Nat → T → List Spot)
    (body : S → Result (ControlFlow S R)) (at_ : Uses → Usize → Bool → S) (out : Uses → Bool → R)
    (halt : ∀ u i, body (at_ u i false) = ok (done (out u false)))
    (last : ∀ u (i : Usize), xs.val.length ≤ i.val → body (at_ u i true) = ok (done (out u true)))
    (one : ∀ u (i j : Usize) vs (lt : i.val < xs.val.length), i + 1#usize = ok j → Walk t a u vs →
      ∃ v u', body (at_ u i true) = ok (cont (at_ u' j v)) ∧
        if v then Walk t a u' (vs ++ place i.val xs.val[i.val]) else ¬ t.AtSpots)
    (u : Uses) (i : Usize) (vs : List Spot) (h : Walk t a u vs) :
    ∃ v u', loop body (at_ u i true) = ok (out u' v) ∧
      if v then Walk t a u' (vs ++ (xs.val.zipIdx.drop i.val).flatMap fun p => place p.2 p.1)
      else ¬ t.AtSpots := by
  rw [loop]
  by_cases more : i.val < xs.val.length
  · obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    obtain ⟨v,u',step,next⟩ := one u i j vs more inc h
    rw [step,bind_ok]
    have list : xs.val.zipIdx.drop i.val =
        (xs.val[i.val],i.val) :: xs.val.zipIdx.drop j.val := by
      rw [List.drop_eq_getElem_cons (by simpa using more),hj]
      simp
    cases v with
    | false =>
      refine ⟨false,u',?_,next⟩
      show loop body _ = _
      rw [loop,halt,bind_ok]
    | true =>
      obtain ⟨v,w,run,rest⟩ := walk_loop xs place body at_ out halt last one u' j _ next
      refine ⟨v,w,run,?_⟩
      rw [list,List.flatMap_cons,← List.append_assoc]
      exact rest
  · refine ⟨true,u,by rw [last u i (by omega),bind_ok],?_⟩
    rw [List.drop_eq_nil_of_le (by simpa using more)]
    simpa using h
termination_by xs.val.length - i.val
decreasing_by omega

end Lemma.Link.Admission
