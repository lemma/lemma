module
public import Proofs.ListVisibility
public import Proofs.Sites.SiteEdgesOrder

/-! The list that the search of the planner finds is the first missing list of the specification
(`Program.firstMissingList`): the first place of `Program.listSites` that has a missing list, and
the first missing list of that place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

/-! ## Lists -/

/-- Related lists have related elements at each place of the left list. -/
theorem forall₂_getElem?_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {a : α} (hi : l[i]? = some a) :
    ∃ b, m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hi)

/-- The first element with a property is the element at a place where it holds and before which
it does not hold. -/
theorem find?_decide_first {α : Type} {q : α → Prop} [inst : DecidablePred q] {a : α}
    (l : List α) : ∀ (i : Nat), l[i]? = some a → q a → (∀ b ∈ l.take i, ¬q b) →
      l.find? (fun x => decide (q x)) = some a := by
  induction l with
  | nil =>
    intro i h
    simp at h
  | cons b t ih =>
    intro i h hq prior
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have hyes := decide_eq_true hq
      simp only [List.find?_cons, hyes]
    | succ i =>
      have hno : decide (q b) = false := decide_eq_false (prior b (by simp))
      have rest := ih i (by simpa using h) hq (fun c hc => prior c (by simp [hc]))
      simp only [List.find?_cons, hno]
      exact rest

/-- The first result of a function on a list is its result at a place before which it has none. -/
theorem findSome?_first_at {α β : Type} {f : α → Option β} {b : β} (l : List α) :
    ∀ (i : Nat) (a : α), l[i]? = some a → f a = some b →
      (∀ j < i, ∀ c, l[j]? = some c → f c = none) → l.findSome? f = some b := by
  induction l with
  | nil =>
    intro i a h
    simp at h
  | cons x t ih =>
    intro i a h hf prior
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.findSome?_cons, hf]
    | succ i =>
      have hx : f x = none := prior 0 (Nat.succ_pos i) x List.getElem?_cons_zero
      have rest := ih i a (by simpa using h) hf
        (fun j hj c hc => prior (j + 1) (Nat.succ_lt_succ hj) c (by simpa using hc))
      simp only [List.findSome?_cons, hx]
      exact rest

/-- The first result on the lists of a list is the first result of the first list that has one. -/
theorem findSome?_flatMap_each {α β γ : Type} (f : β → Option γ) (g : α → List β)
    (l : List α) :
    (l.flatMap g).findSome? f = l.findSome? fun a => (g a).findSome? f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih]
    cases h : (g a).findSome? f with
    | none => simp only [List.findSome?_cons, h, Option.none_or]
    | some b => simp only [List.findSome?_cons, h, Option.some_or]

/-! ## One place of the search -/

/-- An edge of the Rust binds the labels that its step binds in the specification. -/
theorem unboundEdge_iff {P : Program} {A : Annotations} {parent : Nat}
    {x : eval.heap.Seg × Usize} {s : Segment × Nat} (ok : EdgeOk P A parent x)
    (rep : StepRep x s) (label : Nat) :
    UnboundEdge P A parent label x.1 ↔ label ∉ P.boundBy A parent s.1 := by
  obtain ⟨seg, target⟩ := x
  obtain ⟨step, _⟩ := s
  obtain ⟨same, -⟩ := rep
  cases seg with
  | Application nm =>
    cases step with
    | application n =>
      have hn : nm.val = n := same
      subst hn
      rcases ok with ⟨nm', hx, o, args, app⟩ | ⟨lab, _, _, hx, -⟩
      · have hx' : eval.heap.Seg.Application nm = eval.heap.Seg.Application nm' := hx
        cases hx'
        have app' : P.application A parent nm.val = some (o, .apply target.val nm.val args) := app
        have bound : P.boundBy A parent (.application nm.val) = args.map Prod.fst := by
          simp only [Program.boundBy, app']
        show UnboundEdge P A parent label (.Application nm) ↔
          label ∉ P.boundBy A parent (.application nm.val)
        rw [bound]
        constructor
        · intro free
          exact free.1 nm rfl o target.val args app'
        · intro free
          refine ⟨?_, fun _ h => by cases h⟩
          intro k hk o' d args' h
          cases hk
          rw [app'] at h
          cases h
          exact free
      · have hx' : eval.heap.Seg.Application nm = eval.heap.Seg.Label lab := hx
        cases hx'
    | label _ => exact False.elim same
    | position _ => exact False.elim same
  | Label lab =>
    cases step with
    | label l =>
      have hl : lab.val = l := same
      subst hl
      show UnboundEdge P A parent label (.Label lab) ↔
        label ∉ (P.rowArguments parent lab.val).map Prod.fst
      constructor
      · intro free
        exact free.2 lab rfl
      · intro free
        refine ⟨fun _ h => (by cases h), ?_⟩
        intro r hr
        cases hr
        exact free
    | application _ => exact False.elim same
    | position _ => exact False.elim same
  | Position _ => exact False.elim same

/-- The first missing list of a definition is the label of the member at a place that is a missing
list and is not bound, when no missing list before it is free. -/
theorem membersFirstMissing_some {D : Definition} {bound : List Nat} {i : Nat} {m : MemberDecl}
    (hm : D.members[i]? = some m) (missing : m.MissingList) (free : m.label ∉ bound)
    (prior : ∀ m' ∈ D.members.take i, m'.MissingList → m'.label ∈ bound) :
    D.firstMissing bound = some m.label := by
  unfold Definition.firstMissing
  exact (congrArg (Option.map fun x : MemberDecl => x.label)
    (find?_decide_first (q := fun m' : MemberDecl => m'.MissingList ∧ m'.label ∉ bound)
      (inst := _) D.members i hm (And.intro missing free)
      (fun m' mem h => h.2 (prior m' mem h.1)))).trans (Option.map_some _ _)

/-- A definition has no first missing list when each of its missing lists is bound. -/
theorem membersFirstMissing_none {D : Definition} {bound : List Nat}
    (all : ∀ m ∈ D.members, m.MissingList → m.label ∈ bound) : D.firstMissing bound = none := by
  unfold Definition.firstMissing
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro m mem h
  have h' : m.MissingList ∧ m.label ∉ bound := by simpa using h
  exact h'.2 (all m mem h'.1)

/-- The missing list of a place of the search is the first missing list of its definition that is
free, when the free labels are those that the place does not bind. -/
theorem missingAtSite_first {P : Program} {d l : Nat} {free : Nat → Prop} {bound : List Nat}
    (first : FirstAt P d free l) (hfree : ∀ lab, free lab ↔ lab ∉ bound) :
    P.missingAtSite (d, bound) = some (d, l) := by
  obtain ⟨D, i, m, hd, hm, lab, missing, yes, prior⟩ := first
  subst lab
  have found := membersFirstMissing_some hm missing ((hfree _).mp yes)
    (fun m' mem miss => Classical.byContradiction fun h => prior m' mem miss ((hfree _).mpr h))
  show (P.definitions[d]?).bind (fun D => (D.firstMissing bound).map fun l => (d, l)) =
    some (d, m.label)
  rw [hd, Option.bind_some, found, Option.map_some]

/-- A place of the search has no missing list when its definition has no missing list that is
free. -/
theorem missingAtSite_none {P : Program} {d : Nat} {free : Nat → Prop} {bound : List Nat}
    (clear : ∀ l, ¬MissingAt P d free l) (hfree : ∀ lab, free lab ↔ lab ∉ bound) :
    P.missingAtSite (d, bound) = none := by
  show (P.definitions[d]?).bind (fun D => (D.firstMissing bound).map fun l => (d, l)) = none
  cases hd : P.definitions[d]? with
  | none => rw [Option.bind_none]
  | some D =>
    rw [Option.bind_some, membersFirstMissing_none (fun m mem miss =>
      Classical.byContradiction fun h =>
        clear m.label ⟨D, hd, m, mem, miss, rfl, (hfree _).mpr h⟩), Option.map_none]

/-! ## The places below a definition -/

/-- No place below a definition has a missing list when none of its edges has one. -/
theorem sitesBelow_none {P : Program} {A : Annotations} {parent : Nat}
    {w : List (eval.heap.Seg × Usize)} (valid : ∀ x ∈ w, EdgeOk P A parent x)
    (order : List.Forall₂ StepRep w (P.siteSteps A parent))
    (clear : ∀ d l, ¬MissingOn P A parent w d l) :
    (P.sitesBelow A parent).findSome? P.missingAtSite = none := by
  rw [List.findSome?_eq_none_iff]
  intro t ht
  unfold Program.sitesBelow at ht
  by_cases hsite : Hnf.SiteDef P A parent
  · rw [ite_eq_left hsite] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
    obtain ⟨x, hx, rep⟩ := forall₂_getElem?' order hj
    have mem := List.mem_of_getElem? hx
    exact missingAtSite_none (free := fun label => UnboundEdge P A parent label x.1)
      (fun l miss => clear s.2 l ⟨x, mem, rep.2, miss⟩) (unboundEdge_iff (valid x mem) rep)
  · rw [ite_eq_right hsite] at ht
    cases ht

/-! ## The whole search -/

/-- With no missing list at the root, the first missing list is that of the first definition, by
index, below which a place has one. -/
theorem firstMissingList_below {P : Program} {A : Annotations}
    (noRoot : ∀ l, ¬MissingAt P P.root (fun _ => True) l) :
    P.firstMissingList A =
      (List.range P.definitions.length).findSome? fun parent =>
        (P.sitesBelow A parent).findSome? P.missingAtSite := by
  have root : P.missingAtSite (P.root, []) = none :=
    missingAtSite_none (free := fun _ => True) (bound := []) noRoot (fun _ => by simp)
  unfold Program.firstMissingList Program.listSites
  simp only [List.findSome?_cons, root, findSome?_flatMap_each]

/-- The first missing list of the root is the first missing list of the program. -/
theorem firstMissingList_root {P : Program} {A : Annotations} {l : Nat}
    (first : FirstAt P P.root (fun _ => True) l) : P.firstMissingList A = some (P.root, l) := by
  have root : P.missingAtSite (P.root, []) = some (P.root, l) :=
    missingAtSite_first (free := fun _ => True) (bound := []) first (fun _ => by simp)
  unfold Program.firstMissingList Program.listSites
  simp only [List.findSome?_cons, root]

/-- A program without a missing list at any member has no first missing list. -/
theorem firstMissingList_none {P : Program} {A : Annotations}
    (all : ∀ D ∈ P.definitions, ∀ m ∈ D.members, ¬m.MissingList) :
    P.firstMissingList A = none := by
  unfold Program.firstMissingList
  rw [List.findSome?_eq_none_iff]
  intro s _
  obtain ⟨d, bound⟩ := s
  refine missingAtSite_none (free := fun lab => lab ∉ bound) ?_ (fun _ => Iff.rfl)
  rintro l ⟨D, hd, m, mem, missing, -, -⟩
  exact all D (List.mem_of_getElem? hd) m mem missing

/-- The search of the Rust over the edges of the definitions that have a site finds the first
missing list of the specification: the edges of a definition are its steps in their order, and
the marked definitions are those that have a site. -/
theorem firstMissingList_sites {P : Program} {A : Annotations}
    {edges : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))}
    {sites : alloc.vec.Vec Bool} (elen : edges.val.length = P.definitions.length)
    (valid : ∀ i v, edges.val[i]? = some v → ∀ x ∈ v.val, EdgeOk P A i x)
    (order : ∀ i v, edges.val[i]? = some v → List.Forall₂ StepRep v.val (P.siteSteps A i))
    (mark : ∀ i v, edges.val[i]? = some v → (sites.val[i]? = some true ↔ Hnf.SiteDef P A i))
    (noRoot : ∀ l, ¬MissingAt P P.root (fun _ => True) l) :
    (∀ d l, FirstVisible P A edges sites d l → P.firstMissingList A = some (d, l)) ∧
    ((∀ d l, ¬VisibleMissing P A edges sites d l) → P.firstMissingList A = none) := by
  have clearAt : ∀ j w, edges.val[j]? = some w →
      (sites.val[j]? = some true → ∀ d l, ¬MissingOn P A j w.val d l) →
      (P.sitesBelow A j).findSome? P.missingAtSite = none := by
    intro j w hw clear
    by_cases hsite : Hnf.SiteDef P A j
    · exact sitesBelow_none (valid j w hw) (order j w hw) (clear ((mark j w hw).mpr hsite))
    · unfold Program.sitesBelow
      rw [ite_eq_right hsite, List.findSome?_nil]
  rw [firstMissingList_below noRoot]
  constructor
  · rintro d l ⟨k, v, hv, hs, ⟨i, x, hx, hd, first, before⟩, prior⟩
    have hk : k < P.definitions.length := by
      rw [← elen]
      exact (List.getElem?_eq_some_iff.mp hv).choose
    refine findSome?_first_at _ k k (List.getElem?_range hk) ?_ ?_
    · show (P.sitesBelow A k).findSome? P.missingAtSite = some (d, l)
      obtain ⟨s, hstep, rep⟩ := forall₂_getElem?_left (order k v hv) hx
      have target : s.2 = d := rep.2.symm.trans hd
      unfold Program.sitesBelow
      rw [ite_eq_left ((mark k v hv).mp hs)]
      refine findSome?_first_at _ i (s.2, P.boundBy A k s.1) ?_ ?_ ?_
      · rw [List.getElem?_map, hstep, Option.map_some]
      · rw [target]
        exact missingAtSite_first first
          (unboundEdge_iff (valid k v hv x (List.mem_of_getElem? hx)) rep)
      · intro j hj c hc
        rw [List.getElem?_map] at hc
        obtain ⟨s', hstep', rfl⟩ := Option.map_eq_some_iff.mp hc
        obtain ⟨x', hx', rep'⟩ := forall₂_getElem?' (order k v hv) hstep'
        have mem' : x' ∈ v.val.take i :=
          List.mem_of_getElem? ((List.getElem?_take_of_lt hj).trans hx')
        exact missingAtSite_none (free := fun label => UnboundEdge P A k label x'.1)
          (fun l' miss => before s'.2 l' ⟨x', mem', rep'.2, miss⟩)
          (unboundEdge_iff (valid k v hv x' (List.mem_of_getElem? hx')) rep')
    · intro j hj c hc
      have hjn : j < P.definitions.length := Nat.lt_trans hj hk
      have hjl : j < edges.val.length := by
        rw [elen]
        exact hjn
      rw [List.getElem?_range hjn] at hc
      cases hc
      exact clearAt j _ (List.getElem?_eq_getElem hjl)
        (fun marked => prior j hj _ (List.getElem?_eq_getElem hjl) marked)
  · intro clear
    rw [List.findSome?_eq_none_iff]
    intro j hj
    have hjl : j < edges.val.length := by
      rw [elen]
      exact List.mem_range.mp hj
    exact clearAt j _ (List.getElem?_eq_getElem hjl)
      (fun marked d l miss => clear d l ⟨j, _, List.getElem?_eq_getElem hjl, marked, miss⟩)

end Lemma.Link.RoomUnit
