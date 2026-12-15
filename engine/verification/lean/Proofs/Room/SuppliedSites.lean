module
public import Specification.Ir.Room

/-! A catalogue of factor paths. A concrete prefix can be supplied by the existing concrete
frame count. Every continuation starts with an identified row label and position zero, followed
by zero or more named applications. The catalogue keeps full keys, including the list label. -/

@[expose] public section

namespace Lemma.Ir.Room.SuppliedSites

open Classical

def appsTo (g : Nat) (os : List (Expr × Nat × Bool × Ann)) : List Nat :=
  os.filterMap fun o => match o.1 with
    | .apply f name _ => if f = g then some name else none
    | _ => none

theorem appsTo_length (g : Nat) (os : List (Expr × Nat × Bool × Ann)) :
    (appsTo g os).length = (os.filterMap fun o => match o.1 with
      | .apply f _ _ => some f
      | _ => none).count g := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rcases o with ⟨e, rest⟩
    simp only [appsTo] at ih ⊢
    cases e <;> simp only [List.filterMap_cons, ih]
    split <;> rename_i h <;> simp_all [eq_comm]

/-- The suffixes of site steps from `p` to `g`. Each row member contributes its own
label, even when several members share a row definition. -/
noncomputable def steps (P : Program) (A : Annotations) (row : Bool) (p g : Nat) : List Key :=
  match P.definitions[p]? with
  | none => []
  | some D =>
    if row then
      (D.members.filter fun m => decide (m.expr.IsGiven ∧
        (m.ty = .list (.inst {g}) ∨ m.ty = .list (.row g)))).map fun m => [.label m.label, .position 0]
    else (appsTo g (D.occs A p 0)).map fun name => [.application name]

theorem steps_length (P : Program) (A : Annotations) (row : Bool) (p g : Nat) :
    (steps P A row p g).length = (if row then rowMembers P else siteApps P A) p g := by
  cases row <;> cases h : P.definitions[p]? <;> simp [steps, h, rowMembers, siteApps, appsTo_length]
  congr 2

/-- Extend every parent key by each step into the target definition. -/
noncomputable def children (P : Program) (A : Annotations) (row : Bool)
    (parents : Nat → List Key) (g : Nat) : List Key :=
  (List.range P.definitions.length).flatMap fun p =>
    (parents p).flatMap fun k => (steps P A row p g).map (k ++ ·)

theorem children_length (P : Program) (A : Annotations) (row : Bool)
    {parents : Nat → List Key} {F : Nat → Nat} (h : ∀ p, (parents p).length ≤ F p) (g : Nat) :
    (children P A row parents g).length ≤
      siteChildren P.definitions.length (if row then rowMembers P else siteApps P A) F g := by
  unfold children siteChildren
  rw [List.length_flatMap]
  apply List.sum_le_sum
  intro p _
  simp only [List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, steps_length]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right ((if row then rowMembers P else siteApps P A) p g) (h p)

/-- The application chains starting at the new rows. -/
noncomputable def applications (P : Program) (A : Annotations) (seeds : Nat → List Key) :
    Nat → Nat → List Key
  | 0 => fun _ => []
  | k + 1 => fun g => seeds g ++ children P A false (applications P A seeds k) g

theorem applications_length (P : Program) (A : Annotations) {seeds : Nat → List Key}
    {S : Nat → Nat} (hs : ∀ g, (seeds g).length ≤ S g) (k g : Nat) :
    (applications P A seeds k g).length ≤ siteApplications P.definitions.length (siteApps P A) S k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [applications, List.length_append, siteApplications]
    exact Nat.add_le_add (hs g) (children_length P A false ih g)

/-- Concrete keys together with the nonconcrete paths at each row depth. -/
noncomputable def keys (P : Program) (A : Annotations) (concrete : Nat → List Key) :
    Nat → Nat → List Key
  | 0 => concrete
  | k + 1 => fun g => concrete g ++ applications P A (children P A true (keys P A concrete k))
      P.definitions.length g

theorem keys_length (P : Program) (A : Annotations) (N : Nat) {concrete : Nat → List Key}
    (hc : ∀ g, (concrete g).length ≤ P.framesOf A N g) (k g : Nat) :
    (keys P A concrete k g).length ≤ siteLayers P A N k g := by
  induction k generalizing g with
  | zero => exact hc g
  | succ k ih =>
    rw [keys, List.length_append, siteLayers]
    exact Nat.add_le_add (hc g) (applications_length P A (children_length P A true ih) _ g)

/-- A chain of named applications after the last unknown row. -/
inductive AppTail (P : Program) (A : Annotations) (d : Nat) (k : Key) :
    Nat → Key → Nat → Prop where
  | start : AppTail P A d k d k 0
  | next {p parent g suffix t} (before : AppTail P A d k p parent t)
      (hp : p < P.definitions.length) (edge : suffix ∈ steps P A false p g) :
      AppTail P A d k g (parent ++ suffix) (t + 1)

theorem mem_children {P : Program} {A : Annotations} {row : Bool} {parents : Nat → List Key}
    {p g : Nat} {k suffix : Key} (hp : p < P.definitions.length) (hk : k ∈ parents p)
    (he : suffix ∈ steps P A row p g) : k ++ suffix ∈ children P A row parents g :=
  List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
    List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨suffix, he, rfl⟩⟩⟩

theorem AppTail.mem {P : Program} {A : Annotations} {d g t : Nat} {k last : Key}
    {seeds : Nat → List Key} (tail : AppTail P A d k g last t) (hk : k ∈ seeds d)
    {fuel : Nat} (ht : t < fuel) : last ∈ applications P A seeds fuel g := by
  induction tail generalizing fuel with
  | start =>
    cases fuel with
    | zero => omega
    | succ fuel => exact List.mem_append_left _ hk
  | next before hp edge ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      exact List.mem_append_right _ (mem_children hp (ih (by omega)) edge)

/-- A concrete start, or another identified zero row and its application suffix. Depth counts
only the zero rows. The number of applications after the last row is strictly below the number
of definitions, by the planner's application ordering. -/
inductive Route (P : Program) (A : Annotations) (concrete : Nat → List Key) :
    Nat → Nat → Key → Prop where
  | known {d k} (hk : k ∈ concrete d) : Route P A concrete 0 d k
  | row {j p parent d suffix g last t} (before : Route P A concrete j p parent)
      (hp : p < P.definitions.length) (edge : suffix ∈ steps P A true p d)
      (tail : AppTail P A d (parent ++ suffix) g last t) (ht : t < P.definitions.length) :
      Route P A concrete (j + 1) g last

theorem Route.mem {P : Program} {A : Annotations} {concrete : Nat → List Key}
    {j g : Nat} {last : Key} (route : Route P A concrete j g last) {N : Nat} (hj : j ≤ N) :
    last ∈ keys P A concrete N g := by
  induction route generalizing N with
  | known hk =>
    cases N with
    | zero => exact hk
    | succ N => exact List.mem_append_left _ hk
  | row before hp edge tail ht ih =>
    cases N with
    | zero => omega
    | succ N =>
      exact List.mem_append_right _ (tail.mem (mem_children hp (ih (by omega)) edge) ht)

/-- The immediate read keys of an instance, one per application name and row-list label. -/
noncomputable def localParts (P : Program) (A : Annotations) (d : Nat) : List Segment :=
  match P.definitions[d]? with
  | none => []
  | some D => (D.names A d).map Segment.application ++
      (D.members.filter fun m => decide (∃ g, m.expr.IsGiven ∧
        (m.ty = .list (.inst {g}) ∨ m.ty = .list (.row g)))).map fun m => .label m.label

theorem localParts_length (P : Program) (A : Annotations) (d : Nat) :
    (localParts P A d).length = appsOf P A d + rowLists P d := by
  unfold localParts appsOf rowLists
  cases P.definitions[d]? with
  | none => rfl
  | some D =>
    simp only [List.length_append, List.length_map, Nat.add_right_cancel_iff, Definition.names,
      List.length_filterMap_eq_countP, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro o _
    cases o.1 <;> rfl

/-- The slots in a record reached by factors of a supplied amount. A path read names an
application or a list at an instance. A size read names the instance and both unit indices. -/
noncomputable def readSlots (P : Program) (A : Annotations) (N d l : Nat)
    (concrete : Nat → List Key) :
    List (Sum Key (Key × Nat × Nat)) :=
  let K := keys P A concrete N
  ((Hnf.nameableUnits P A d l).flatMap fun u =>
    (K u.1).map fun k => .inr (k, u.2)) ++
  (List.range P.definitions.length).flatMap fun q =>
    (K q).flatMap fun k => (localParts P A q).map fun s => .inl (k ++ [s])

theorem path_mem_readSlots {P : Program} {A : Annotations} {N d l j g : Nat}
    {concrete : Nat → List Key} {k : Key} {s : Segment} (h : Route P A concrete j g k)
    (hj : j ≤ N) (hg : g < P.definitions.length) (hs : s ∈ localParts P A g) :
    .inl (k ++ [s]) ∈ readSlots P A N d l concrete :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg,
    List.mem_flatMap.mpr ⟨k, h.mem hj, List.mem_map.mpr ⟨s, hs, rfl⟩⟩⟩)

theorem size_mem_readSlots {P : Program} {A : Annotations} {N d l j g m u : Nat}
    {concrete : Nat → List Key} {k : Key} (h : Route P A concrete j g k)
    (hj : j ≤ N) (hu : (g, m, u) ∈ Hnf.nameableUnits P A d l) :
    .inr (k, m, u) ∈ readSlots P A N d l concrete :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨(g, m, u), hu,
    List.mem_map.mpr ⟨k, h.mem hj, rfl⟩⟩)

/-- The number of available slots, retaining list identity throughout every key. -/
theorem readSlots_length {P : Program} {A : Annotations} {N d l : Nat}
    {m : MemberDecl} (hm : (P.definitions[d]?).bind (·.member l) = some m)
    (ha : (Hnf.amountDim m.ty).isSome = true) {concrete : Nat → List Key}
    (hc : ∀ g, (concrete g).length ≤ P.framesOf A N g)
    : (readSlots P A N d l concrete).length ≤ supRd P A N d l := by
  rw [supRd, hm]
  simp only [ha, ↓reduceIte]
  unfold readSlots unitPlaces pathPlaces
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  apply Nat.add_le_add
  · exact List.sum_le_sum fun u _ => by simpa [siteFrames] using keys_length P A N hc N u.1
  · apply List.sum_le_sum
    intro g _
    simp only [List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat]
    exact Nat.mul_le_mul (keys_length P A N hc N g) (localParts_length P A g).le

/-- The finite place cover used by the occurrence bound. Decode each path or size slot at
its full key. Callers need membership for their reads, including stopped walks at empty lists. -/
theorem readCover_card {P : Program} {A : Annotations} {N d l : Nat}
    {m : MemberDecl} (hm : (P.definitions[d]?).bind (·.member l) = some m)
    (ha : (Hnf.amountDim m.ty).isSome = true) {concrete : Nat → List Key}
    (hc : ∀ g, (concrete g).length ≤ P.framesOf A N g)
    (decode : Sum Key (Key × Nat × Nat) → Option Place) :
    ((readSlots P A N d l concrete).filterMap decode).toFinset.card ≤ supRd P A N d l :=
  (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (readSlots_length hm ha hc))

/-- The same slot bound on the distinct reads of a finished record. -/
theorem distinct_reads_le {P : Program} {A : Annotations} {N d l : Nat}
    {m : MemberDecl} (hm : (P.definitions[d]?).bind (·.member l) = some m)
    (ha : (Hnf.amountDim m.ty).isSome = true) {concrete : Nat → List Key}
    (hc : ∀ g, (concrete g).length ≤ P.framesOf A N g)
    (decode : Sum Key (Key × Nat × Nat) → Option Place) {reads : List Place} (hn : reads.Nodup)
    (hcover : reads ⊆ (readSlots P A N d l concrete).filterMap decode) :
    reads.length ≤ supRd P A N d l :=
  (hn.length_le_of_subset hcover).trans ((List.length_filterMap_le _ _).trans (readSlots_length hm ha hc))

end Lemma.Ir.Room.SuppliedSites
