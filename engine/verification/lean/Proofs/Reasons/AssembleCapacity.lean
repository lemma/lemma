module
public import Specification.Ir.Reports
public import Specification.Ir.Representable
public import Proofs.Reasons.LengthsCount

/-! The reports of a representable program are fewer than 2^40. A report is fixed by its spot, its
kind and its reason (the flag `secondary` is that of `Spot.Secondary`), and every such triple of a
report is in a list of candidates of the program: the flat reasons of each spot, the indexed reasons
of each table and definition, and for each root of a definition the reasons that carry a path, at
every path of its evidence. The candidates are at most 9 + 6 measures + 8 definitions + 3 tables
+ 24 nodes of the evidence, each below 2^32. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link.Cap

open Classical

/-! ## The paths of the evidence -/

mutual
/-- Every path of a tree of evidence, the root `[]` first. -/
def annPaths : Ann → List (List Nat)
  | .node _ _ _ _ ps => [] :: annPathsFrom 0 ps
/-- The paths into a list of parts, the first at index `i`. -/
def annPathsFrom : Nat → List Ann → List (List Nat)
  | _, [] => []
  | i, p :: ps => (annPaths p).map (i :: ·) ++ annPathsFrom (i + 1) ps
end

mutual
theorem annPaths_length : (a : Ann) → (annPaths a).length = annSize a
  | .node _ _ _ _ ps => by
    simp only [annPaths, annSize, List.length_cons, annPathsFrom_length 0 ps]
    omega
theorem annPathsFrom_length : (i : Nat) → (ps : List Ann) → (annPathsFrom i ps).length = annSizes ps
  | _, [] => by simp [annPathsFrom, annSizes]
  | i, p :: ps => by
    simp only [annPathsFrom, annSizes, List.length_append, List.length_map, annPaths_length p,
      annPathsFrom_length (i + 1) ps]
end

mutual
theorem cap_annSize_eq_size : (a : Ann) → annSize a = a.size
  | .node r l n t ps => by
    rw [annSize, Ann.size, List.attach_map_val (l := ps) (f := Ann.size), cap_annSizes_eq ps]
theorem cap_annSizes_eq : (ps : List Ann) → annSizes ps = (ps.map Ann.size).sum
  | [] => rfl
  | p :: ps => by
    simp only [annSizes, cap_annSize_eq_size p, cap_annSizes_eq ps, List.map_cons, List.sum_cons]
end

theorem annPaths_length_size (a : Ann) : (annPaths a).length = a.size := by
  rw [annPaths_length, cap_annSize_eq_size]

theorem cap_size_pos (a : Ann) : 1 ≤ a.size := by
  rw [← cap_annSize_eq_size]; exact annSize_pos a

theorem annPathsFrom_mem (ns : List Nat) (y : Ann) (hy : ns ∈ annPaths y) :
    ∀ (ps : List Ann) (k i : Nat), ps[i]? = some y → (k + i) :: ns ∈ annPathsFrom k ps := by
  intro ps
  induction ps with
  | nil => intro k i h; simp at h
  | cons p ps ih =>
    intro k i h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [annPathsFrom, List.mem_append, List.mem_map]
      exact Or.inl ⟨ns, hy, by simp⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih (k + 1) i h
      simp only [annPathsFrom, List.mem_append]
      refine Or.inr ?_
      have e : k + (i + 1) = k + 1 + i := by omega
      rw [e]
      exact this

/-- A path of the evidence is in `annPaths`. -/
theorem annPath_mem : ∀ (ns : List Nat) (a : Ann), AnnPath a ns → ns ∈ annPaths a
  | [], a, _ => by cases a; simp [annPaths]
  | i :: ns, a, h => by
    obtain ⟨y, hy, hp⟩ := h
    cases a with
    | node r l n t ps =>
      have := annPathsFrom_mem ns y (annPath_mem ns y hp) ps 0 i hy
      simp only [Nat.zero_add] at this
      simp only [annPaths, List.mem_cons]
      exact Or.inr this

/-- A walk whose step goes to a part of the evidence is a path of the evidence. -/
theorem walk_ann_annPath {C N : Type} (step : C → N → Nat → C → N → Prop) (g : N → Ann)
    (hs : ∀ c n i c' n', step c n i c' n' → (g n).parts[i]? = some (g n')) :
    ∀ (ns : List Nat) (c : C) (n : N) (c' : C) (n' : N), Walk step ns c n c' n' →
      AnnPath (g n) ns
  | [], _, _, _, _, _ => trivial
  | i :: ns, c, n, c', n', h => by
    obtain ⟨c₁, n₁, hst, hw⟩ := h
    exact ⟨g n₁, hs c n i c₁ n₁ hst, walk_ann_annPath step g hs ns c₁ n₁ c' n' hw⟩

theorem cap_fits_part {a : Ann} {e : Expr} (hf : Ann.Fits a e) {i : Nat} {p : Expr}
    (hp : e.parts[i]? = some p) : ∃ q, a.parts[i]? = some q ∧ Ann.Fits q p := by
  cases hf with
  | node hl h =>
    have hi : i < a.parts.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hp).1
    refine ⟨a.parts[i], by simp, h (a.parts[i], p) ?_⟩
    rw [List.mem_iff_getElem?]
    exact ⟨i, List.getElem?_zip_eq_some.mpr ⟨by simp, hp⟩⟩

/-- A walk over an expression alone whose step goes to a part, from an expression that its evidence
fits, is a path of the evidence. -/
theorem walk_fits_annPath {C : Type} (step : C → Expr → Nat → C → Expr → Prop)
    (hs : ∀ c e i c' p, step c e i c' p → e.parts[i]? = some p) :
    ∀ (ns : List Nat) (c : C) (e : Expr) (c' : C) (x : Expr) (a : Ann), Walk step ns c e c' x →
      Ann.Fits a e → AnnPath a ns
  | [], _, _, _, _, _, _, _ => trivial
  | i :: ns, c, e, c', x, a, h, hf => by
    obtain ⟨c₁, p, hst, hw⟩ := h
    obtain ⟨q, hq, hfq⟩ := cap_fits_part hf (hs c e i c₁ p hst)
    exact ⟨q, hq, walk_fits_annPath step hs ns c₁ p c' x q hw hfq⟩

theorem annStep_annPath {ns : List Nat} {b : Bool} {e : Expr} {a : Ann} {b' : Bool} {n : Expr × Ann}
    (h : Walk Expr.AnnStep ns b (e, a) b' n) : ns ∈ annPaths a :=
  annPath_mem ns a (walk_ann_annPath Expr.AnnStep Prod.snd (fun _ _ _ _ _ h => h.2.1) ns _ _ _ _ h)

theorem nameStep_annPath (P : Program) {ns : List Nat} {Γ Γ' : Scope} {e x : Expr} {a : Ann}
    (h : Walk P.NameStep ns Γ e Γ' x) (hf : Ann.Fits a e) : ns ∈ annPaths a :=
  annPath_mem ns a (walk_fits_annPath P.NameStep (fun _ _ _ _ _ h => h.1) ns _ _ _ _ a h hf)

theorem noTypeAt_annPath (P : Program) {ns : List Nat} {Γ : Scope} {e : Expr} {a : Ann}
    (h : Typed.NoTypeAt P Γ e ns) (hf : Ann.Fits a e) : ns ∈ annPaths a := by
  obtain ⟨-, Γ', x, hw, -⟩ := h
  exact annPath_mem ns a (walk_fits_annPath P.TypeStep (fun _ _ _ _ _ h => h.1) ns _ _ _ _ a hw hf)

theorem rankFailsAt_annPath (P : Program) (A : Annotations) {ns : List Nat} {Γ : Scope} {e : Expr}
    {a : Ann} (h : Ranked.FailsAt P A Γ e a ns) : ns ∈ annPaths a := by
  obtain ⟨-, c, n, hw, -⟩ := h
  exact annPath_mem ns a
    (walk_ann_annPath P.RankStep Prod.snd (fun _ _ _ _ _ h => h.2.1) ns _ _ _ _ hw)

theorem longFailsAt_annPath (P : Program) (A : Annotations) {N d : Nat} {ns : List Nat} {e : Expr}
    {a : Ann} (h : Long.FailsAt P A N d e a ns) : ns ∈ annPaths a :=
  annPath_mem ns a (failsAt_annPath P A N d e a ns h)

theorem annFailsAt_annPath {R : Unit → Ann → Prop} {ns : List Nat} {a : Ann}
    (h : Walk.FailsAt Ann.Step R () a ns) : ns ∈ annPaths a := by
  obtain ⟨-, c, n, hw, -⟩ := h
  exact annPath_mem ns a (walk_ann_annPath Ann.Step id (fun _ _ _ _ _ h => h) ns _ _ _ _ hw)

/-! ## The candidates -/

/-- A spot, a kind and a reason: what fixes a report of `Reports`. -/
abbrev Cand := Spot × Rejection × Reason

/-- The key of a report. -/
def reportKey (r : Report) : Cand := (r.spot, r.kind, r.reason)

/-- The reasons at a spot for a kind. -/
def flatAt (s : Spot) (k : Rejection) (cs : List Reason) : List Cand := cs.map fun c => (s, k, c)

/-- The spot of a root of the definition `d`. -/
def rootSpot (d : Nat) : Root → Spot
  | .member l => .member d l
  | .size m u => .size d m u

/-- The reasons that carry the path `ns` of the root `r` of the definition `d`. -/
def pathCands (d : Nat) (r : Root) (ns : List Nat) : List Cand :=
  flatAt (rootSpot d r) .scope [.annotationShape ns, .unresolvedName ns, .unknownDefinition ns,
    .duplicateArgument ns, .argumentNotGiven ns, .applicationOpen ns] ++
  [(rootSpot d r, .ranking, .rank ns), (rootSpot d r, .typing, .noType ns),
    (rootSpot d r, .typing, .sizeNoType ns), (rootSpot d r, .lengths, .length ns),
    (.program, .size, .tooManyOperands d r ns), (.program, .size, .lengthTooLong d r ns)]

/-- The reasons with a path of the root `r` of the definition `d` with the evidence `a`. -/
def rootCands (d : Nat) (r : Root) (a : Ann) : List Cand := (annPaths a).flatMap (pathCands d r)

/-- The candidates of the member `l` of the definition `d`. -/
def memberCands (A : Annotations) (d l : Nat) : List Cand :=
  rootCands d (.member l) (A.member d l) ++
  flatAt (.member d l) .typing [.declaredTypeNotWellFormed, .rowMemberType, .rowFallbackNotEmpty,
    .declaredTypeMismatch, .givenNotWhole, .givenLabelMismatch, .instanceNotBound,
    .requestMakesInstance, .aboutMissing, .givenAboutOther] ++
  [(.member d l, .lengths, .total), (.program, .steps, .unitSpanTooLarge d l)]

/-- The candidates of the size of the unit `u` of the measure `m` of the definition `d`. -/
def sizeCands (A : Annotations) (d m u : Nat) : List Cand :=
  rootCands d (.size m u) (A.size d m u) ++ [(.size d m u, .ranking, .unitRank)] ++
  flatAt (.size d m u) .typing [.sizeTypeMismatch, .sizeNotPositive, .sizeReadsGiven,
    .sizeNotFactorForm]

/-- The candidates of the definition `D` at the index `d`: its own, those of the program about it,
and those of its members and units. -/
def defCands (A : Annotations) (d : Nat) (D : Definition) : List Cand :=
  [(.definition d, .scope, .duplicateName)] ++
  flatAt (.definition d) .typing [.duplicateMemberLabel, .duplicateTableMeasure,
    .duplicateKeyLabel, .keyMemberMissing, .keyNotPart, .keyPartRange] ++
  (List.range D.tables.length).flatMap (fun i =>
    [(.definition d, .typing, .tableMeasureOutOfRange i),
      (.definition d, .typing, .duplicateUnitName i), (.program, .size, .tooManyRows d i)]) ++
  [(.program, .size, .tooManyMembers d)] ++
  D.members.flatMap (fun m => memberCands A d m.label) ++
  D.tables.flatMap (fun t => t.rows.flatMap fun r => sizeCands A d t.measure r.name)

/-- The candidates of the program as a whole. -/
def progCands : List Cand :=
  [(.program, .scope, .cycle), (.program, .typing, .rootOutOfRange)] ++
  flatAt .program .size [.tooManyDefinitions, .tooManyMeasures, .tooManyOccurrences,
    .tooManyBodyOccurrences] ++
  flatAt .program .steps [.boundAboveSteps, .boundAboveLongest, .roomAboveLimit]

/-- The candidates of a measure. -/
def measureCands (i : Nat) : List Cand :=
  flatAt (.measure i) .typing [.factorOutOfRange, .factorExponentZero, .measureCycle,
    .dimensionEmpty, .dimensionTooLarge, .ownNotLinked]

/-- Every candidate of the program. -/
def cands (P : Program) (A : Annotations) : List Cand :=
  progCands ++ (List.range P.measures.length).flatMap measureCands ++
    P.definitions.zipIdx.flatMap (fun p => defCands A p.2 p.1)

/-! ## Every report is a candidate -/

theorem cap_member_some {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem mem_cands_def {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    (hD : P.definitions[d]? = some D) {x : Cand} (hx : x ∈ defCands A d D) : x ∈ cands P A :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, hx⟩)

theorem mem_defCands_member {A : Annotations} {d : Nat} {D : Definition} {m : MemberDecl}
    (hm : m ∈ D.members) {x : Cand} (hx : x ∈ memberCands A d m.label) : x ∈ defCands A d D := by
  unfold defCands
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hm, hx⟩))

theorem mem_defCands_size {A : Annotations} {d : Nat} {D : Definition} {t : Table} {r : UnitRow}
    (ht : t ∈ D.tables) (hr : r ∈ t.rows) {x : Cand} (hx : x ∈ sizeCands A d t.measure r.name) :
    x ∈ defCands A d D := by
  unfold defCands
  exact List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨r, hr, hx⟩⟩)

theorem mem_rootCands {d : Nat} {r : Root} {a : Ann} {ns : List Nat} (hns : ns ∈ annPaths a)
    {x : Cand} (hx : x ∈ pathCands d r ns) : x ∈ rootCands d r a :=
  List.mem_flatMap.mpr ⟨ns, hns, hx⟩

theorem mem_member_root {A : Annotations} {d l : Nat} {ns : List Nat}
    (hns : ns ∈ annPaths (A.member d l)) {x : Cand} (hx : x ∈ pathCands d (.member l) ns) :
    x ∈ memberCands A d l := by
  unfold memberCands
  exact List.mem_append_left _ (List.mem_append_left _ (mem_rootCands hns hx))

theorem mem_size_root {A : Annotations} {d m u : Nat} {ns : List Nat}
    (hns : ns ∈ annPaths (A.size d m u)) {x : Cand} (hx : x ∈ pathCands d (.size m u) ns) :
    x ∈ sizeCands A d m u := by
  unfold sizeCands
  exact List.mem_append_left _ (List.mem_append_left _ (mem_rootCands hns hx))

/-- The scope reasons of an expression with the evidence `a` are at paths of `a`. -/
theorem scopeFails_mem (P : Program) (d : Nat) (e : Expr) (a : Ann) (c : Reason)
    (hc : P.ScopeFails A d e a c) (hw : c.WalksExpression → Ann.Fits a e) :
    ∃ ns, ns ∈ annPaths a ∧ (c = .annotationShape ns ∨ c = .unresolvedName ns ∨
      c = .unknownDefinition ns ∨ c = .duplicateArgument ns ∨ c = .argumentNotGiven ns ∨
      c = .applicationOpen ns) := by
  cases c <;> simp only [Program.ScopeFails] at hc
  case annotationShape ns =>
    obtain ⟨-, c, n, hwk, -⟩ := hc
    exact ⟨ns, annStep_annPath hwk, by simp⟩
  case unresolvedName ns =>
    obtain ⟨Γ, x, hwk, -⟩ := hc
    exact ⟨ns, nameStep_annPath P hwk (hw trivial), by simp⟩
  case unknownDefinition ns =>
    rcases hc with ⟨Γ, x, f, n, args, hwk, -⟩ | ⟨b, x, xa, f, n, args, hwk, -⟩
    · exact ⟨ns, nameStep_annPath P hwk (hw trivial), by simp⟩
    · exact ⟨ns, annStep_annPath hwk, by simp⟩
  case duplicateArgument ns =>
    obtain ⟨Γ, x, f, n, args, hwk, -⟩ := hc
    exact ⟨ns, nameStep_annPath P hwk (hw trivial), by simp⟩
  case argumentNotGiven ns =>
    obtain ⟨Γ, x, f, n, args, hwk, -⟩ := hc
    exact ⟨ns, nameStep_annPath P hwk (hw trivial), by simp⟩
  case applicationOpen ns =>
    obtain ⟨x, xa, f, n, args, hwk, -⟩ := hc
    exact ⟨ns, annStep_annPath hwk, by simp⟩

theorem member_mem (P : Program) (A : Annotations) (L : Limits) (d l : Nat) (k : Rejection)
    (c : Reason) (hf : Spot.Fails P A L k (.member d l) c)
    (hw : c.WalksExpression → Spot.RootFits P A (.member d l)) :
    (Spot.member d l, k, c) ∈ cands P A := by
  have key : ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      (Spot.member d l, k, c) ∈ memberCands A d l := by
    cases k <;> simp only [Spot.Fails] at hf
    · obtain ⟨D, m, hD, hm, hc⟩ := hf
      refine ⟨D, m, hD, hm, ?_⟩
      obtain ⟨ns, hns, hcs⟩ := scopeFails_mem P d m.expr _ c hc (fun h => hw h D m hD hm)
      refine mem_member_root hns ?_
      rcases hcs with h | h | h | h | h | h <;> subst h <;> simp [pathCands, flatAt, rootSpot]
    · obtain ⟨D, m, hD, hm, hc⟩ := hf
      refine ⟨D, m, hD, hm, ?_⟩
      cases c <;> simp only [Program.RankFails] at hc
      exact mem_member_root (rankFailsAt_annPath P A hc) (by simp [pathCands, rootSpot])
    · obtain ⟨D, m, hD, hm, hc⟩ := hf
      refine ⟨D, m, hD, hm, ?_⟩
      cases c <;> simp only [Program.MemberFails] at hc
      case noType ns =>
        exact mem_member_root (noTypeAt_annPath P hc (hw trivial D m hD hm))
          (by simp [pathCands, rootSpot])
      all_goals simp [memberCands, flatAt]
    · obtain ⟨D, m, hD, hm, hc⟩ := hf
      refine ⟨D, m, hD, hm, ?_⟩
      rcases hc with ⟨ns, rfl, hl⟩ | ⟨rfl, -⟩
      · exact mem_member_root (longFailsAt_annPath P A hl) (by simp [pathCands, rootSpot])
      · simp [memberCands]
  obtain ⟨D, m, hD, hm, hx⟩ := key
  obtain ⟨hmm, rfl⟩ := cap_member_some hm
  exact mem_cands_def hD (mem_defCands_member hmm hx)

theorem size_mem (P : Program) (A : Annotations) (L : Limits) (d mu u : Nat) (k : Rejection)
    (c : Reason) (hf : Spot.Fails P A L k (.size d mu u) c)
    (hw : c.WalksExpression → Spot.RootFits P A (.size d mu u)) :
    (Spot.size d mu u, k, c) ∈ cands P A := by
  have key : ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = mu ∧ r ∈ t.rows ∧
      r.name = u ∧ (Spot.size d mu u, k, c) ∈ sizeCands A d mu u := by
    cases k <;> simp only [Spot.Fails] at hf
    · obtain ⟨D, t, r, hD, ht, htm, hr, hru, hc⟩ := hf
      refine ⟨D, t, r, hD, ht, htm, hr, hru, ?_⟩
      obtain ⟨ns, hns, hcs⟩ :=
        scopeFails_mem P d r.size _ c hc (fun h => hw h D t r hD ht htm hr hru)
      refine mem_size_root hns ?_
      rcases hcs with h | h | h | h | h | h <;> subst h <;> simp [pathCands, flatAt, rootSpot]
    · obtain ⟨D, t, r, hD, ht, htm, hr, hru, hc⟩ := hf
      refine ⟨D, t, r, hD, ht, htm, hr, hru, ?_⟩
      rcases hc with hc | ⟨rfl, -⟩
      · cases c <;> simp only [Program.RankFails] at hc
        exact mem_size_root (rankFailsAt_annPath P A hc) (by simp [pathCands, rootSpot])
      · simp [sizeCands]
    · obtain ⟨D, t, r, hD, ht, htm, hr, hru, hc⟩ := hf
      refine ⟨D, t, r, hD, ht, htm, hr, hru, ?_⟩
      cases c <;> simp only [Program.SizeFails] at hc
      case sizeNoType ns =>
        exact mem_size_root (noTypeAt_annPath P hc (hw trivial D t r hD ht htm hr hru))
          (by simp [pathCands, rootSpot])
      all_goals simp [sizeCands, flatAt]
    · obtain ⟨D, t, r, hD, ht, htm, hr, hru, ns, rfl, hl⟩ := hf
      exact ⟨D, t, r, hD, ht, htm, hr, hru,
        mem_size_root (longFailsAt_annPath P A hl) (by simp [pathCands, rootSpot])⟩
  obtain ⟨D, t, r, hD, ht, rfl, hr, rfl, hx⟩ := key
  exact mem_cands_def hD (mem_defCands_size ht hr hx)

theorem program_mem (P : Program) (A : Annotations) (L : Limits) (k : Rejection) (c : Reason)
    (hf : Spot.Fails P A L k .program c) : (Spot.program, k, c) ∈ cands P A := by
  have hp : ∀ x ∈ progCands, x ∈ cands P A := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ hx)
  cases k <;> simp only [Spot.Fails] at hf
  · obtain ⟨rfl, -⟩ := hf; exact hp _ (by simp [progCands])
  · obtain ⟨rfl, -⟩ := hf; exact hp _ (by simp [progCands])
  · cases c <;> simp only [Program.TooLargeFails] at hf
    case tooManyMembers d =>
      obtain ⟨D, hD, -⟩ := hf
      exact mem_cands_def hD (by simp [defCands])
    case tooManyRows d i =>
      obtain ⟨D, t, hD, ht, -⟩ := hf
      have hi : i < D.tables.length := (List.getElem?_eq_some_iff.mp ht).1
      refine mem_cands_def hD ?_
      unfold defCands
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))))
    case tooManyOperands d r ns =>
      obtain ⟨D, e, a, hD, hr, b, x, xa, hwk, -⟩ := hf
      have hns := annStep_annPath hwk
      refine mem_cands_def hD ?_
      cases r with
      | member l =>
        obtain ⟨m, hm, rfl, -, rfl⟩ := hr
        exact mem_defCands_member hm (mem_member_root hns (by simp [pathCands]))
      | size mu u =>
        obtain ⟨t, ht, rfl, r, hr, rfl, -, rfl⟩ := hr
        exact mem_defCands_size ht hr (mem_size_root hns (by simp [pathCands]))
    case lengthTooLong d r ns =>
      obtain ⟨D, e, a, hD, hr, hl⟩ := hf
      have hns := annFailsAt_annPath hl
      refine mem_cands_def hD ?_
      cases r with
      | member l =>
        obtain ⟨m, hm, rfl, -, rfl⟩ := hr
        exact mem_defCands_member hm (mem_member_root hns (by simp [pathCands]))
      | size mu u =>
        obtain ⟨t, ht, rfl, r, hr, rfl, -, rfl⟩ := hr
        exact mem_defCands_size ht hr (mem_size_root hns (by simp [pathCands]))
    all_goals exact hp _ (by simp [progCands, flatAt])
  · rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨d, l, D, m, -, rfl, hD, hm, -⟩
    · exact hp _ (by simp [progCands, flatAt])
    · exact hp _ (by simp [progCands, flatAt])
    · exact hp _ (by simp [progCands, flatAt])
    · obtain ⟨hmem, rfl⟩ := cap_member_some hm
      exact mem_cands_def hD (mem_defCands_member hmem (by simp [memberCands]))

theorem measure_mem (P : Program) (A : Annotations) (L : Limits) (i : Nat) (k : Rejection)
    (c : Reason) (hf : Spot.Fails P A L k (.measure i) c) : (Spot.measure i, k, c) ∈ cands P A := by
  cases k <;> simp only [Spot.Fails] at hf
  have hi : i < P.measures.length := by
    cases c <;> simp only [Program.MeasureFails] at hf
    all_goals first
      | (obtain ⟨fs, h, -⟩ := hf; exact (List.getElem?_eq_some_iff.mp h).1)
      | (obtain ⟨⟨fs, h⟩, -⟩ := hf; exact (List.getElem?_eq_some_iff.mp h).1)
      | (obtain ⟨h, -⟩ := hf; exact (List.getElem?_eq_some_iff.mp h).1)
  have hc : (Spot.measure i, Rejection.typing, c) ∈ measureCands i := by
    cases c <;> simp only [Program.MeasureFails] at hf <;> simp [measureCands, flatAt]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩))

theorem definition_mem (P : Program) (A : Annotations) (L : Limits) (d : Nat) (k : Rejection)
    (c : Reason) (hf : Spot.Fails P A L k (.definition d) c) :
    (Spot.definition d, k, c) ∈ cands P A := by
  cases k <;> simp only [Spot.Fails] at hf
  · obtain ⟨rfl, D, hD, -⟩ := hf
    exact mem_cands_def hD (by simp [defCands])
  · obtain ⟨D, hD, hc⟩ := hf
    refine mem_cands_def hD ?_
    cases c <;> simp only [Program.ShapeFails] at hc
    case tableMeasureOutOfRange i =>
      obtain ⟨t, ht, -⟩ := hc
      have hi : i < D.tables.length := (List.getElem?_eq_some_iff.mp ht).1
      unfold defCands
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))))
    case duplicateUnitName i =>
      obtain ⟨t, ht, -⟩ := hc
      have hi : i < D.tables.length := (List.getElem?_eq_some_iff.mp ht).1
      unfold defCands
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))))
    all_goals simp [defCands, flatAt]

/-- The key of every report is a candidate of the program. -/
theorem key_mem_cands (P : Program) (A : Annotations) (L : Limits) (y : Report)
    (hy : y ∈ Reports P A L) : reportKey y ∈ cands P A := by
  obtain ⟨hf, -, hw, -⟩ := hy
  unfold reportKey
  generalize y.kind = k at hf hw
  generalize y.reason = c at hf hw
  generalize y.spot = s at hf hw
  cases s with
  | program => exact program_mem P A L k c hf
  | measure i => exact measure_mem P A L i k c hf
  | definition d => exact definition_mem P A L d k c hf
  | member d l => exact member_mem P A L d l k c hf hw
  | size d mu u => exact size_mem P A L d mu u k c hf hw

/-- Two reports with one key are one: the flag is that of `Spot.Secondary`. -/
theorem key_inj (P : Program) (A : Annotations) (L : Limits) (y y' : Report)
    (hy : y ∈ Reports P A L) (hy' : y' ∈ Reports P A L) (h : reportKey y = reportKey y') : y = y' := by
  obtain ⟨-, -, -, hs⟩ := hy
  obtain ⟨-, -, -, hs'⟩ := hy'
  obtain ⟨s, k, c, b⟩ := y
  obtain ⟨s', k', c', b'⟩ := y'
  simp only [reportKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only at hs hs'
  have : b = b' := by
    cases b <;> cases b' <;> simp_all
  rw [this]

/-! ## The number of candidates -/

theorem flatAt_length (s : Spot) (k : Rejection) (cs : List Reason) :
    (flatAt s k cs).length = cs.length := by simp [flatAt]

theorem rootCands_length (d : Nat) (r : Root) (a : Ann) :
    (rootCands d r a).length = 12 * a.size := by
  unfold rootCands
  rw [List.length_flatMap, ← annPaths_length_size]
  have : ∀ ns, (pathCands d r ns).length = 12 := by intro ns; simp [pathCands, flatAt]
  simp only [this, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem memberCands_length (A : Annotations) (d l : Nat) :
    (memberCands A d l).length ≤ 24 * (A.member d l).size := by
  have := cap_size_pos (A.member d l)
  simp only [memberCands, List.length_append, rootCands_length, flatAt_length]
  simp
  omega

theorem sizeCands_length (A : Annotations) (d m u : Nat) :
    (sizeCands A d m u).length ≤ 24 * (A.size d m u).size := by
  have := cap_size_pos (A.size d m u)
  simp only [sizeCands, List.length_append, rootCands_length, flatAt_length]
  simp
  omega

/-- The nodes of the evidence of the definition `D` at `d`, as `Annotations.spotNodes` counts them. -/
def defNodes (A : Annotations) (d : Nat) (D : Definition) : Nat :=
  (D.members.map fun m => (A.member d m.label).size).sum +
    (D.tables.map fun t => (t.rows.map fun r => (A.size d t.measure r.name).size).sum).sum

theorem cap_sum_map_mul {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem defCands_length (A : Annotations) (d : Nat) (D : Definition) :
    (defCands A d D).length ≤ 8 + 3 * D.tables.length + 24 * defNodes A d D := by
  unfold defCands defNodes
  simp only [List.length_append, List.length_flatMap, flatAt_length, List.length_cons,
    List.length_nil]
  have h1 : ((List.range D.tables.length).map fun _ => 0 + 1 + 1 + 1).sum = 3 * D.tables.length := by
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  have h2 : (D.members.map fun m => (memberCands A d m.label).length).sum ≤
      24 * (D.members.map fun m => (A.member d m.label).size).sum := by
    rw [← cap_sum_map_mul]
    exact List.sum_le_sum (fun m _ => memberCands_length A d m.label)
  have h3 : (D.tables.map fun t => ((t.rows.flatMap fun r => sizeCands A d t.measure r.name)).length).sum ≤
      24 * (D.tables.map fun t => (t.rows.map fun r => (A.size d t.measure r.name).size).sum).sum := by
    rw [← cap_sum_map_mul]
    refine List.sum_le_sum (fun t _ => ?_)
    rw [List.length_flatMap, ← cap_sum_map_mul]
    exact List.sum_le_sum (fun r _ => sizeCands_length A d t.measure r.name)
  simp only [List.length_flatMap] at h3
  rw [h1]
  omega

theorem cands_length (P : Program) (A : Annotations) :
    (cands P A).length ≤ 9 + 6 * P.measures.length + 8 * P.definitions.length +
      3 * (P.definitions.map fun D => D.tables.length).sum + 24 * Annotations.spotNodes P A := by
  unfold cands
  simp only [List.length_append, List.length_flatMap]
  have hp : progCands.length = 9 := by simp [progCands, flatAt]
  have hm : ((List.range P.measures.length).map fun i => (measureCands i).length).sum =
      6 * P.measures.length := by
    simp [measureCands, flatAt, List.map_const', List.sum_replicate, Nat.mul_comm]
  have hgen : ∀ l : List (Definition × Nat),
      (l.map fun p => (defCands A p.2 p.1).length).sum ≤
        8 * l.length + 3 * (l.map fun p => p.1.tables.length).sum +
          24 * (l.map fun p => defNodes A p.2 p.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      have := defCands_length A p.2 p.1
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hz := hgen P.definitions.zipIdx
  have ht : (P.definitions.zipIdx.map fun p => p.1.tables.length) =
      P.definitions.map fun D => D.tables.length := by
    rw [show (fun p : Definition × Nat => p.1.tables.length) =
      (fun D : Definition => D.tables.length) ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst]
  have hn : (P.definitions.zipIdx.map fun p => defNodes A p.2 p.1).sum =
      Annotations.spotNodes P A := rfl
  rw [ht, hn, List.length_zipIdx] at hz
  rw [hp, hm]
  omega

end Lemma.Link.Cap

namespace Lemma.Link

open Lemma.Link.Cap Classical

/-! ## The capacity -/

/-- The reports of a representable program with representable evidence are fewer than 2^40. -/
theorem reports_capacity (P : Program) (A : Annotations) (L : Limits) (hP : P.Representable)
    (hA : Annotations.Representable P A) (ys : List Report) (hnd : ys.Nodup)
    (hy : ∀ y ∈ ys, y ∈ Reports P A L) : ys.length < 2 ^ 40 := by
  obtain ⟨-, -, hc, -⟩ := hP
  obtain ⟨hDn, hMs, -, -, -, hT, -⟩ := hc
  have hN := hA.2.1
  have hknd : (ys.map reportKey).Nodup :=
    hnd.map_on (fun y hy' y' hy'' h => key_inj P A L y y' (hy y hy') (hy y' hy'') h)
  have hsub : ys.map reportKey ⊆ cands P A := by
    intro x hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hx
    exact key_mem_cands P A L y (hy y hy')
  have hle := (List.subperm_of_subset hknd hsub).length_le
  have hcl := cands_length P A
  rw [List.length_map] at hle
  unfold nameLimit at hDn hMs hT hN
  omega

end Lemma.Link
