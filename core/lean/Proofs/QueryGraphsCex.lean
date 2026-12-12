module
public import Proofs.QueryClosureKnown
public import Proofs.TotalExists

/-! A sparse family for the size clause of KeyGraphs. The only request key
supplies an amount. Its factors name units through two recursive rows of
the same list with a fallback. No row is made. The second list label is
nevertheless consulted and known, at precisely the named first positions. -/

@[expose] public section

namespace Lemma.Ir.SparseRows

open Classical QueryFinitePattern

/-- A root amount, a list of the definition's own rows with a fallback, and
a nameable unit. Other definitions and members need no restrictions. -/
structure Layout (c : Ctx) where
  root : Definition
  amount : MemberDecl
  rows : MemberDecl
  fallback : Expr
  size : Expr
  defn : c.prog.definitions[c.prog.root]? = some root
  first : root.member 0 = some amount
  second : root.member 1 = some rows
  given : amount.expr = .given 0 none
  measure : amount.ty = .elem (.measure (.dimension (c.prog.dim 0)))
  list : rows.expr = .given 1 (some fallback)
  recursive : rows.ty = .list (.row c.prog.root)
  unit : root.size 0 0 = some size
  lower : c.evidence.unit c.prog.root 0 0 < c.evidence.member c.prog.root 0

def path (j : Nat) : Key := [.label 1, .position j, .label 1, .position 1]

def key (j : Nat) : Key := [.label 1, .position j, .label 1]

/-- Every pair adds two new positions without changing the dimension. -/
def factors : Nat → List (Key × Nat × Nat × Int)
  | 0 => [(path 2, 0, 0, 1)]
  | n+1 => (path (4*n+6), 0, 0, 1) :: (path (4*n+4), 0, 0, -1) :: factors n

def supply (c : Ctx) (n : Nat) : Ctx :=
  { c with req := fun k => if k = [.label 0] then some (.amount 1 (factors n)) else none }

def target (c : Ctx) : Place := ⟨c.rootInstance.frame 0, .given 0 none⟩

variable {c : Ctx} {n : Nat} {L : Limits} {A : Annotations}

theorem factor_mem {f : Key × Nat × Nat × Int} (h : f ∈ factors n) :
    ∃ i ≤ 2*n, f.1 = path (2*i+2) ∧ f.2.1 = 0 ∧ f.2.2.1 = 0 := by
  induction n with
  | zero =>
    simp [factors] at h
    subst f
    exact ⟨0, le_rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [factors, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨2*n+2, by omega, congrArg path (by omega), rfl, rfl⟩
    · exact ⟨2*n+1, by omega, congrArg path (by omega), rfl, rfl⟩
    obtain ⟨i, hi, rest⟩ := ih h
    exact ⟨i, by omega, rest⟩

theorem factor_at {i : Nat} (hi : i ≤ 2*n) : ∃ f ∈ factors n, f.1 = path (2*i+2) := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨_, List.mem_cons_self, rfl⟩
  | succ n ih =>
    by_cases h : i ≤ 2*n
    · obtain ⟨f, hf, eq⟩ := ih h
      exact ⟨f, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf), eq⟩
    by_cases last : i = 2*n+2
    · exact ⟨_, List.mem_cons_self, congrArg path (by omega)⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, congrArg path (by omega)⟩

theorem dimension (P : Program) (n : Nat) : P.factorsDim (factors n) = P.dim 0 := by
  induction n with
  | zero => simp [Program.factorsDim, factors]
  | succ n ih =>
    unfold Program.factorsDim at *
    simp [factors, ih]

theorem setup (h : Layout c) (plan : Planned c.prog A L) (ann : c.ann = A) (n : Nat) :
    Setup (supply c n) A L := by
  have sole (k : Key) (hk : (supply c n).req k ≠ none) : k = [.label 0] := by
    by_contra ne
    simp [supply, ne] at hk
  refine ⟨plan, ann, fun k hk => ?_, fun k q l j rest hk eq => ?_, {[.label 0]}, ?_, ?_⟩
  · refine ⟨[], 0, c.prog.root, h.root, h.amount, sole k hk, (Ctx.sitesRight c _ _).mpr .root,
      h.defn, h.first, by rw [h.given]; trivial, by rw [h.measure]; trivial, ?_⟩
    rintro ⟨q, d, x, f, args, eq, -⟩
    simp at eq
  · rw [sole k hk] at eq
    have := congrArg List.length eq
    simp at this; omega
  · exact fun k hk => Finset.mem_singleton.mpr (sole k hk)
  · simp [supply, ReqVal.weight]

theorem shaped (h : Layout c) (n : Nat) :
    Shape (supply c n) c.prog.root 0 h.amount.ty (.amount 1 (factors n)) := by
  rw [h.measure]
  refine .amount Hnf.fits_one (by cases n <;> simp [factors]) ?_ (dimension c.prog n)
  intro f hf
  obtain ⟨i, -, p, m, u⟩ := factor_mem hf
  rw [p, m, u]
  refine ⟨c.prog.root, h.size, (Ctx.sitesRight c _ _).mpr ?_, ?_, h.lower⟩
  · have row : ∀ p j, Site c.prog c.evidence p c.prog.root → 1 ≤ j →
        Site c.prog c.evidence (p ++ [.label 1, .position j]) c.prog.root :=
      fun p j site pos => .row site h.defn h.second (by rw [h.list]; trivial) (.inr h.recursive) pos
    exact row _ 1 (row [] (2*i+2) .root (by omega)) le_rfl
  · change (c.prog.definitions[c.prog.root]?).bind _ = _
    rw [h.defn]
    exact h.unit

/-- The two possible row prefixes on a factor path. -/
theorem split_path {j l r : Nat} {q rest : Key}
    (eq : path j = q ++ [.label l, .position r] ++ rest) :
    l = 1 ∧ (q = [] ∨ q = [.label 1, .position j]) := by
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨d, qs⟩⟩⟩
  · simp [path] at eq
    exact ⟨eq.1, .inl rfl⟩
  · simp [path] at eq
  · simp [path] at eq
    obtain ⟨rfl, rfl, rfl, -⟩ := eq
    exact ⟨rfl, .inr rfl⟩
  · have := congrArg List.length eq
    simp [path] at this; omega

theorem blocked (h : Layout c) (j : Nat) :
    ¬ ((supply c n).PathMade (path j) ∨ (supply c n).PathPending (path j)) := by
  rintro (made | ⟨q, l, r, rest, d, D, m, eq, made, -, site, hd, hm, given, -⟩)
  · obtain ⟨k, hk, -⟩ := made [] 1 j [.label 1, .position 1] rfl
    simp [supply] at hk
  obtain ⟨rfl, rfl | rfl⟩ := split_path eq
  · have atRoot := (Ctx.sitesRight (supply c n) _ _).mp site
    obtain rfl := atRoot.unique .root
    change c.prog.definitions[c.prog.root]? = some D at hd
    rw [h.defn] at hd
    cases hd
    rw [h.second] at hm
    cases hm
    rw [h.list] at given
    cases given
  · obtain ⟨k, hk, -⟩ := made [] 1 j [] rfl
    simp [supply] at hk

theorem no_paths (h : Layout c) {M : Memo} {Φ : Frame} {T : Ty} {qs : List Key}
    {os : List Outcome} {rs : List Place}
    (read : PathsReadW (supply c n) M ((supply c n).raise Φ (.shape T)) qs os rs)
    (all : ∀ q ∈ qs, ∃ j, q = path j) :
    rs = [] ∧ ∀ names, sizePlaces names os = [] := by
  induction read with
  | nil => simp [sizePlaces]
  | read ok =>
    obtain ⟨j, rfl⟩ := all _ List.mem_cons_self
    exact absurd ok (blocked h j)
  | wrong hw tail ih =>
    obtain ⟨hr, hn⟩ := ih (fun q hq => all q (List.mem_cons_of_mem _ hq))
    refine ⟨hr, fun names => ?_⟩
    cases names with
    | nil => rfl
    | cons x xs => exact hn xs

/-- No abstract walk can cross the first row. -/
theorem first_row (h : Layout c) {D : Definition} {m : MemberDecl}
    (hd : c.prog.definitions[c.prog.root]? = some D) (hm : D.member 1 = some m)
    (hr : ((supply c n).widening A L).RowsRead c.rootInstance 1 m) : False := by
  rw [h.defn] at hd
  cases hd
  rw [h.second] at hm
  cases hm
  rcases hr.2 with ⟨r, hr⟩ | he
  · change (supply c n).req [.label 1] = some (.rows r) at hr
    simp [supply] at hr
  · rw [h.list] at he
    cases he

theorem no_walk (h : Layout c) {κ : Key} {i : Instance} {rs : List Place}
    (walk : AInstanceAt ((supply c n).widening A L) κ i rs) :
    κ.head? ≠ some (.label 1) := by
  cases walk with
  | root => simp
  | @app p i j x l e rs prior ha ho hp =>
    cases p with
    | nil => simp
    | cons a b => exact no_walk (κ := a :: b) h prior
  | @row p i r l k D m t rs prior hd hm read ht ho hp =>
    cases p with
    | cons a b => exact no_walk (κ := a :: b) h prior
    | nil =>
      intro he
      simp only [List.nil_append, List.head?_cons, Option.some.injEq, Segment.label.injEq] at he
      subst l
      have base : i = c.rootInstance := by
        generalize eq : ([] : Key) = q at prior
        cases prior with
        | root => rfl
        | app => simp at eq
        | row => simp at eq
      subst i
      exact first_row h hd hm read
termination_by κ.length
decreasing_by all_goals subst p; simp

theorem no_units (h : Layout c) {f : Key × Nat × Nat × Int} {rs : List Place}
    (hf : f ∈ factors n) (hu : UnitReads ((supply c n).widening A L) f rs) : False := by
  obtain ⟨i, -, p, -⟩ := factor_mem hf
  have stop {κ q : Key} {j : Instance} {r : List Place}
      (walk : AInstanceAt ((supply c n).widening A L) κ j r)
      (hm : Key.Matches κ q) (head : q.head? = some (.label 1)) : False := by
    have hz := congrArg List.head? (finP_matches hm).1
    rw [finPZero, finPZero, List.head?_map, List.head?_map, head] at hz
    obtain ⟨s, hs, eq⟩ := Option.map_eq_some_iff.mp
      (show κ.head?.map finPZ = some (.label 1) from hz.symm)
    exact no_walk h walk (by rw [hs, finPZ_label eq])
  cases hu with
  | size hm walk => exact stop walk hm (by rw [p]; rfl)
  | list eq hm walk hd mem read =>
    rw [p] at eq
    obtain ⟨rfl, rfl | rfl⟩ := split_path eq
    · cases hm
      generalize hq : ([] : Key) = q at walk
      cases walk with
      | root => exact first_row h hd mem read
      | app => simp at hq
      | row => simp at hq
    · exact stop walk hm rfl

theorem no_read (h : Layout c) {ρ : Place}
    (read : MayRead' ((supply c n).widening A L) (target c) ρ) : False := by
  have supplied : (supply c n).req ((c.rootInstance.frame 0).keyOf 0) = some (.amount 1 (factors n)) :=
    by change (supply c n).req [.label 0] = _; simp [supply]
  cases read with
  | step step mem inside =>
    cases step with
    | step hs =>
      cases hs with
      | givenBound hb => cases hb
      | givenPresent => cases inside
      | @givenSupplied _ _ _ _ m _ _ _ hb hd hm req rs =>
        change (supply c n).req ((c.rootInstance.frame 0).keyOf 0) = _ at req
        rw [supplied] at req
        cases req
        generalize hmty : m.ty = ty at rs
        cases rs with
        | wrong => cases inside
        | amount shape paths =>
          obtain ⟨none, sizes⟩ := no_paths h paths (by
            intro q hq
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
            obtain ⟨i, -, eq, -⟩ := factor_mem hf
            exact ⟨_, eq⟩)
          rw [none, sizes] at inside
          cases inside
    | supplied => cases inside
    | openReads hb hd hm openKey =>
      obtain ⟨k, matchesKey, absent, -⟩ := openKey
      have eq := Key.eq_of_matches (show Segment.position 0 ∉ (c.rootInstance.frame 0).keyOf 0
        from by change Segment.position 0 ∉ [Segment.label 0]; simp) matchesKey
      subst k
      rw [supplied] at absent
      cases absent
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | listOf hb => cases hb
  | body hb => cases hb
  | pick hx => cases hx
  | keyElem hx => rcases hx with hx | hx <;> cases hx
  | keyPlace hx => rcases hx with hx | hx <;> cases hx
  | supplied hb hd hm req shape names units =>
    change (supply c n).req _ = _ at req
    rw [supplied] at req
    cases req
    cases names with
    | amount hf => exact no_units h hf units

/-- Exact section of Known at the second label. -/
theorem known_iff (h : Layout c) (hs : Setup (supply c n) A L) (rows : 1 ≤ L.rows) (j : Nat) :
    Known (supply c n) A L (target c) (key j) ↔ ∃ i ≤ 2*n, j = 2*i+2 := by
  have supplied : (supply c n).req [.label 0] = some (.amount 1 (factors n)) := by simp [supply]
  constructor
  · rintro ⟨⟨ρ, κ, hr, consult, hm⟩, -⟩
    have same : ρ = target c := by
      clear consult
      induction hr with
      | here => rfl
      | read prior read ih => rw [ih] at read; exact False.elim (no_read h read)
    subst ρ
    obtain ⟨Φ, l, fb, eq, arg, own | extra⟩ := consult
    · cases eq
      subst κ
      have := List.Forall₂.length_eq hm
      change 1 = 3 at this
      contradiction
    cases eq
    obtain ⟨b, K, rv, D, m, wide, matchesK, req, hd, mem, shape, row, depth⟩ := extra
    change Key.Matches [.label 0] K at matchesK
    obtain rfl := Key.eq_of_matches (by simp) matchesK
    have sameVal := wide.1.2.2.2.1 _ _ supplied
    rw [sameVal] at req
    cases req
    obtain ⟨-, -, -, -, -, -, -, nz⟩ := finP_rowKey_prefix shape row
    have eq := Key.eq_of_matches nz hm
    cases row with
    | amount hf part =>
      obtain ⟨i, hi, p, -⟩ := factor_mem hf
      rw [p] at part
      obtain ⟨rfl, rfl | rfl⟩ := split_path part
      · simp [key] at eq
      · exact ⟨i, hi, by simpa [key] using eq⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨f, hf, pathEq⟩ := factor_at hi
    have site : Site c.prog c.evidence [.label 1, .position (2*i+2)] c.prog.root :=
      .row (p := []) .root h.defn h.second (by rw [h.list]; trivial) (.inr h.recursive) (by omega)
    refine ⟨⟨target c, key (2*i+2), .here, ?_, finP_matches_self (by simp [key])⟩,
      .inr ⟨[.label 1, .position (2*i+2)], 1, c.prog.root, h.root, h.rows, h.fallback, rfl,
        (Ctx.sitesRight c _ _).mpr site, h.defn, h.second, h.list⟩⟩
    refine ⟨c.rootInstance.frame 0, 0, none, rfl, rfl, .inr ⟨supply c n, [.label 0], _, h.root,
      h.amount, finP_widens_refl hs, finP_matches_self (k := [.label 0]) (by simp), supplied, h.defn, h.first,
      shaped h n, ?_, rows⟩⟩
    exact .amount (q := [.label 1, .position (2*i+2)]) (l := 1) (j := 1) (rest := []) hf pathEq

/-- Each isolated position forces an interval ending at that position, even
in a cyclic, nondeterministic graph with arbitrary sharing. -/
theorem edge_lower (g : KeyGraph)
    (exactKeys : ∀ j, g.Spells (key j) ↔ ∃ i ≤ 2*n, j = 2*i+2) :
    2*n+1 ≤ g.edges.length := by
  let ends := g.edges.filterMap fun e => match e.2.1 with
    | .positions _ hi => some hi
    | _ => none
  have mem (i : Nat) (hi : i < 2*n+1) : 2*i+2 ∈ ends := by
    have yes := (exactKeys (2*i+2)).mpr ⟨i, by omega, rfl⟩
    have no : ¬ g.Spells (key (2*i+3)) := by
      rw [exactKeys]
      rintro ⟨j, -, eq⟩
      omega
    cases yes with
    | edge firstEdge firstLabel tail =>
      cases tail with
      | @edge a b p s rest edge pat last =>
        have reject : ¬ p.Spells (.position (2*i+3)) :=
          fun pos => no (.edge firstEdge firstLabel (.edge edge pos last))
        cases p with
        | application => cases pat
        | label => cases pat
        | anyPosition => exact False.elim (reject ⟨_, rfl, by omega⟩)
        | positions lo high =>
          obtain ⟨j, eq, low, left, right⟩ := pat
          cases eq
          have upper : high < 2*i+3 :=
            Nat.lt_of_not_ge fun ge => reject ⟨_, rfl, low, by omega, ge⟩
          exact List.mem_filterMap.mpr ⟨_, edge, congrArg some (show high = 2*i+2 by omega)⟩
  have bound := Finset.card_le_card_of_injOn (s := Finset.range (2*n+1)) (t := ends.toFinset)
    (fun i => 2*i+2) (fun i hi => List.mem_toFinset.mpr (mem i (Finset.mem_range.mp hi)))
    (by intro i hi j hj eq; dsimp only at eq; omega)
  rw [Finset.card_range] at bound
  exact bound.trans (ends.toFinset_card_le.trans (List.length_filterMap_le ..))

/-- For every plan containing this layout a fixed allowance of at least
one row suffices to refute the program-only factor, for all graph producers. -/
theorem not_keyGraphs (h : Layout c) (plan : Planned c.prog c.ann L) (rows : 1 ≤ L.rows) :
    ¬ KeyGraphs c.prog c.ann := by
  rintro ⟨F, graphs⟩
  let n := F * (c.prog.bound c.ann L.rows +
    c.prog.definitions.length * (L.rows + 1) * c.prog.occurrences c.ann)
  have hs := setup h plan rfl n
  obtain ⟨es, ht⟩ := totalExists_final _ _ _ hs
  have rootPlace : (supply c n).RootPlace (target c) := by
    have lab : h.amount.label = 0 := by simpa using List.find?_some h.first
    exact ⟨h.root, h.amount, h.defn, List.mem_of_find?_eq_some h.first, by rw [lab, h.given]; rfl⟩
  obtain ⟨e, he, hp⟩ := ht.2.1 _ (.root rootPlace)
  obtain ⟨gn, gk, -, known, size⟩ := graphs (supply c n) L es rfl hs ht e he
  rw [hp] at known
  have lower := edge_lower (n := n) gk fun j =>
    (known (key j)).symm.trans (known_iff h hs rows j)
  have cap : F * queryWeight (supply c n) c.ann L es ≤ n :=
    Nat.mul_le_mul_left F (Nat.add_le_add_right ht.2.2.1 _)
  unfold KeyGraph.size at size
  omega

end Lemma.Ir.SparseRows
