module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsLongLean

/-! The positions of the walk of `Long` (`Expr.LongStep`) as the worklist of
`plan::lengths_reasons::walk` lists them, and `Long.FailsAt`, `Long.SecondaryAt` as what is read of the
positions: a path is a failure exactly when the local checks fail at its position while `Long` holds at
the positions of its parts. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

/-- The item of the walk at a context and a node. -/
def ofCN (c : Nat × Bool × List Nat) (n : Expr × Ann) : LItem := (c.1, c.2.1, c.2.2, n.1, n.2)

/-- A position of the worklist: its item, its path from the root, the position of its parent and its
index among the parts of the parent. -/
structure LPos where
  item : LItem
  path : List Nat
  parent : Nat
  idx : Nat

/-- The worklist `T` lists the positions of the walk from the root item `L0`: the root is first, a
position is a part of an earlier position, and every part of every position is a position. -/
structure LEnum (T : List LPos) (L0 : LItem) : Prop where
  root : T[0]? = some ⟨L0, [], 0, 0⟩
  sound : ∀ j p, T[j]? = some p → 0 < j → ∃ q, T[p.parent]? = some q ∧ p.parent < j ∧
    (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann)[p.idx]? = some p.item ∧
      p.path = q.path ++ [p.idx]
  complete : ∀ j q, T[j]? = some q → ∀ i ch,
    (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann)[i]? = some ch →
      ∃ c p, T[c]? = some p ∧ 0 < c ∧ p.parent = j ∧ p.idx = i ∧ p.item = ch

/-- `Long` holds at every part of the position `j` (what `parts_hold` says of `j`). -/
def PartsHold (P : Program) (A : Annotations) (N d : Nat) (T : List LPos) (j : Nat) : Prop :=
  ∀ c p, T[c]? = some p → 0 < c → p.parent = j → LongItem P A N d p.item

theorem step_iff_child (c c' : Nat × Bool × List Nat) (n n' : Expr × Ann) (i : Nat) :
    Expr.LongStep c n i c' n' ↔
      (childrenOf c.1 c.2.1 c.2.2 n.1 n.2)[i]? = some (ofCN c' n') := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have := childrenOf_get c.1 c.2.1 c.2.2 n.1 n.2 i n'.1 n'.2 h1 h2
    rw [this]
    simp only [ofCN]
    rw [← h3, ← h4, ← h5]
  · intro h
    unfold childrenOf at h
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h
    obtain ⟨a, ⟨⟨e1, x1⟩, hz, rfl⟩, hv⟩ := h
    have hz' := List.getElem?_zip_eq_some.mp hz
    simp only [ofCN, Prod.mk.injEq] at hv
    obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
    simp only [Nat.zero_add] at hv1 hv2 hv3
    refine ⟨?_, ?_, hv1.symm, hv2.symm, hv3.symm⟩
    · rw [hz'.1, hv4]
    · rw [hz'.2, hv5]

theorem walk_append {C N : Type} (step : C → N → Nat → C → N → Prop) (ns ms : List Nat)
    (c0 : C) (n0 : N) (c : C) (n : N) :
    Walk step (ns ++ ms) c0 n0 c n ↔
      ∃ c1 n1, Walk step ns c0 n0 c1 n1 ∧ Walk step ms c1 n1 c n := by
  induction ns generalizing c0 n0 with
  | nil =>
    simp only [List.nil_append, Walk]
    constructor
    · intro h; exact ⟨c0, n0, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨c1, n1, ⟨h1, h2⟩, h⟩; subst h1; subst h2; exact h
  | cons i ns ih =>
    simp only [List.cons_append, Walk]
    constructor
    · rintro ⟨c1, n1, hs, h⟩
      obtain ⟨c2, n2, h2, h3⟩ := (ih c1 n1).mp h
      exact ⟨c2, n2, ⟨c1, n1, hs, h2⟩, h3⟩
    · rintro ⟨c2, n2, ⟨c1, n1, hs, h2⟩, h3⟩
      exact ⟨c1, n1, hs, (ih c1 n1).mpr ⟨c2, n2, h2, h3⟩⟩

theorem walk_single {C N : Type} (step : C → N → Nat → C → N → Prop) (i : Nat)
    (c0 : C) (n0 : N) (c : C) (n : N) :
    Walk step [i] c0 n0 c n ↔ step c0 n0 i c n := by
  simp only [Walk]
  constructor
  · rintro ⟨c1, n1, hs, h1, h2⟩; subst h1; subst h2; exact hs
  · intro h; exact ⟨c, n, h, rfl, rfl⟩

/-- `Long` at the start of a walk is `Long` at its end. -/
theorem long_walk_down (P : Program) (A : Annotations) (N d : Nat) (ns : List Nat)
    (c0 : Nat × Bool × List Nat) (n0 : Expr × Ann) (c : Nat × Bool × List Nat) (n : Expr × Ann)
    (h : Walk Expr.LongStep ns c0 n0 c n) (hl : LongItem P A N d (ofCN c0 n0)) :
    LongItem P A N d (ofCN c n) := by
  induction ns generalizing c0 n0 with
  | nil =>
    simp only [Walk] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2; exact hl
  | cons i ns ih =>
    obtain ⟨c1, n1, hs, hw⟩ := h
    refine ih c1 n1 hw ?_
    have := ((long_iff P A N d (ofCN c0 n0)).mp hl).2
    exact this _ (List.mem_of_getElem? ((step_iff_child _ _ _ _ _).mp hs))

/-- The walk to a path ends at the item of the position that has the path. -/
theorem enum_walk {T : List LPos} {c0 : Nat × Bool × List Nat} {n0 : Expr × Ann}
    (hE : LEnum T (ofCN c0 n0)) (ns : List Nat) (c : Nat × Bool × List Nat) (n : Expr × Ann) :
    Walk Expr.LongStep ns c0 n0 c n ↔ ∃ (j : Nat) (p : LPos), T[j]? = some p ∧ p.path = ns ∧ p.item = ofCN c n := by
  constructor
  · intro h
    have key : ∀ (ns : List Nat) (j : Nat) (p : LPos), T[j]? = some p →
        ∀ c n, Walk Expr.LongStep ns (p.item.1, p.item.2.1, p.item.2.2.1) (p.item.expr, p.item.ann) c n →
          ∃ (j' : Nat) (p' : LPos), T[j']? = some p' ∧ p'.path = p.path ++ ns ∧ p'.item = ofCN c n := by
      intro ns
      induction ns with
      | nil =>
        intro j p hp c n hw
        simp only [Walk] at hw
        obtain ⟨h1, h2⟩ := hw
        refine ⟨j, p, hp, by simp, ?_⟩
        subst h1; subst h2; rfl
      | cons i ns ih =>
        intro j p hp c n hw
        obtain ⟨c1, n1, hs, hw'⟩ := hw
        obtain ⟨cc, pc, hpc, hpos, hpar, hidx, hitem⟩ :=
          hE.complete j p hp i _ ((step_iff_child _ _ _ _ _).mp hs)
        obtain ⟨j', p', hp', hpath, hit'⟩ := ih cc pc hpc c n (by
          rw [hitem]; exact hw')
        refine ⟨j', p', hp', ?_, hit'⟩
        rw [hpath]
        have := (hE.sound cc pc hpc hpos)
        obtain ⟨q, hq, -, -, hpp⟩ := this
        rw [hpar] at hq
        rw [hp] at hq
        cases hq
        rw [hpp, hidx]
        simp
    obtain ⟨j', p', hp', hpath, hit'⟩ := key ns 0 ⟨ofCN c0 n0, [], 0, 0⟩ hE.root c n h
    exact ⟨j', p', hp', by simpa using hpath, hit'⟩
  · rintro ⟨j, p, hp, hpath, hit⟩
    have key : ∀ (j : Nat) (p : LPos), T[j]? = some p →
        Walk Expr.LongStep p.path c0 n0 (p.item.1, p.item.2.1, p.item.2.2.1)
          (p.item.expr, p.item.ann) := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro p hp
        by_cases hj : 0 < j
        · obtain ⟨q, hq, hlt, hch, hpath⟩ := hE.sound j p hp hj
          have hw := ih p.parent hlt q hq
          rw [hpath, walk_append]
          refine ⟨_, _, hw, ?_⟩
          rw [walk_single]
          rw [step_iff_child]
          rw [hch]
          rfl
        · have hj0 : j = 0 := by omega
          subst hj0
          rw [hE.root] at hp
          cases hp
          simp [Walk, ofCN]
    have := key j p hp
    rw [hpath, hit] at this
    simpa [ofCN] using this


/-- The context and the node of an item. -/
abbrev LItem.ctx (li : LItem) : Nat × Bool × List Nat := (li.1, li.2.1, li.2.2.1)

abbrev LItem.node (li : LItem) : Expr × Ann := (li.expr, li.ann)

theorem ofCN_ctx_node (li : LItem) : ofCN li.ctx li.node = li := rfl

/-- `Long` holds at every part of a position exactly when it holds at the items of its parts. -/
theorem partsHold_iff {T : List LPos} {L0 : LItem} (hE : LEnum T L0) (P : Program) (A : Annotations)
    (N d : Nat) {j : Nat} {p : LPos} (hp : T[j]? = some p) :
    PartsHold P A N d T j ↔
      ∀ ch ∈ childrenOf p.item.1 p.item.2.1 p.item.2.2.1 p.item.expr p.item.ann,
        LongItem P A N d ch := by
  constructor
  · intro h ch hch
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hch
    have hget' : (childrenOf p.item.1 p.item.2.1 p.item.2.2.1 p.item.expr p.item.ann)[i]? = some ch :=
      by rw [List.getElem?_eq_getElem hi, hget]
    obtain ⟨c, p', hp', hpos, hpar, hidx, hitem⟩ := hE.complete j p hp i ch hget'
    rw [← hitem]
    exact h c p' hp' hpos hpar
  · intro h c p' hp' hpos hpar
    obtain ⟨q, hq, -, hch, -⟩ := hE.sound c p' hp' hpos
    rw [hpar, hp] at hq
    cases hq
    exact h _ (List.mem_of_getElem? hch)

/-- The walk is innermost at a position when `Long` fails there and holds at the positions of its
parts. -/
theorem enum_innermost {T : List LPos} {L0 : LItem} (hE : LEnum T L0) (P : Program)
    (A : Annotations) (N d : Nat) {j : Nat} {p : LPos} (hp : T[j]? = some p) :
    Walk.Innermost Expr.LongStep (fun c n => Long P A N d c.1 c.2.1 c.2.2 n.1 n.2)
        p.item.ctx p.item.node ↔ ¬ LongItem P A N d p.item ∧ PartsHold P A N d T j := by
  rw [partsHold_iff hE P A N d hp]
  unfold Walk.Innermost
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ch hch => ?_⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hch
    have hget' : (childrenOf p.item.1 p.item.2.1 p.item.2.2.1 p.item.expr p.item.ann)[i]? = some ch :=
      by rw [List.getElem?_eq_getElem hi, hget]
    have hs := (step_iff_child p.item.ctx ch.ctx p.item.node ch.node i).mpr hget'
    exact h2 i _ _ hs
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i c' n' hs => ?_⟩
    have := (step_iff_child _ _ _ _ _).mp hs
    exact h2 _ (List.mem_of_getElem? this)

/-- A path where `Long` fails innermost: the position of the path fails its local checks while `Long`
holds at the positions of its parts. -/
theorem lengthsFailsAt_iff {T : List LPos} {c0 : Nat × Bool × List Nat} {n0 : Expr × Ann}
    (hE : LEnum T (ofCN c0 n0)) (P : Program) (A : Annotations) (N d : Nat) (ns : List Nat) :
    Walk.FailsAt Expr.LongStep (fun c n => Long P A N d c.1 c.2.1 c.2.2 n.1 n.2) c0 n0 ns ↔
      ∃ (j : Nat) (p : LPos), T[j]? = some p ∧ p.path = ns ∧ ¬ LocOk P A N d p.item ∧
        PartsHold P A N d T j := by
  have key : ∀ (j : Nat) (p : LPos), T[j]? = some p →
      (¬ LongItem P A N d p.item ∧ PartsHold P A N d T j ↔
        ¬ LocOk P A N d p.item ∧ PartsHold P A N d T j) := by
    intro j p hp
    rw [partsHold_iff hE P A N d hp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hl => h1 ?_, h2⟩
      exact (long_iff P A N d p.item).mpr ⟨hl, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hl => h1 ((long_iff P A N d p.item).mp hl).1, h2⟩
  constructor
  · rintro ⟨-, c, n, hw, hin⟩
    obtain ⟨j, p, hp, hpath, hit⟩ := (enum_walk hE ns c n).mp hw
    have hc : c = p.item.ctx := (congrArg LItem.ctx hit).symm
    have hn : n = p.item.node := (congrArg LItem.node hit).symm
    subst hc; subst hn
    obtain ⟨h1, h2⟩ := (enum_innermost hE P A N d hp).mp hin
    exact ⟨j, p, hp, hpath, ((key j p hp).mp ⟨h1, h2⟩).1, h2⟩
  · rintro ⟨j, p, hp, hpath, h1, h2⟩
    have hin := (enum_innermost hE P A N d hp).mpr ((key j p hp).mpr ⟨h1, h2⟩)
    have hw : Walk Expr.LongStep ns c0 n0 p.item.ctx p.item.node :=
      (enum_walk hE ns _ _).mpr ⟨j, p, hp, hpath, rfl⟩
    refine ⟨fun hl => ?_, _, _, hw, hin⟩
    exact hin.1 (long_walk_down P A N d ns c0 n0 _ _ hw hl)


/-- As `lengthsFailsAt_iff`, at a position that has the property `Q`. -/
theorem failsAtWith_iff {T : List LPos} {c0 : Nat × Bool × List Nat} {n0 : Expr × Ann}
    (hE : LEnum T (ofCN c0 n0)) (P : Program) (A : Annotations) (N d : Nat)
    (Q : Nat × Bool × List Nat → Expr × Ann → Prop) (ns : List Nat) :
    Walk.FailsAtWith Expr.LongStep (fun c n => Long P A N d c.1 c.2.1 c.2.2 n.1 n.2) Q c0 n0 ns ↔
      ∃ (j : Nat) (p : LPos), T[j]? = some p ∧ p.path = ns ∧ ¬ LocOk P A N d p.item ∧
        PartsHold P A N d T j ∧ Q p.item.ctx p.item.node := by
  have key : ∀ (j : Nat) (p : LPos), T[j]? = some p →
      (¬ LongItem P A N d p.item ∧ PartsHold P A N d T j ↔
        ¬ LocOk P A N d p.item ∧ PartsHold P A N d T j) := by
    intro j p hp
    rw [partsHold_iff hE P A N d hp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hl => h1 ?_, h2⟩
      exact (long_iff P A N d p.item).mpr ⟨hl, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hl => h1 ((long_iff P A N d p.item).mp hl).1, h2⟩
  constructor
  · rintro ⟨-, c, n, hw, hin, hq⟩
    obtain ⟨j, p, hp, hpath, hit⟩ := (enum_walk hE ns c n).mp hw
    have hc : c = p.item.ctx := (congrArg LItem.ctx hit).symm
    have hn : n = p.item.node := (congrArg LItem.node hit).symm
    subst hc; subst hn
    obtain ⟨h1, h2⟩ := (enum_innermost hE P A N d hp).mp hin
    exact ⟨j, p, hp, hpath, ((key j p hp).mp ⟨h1, h2⟩).1, h2, hq⟩
  · rintro ⟨j, p, hp, hpath, h1, h2, hq⟩
    have hin := (enum_innermost hE P A N d hp).mpr ((key j p hp).mpr ⟨h1, h2⟩)
    have hw : Walk Expr.LongStep ns c0 n0 p.item.ctx p.item.node :=
      (enum_walk hE ns _ _).mpr ⟨j, p, hp, hpath, rfl⟩
    refine ⟨fun hl => ?_, _, _, hw, hin, hq⟩
    exact hin.1 (long_walk_down P A N d ns c0 n0 _ _ hw hl)


/-- The scopes of the walk of `Program.NameStep` are of the definition of the root. -/
theorem nameStep_definition (P : Program) (ns : List Nat) (Γ : Scope) (e : Expr) (Γ' : Scope)
    (x : Expr) (h : Walk P.NameStep ns Γ e Γ' x) : Γ'.definition = Γ.definition := by
  induction ns generalizing Γ e with
  | nil => obtain ⟨h1, -⟩ := h; rw [h1]
  | cons i ns ih =>
    obtain ⟨Γ1, e1, hs, hw⟩ := h
    rw [ih Γ1 e1 hw]
    unfold Program.NameStep at hs
    obtain ⟨-, hs⟩ := hs
    rcases hb : e.bodyOp? with _ | ⟨l, b⟩
    · rw [hb] at hs; simp only at hs; rw [hs]
    · rw [hb] at hs
      simp only at hs
      by_cases hi : i = 1
      · simp only [hi, ↓reduceIte] at hs
        obtain ⟨E, -, rfl⟩ := hs
        rfl
      · simp only [hi, ↓reduceIte] at hs
        rw [hs]

/-- The expression that a walk of the names ends at is that of a walk of the lengths of the same path. -/
theorem nameStep_expr (P : Program) (ns : List Nat) (Γ : Scope) (e : Expr) (Γ' : Scope) (x : Expr)
    (c0 : Nat × Bool × List Nat) (a : Ann) (c : Nat × Bool × List Nat) (n : Expr × Ann)
    (h : Walk P.NameStep ns Γ e Γ' x) (hl : Walk Expr.LongStep ns c0 (e, a) c n) : x = n.1 := by
  induction ns generalizing Γ e a c0 with
  | nil =>
    obtain ⟨-, h2⟩ := h
    obtain ⟨-, h4⟩ := hl
    rw [h2, h4]
  | cons i ns ih =>
    obtain ⟨Γ1, e1, hs, hw⟩ := h
    obtain ⟨c1, n1, hs', hw'⟩ := hl
    have h1 : e.parts[i]? = some e1 := hs.1
    have h2 : e.parts[i]? = some n1.1 := hs'.1
    rw [h1] at h2
    have h3 : e1 = n1.1 := Option.some.inj h2
    subst h3
    exact ih Γ1 n1.1 c1 n1.2 hw hw'

/-- The path is reached by the walk of the names: `Program.NameBreaks` asks it. -/
def NameReach (P : Program) (d : Nat) (e : Expr) (ns : List Nat) : Prop :=
  ∃ Γ' x, Walk P.NameStep ns ⟨d, []⟩ e Γ' x

/-- What `Long.SecondaryAt` says of the positions: the evidence has not the shape of the expression
at the position of the path, or the position is a `given` of a member that the definition has not,
where the frames times the length are above the total, and the path is reached by the names. -/
theorem longSecondaryAt_iff {T : List LPos} {c0 : Nat × Bool × List Nat} {n0 : Expr × Ann}
    (hE : LEnum T (ofCN c0 n0)) (P : Program) (A : Annotations) (N d : Nat) (e : Expr) (a : Ann)
    (h0 : (n0 : Expr × Ann) = (e, a)) (hc0 : c0 = (P.framesOf A N d, false, [])) (ns : List Nat) :
    Long.SecondaryAt P A N d e a ns ↔
      ∃ (j : Nat) (p : LPos), T[j]? = some p ∧ p.path = ns ∧ ¬ LocOk P A N d p.item ∧
        PartsHold P A N d T j ∧
        (p.item.ann.parts.length ≠ p.item.expr.parts.length ∨
          (¬ p.item.1 * p.item.ann.length ≤ p.item.ann.total ∧
            (∃ l fb, p.item.expr = .given l fb ∧ P.memberTy d l = none) ∧ Ann.Fits a e ∧
              NameReach P d e ns)) := by
  subst h0; subst hc0
  unfold Long.SecondaryAt
  simp only [failsAtWith_iff hE P A N d]
  constructor
  · rintro (⟨j, p, hp, hpath, h1, h2, hq⟩ | ⟨⟨j, p, hp, hpath, h1, h2, hq⟩, hfit, Γ', x, hw, hg, hnu⟩)
    · exact ⟨j, p, hp, hpath, h1, h2, Or.inl hq⟩
    · have hwl : Walk Expr.LongStep ns (P.framesOf A N d, false, []) (e, a) p.item.ctx p.item.node :=
        (enum_walk hE ns _ _).mpr ⟨j, p, hp, hpath, rfl⟩
      have hx := nameStep_expr P ns ⟨d, []⟩ e Γ' x _ a _ _ hw hwl
      subst hx
      refine ⟨j, p, hp, hpath, h1, h2, Or.inr ⟨hq, ?_, hfit, Γ', _, hw⟩⟩
      show ∃ l fb, p.item.node.1 = .given l fb ∧ P.memberTy d l = none
      cases hxe : p.item.node.1 with
      | given l fb =>
        refine ⟨l, fb, rfl, ?_⟩
        have hd := nameStep_definition P ns ⟨d, []⟩ e Γ' _ hw
        rw [hxe] at hnu
        simp only [Program.NameUsed, Program.NameOk] at hnu
        rw [hd] at hnu
        simpa using hnu
      | _ => rw [hxe] at hg; exact absurd hg (by simp [Expr.IsGiven])
  · rintro ⟨j, p, hp, hpath, h1, h2, hq | ⟨hq, ⟨l, fb, hg, hm⟩, hfit, Γ', x, hw⟩⟩
    · exact Or.inl ⟨j, p, hp, hpath, h1, h2, hq⟩
    · refine Or.inr ⟨⟨j, p, hp, hpath, h1, h2, hq⟩, hfit, Γ', x, hw, ?_, ?_⟩
      · have hwl : Walk Expr.LongStep ns (P.framesOf A N d, false, []) (e, a) p.item.ctx p.item.node :=
          (enum_walk hE ns _ _).mpr ⟨j, p, hp, hpath, rfl⟩
        have hx := nameStep_expr P ns ⟨d, []⟩ e Γ' x _ a _ _ hw hwl
        rw [hx]
        show p.item.expr.IsGiven
        rw [hg]; trivial
      · have hwl : Walk Expr.LongStep ns (P.framesOf A N d, false, []) (e, a) p.item.ctx p.item.node :=
          (enum_walk hE ns _ _).mpr ⟨j, p, hp, hpath, rfl⟩
        have hx := nameStep_expr P ns ⟨d, []⟩ e Γ' x _ a _ _ hw hwl
        have hd := nameStep_definition P ns ⟨d, []⟩ e Γ' x hw
        rw [hx]
        show ¬ P.NameUsed Γ' p.item.expr
        rw [hg]
        simp only [Program.NameUsed, Program.NameOk]
        rw [hd]
        simp [hm]

end Lemma.Link
