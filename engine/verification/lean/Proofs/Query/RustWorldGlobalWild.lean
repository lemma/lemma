module
public import Proofs.Query.RustWorldGlobalStep
public import Proofs.Query.RustWorldGlobalKey

/-! Part C9d of goal 5: the keys a walk of `world.rs` follows when it is `wild` (`Key.Matches`: the
position `0` of a key of the model stands for every position of at least 1 of the key walked), and
what the walk reads on the way: the places of `AInstanceAt` at the keys that match a prefix, and the
lists of rows that `UnitReads.list` reads. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## The keys a walk matches -/

/-- The keys of the model that a walk along `K` stands for: `K` itself, or when `wild` the keys
that match `K` (`Key.Matches`). -/
def WMatch : Bool → Key → Key → Prop
  | false, κ, K => κ = K
  | true, κ, K => Key.Matches κ K

/-- The keys a walk along `R` passes (`WalkDem`): `ToRoot R`, or when `wild` `ToUnit R`. -/
def WTo : Bool → Key → Key → Prop
  | false, R => ToRoot R
  | true, R => ToUnit R

theorem forall₂_split {α β : Type} {S : α → β → Prop} {κ : List α} {K T : List β}
    (h : List.Forall₂ S κ (K ++ T)) :
    ∃ a b, κ = a ++ b ∧ List.Forall₂ S a K ∧ List.Forall₂ S b T := by
  refine ⟨κ.take K.length, κ.drop K.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have := List.forall₂_take K.length h
    rwa [List.take_left' rfl] at this
  · have := List.forall₂_drop K.length h
    rwa [List.drop_left' rfl] at this

theorem wmatch_nil {wild : Bool} {κ : Key} : WMatch wild κ [] ↔ κ = [] := by
  cases wild
  · exact Iff.rfl
  · exact List.forall₂_nil_right_iff

theorem wmatch_append {wild : Bool} {κ K T : Key} (h : WMatch wild κ (K ++ T)) :
    ∃ a b, κ = a ++ b ∧ WMatch wild a K ∧ WMatch wild b T := by
  cases wild
  · exact ⟨K, T, h, rfl, rfl⟩
  · exact forall₂_split h

theorem wmatch_cat {wild : Bool} {a b K T : Key} (h1 : WMatch wild a K) (h2 : WMatch wild b T) :
    WMatch wild (a ++ b) (K ++ T) := by
  cases wild
  · show a ++ b = K ++ T
    rw [show a = K from h1, show b = T from h2]
  · exact List.rel_append h1 h2

theorem wmatch_length {wild : Bool} {κ K : Key} (h : WMatch wild κ K) : κ.length = K.length := by
  cases wild
  · rw [show κ = K from h]
  · exact List.Forall₂.length_eq h

theorem wmatch_take {wild : Bool} {κ K : Key} (h : WMatch wild κ K) (i : Nat) :
    WMatch wild (κ.take i) (K.take i) := by
  cases wild
  · show κ.take i = K.take i
    rw [show κ = K from h]
  · exact List.forall₂_take i h

theorem seg_matches_app {a : Segment} {n : Nat} :
    Segment.Matches a (.application n) ↔ a = .application n := by
  rcases a with l | n' | j
  · simp [Segment.Matches]
  · simp [Segment.Matches]
  · rcases j with _ | j
    · simp [Segment.Matches]
    · simp [Segment.Matches]

theorem seg_matches_label {a : Segment} {l : Nat} :
    Segment.Matches a (.label l) ↔ a = .label l := by
  rcases a with l' | n' | j
  · simp [Segment.Matches]
  · simp [Segment.Matches]
  · rcases j with _ | j
    · simp [Segment.Matches]
    · simp [Segment.Matches]

theorem seg_matches_pos {a : Segment} {j : Nat} :
    Segment.Matches a (.position j) ↔ (a = .position j ∧ j ≠ 0) ∨ (a = .position 0 ∧ 1 ≤ j) := by
  rcases a with l' | n' | k
  · simp [Segment.Matches]
  · simp [Segment.Matches]
  · rcases k with _ | k
    · simp only [Segment.Matches, Segment.position.injEq, true_and]
      constructor
      · rintro ⟨j', rfl, hj⟩
        exact Or.inr hj
      · rintro (⟨h, h'⟩ | h)
        · exact absurd h.symm h'
        · exact ⟨j, rfl, h⟩
    · simp only [Segment.Matches, Segment.position.injEq]
      omega

/-- A key that a walk matches with a key that ends in an application. -/
theorem wmatch_app {wild : Bool} {κ K : Key} {n : Nat} :
    WMatch wild κ (K ++ [.application n]) ↔ ∃ κ0, κ = κ0 ++ [.application n] ∧ WMatch wild κ0 K := by
  constructor
  · intro h
    obtain ⟨a, b, rfl, ha, hb⟩ := wmatch_append h
    refine ⟨a, ?_, ha⟩
    cases wild
    · rw [show b = [.application n] from hb]
    · cases hb with
      | cons hs hr =>
        cases hr
        rw [seg_matches_app.mp hs]
  · rintro ⟨κ0, rfl, h⟩
    refine wmatch_cat h ?_
    cases wild
    · rfl
    · exact .cons (seg_matches_app.mpr rfl) .nil

/-- A key that a walk matches with a key that ends in a row at a position other than `0` when
`wild`. -/
theorem wmatch_row {wild : Bool} {κ K : Key} {l j : Nat} (hz : wild = true → j ≠ 0) :
    WMatch wild κ (K ++ [.label l, .position j]) ↔ ∃ κ0 j', κ = κ0 ++ [.label l, .position j'] ∧
      WMatch wild κ0 K ∧ (j' = j ∨ (wild = true ∧ 1 ≤ j ∧ j' = 0)) := by
  constructor
  · intro h
    obtain ⟨a, b, rfl, ha, hb⟩ := wmatch_append h
    cases wild
    · exact ⟨a, j, by rw [show b = [.label l, .position j] from hb], ha, Or.inl rfl⟩
    · cases hb with
      | cons hs hr =>
        cases hr with
        | cons hs2 hr2 =>
          cases hr2
          rw [seg_matches_label.mp hs]
          rcases seg_matches_pos.mp hs2 with ⟨rfl, -⟩ | ⟨rfl, hj⟩
          · exact ⟨a, j, rfl, ha, Or.inl rfl⟩
          · exact ⟨a, 0, rfl, ha, Or.inr ⟨rfl, hj, rfl⟩⟩
  · rintro ⟨κ0, j', rfl, h, hj⟩
    refine wmatch_cat h ?_
    cases wild
    · rcases hj with rfl | ⟨h', -⟩
      · rfl
      · cases h'
    · refine .cons (seg_matches_label.mpr rfl) (.cons (seg_matches_pos.mpr ?_) .nil)
      rcases hj with rfl | ⟨-, hj, rfl⟩
      · exact Or.inl ⟨rfl, hz rfl⟩
      · exact Or.inr ⟨rfl, hj⟩

/-- The kind of a part survives matching. -/
theorem seg_matches_inv {a b : Segment} (h : Segment.Matches a b) :
    (∀ l, a = .label l → b = .label l) ∧ (∀ n, a = .application n → b = .application n) ∧
      (∀ k, a = .position k → ∃ j, b = .position j) := by
  rcases a with l | n | k
  · refine ⟨?_, ?_, ?_⟩
    · intro l' he
      cases he
      exact (show Segment.label l = b from h).symm
    · intro n' he
      cases he
    · intro k' he
      cases he
  · refine ⟨?_, ?_, ?_⟩
    · intro l' he
      cases he
    · intro n' he
      cases he
      exact (show Segment.application n = b from h).symm
    · intro k' he
      cases he
  · refine ⟨?_, ?_, ?_⟩
    · intro l' he
      cases he
    · intro n' he
      cases he
    · intro k' he
      cases he
      rcases k with _ | k
      · obtain ⟨j, hj, -⟩ := h
        exact ⟨j, hj⟩
      · exact ⟨k + 1, (show Segment.position (k + 1) = b from h).symm⟩

theorem walkable_matches : ∀ (κ K : Key), List.Forall₂ Segment.Matches κ K →
    walkable κ = walkable K
  | [], K, h => by cases h; rfl
  | .application n :: κ, K, h => by
    cases h with
    | cons hs hr =>
      rw [(seg_matches_inv hs).2.1 n rfl]
      simp only [walkable]
      exact walkable_matches κ _ hr
  | .label l :: .position k :: κ, K, h => by
    cases h with
    | cons hs hr =>
      cases hr with
      | cons hs2 hr2 =>
        rw [(seg_matches_inv hs).1 l rfl]
        obtain ⟨j, hj⟩ := (seg_matches_inv hs2).2.2 k rfl
        rw [hj]
        simp only [walkable]
        exact walkable_matches κ _ hr2
  | .label l :: [], K, h => by
    cases h with
    | cons hs hr =>
      cases hr
      rw [(seg_matches_inv hs).1 l rfl]
  | .label l :: .label l' :: κ, K, h => by
    cases h with
    | cons hs hr =>
      cases hr with
      | cons hs2 hr2 =>
        rw [(seg_matches_inv hs).1 l rfl, (seg_matches_inv hs2).1 l' rfl]
        rfl
  | .label l :: .application n :: κ, K, h => by
    cases h with
    | cons hs hr =>
      cases hr with
      | cons hs2 hr2 =>
        rw [(seg_matches_inv hs).1 l rfl, (seg_matches_inv hs2).2.1 n rfl]
        rfl
  | .position k :: κ, K, h => by
    cases h with
    | cons hs hr =>
      obtain ⟨j, hj⟩ := (seg_matches_inv hs).2.2 k rfl
      rw [hj]
      rfl

/-- A walk matches keys of one walkability. -/
theorem wmatch_walkable {wild : Bool} {κ K : Key} (h : WMatch wild κ K) :
    walkable κ = walkable K := by
  cases wild
  · rw [show κ = K from h]
  · exact walkable_matches κ K h

/-! ## What a walk reaches and reads -/

/-- The instances at keys that a walk along `K` stands for. -/
def WAt (w : World) (wild : Bool) (K : Key) (J : Instance) : Prop :=
  ∃ κ rs, WMatch wild κ K ∧ AInstanceAt w κ J rs

/-- What a way to the instance `J` at a key that a walk along `K` stands for reads. -/
def WRd (w : World) (wild : Bool) (K : Key) (J : Instance) (ρ : Place) : Prop :=
  ∃ κ rs, WMatch wild κ K ∧ AInstanceAt w κ J rs ∧ ρ ∈ rs

/-- States of a walk along `K`: one for each instance at a key it stands for, each reading what a
way to its instance reads, together all of it. -/
def AtKeyW (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap) (ps : List Place)
    (wild : Bool) (K : Key) (L : List eval.query.world.Reached) : Prop :=
  Covers nodes heap ps (WAt w wild K) L ∧ RdSound nodes heap ps L (WRd w wild K) ∧
    RdComplete nodes heap ps L (WRd w wild K)

theorem atKeyW_mono {nodes : List ir.program.Node} {w : World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {wild : Bool} {K : Key} {L : List eval.query.world.Reached}
    (he : HeapExtends heap heap') (hp : ps <+: ps') (h : AtKeyW nodes w heap ps wild K L) :
    AtKeyW nodes w heap' ps' wild K L :=
  ⟨covers_mono he hp h.1, rdSound_mono he hp h.1.1 h.2.1, rdComplete_mono he hp h.2.2⟩

/-- The lists of rows a walk along `R` read before the part `i` (`UnitReads.list`). -/
def LRd (w : World) (wild : Bool) (R : Key) (i : Nat) (ρ : Place) : Prop :=
  ∃ q l j rest κ I rs D m, R = q ++ [.label l, .position j] ++ rest ∧ q.length < i ∧
    WMatch wild κ q ∧ AInstanceAt w κ I rs ∧ w.ctx.prog.definitions[I.definition]? = some D ∧
    D.member l = some m ∧ w.RowsRead I l m ∧ (ρ ∈ rs ∨ ρ = ⟨I.frame l, m.expr⟩)

theorem lRd_zero {w : World} {wild : Bool} {R : Key} {ρ : Place} : ¬ LRd w wild R 0 ρ := by
  rintro ⟨q, l, j, rest, κ, I, rs, D, m, -, hq, -⟩
  omega

/-- A state of a walk at an instance. -/
theorem stateOf_wat {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {K : Key} {L : List eval.query.world.Reached}
    (hc : AtKeyW nodes w heap ps wild K L) {x : eval.query.world.Reached} (hx : x ∈ L) {I : Instance}
    (hI : InstanceRep nodes heap x.«instance».val I) : WAt w wild K I := by
  obtain ⟨J, hJ, hA⟩ := hc.1.2.1 x hx
  rw [Lists.instanceFun hI _ hJ]
  exact hA

/-- `SQ` over all the states of a list. -/
theorem sq_all {nodes : List ir.program.Node} {heap0 : eval.heap.Heap} {ps0 : List Place}
    {L : List eval.query.world.Reached}
    {P : Instance → (Place → Prop) → Instance → Place → Prop} {J : Instance} {ρ : Place} :
    SQ nodes heap0 ps0 L P L.length J ρ ↔
      ∃ x ∈ L, ∃ I, InstanceRep nodes heap0 x.«instance».val I ∧ P I (Holds ps0 x.reads) J ρ := by
  constructor
  · rintro ⟨k, -, x, I, hx, hI, hP⟩
    exact ⟨x, List.mem_of_getElem? hx, I, hI, hP⟩
  · rintro ⟨x, hx, I, hI, hP⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    exact ⟨k, (List.getElem?_eq_some_iff.mp hk).1, x, I, hk, hI, hP⟩

/-- What the states of a walk along `K` read through an application. -/
theorem app_wrd {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {K : Key} {L : List eval.query.world.Reached}
    (hc : AtKeyW nodes w heap ps wild K L) (n : Nat) (J : Instance) (ρ : Place) :
    SQ nodes heap ps L (AppP w n) L.length J ρ ↔ WRd w wild (K ++ [.application n]) J ρ := by
  rw [sq_all]
  constructor
  · rintro ⟨x, hx, I, hI, l, e, he, hm, hp, hρ⟩
    obtain ⟨κ, rs, hκ, hA⟩ := stateOf_wat hc hx hI
    have hA' : AInstanceAt w (κ ++ [.application n]) J (rs ++ [⟨I.frameOf l, e⟩]) :=
      .app hA he hm (by rw [hp, ainst_path hA])
    have hκ' : WMatch wild (κ ++ [.application n]) (K ++ [.application n]) :=
      wmatch_app.mpr ⟨κ, rfl, hκ⟩
    rcases hρ with h | rfl
    · obtain ⟨J', hJ', hq⟩ := hc.2.1 x hx
      rw [← Lists.instanceFun hI _ hJ'] at hq
      obtain ⟨κ1, rs1, hκ1, hA1, hρ1⟩ := hq ρ h
      exact ⟨κ1 ++ [.application n], rs1 ++ [⟨I.frameOf l, e⟩], wmatch_app.mpr ⟨κ1, rfl, hκ1⟩,
        .app hA1 he hm (by rw [hp, ainst_path hA1]), List.mem_append_left _ hρ1⟩
    · exact ⟨_, _, hκ', hA', List.mem_append_right _ (List.mem_singleton_self _)⟩
  · rintro ⟨κ', rs', hκ', hA', hρ⟩
    obtain ⟨κ, rfl, hκ⟩ := wmatch_app.mp hκ'
    generalize hK' : κ ++ [Segment.application n] = K' at hA'
    cases hA' with
    | root => simp at hK'
    | row _ _ _ _ _ _ _ =>
      rw [show ∀ (q : Key) a b, q ++ [a, b] = (q ++ [a]) ++ [b] by simp] at hK'
      have := (List.append_inj' hK' rfl).2
      simp at this
    | @app p I _ n' l e rs hA he hm hp =>
      obtain ⟨h1, h2⟩ := List.append_inj' hK' rfl
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at h2
      subst h1 h2
      rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨x, hx, hxI, hh⟩ := hc.2.2 I ρ ⟨_, rs, hκ, hA, hρ⟩
        exact ⟨x, hx, I, hxI, l, e, he, hm, by rw [hp, ainst_path hA], Or.inl hh⟩
      · rw [List.mem_singleton] at hρ
        subst hρ
        obtain ⟨x, hx, hxI⟩ := hc.1.2.2 I ⟨_, rs, hκ, hA⟩
        exact ⟨x, hx, I, hxI, l, e, he, hm, by rw [hp, ainst_path hA], Or.inr rfl⟩

/-- The instances the states of a walk along `K` reach through an application. -/
theorem app_wat {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {K : Key} {L : List eval.query.world.Reached}
    (hc : AtKeyW nodes w heap ps wild K L) (n : Nat) (J : Instance) :
    (∃ I, StateOf nodes heap L I ∧ AppOf w I n J) ↔ WAt w wild (K ++ [.application n]) J := by
  constructor
  · rintro ⟨I, ⟨x, hx, hxI⟩, l, e, he, hm, hp⟩
    obtain ⟨κ, rs, hκ, hA⟩ := stateOf_wat hc hx hxI
    exact ⟨_, _, wmatch_app.mpr ⟨κ, rfl, hκ⟩, .app hA he hm (by rw [hp, ainst_path hA])⟩
  · rintro ⟨κ', rs', hκ', hA'⟩
    obtain ⟨κ, rfl, hκ⟩ := wmatch_app.mp hκ'
    obtain ⟨I, rs, l, e, hA, he, hm, hp⟩ := ainst_app_iff.mp ⟨rs', hA'⟩
    obtain ⟨x, hx, hxI⟩ := hc.1.2.2 I ⟨_, rs, hκ, hA⟩
    exact ⟨I, ⟨x, hx, hxI⟩, l, e, he, hm, by rw [hp, ainst_path hA]⟩

/-- A row at a position `j'` that a walk along `K ++ [label l, position j]` stands for. -/
theorem rowAt_iff {I J : Instance} {l : Nat} {k : Usize} :
    RowAt (I.path ++ [.label l]) (some k) J ↔ J.path = I.path ++ [.label l, .position k.val] := by
  constructor
  · rintro ⟨j', hp, hj⟩
    rw [hp, hj k rfl, List.append_assoc]
    rfl
  · intro hp
    exact ⟨k.val, by rw [hp, List.append_assoc]; rfl, fun y hy => by cases hy; rfl⟩

/-- What the states of a walk along `K` read through a row. -/
theorem row_wrd {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {K : Key} {L : List eval.query.world.Reached}
    (hc : AtKeyW nodes w heap ps wild K L) (l : Nat) (j : Usize) (hz : wild = true → j.val ≠ 0)
    (J : Instance) (ρ : Place) :
    SQ nodes heap ps L (RowP w l j wild) L.length J ρ ↔
      WRd w wild (K ++ [.label l, .position j.val]) J ρ := by
  rw [sq_all]
  have hfw : ∀ {I : Instance} {x : eval.query.world.Reached} {k : Usize} {j' : Nat}, k.val = j' →
      InstanceRep nodes heap x.«instance».val I → x ∈ L →
      (wild = true ∧ 1 ≤ j.val ∧ j' = 0 ∨ j' = j.val) →
      RowRd w I l (some k) (Holds ps x.reads) J ρ →
        WRd w wild (K ++ [.label l, .position j.val]) J ρ := by
    intro I x k j' hk hI hx hjj ⟨D, m, t, hD, hm, hr, ht, hf, hra, hρ⟩
    obtain ⟨κ, rs, hκ, hA⟩ := stateOf_wat hc hx hI
    have hp : J.path = κ ++ [.label l, .position j'] := by
      rw [rowAt_iff.mp hra, ainst_path hA, hk]
    have hW : ∀ κ1, WMatch wild κ1 K →
        WMatch wild (κ1 ++ [.label l, .position j']) (K ++ [.label l, .position j.val]) :=
      fun κ1 h1 => (wmatch_row hz).mpr ⟨κ1, j', rfl, h1, by tauto⟩
    rcases hρ with h | h | h
    · obtain ⟨J', hJ', hq⟩ := hc.2.1 x hx
      rw [← Lists.instanceFun hI _ hJ'] at hq
      obtain ⟨κ1, rs1, hκ1, hA1, hρ1⟩ := hq ρ h
      refine ⟨_, rs1 ++ [⟨I.frame l, m.expr⟩] ++ t.reads, hW κ1 hκ1,
        .row hA1 hD hm hr ht hf (by rw [hp, ← ainst_path hA, ← ainst_path hA1]), ?_⟩
      exact List.mem_append_left _ (List.mem_append_left _ hρ1)
    · subst h
      exact ⟨_, _, hW κ hκ, .row hA hD hm hr ht hf hp,
        List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
    · exact ⟨_, _, hW κ hκ, .row hA hD hm hr ht hf hp, List.mem_append_right _ h⟩
  constructor
  · rintro ⟨x, hx, I, hI, h | ⟨hw, hj, h⟩⟩
    · exact hfw rfl hI hx (Or.inr rfl) h
    · exact hfw rfl hI hx (Or.inl ⟨hw, hj, rfl⟩) h
  · rintro ⟨κ', rs', hκ', hA', hρ⟩
    obtain ⟨κ, j', rfl, hκ, hj⟩ := (wmatch_row hz).mp hκ'
    generalize hK' : κ ++ [Segment.label l, .position j'] = K' at hA'
    cases hA' with
    | root => simp at hK'
    | app _ _ _ _ =>
      rw [show ∀ (q : Key) a b, q ++ [a, b] = (q ++ [a]) ++ [b] by simp] at hK'
      have := (List.append_inj' hK' rfl).2
      simp at this
    | @row p I r l' k D m t rs hA hD hmm hr ht hf hp =>
      obtain ⟨h1, h2⟩ := List.append_inj' hK' rfl
      simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      subst h1
      have hrow : ∀ (u : Usize), u.val = j' →
          RowAt (I.path ++ [.label l]) (some u) J := fun u hu =>
        rowAt_iff.mpr (by rw [hp, ainst_path hA, hu])
      have hB : ∀ x, x ∈ L → InstanceRep nodes heap x.«instance».val I → Holds ps x.reads ρ ∨
          ρ = ⟨I.frame l, m.expr⟩ ∨ ρ ∈ t.reads →
          ∃ x ∈ L, ∃ I', InstanceRep nodes heap x.«instance».val I' ∧
            RowStepRd w I' l j wild (Holds ps x.reads) J ρ := by
        intro x hx hxI hh
        rcases hj with rfl | ⟨hw, hj1, rfl⟩
        · exact ⟨x, hx, I, hxI, Or.inl ⟨D, m, t, hD, hmm, hr, ht, hf, hrow j rfl, hh⟩⟩
        · exact ⟨x, hx, I, hxI, Or.inr ⟨hw, hj1, D, m, t, hD, hmm, hr, ht, hf, hrow 0#usize rfl, hh⟩⟩
      rcases List.mem_append.mp hρ with hρ | hρ
      · rcases List.mem_append.mp hρ with hρ | hρ
        · obtain ⟨x, hx, hxI, hh⟩ := hc.2.2 I ρ ⟨_, rs, hκ, hA, hρ⟩
          exact hB x hx hxI (Or.inl hh)
        · rw [List.mem_singleton] at hρ
          obtain ⟨x, hx, hxI⟩ := hc.1.2.2 I ⟨_, rs, hκ, hA⟩
          exact hB x hx hxI (Or.inr (Or.inl hρ))
      · obtain ⟨x, hx, hxI⟩ := hc.1.2.2 I ⟨_, rs, hκ, hA⟩
        exact hB x hx hxI (Or.inr (Or.inr hρ))

/-- The instances the states of a walk along `K` reach through a row. -/
theorem row_wat {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {K : Key} {L : List eval.query.world.Reached}
    (hc : AtKeyW nodes w heap ps wild K L) (l : Nat) (j : Usize) (hz : wild = true → j.val ≠ 0)
    (J : Instance) :
    (∃ I, StateOf nodes heap L I ∧ RowStepOf w I l j wild J) ↔
      WAt w wild (K ++ [.label l, .position j.val]) J := by
  constructor
  · rintro ⟨I, ⟨x, hx, hxI⟩, hJ⟩
    obtain ⟨κ, rs, hκ, hA⟩ := stateOf_wat hc hx hxI
    have go : ∀ (k : Usize) (j' : Nat), k.val = j' → (j' = j.val ∨ (wild = true ∧ 1 ≤ j.val ∧ j' = 0)) →
        RowOf w I l (some k) J → WAt w wild (K ++ [.label l, .position j.val]) J := by
      rintro k j' rfl hjj ⟨D, m, t, hD, hm, hr, ht, hf, hra⟩
      exact ⟨_, _, (wmatch_row hz).mpr ⟨κ, k.val, rfl, hκ, hjj⟩,
        .row hA hD hm hr ht hf (by rw [rowAt_iff.mp hra, ainst_path hA])⟩
    rcases hJ with h | ⟨hw, hj, h⟩
    · exact go j j.val rfl (Or.inl rfl) h
    · exact go 0#usize 0 rfl (Or.inr ⟨hw, hj, rfl⟩) h
  · rintro ⟨κ', rs', hκ', hA'⟩
    obtain ⟨κ, j', rfl, hκ, hj⟩ := (wmatch_row hz).mp hκ'
    obtain ⟨I, rs, D, m, t, hA, hD, hm, hr, ht, hf, hp⟩ := ainst_row_iff.mp ⟨rs', hA'⟩
    obtain ⟨x, hx, hxI⟩ := hc.1.2.2 I ⟨_, rs, hκ, hA⟩
    refine ⟨I, ⟨x, hx, hxI⟩, ?_⟩
    rcases hj with rfl | ⟨hw, hj1, rfl⟩
    · exact Or.inl ⟨D, m, t, hD, hm, hr, ht, hf, rowAt_iff.mpr (by rw [hp, ainst_path hA])⟩
    · exact Or.inr ⟨hw, hj1, D, m, t, hD, hm, hr, ht, hf,
        rowAt_iff.mpr (by rw [hp, ainst_path hA]; rfl)⟩

/-- What the states of a walk along `K` read on the way to the list of rows `l`. -/
theorem list_wrd {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {K : Key} {L : List eval.query.world.Reached}
    (hc : AtKeyW nodes w heap ps wild K L) (l : Nat) (ρ : Place) :
    SQ nodes heap ps L (ListP w l) L.length J0 ρ ↔
      ∃ κ I rs D m, WMatch wild κ K ∧ AInstanceAt w κ I rs ∧
        w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧ w.RowsRead I l m ∧
        (ρ ∈ rs ∨ ρ = ⟨I.frame l, m.expr⟩) := by
  rw [sq_all]
  constructor
  · rintro ⟨x, hx, I, hI, D, m, hD, hm, hr, hρ⟩
    obtain ⟨κ, rs, hκ, hA⟩ := stateOf_wat hc hx hI
    rcases hρ with h | h
    · obtain ⟨J', hJ', hq⟩ := hc.2.1 x hx
      rw [← Lists.instanceFun hI _ hJ'] at hq
      obtain ⟨κ1, rs1, hκ1, hA1, hρ1⟩ := hq ρ h
      exact ⟨κ1, I, rs1, D, m, hκ1, hA1, hD, hm, hr, Or.inl hρ1⟩
    · exact ⟨κ, I, rs, D, m, hκ, hA, hD, hm, hr, Or.inr h⟩
  · rintro ⟨κ, I, rs, D, m, hκ, hA, hD, hm, hr, hρ⟩
    rcases hρ with h | h
    · obtain ⟨x, hx, hxI, hh⟩ := hc.2.2 I ρ ⟨κ, rs, hκ, hA, h⟩
      exact ⟨x, hx, I, hxI, D, m, hD, hm, hr, Or.inl hh⟩
    · obtain ⟨x, hx, hxI⟩ := hc.1.2.2 I ⟨κ, rs, hκ, hA⟩
      exact ⟨x, hx, I, hxI, D, m, hD, hm, hr, Or.inr h⟩

/-! ## The lists read along the key -/

/-- A walk stands for keys that match prefixes of the key walked. -/
theorem wto_of {wild : Bool} {R q κ : Key} (hκ : WMatch wild κ q) (hq : q <+: R) :
    WTo wild R κ := by
  cases wild
  · show κ <+: R
    rw [show κ = q from hκ]
    exact hq
  · exact ⟨q, hq, hκ⟩

/-- No list is read at a part where no instance is at the keys a walk stands for. -/
theorem lRd_le {w : World} {wild : Bool} {R : Key} {i i' : Nat} (hii : i ≤ i')
    (hno : ∀ q l j rest, R = q ++ [.label l, .position j] ++ rest → i ≤ q.length →
      ∀ κ I rs, WMatch wild κ q → ¬ AInstanceAt w κ I rs) (ρ : Place) :
    LRd w wild R i' ρ ↔ LRd w wild R i ρ := by
  constructor
  · rintro ⟨q, l, j, rest, κ, I, rs, D, m, hR, hq, hκ, hA, hrest⟩
    by_cases h : q.length < i
    · exact ⟨q, l, j, rest, κ, I, rs, D, m, hR, h, hκ, hA, hrest⟩
    · exact absurd hA (hno q l j rest hR (by omega) κ I rs hκ)
  · rintro ⟨q, l, j, rest, κ, I, rs, D, m, hR, hq, hrest⟩
    exact ⟨q, l, j, rest, κ, I, rs, D, m, hR, by omega, hrest⟩

/-- The parts of a key at a row. -/
theorem get_of_split {R q rest : Key} {l j : Nat} (h : R = q ++ [.label l, .position j] ++ rest) :
    R[q.length]? = some (.label l) ∧ R[q.length + 1]? = some (.position j) := by
  subst h
  simp

/-- A prefix of a key, by its length. -/
theorem take_of_split {R q T : Key} (h : R = q ++ T) {i : Nat} (hi : i ≤ q.length) :
    q.take i = R.take i := by
  rw [h, List.take_append_of_le_length hi]

/-- No instance past the part `i` of a key, when no instance is at it. -/
theorem no_after_empty {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {R : Key} {i : Nat} (hwk : walkable (R.take i) = true)
    (hc : AtKeyW nodes w heap ps wild (R.take i) []) :
    ∀ q l j rest, R = q ++ [.label l, .position j] ++ rest → i ≤ q.length →
      ∀ κ I rs, WMatch wild κ q → ¬ AInstanceAt w κ I rs := by
  intro q l j rest hR hq κ I rs hκ hA
  have hqt : q = R.take i ++ q.drop i := by
    rw [← take_of_split (by rw [hR, List.append_assoc]) hq, List.take_append_drop]
  rw [hqt] at hκ
  obtain ⟨a, b, rfl, ha, -⟩ := wmatch_append hκ
  obtain ⟨J, rs', hJ⟩ := ainst_prefix hA a b rfl (by rw [wmatch_walkable ha]; exact hwk)
  obtain ⟨x, hx, -⟩ := hc.1.2.2 J ⟨a, rs', ha, hJ⟩
  cases hx

/-- No walkable step starts at the part `i` of a key. -/
def NoStep (R : Key) (i : Nat) : Prop := ∀ x, x ≠ [] → x <+: R.drop i → walkable x = false

theorem noStep_pos {R : Key} {i k : Nat} (h : R[i]? = some (.position k)) : NoStep R i := by
  intro x hx ⟨t, ht⟩
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hlt, heq] at ht
  rcases x with _ | ⟨a, x⟩
  · exact absurd rfl hx
  · simp only [List.cons_append, List.cons.injEq] at ht
    rw [ht.1]
    rfl

theorem noStep_label {R : Key} {i l : Nat} (h : R[i]? = some (.label l))
    (h2 : ∀ j, R[i + 1]? ≠ some (.position j)) : NoStep R i := by
  intro x hx ⟨t, ht⟩
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hlt, heq] at ht
  rcases x with _ | ⟨a, x⟩
  · exact absurd rfl hx
  · simp only [List.cons_append, List.cons.injEq] at ht
    obtain ⟨rfl, ht⟩ := ht
    rcases x with _ | ⟨b, x⟩
    · rfl
    · have hb : R[i + 1]? = some b := by
        have := congrArg (·[0]?) ht
        simpa [List.getElem?_drop] using this.symm
      rcases b with l2 | n2 | j2
      · rfl
      · rfl
      · exact absurd hb (h2 j2)

/-- No instance past the part `i` of a key where no walkable step starts. -/
theorem no_after_bad {w : World} {wild : Bool} {R : Key} {i : Nat}
    (hwk : walkable (R.take i) = true) (hns : NoStep R i) :
    ∀ q l j rest, R = q ++ [.label l, .position j] ++ rest → i ≤ q.length →
      ∀ κ I rs, WMatch wild κ q → ¬ AInstanceAt w κ I rs := by
  intro q l j rest hR hq κ I rs hκ hA
  have hwq : walkable q = true := by rw [← wmatch_walkable hκ]; exact ainst_walkable hA
  have hqt : q = R.take i ++ q.drop i := by
    rw [← take_of_split (by rw [hR, List.append_assoc]) hq, List.take_append_drop]
  have hx : walkable (q.drop i ++ [.label l, .position j]) = true := by
    have h1 : walkable (q ++ [.label l, .position j]) = true := by
      rw [walkable_append _ hwq]; rfl
    rw [hqt, List.append_assoc, walkable_append _ hwk] at h1
    exact h1
  have hpre : q.drop i ++ [.label l, .position j] <+: R.drop i := by
    refine ⟨rest, ?_⟩
    simp only [hR, List.append_assoc, List.drop_append_of_le_length hq]
  rw [hns _ (by simp) hpre] at hx
  cases hx

/-- The keys a walk stands for past a part where no walkable step starts: none. -/
theorem no_wat_bad {w : World} {wild : Bool} {R : Key} {i : Nat} (hi : i < R.length)
    (hwk : walkable (R.take i) = true) (hns : NoStep R i) (J : Instance) :
    ¬ WAt w wild R J := by
  rintro ⟨κ, rs, hκ, hA⟩
  have h1 := ainst_walkable hA
  rw [wmatch_walkable hκ, ← List.take_append_drop i R, walkable_append _ hwk,
    hns _ (by simp; omega) (List.prefix_refl _)] at h1
  cases h1

/-- No states, when no instance is at the keys a walk stands for. -/
theorem atKeyW_nil {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {wild : Bool} {K : Key} (hno : ∀ J, ¬ WAt w wild K J) :
    AtKeyW nodes w heap ps wild K [] := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun J hJ => absurd hJ (hno J)⟩, rdSound_nil, ?_⟩
  · cases hx
  · cases hx
  rintro J ρ ⟨κ, rs, hκ, hA, -⟩
  exact absurd ⟨κ, rs, hκ, hA⟩ (hno J)

/-- The lists read past an application. -/
theorem lRd_app {w : World} {wild : Bool} {R : Key} {i n : Nat}
    (h : R[i]? = some (.application n)) (ρ : Place) :
    LRd w wild R (i + 1) ρ ↔ LRd w wild R i ρ := by
  constructor
  · rintro ⟨q, l, j, rest, κ, I, rs, D, m, hR, hq, hrest⟩
    refine ⟨q, l, j, rest, κ, I, rs, D, m, hR, ?_, hrest⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
    · exact hq
    · have := (get_of_split hR).1
      rw [hq, h] at this
      cases this
  · rintro ⟨q, l, j, rest, κ, I, rs, D, m, hR, hq, hrest⟩
    exact ⟨q, l, j, rest, κ, I, rs, D, m, hR, by omega, hrest⟩

/-- The lists read past a row: those before, and the list of the row at the instances before it. -/
theorem lRd_row {w : World} {wild : Bool} {R : Key} {i l j : Nat}
    (h1 : R[i]? = some (.label l)) (h2 : R[i + 1]? = some (.position j)) (ρ : Place) :
    LRd w wild R (i + 2) ρ ↔ LRd w wild R i ρ ∨
      ∃ κ I rs D m, WMatch wild κ (R.take i) ∧ AInstanceAt w κ I rs ∧
        w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧ w.RowsRead I l m ∧
        (ρ ∈ rs ∨ ρ = ⟨I.frame l, m.expr⟩) := by
  have hi1 : i + 1 < R.length := (List.getElem?_eq_some_iff.mp h2).1
  constructor
  · rintro ⟨q, l', j', rest, κ, I, rs, D, m, hR, hq, hκ, hA, hrest⟩
    by_cases hlt : q.length < i
    · exact Or.inl ⟨q, l', j', rest, κ, I, rs, D, m, hR, hlt, hκ, hA, hrest⟩
    · obtain ⟨g1, g2⟩ := get_of_split hR
      by_cases he : q.length = i
      · rw [he, h1] at g1
        cases g1
        have hq' : q = R.take i := by
          rw [← he, ← take_of_split (by rw [hR, List.append_assoc]) le_rfl, List.take_length]
        rw [hq'] at hκ
        exact Or.inr ⟨κ, I, rs, D, m, hκ, hA, hrest⟩
      · rw [show q.length = i + 1 by omega, h2] at g1
        cases g1
  · rintro (⟨q, l', j', rest, κ, I, rs, D, m, hR, hq, hrest⟩ | ⟨κ, I, rs, D, m, hκ, hrest⟩)
    · exact ⟨q, l', j', rest, κ, I, rs, D, m, hR, by omega, hrest⟩
    · refine ⟨R.take i, l, j, R.drop (i + 2), κ, I, rs, D, m, ?_, by simp, hκ, hrest⟩
      obtain ⟨hlt1, heq1⟩ := List.getElem?_eq_some_iff.mp h1
      obtain ⟨hlt2, heq2⟩ := List.getElem?_eq_some_iff.mp h2
      conv_lhs => rw [← List.take_append_drop i R]
      rw [List.drop_eq_getElem_cons hlt1, heq1, List.drop_eq_getElem_cons hlt2, heq2]
      simp

end Lemma.Link.QueryWorld
