module
public import Proofs.Query.RoomCountCntLen
public import Proofs.Query.RoomCountLegitEns
public import Proofs.QueryPinnedUnique
public import Proofs.Query.RoomCountCntFamStep

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 1: **what a count bounds** (`CntOK`).

A count `k : Room.Cnt` bounds a place `π` of a world when
- `v`: the instances `π` may be (`InstS`) are at most `k.v`;
- `ei`: the instances its elements may force to (`ElemInst`) are at most `k.ei`;
- `el`: the places of its pending elements (`ElemPl`) are at most `k.el`;
- `ee`: the instances one element may force to (`TInst`) are at most `k.ee`.

These are the counts of the world that the planner's node weights use (lcn-run-4 section 4 (a)):
the members a projection reads are at the instances of its operand, the elements a pick or a binder
reads are pending elements of a list. A set of at most `n` elements is `AtMost` (a finset holds it).

`CntWorld` gathers what the count uses of a world: type soundness (`TS.Hyp`), the ranking
(`RankedWorld`), legit binders (`Legit`), instances whose arguments are pending (`PendArgs`), the
fixpoint of the places that change (`changes`), and at most one outcome of a place with no
`present` source (`unique`). Both worlds of a plan have it (`cntWorld_widening`,
`cntWorld_accepting`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.FrameHold

/-! ## Sets of at most `n` elements -/

/-- A set of at most `n` elements: a finset of at most `n` elements holds it. -/
def AtMost {α : Type} (S : Set α) (n : Nat) : Prop :=
  ∃ s : Finset α, (∀ x ∈ S, x ∈ s) ∧ s.card ≤ n

theorem AtMost.mono {α : Type} {S T : Set α} {m n : Nat} (h : AtMost T m) (hs : ∀ x ∈ S, x ∈ T)
    (hn : m ≤ n) : AtMost S n := by
  obtain ⟨s, hs', hc⟩ := h
  exact ⟨s, fun x hx => hs' x (hs x hx), hc.trans hn⟩

theorem AtMost.none {α : Type} {S : Set α} (h : ∀ x, x ∉ S) (n : Nat) : AtMost S n :=
  ⟨∅, fun x hx => absurd hx (h x), by simp⟩

theorem AtMost.union {α : Type} {S T : Set α} {m n : Nat} (hS : AtMost S m) (hT : AtMost T n) :
    AtMost (S ∪ T) (m + n) := by
  obtain ⟨s, hs, hc⟩ := hS
  obtain ⟨t, ht, hd⟩ := hT
  refine ⟨s ∪ t, fun x hx => ?_, (Finset.card_union_le _ _).trans (by omega)⟩
  rcases hx with h | h
  · exact Finset.mem_union_left _ (hs x h)
  · exact Finset.mem_union_right _ (ht x h)

theorem AtMost.of_or {α : Type} {S T U : Set α} {m n : Nat} (hS : AtMost S m) (hT : AtMost T n)
    (h : ∀ x ∈ U, x ∈ S ∨ x ∈ T) : AtMost U (m + n) :=
  (hS.union hT).mono (fun x hx => h x hx) le_rfl

/-- A set with at most one element. -/
theorem AtMost.sub_one {α : Type} {S : Set α} (h : ∀ x ∈ S, ∀ y ∈ S, x = y) : AtMost S 1 := by
  by_cases hne : ∃ x, x ∈ S
  · obtain ⟨x, hx⟩ := hne
    exact ⟨{x}, fun y hy => Finset.mem_singleton.mpr (h y hy x hx), by simp⟩
  · exact ⟨∅, fun y hy => absurd ⟨y, hy⟩ hne, by simp⟩

theorem AtMost.singleton {α : Type} (x : α) : AtMost {y | y = x} 1 :=
  AtMost.sub_one fun a ha b hb => by
    have h1 : a = x := ha
    have h2 : b = x := hb
    rw [h1, h2]

/-- A union over at most `m` indices of sets of at most `n` elements each. -/
theorem AtMost.biUnion {α β : Type} {I : Set α} {f : α → Set β} {m n : Nat} (hI : AtMost I m)
    (hf : ∀ i ∈ I, AtMost (f i) n) : AtMost {y | ∃ i ∈ I, y ∈ f i} (m * n) := by
  obtain ⟨s, hs, hc⟩ := hI
  let g : α → Finset β := fun i => if h : i ∈ I then (hf i h).choose else ∅
  have hg : ∀ i, (g i).card ≤ n := by
    intro i
    simp only [g]
    split
    · exact (Classical.choose_spec (hf i ‹_›)).2
    · simp
  refine ⟨s.biUnion g, fun y hy0 => ?_, ?_⟩
  · obtain ⟨i, hi, hy⟩ := hy0
    refine Finset.mem_biUnion.mpr ⟨i, hs i hi, ?_⟩
    simp only [g, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hf i hi)).1 y hy
  · calc (s.biUnion g).card ≤ ∑ i ∈ s, (g i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ s, n := Finset.sum_le_sum fun i _ => hg i
      _ = s.card * n := by simp
      _ ≤ m * n := Nat.mul_le_mul_right _ hc

/-- A union over the indices of a list, each set within its own bound. -/
theorem AtMost.list {ι β : Type} (l : List ι) (f : ι → Set β) (c : ι → Nat)
    (h : ∀ i ∈ l, AtMost (f i) (c i)) : AtMost {y | ∃ i ∈ l, y ∈ f i} (l.map c).sum := by
  induction l with
  | nil => exact AtMost.none (fun y hy => by obtain ⟨i, hi, _⟩ := hy; simp at hi) _
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ((h x List.mem_cons_self).union (ih fun i hi => h i (List.mem_cons_of_mem _ hi))).mono
      (fun y hy => ?_) le_rfl
    obtain ⟨i, hi, hy⟩ := hy
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inl hy
    · exact Or.inr ⟨i, hi, hy⟩

/-! ## What a count bounds -/

/-- The instances a place may be. -/
def InstS (w : World) (π : Place) : Set Instance := {j | MayOut w π (.val (.inst j))}

/-- The instances a thunk may force to. -/
def TInst (w : World) (t : Thunk) : Set Instance := {j | ForceOut w t (.val (.inst j))}

/-- The instances the elements of the lists of a place may force to. -/
def ElemInst (w : World) (π : Place) : Set Instance :=
  {j | ∃ t, ElemFrom w π t ∧ ForceOut w t (.val (.inst j))}

/-- The places of the pending elements of the lists of a place. -/
def ElemPl (w : World) (π : Place) : Set Place := {ρ | ElemFrom w π (.pending ρ.expr ρ.frame)}

/-- **A count bounds the sets of a place**: its instances, the instances of its elements, its
pending elements, and the instances of each element. -/
structure CntB (w : World) (π : Place) (k : Cnt) : Prop where
  v : AtMost (InstS w π) k.v
  ei : AtMost (ElemInst w π) k.ei
  el : AtMost (ElemPl w π) k.el
  ee : ∀ t, ElemFrom w π t → AtMost (TInst w t) k.ee

/-- The scan visits each list position, including repeated thunks. Ready
elements need only the per-position allowance. A pending position visits
each instance in the record of its expression. -/
noncomputable def pendingVisits (w : World) : Thunk → Nat
  | .ready _ => 0
  | .pending x Φ => (InstS w ⟨Φ,x⟩).ncard

def PendingBound (w : World) (π : Place) (n : Nat) : Prop :=
  ∀ ts, MayOut w π (.val (.list ts)) → (ts.map (pendingVisits w)).sum ≤ n

theorem pending_empty {w : World} {π : Place} {n : Nat}
    (empty : ∀ q, q ∉ ElemPl w π) : PendingBound w π n := by
  intro ts out
  have eq : (ts.map (pendingVisits w)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hx
    cases t with
    | ready => rfl
    | pending e Ψ => exact (empty ⟨Ψ,e⟩ (.list out rfl mem)).elim
  exact eq ▸ Nat.zero_le _

theorem PendingBound.of_list {w : World} {π : Place} {n : Nat}
    (h : PendingBound w π n) {v : Value} {ts : List Thunk}
    (out : MayOut w π (.val v)) (ls : v.asList? = some ts) :
    (ts.map (pendingVisits w)).sum ≤ n := by
  cases v <;> simp only [Value.asList?,reduceCtorEq,Option.some.injEq] at ls
  · subst ts; exact h _ out
  · subst ts
    simp [List.map_map,Function.comp_def,pendingVisits]

theorem AtMost.ncard {α : Type} {s : Set α} {n : Nat} (h : AtMost s n) : s.ncard ≤ n := by
  obtain ⟨u,sub,card⟩ := h
  exact (Set.ncard_le_ncard (t := (u : Set α)) sub u.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact card)

/-- **A count bounds a place**: the sets of `CntB`; a place with a list has a count of at least
one value (`pos`); for every relation of records with the families of `FamsAt`, a record of the
place has at most `fa` families (`fa`), and a record of the place of a pending element of its lists
at most `fe` (`fe`). -/
structure CntOK (w : World) (π : Place) (k : Cnt) : Prop extends CntB w π k where
  visits : PendingBound w π k.ei
  pos : ∀ v, MayOut w π (.val v) → v.IsListLike → 1 ≤ k.v
  fa : ∀ rec, FamsAt w rec → ∀ a, rec π a → AtMost (FamS a) k.fa
  fe : ∀ rec, FamsAt w rec → ∀ ρ ∈ ElemPl w π, ∀ b, rec ρ b → AtMost (FamS b) k.fe

/-- One count is part by part at most another. -/
def Cnt.Le (x y : Cnt) : Prop :=
  x.v ≤ y.v ∧ x.ei ≤ y.ei ∧ x.el ≤ y.el ∧ x.ee ≤ y.ee ∧ x.fa ≤ y.fa ∧ x.fe ≤ y.fe

theorem CntB.mono {w : World} {π : Place} {k k' : Cnt} (h : CntB w π k) (hk : Cnt.Le k k') :
    CntB w π k' :=
  ⟨h.v.mono (fun _ h => h) hk.1, h.ei.mono (fun _ h => h) hk.2.1, h.el.mono (fun _ h => h) hk.2.2.1,
    fun t ht => (h.ee t ht).mono (fun _ h => h) hk.2.2.2.1⟩

theorem CntOK.mono {w : World} {π : Place} {k k' : Cnt} (h : CntOK w π k) (hk : Cnt.Le k k') :
    CntOK w π k' :=
  ⟨h.toCntB.mono hk, fun ts out => (h.visits ts out).trans hk.2.1, fun v hv hl => (h.pos v hv hl).trans hk.1,
    fun rec hR a ha => (h.fa rec hR a ha).mono (fun _ h => h) hk.2.2.2.2.1,
    fun rec hR ρ hρ b hb => (h.fe rec hR ρ hρ b hb).mono (fun _ h => h) hk.2.2.2.2.2⟩

/-- A count with the place itself as one more family bounds what the count bounds. -/
theorem CntOK.own {w : World} {π : Place} {k : Cnt} (h : CntOK w π k) : CntOK w π k.own :=
  h.mono ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.le_succ _, le_rfl⟩

/-- A place whose instances and elements are those of another: the sets of its count. -/
theorem CntB.of_sub {w : World} {π ρ : Place} {k : Cnt} (h : CntB w ρ k)
    (hi : ∀ j, MayOut w π (.val (.inst j)) → MayOut w ρ (.val (.inst j)))
    (he : ∀ t, ElemFrom w π t → ElemFrom w ρ t) : CntB w π k :=
  ⟨h.v.mono (fun j hj => hi j hj) le_rfl,
    h.ei.mono (fun j hj => by obtain ⟨t, ht, hf⟩ := hj; exact ⟨t, he t ht, hf⟩) le_rfl,
    h.el.mono (fun σ hσ => he _ hσ) le_rfl, fun t ht => h.ee t (he t ht)⟩

/-- A place with no instance and no element: every count bounds its sets. -/
theorem CntB.none {w : World} {π : Place} (hi : ∀ j, ¬ MayOut w π (.val (.inst j)))
    (he : ∀ t, ¬ ElemFrom w π t) (k : Cnt) : CntB w π k :=
  ⟨AtMost.none (fun _ hj => hi _ hj) _, AtMost.none (fun _ hj => by obtain ⟨t, ht, _⟩ := hj; exact he t ht) _,
    AtMost.none (fun _ hσ => he _ hσ) _, fun t ht => absurd ht (he t)⟩

/-! ## The families of the records -/

/-- The families of the records `f ρ` of the places `ρ` of `G` that `rec` relates them to. -/
def FamU (rec : Place → ARec → Prop) (f : Place → ARec) (G : Set Place) : Set Place :=
  {σ | ∃ ρ ∈ G, rec ρ (f ρ) ∧ σ ∈ (f ρ).families}

theorem famU_mono {rec : Place → ARec → Prop} {f : Place → ARec} {G G' : Set Place}
    (h : ∀ ρ ∈ G, ρ ∈ G') : ∀ σ ∈ FamU rec f G, σ ∈ FamU rec f G' := by
  rintro σ ⟨ρ, hρ, hr, hσ⟩
  exact ⟨ρ, h ρ hρ, hr, hσ⟩

theorem famU_none {rec : Place → ARec → Prop} {f : Place → ARec} {G : Set Place}
    (h : ∀ ρ, ρ ∉ G) (n : Nat) : AtMost (FamU rec f G) n :=
  AtMost.none (fun σ hσ => by obtain ⟨ρ, hρ, -⟩ := hσ; exact h ρ hρ) n

/-- The families over at most `m` places, each record with at most `n`. -/
theorem famU_le {rec : Place → ARec → Prop} {f : Place → ARec} {G : Set Place} {m n : Nat}
    (hG : AtMost G m) (hb : ∀ ρ ∈ G, ∀ b, rec ρ b → AtMost (FamS b) n) :
    AtMost (FamU rec f G) (m * n) := by
  refine (AtMost.biUnion (I := {ρ | ρ ∈ G ∧ rec ρ (f ρ)}) (f := fun ρ => FamS (f ρ))
    (hG.mono (fun ρ h => h.1) le_rfl) (fun ρ h => hb ρ h.1 _ h.2)).mono ?_ le_rfl
  rintro σ ⟨ρ, hρ, hr, hσ⟩
  exact ⟨ρ, ⟨hρ, hr⟩, hσ⟩

/-- The families over one place. -/
theorem famU_one {rec : Place → ARec → Prop} {f : Place → ARec} {ρ : Place} {n : Nat}
    (hb : ∀ b, rec ρ b → AtMost (FamS b) n) : AtMost (FamU rec f {x | x = ρ}) n := by
  have := famU_le (rec := rec) (f := f) (AtMost.singleton ρ) (fun x hx b hb' => by
    have e : x = ρ := hx
    subst e
    exact hb b hb')
  simpa using this

theorem famU_union {rec : Place → ARec → Prop} {f : Place → ARec} {G G' : Set Place} {m n : Nat}
    (h : AtMost (FamU rec f G) m) (h' : AtMost (FamU rec f G') n) :
    AtMost (FamU rec f {ρ | ρ ∈ G ∨ ρ ∈ G'}) (m + n) :=
  (h.union h').mono (fun σ hσ => by
    obtain ⟨ρ, hρ, hr, hs⟩ := hσ
    rcases hρ with hρ | hρ
    · exact Or.inl ⟨ρ, hρ, hr, hs⟩
    · exact Or.inr ⟨ρ, hρ, hr, hs⟩) le_rfl

/-- **The families of a record of `τ`**: `τ` and the families of the records of the places of a
set `G` that holds every `FamStep` of `τ`, bounded for every choice of records. -/
theorem fams_le {w : World} {rec : Place → ARec → Prop} (hR : FamsAt w rec) {τ : Place} {a : ARec}
    (ha : rec τ a) {G : Set Place} (hG : ∀ ρ, FamStep w τ ρ → ρ ∈ G) {n : Nat}
    (hU : ∀ f, AtMost (FamU rec f G) n) : AtMost (FamS a) (n + 1) := by
  obtain ⟨f, hf⟩ := hR τ a ha
  refine ((hU f).union (AtMost.singleton τ)).mono (fun σ hσ => ?_) le_rfl
  rcases hf σ hσ with rfl | ⟨ρ, hst, hr, hs⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨ρ, hG ρ hst, hr, hs⟩

/-- A place with no `FamStep` has a record with at most itself among its families. -/
theorem fams_self {w : World} {rec : Place → ARec → Prop} (hR : FamsAt w rec) {τ : Place}
    {a : ARec} (ha : rec τ a) (h : ∀ ρ, ¬ FamStep w τ ρ) : AtMost (FamS a) 1 :=
  fams_le (G := ∅) hR ha (fun ρ hρ => absurd hρ (h ρ)) (fun _ => famU_none (fun _ h => h) 0)

/-- **No instance, no element, no `FamStep`**: a count of at least one value and one family. -/
theorem CntOK.none {w : World} {π : Place} (hi : ∀ j, ¬ MayOut w π (.val (.inst j)))
    (he : ∀ t, ¬ ElemFrom w π t) (hf : ∀ ρ, ¬ FamStep w π ρ) {k : Cnt} (hv : 1 ≤ k.v)
    (hfa : 1 ≤ k.fa) : CntOK w π k :=
  ⟨CntB.none hi he k, pending_empty (fun _ h => he _ h), fun _ _ _ => hv,
    fun _ hR _ ha => (fams_self hR ha hf).mono (fun _ h => h) hfa,
    fun _ _ _ hρ => absurd hρ (he _)⟩

theorem tInst_pending {w : World} {e : Expr} {Ψ : Frame} :
    TInst w (.pending e Ψ) = InstS w ⟨Ψ, e⟩ := by
  ext j
  constructor
  · intro h
    cases h with
    | pending h => exact h
  · intro h
    exact ForceOut.pending h

theorem tInst_ready {w : World} {v : Value} : ∀ j ∈ TInst w (.ready v), v = .inst j := by
  intro j h
  cases h
  rfl

theorem tInst_ready_le {w : World} {v : Value} : AtMost (TInst w (.ready v)) 1 :=
  AtMost.sub_one fun x hx y hy => by
    have h1 := tInst_ready x hx
    have h2 := tInst_ready y hy
    rw [h1] at h2
    exact Value.inst.inj h2

/-- The instances of an element are among the instances of the elements. -/
theorem tInst_sub_elemInst {w : World} {π : Place} {t : Thunk} (ht : ElemFrom w π t) :
    ∀ j ∈ TInst w t, j ∈ ElemInst w π := fun _ hj => ⟨t, ht, hj⟩

/-! ## The world of a count -/

/-- The check of instances whose arguments are pending thunks; no condition on binders. -/
def PendArgs : Check where
  inst i := ∀ a ∈ i.arguments, ∃ (e : Expr) (Ψ : Frame), a.2 = Thunk.pending e Ψ
  bind _ _ _ _ := True

theorem worldCheck_pendArgs {w : World} {A : Annotations} : WorldCheck w A PendArgs where
  root := by simp [PendArgs, Instance.arguments]
  app := fun _ _ _ => by
    simp only [PendArgs, Instance.arguments, List.mem_map]
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a.2, _, rfl⟩
  row := fun _ _ _ _ _ _ _ _ _ => by simp [PendArgs, Instance.arguments]
  sup := fun _ _ _ _ _ _ _ => by simp [PendArgs, Instance.arguments]
  list := fun _ _ _ _ _ _ _ _ _ => trivial
  pend := fun _ _ _ => trivial

/-- What the count uses of a world. -/
structure CntWorld (w : World) (A : Annotations) (L : Limits) : Prop where
  hyp : TS.Hyp w A L
  ranked : RankedWorld w A
  changes : ∀ π, GoodP w A π → MayBePresent w π → w.Changes π
  unique : ∀ π, GoodP w A π → ¬ MayBePresent w π → ∀ o o', MayOut w π o → MayOut w π o' → o = o'

theorem cntWorld_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    CntWorld (c.widening A L) A L where
  hyp := TS.hyp_widening hS _
  ranked := ranked_widening hS (chOf c A L)
  changes := fun π hg hm => changes_widening hS π hg hm
  unique := fun _ hg hnp _ _ h h' => pinned_unique hS hg hnp h h'

theorem cntWorld_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    CntWorld (c.accepting A L) A L where
  hyp := TS.hyp_accepting hS _
  ranked := ranked_accepting hS (chOfA c A L)
  changes := fun π hg hm => changes_accepting hS π hg hm
  unique := fun _ hg hnp _ _ h h' => pinned_uniqueA hS hg hnp h h'

end Lemma.Link.RoomCount.CntS
