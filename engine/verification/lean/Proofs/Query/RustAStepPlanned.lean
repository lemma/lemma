module

public import Proofs.Query.RustLists2LookTyped
public import Proofs.Steps.KeyedRaiseAllR

/-! Part C9b of goal 5, run 11: **`abstract_step` with the keyed rules and `lookup` from the
planner**. `abstract_step_spec` (RustAStep.lean) takes, at `unique`, `index` and `lookup`, the posts
of C8's rules as its premise (`RulePrem`). C8 proves them at a good place from the environment of
`abstract_step` and the planner's premises (`keyedPosts_of_good`, `lookupPosts_of_good`,
RustLists2KeyedTyped.lean and RustLists2LookTyped.lean, which import RustAStep.lean, so the two
are joined here, above both). `RulePremP` is `RulePrem` with those posts replaced by what C8's
theorems need: the planner's room (`queryRoom ≤ roomCap`), the cells within `H0 + Hq`, the counts
(`KeyedCount` at each list a keyed rule may read, `LookupCount`). The rooms of the search of
`lookup` (`LookupRoom`) follow from the room of `abstract_step` when `ga` is at least `lookG`
(`lookupRoom_of_ga`, run 14: linear, `lookG`): the search of `lookup` has at most one witness per
branch (`lookup_witBound`), so `|places given| + 1` nodes. `searchT_le` bounds the tree of any
searched rule by the state (exponential in it: `treeSize (3 * n + 3) n`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

/-! ## The tree of a search from the state

The tree of the search of a rule (`searchEnv`) has `treeSize B D` nodes, `B` the most witnesses of
a place given, `D` the places given. The witnesses of a place are at most three and its parts, and
the parts of a rep are distinct cells of the heap: so `B ≤ 3 * cells + 3`, and the tree is bounded
by the state alone (`searchT_le`). -/

/-- A set of ids below `n` has at most `n` items: its ids are distinct. -/
theorem idSet_len_le {s : eval.query.table.IdSet} {xs : List Nat} (hs : IdSetRep s xs) {n : Nat}
    (hlt : ∀ i ∈ xs, i < n) : s.items.val.length ≤ n := by
  have h1 : s.items.val.length = xs.length := by rw [← hs.1, List.length_map]
  rw [h1]
  calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hs.2.1).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card fun i hi =>
        Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))
    _ = n := Finset.card_range _

/-- The ids of a set whose ids stand for values are cells of the heap: at most the cells. -/
theorem idSet_vals_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {s : eval.query.table.IdSet} {xs : List Nat} {vs : List Value} (hs : IdSetRep s xs)
    (hf : List.Forall₂ (fun i v => ValueRep nodes heap i v) xs vs) :
    s.items.val.length ≤ heap.cells.val.length ∧ vs.length = s.items.val.length := by
  refine ⟨idSet_len_le hs fun i hi => ?_, ?_⟩
  · obtain ⟨v, -, hv⟩ := QuerySearch.forall₂_mem_left hf hi
    exact Lists.value_lt hv
  · rw [← hf.length_eq, ← hs.1, List.length_map]

/-- The parts of a rep: at most three times the cells, both in the Rust and as outcomes. -/
theorem parts_len_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q) :
    QuerySearch.partsLen p ≤ 3 * heap.cells.val.length ∧
      (partOuts q).length ≤ 3 * heap.cells.val.length := by
  obtain ⟨⟨ls, hls, hl⟩, ⟨is, his, hi⟩, ⟨os, hos, ho⟩⟩ := h
  obtain ⟨l1, l2⟩ := idSet_vals_le hls hl
  obtain ⟨o1, o2⟩ := idSet_vals_le hos ho
  have hi' : List.Forall₂ (fun i v => ValueRep nodes heap i v) is (q.insts.map Value.inst) :=
    List.forall₂_map_right_iff.mpr hi
  obtain ⟨i1, i2⟩ := idSet_vals_le his hi'
  rw [List.length_map] at i2
  simp only [QuerySearch.partsLen, partOuts, List.length_append, List.length_map]
  omega

/-- The witnesses of a place whose rep the Rust holds: at most `3 * cells + 3`. -/
theorem witnesses_len_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) (c : Ctx) (ρ : Place)
    (m : Mode) : (witnesses c ρ A m).length ≤ 3 * heap.cells.val.length + 3 := by
  cases A with
  | top q =>
    cases r with
    | Top p =>
      have := (parts_len_le (q := q) h).2
      cases m <;> simp only [witnesses, List.length_cons] <;> omega
    | Single _ => exact h.elim
    | Plain _ _ => exact h.elim
  | single v => cases m <;> simp [witnesses]
  | plain f q =>
    cases r with
    | Plain f' p =>
      have := (parts_len_le (q := q) h.2).2
      cases f <;> cases m <;> simp [witnesses] <;> omega
    | Single _ => exact h.elim
    | Top _ => exact h.elim

/-- The number of ids of a rep the Rust holds: at most three times the cells. -/
theorem repLen_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    QuerySearch.repLen r ≤ 3 * heap.cells.val.length := by
  cases r with
  | Top p => cases A with
    | top q => exact (parts_len_le (q := q) h).1
    | _ => exact h.elim
  | Single _ => simp [QuerySearch.repLen]
  | Plain f p => cases A with
    | plain g q => exact (parts_len_le (q := q) h.2).1
    | _ => exact h.elim

theorem forall₂_mem_right' {α β : Type} {P : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ P l1 l2 → ∀ {b : β}, b ∈ l2 → ∃ a ∈ l1, P a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hr, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr'⟩ := forall₂_mem_right' hr h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr'⟩

theorem foldr_max_le_of {K : Nat} : ∀ {xs : List Nat}, (∀ x ∈ xs, x ≤ K) → xs.foldr max 0 ≤ K
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (foldr_max_le_of fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The witnesses of the places given: at most `3 * cells + 3`. -/
theorem witB_le_cells {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    (hrr : QuerySearch.ReadRepsRep nodes heap rr ps R) (c : Ctx) (m : Mode) :
    QuerySearch.witB c R ps m ≤ 3 * heap.cells.val.length + 3 := by
  unfold QuerySearch.witB
  refine foldr_max_le_of fun x hx => ?_
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r, -, hr⟩ := forall₂_mem_right' hrr.2 hρ
  exact witnesses_len_le hr c ρ m

theorem treeSize_mono_B {B B' : Nat} (h : B ≤ B') : ∀ d, QuerySearch.treeSize B d ≤
    QuerySearch.treeSize B' d
  | 0 => le_refl _
  | d + 1 => by
    simp only [QuerySearch.treeSize]
    exact Nat.add_le_add_left (Nat.mul_le_mul h (treeSize_mono_B h d)) 1

theorem treeSize_succ_le (B : Nat) : ∀ d, QuerySearch.treeSize B d ≤ QuerySearch.treeSize B (d + 1)
  | 0 => by simp [QuerySearch.treeSize]
  | d + 1 => by
    have := treeSize_succ_le B d
    simp only [QuerySearch.treeSize] at this ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul_left B this) 1

theorem treeSize_mono_D (B : Nat) {d d' : Nat} (h : d ≤ d') :
    QuerySearch.treeSize B d ≤ QuerySearch.treeSize B d' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (treeSize_succ_le B _)

/-- **The tree of a search from the state**: at most `treeSize (3 * n + 3) n` nodes for any `n` at
least the cells and the places given. -/
theorem searchT_le {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {w : World} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    (hrr : QuerySearch.ReadRepsRep nodes heap rr ps R) (π : Place) (Cr Cost : Nat) {n : Nat}
    (hc : heap.cells.val.length ≤ n) (hp : ps.length ≤ n) :
    (QuerySearch.searchEnv ctx heap w R ps π Cr Cost).T ≤ QuerySearch.treeSize (3 * n + 3) n := by
  refine (QuerySearch.LoopEnv.T_le_TB (QuerySearch.wit_of_ps QuerySearch.witB_le)).trans ?_
  show QuerySearch.treeSize (QuerySearch.witB w.ctx R ps (modeOf π.expr)) ps.length ≤ _
  exact (treeSize_mono_B (by have := witB_le_cells hrr w.ctx (modeOf π.expr); omega)
    _).trans (treeSize_mono_D _ hp)

/-- The room the search of `lookup` needs of `ga` (`AbstractStepSpec`) at the argument `n` (cells,
kids and places given): the cells and the ids of the reps (`4 * n`), the tree of the search (at
most one witness per branch, `lookupEnv_T`: `n + 1` nodes) with the cells of each node at the most
keys of a `lookup` (`2^20`, so `Cost + 5 ≤ 2^22 + 25`), and `2^45`. Linear in `n`. -/
def lookG (n : Nat) : Nat := 4 * n + (n + 1) * (2 ^ 22 + 25) + 2 ^ 45

/-- **`LookupRoom` from the room of `abstract_step`**: with `ga` at least `lookG`, the room
`ga (cells + kids + places given) + more + 2 ≤ Usize.max` of `AbstractStepSpec` gives every field
of `LookupRoom` at a good `lookup` place. -/
theorem lookupRoom_of_ga {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {more : alloc.vec.Vec eval.outcome.Place} {ga : Nat → Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R) (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hga : ∀ n, lookG n ≤ ga n)
    (hroom : ga (heap.cells.val.length + QueryCanon.kidsSum heap heap.cells.val.length + ps.length) +
      more.val.length + 2 ≤ Usize.max) :
    LookupRoom (lookupEnv ctx heap w R ps Φ t ks) heap more rr ps := by
  set n := heap.cells.val.length + QueryCanon.kidsSum heap heap.cells.val.length + ps.length with hn
  have hks := lookup_keys_le E.H hgπ
  have hT : (lookupEnv ctx heap w R ps Φ t ks).TB ≤ n + 1 := by
    rw [lookupEnv_TB]; omega
  have hG := hga n
  have hC : (lookupEnv ctx heap w R ps Φ t ks).Cost + 5 ≤ 2 ^ 22 + 25 := by
    show 4 * ks.length + 20 + 5 ≤ _; omega
  have hTC : (lookupEnv ctx heap w R ps Φ t ks).TB * ((lookupEnv ctx heap w R ps Φ t ks).Cost + 5) ≤
      (n + 1) * (2 ^ 22 + 25) := Nat.mul_le_mul hT hC
  have hT1 : (lookupEnv ctx heap w R ps Φ t ks).TB ≤
      (lookupEnv ctx heap w R ps Φ t ks).TB * ((lookupEnv ctx heap w R ps Φ t ks).Cost + 5) :=
    Nat.le_mul_of_pos_right _ (by omega)
  simp only [lookG] at hG
  refine ⟨by omega, by omega, by omega, fun x hx => ?_⟩
  obtain ⟨ρ, -, hr⟩ := QuerySearch.forall₂_mem_left E.hrr.2 hx
  have := repLen_le hr
  omega

/-- What C8's keyed rules need of the planner at the list `l` of `unique`/`index` (`keyedPosts_of_good`). -/
def KeyedPlan (w : World) (A : Annotations) (heap : eval.heap.Heap) (ps : List Place)
    (R : Place → ARec) (Φ : Ir.Frame) (l : Expr) : Prop :=
  ∃ N, w.ctx.prog.queryRoom A N ≤ Room.roomCap ∧
    heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N ∧
    ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
      KeyedCount w.ctx.prog A N l ts (repOf (hideR ps R))

/-- What C8's `lookup` needs of the planner (`lookupPosts_of_good`); its `LookupRoom` comes from the
room of `abstract_step` (`lookupRoom_of_ga`). -/
def LookupPlan (w : World) (A : Annotations) (heap : eval.heap.Heap) (Φ : Ir.Frame)
    (t : Expr) (ks : List Expr) : Prop :=
  ∃ N, w.ctx.prog.queryRoom A N ≤ Room.roomCap ∧ LookupCount w.ctx.prog A N w Φ t ks ∧
    heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N

/-- **The premise of the rule of `abstract_step` at `⟨Φ, x⟩`**, with the keyed rules and `lookup`
from the planner (`KeyedPlan`, `LookupPlan`); every other rule as `RulePrem`. -/
def RulePremP (w : World) (A : Annotations) (LL : Limits) (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec)
    (place : eval.outcome.Place) (Φ : Ir.Frame) (x : Expr)
    (more : alloc.vec.Vec eval.outcome.Place) : Prop :=
  match x with
  | .unique l | .index l => KeyedPlan w A heap ps R Φ l
  | .lookup t ks => LookupPlan w A heap Φ t ks
  | _ => RulePrem w A LL ctx heap depths limit rr ps R place Φ x more

/-- **`RulePremP` gives `RulePrem`** at a good place: at `unique`/`index` by `keyedPosts_of_good`,
at `lookup` by `lookupPosts_of_good`, elsewhere it is `RulePrem`. -/
theorem rulePrem_of_plan {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x : Expr}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R) (hmax : Usize.max = 2 ^ 64 - 1)
    {ga : Nat → Nat} (hga : ∀ n, lookG n ≤ ga n)
    (hroom : ga (heap.cells.val.length + QueryCanon.kidsSum heap heap.cells.val.length + ps.length) +
      more.val.length + 2 ≤ Usize.max)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩) (hgπ : GoodP w A ⟨Φ, x⟩)
    (hP : RulePremP w A LL ctx heap depths limit rr ps R place Φ x more) :
    RulePrem w A LL ctx heap depths limit rr ps R place Φ x more := by
  cases x with
  | unique l =>
    intro lI hl
    obtain ⟨N, hroom, hcells, hcount⟩ := hP
    exact keyedPosts_of_good kdRaiseAllR_proof E (Or.inl ⟨rfl, rfl⟩) hp hl hgπ hmax hroom hcells
      hcount
  | index l =>
    intro lI hl
    obtain ⟨N, hroom, hcells, hcount⟩ := hP
    exact keyedPosts_of_good kdRaiseAllR_proof E (Or.inr ⟨rfl, rfl⟩) hp hl hgπ hmax hroom hcells
      hcount
  | lookup t ks =>
    obtain ⟨N, hroomQ, hcount, hcells⟩ := hP
    exact lookupPosts_of_good E hp hgπ hroomQ hcount hcells (lookupRoom_of_ga E hgπ hga hroom)
  | _ => exact hP

/-- **`abstract_step`** (`AStepFull`) from the facts of the world (`AStepEnv`), the place good, and,
at a place that is not an element, the premise of its rule with the keyed rules and `lookup` from
the planner (`RulePremP`). -/
theorem abstract_step_spec_plan {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x : Expr}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R) (hmax : Usize.max = 2 ^ 64 - 1)
    {ga : Nat → Nat} (hga : ∀ n, lookG n ≤ ga n)
    (hroom : ga (heap.cells.val.length + QueryCanon.kidsSum heap heap.cells.val.length + ps.length) +
      more.val.length + 2 ≤ Usize.max)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩) (hgπ : GoodP w A ⟨Φ, x⟩)
    (hP : ¬ Place.IsElement ⟨Φ, x⟩ →
      RulePremP w A LL ctx heap depths limit rr ps R place Φ x more) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ⦄ :=
  abstract_step_spec E hp hgπ fun he => rulePrem_of_plan E hmax hga hroom hp hgπ (hP he)

end Lemma.Link.QueryAStep
