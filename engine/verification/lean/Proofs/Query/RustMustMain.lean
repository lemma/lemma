module
public import Proofs.Query.RustMustBody

/-! Part C10b of goal 5, run 2: **`must` of the machine** (`must`, `machine.rs`). The loop ends with
the entry id holding its set (`must_loop_spec`); `Musts::get` of the place then gives the set of its
canonical place, never its `Err` (that place is the entry's: `done_unique`, `Nodup` of the table),
and so `mustSet` of the place (`must_specL`). `mustKeys_of_kSet`: the keys returned spell the set. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat}

/-- **The loop of `must`.** -/
theorem must_loop_spec {gE g : Nat → Nat} (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hg : Grows g) (hc : WCtx nodes ctx w) (hR : RecallFSpec nodes w false g)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (P : MPrem w A G Ask Stk m D K) {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {B c0 : Nat}
    (hB : B = (compK gE g D K)^[4 * D.card + 2] (wl W0 heap0 ps0 T0))
    (hroom : (4 * D.card + 3) * (B + 1) + 2 * B + 4 ≤ Usize.max)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {d : Nat × Nat}
    (hx : MI nodes ctx w A G Stk m D (compK gE g D K) W0 heap0 ps0 T0 B c0
      (W, heap, kt, sets, wt, st) d) :
    eval.query.machine.must_loop W heap kt sets wt st ⦃
      MPost nodes ctx w A G (compK gE g D K) W0 heap0 ps0 T0 B c0 ⦄ := by
  unfold eval.query.machine.must_loop
  exact loop_ghost (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
    (MI nodes ctx w A G Stk m D (compK gE g D K) W0 heap0 ps0 T0 B c0) _ _
    (fun x d hx => by
      rcases x with ⟨a, b, c, e, f, s⟩
      have h := must_body_spec hwe hgE hg hc hR hens hcan P hB hroom _ d hx
      dsimp only at h ⊢
      refine spec_mono h ?_
      intro y hy
      cases y <;> exact hy) d _ hx

/-- The answer of `must` of a set of keys. -/
def mkOf : eval.query.machine.KeySet → eval.query.machine.MustKeys
  | .All => .All
  | .Keys s => .Keys s.items

/-- The keys of a list of path ids: those of its ids. -/
theorem forall₂_mem {heap : eval.heap.Heap} {is : List Usize} {ys : List Key}
    (h : List.Forall₂ (fun i k => PathRep heap i.val k) is ys) (k : Key) :
    k ∈ ys ↔ ∃ i ∈ is, PathRep heap i.val k := by
  induction h with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    simp only [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hk⟩)
      · exact ⟨a, Or.inl rfl, hab⟩
      · exact ⟨i, Or.inr hi, hk⟩
    · rintro ⟨i, rfl | hi, hk⟩
      · exact Or.inl (pathRep_fun hk hab)
      · exact Or.inr ⟨i, hi, hk⟩

theorem forall₂_exists {heap : eval.heap.Heap} :
    ∀ {is : List Usize}, (∀ i ∈ is, ∃ k, PathRep heap i.val k) →
      ∃ ys, List.Forall₂ (fun i k => PathRep heap i.val k) is ys
  | [], _ => ⟨[], .nil⟩
  | i :: is, h => by
    obtain ⟨k, hk⟩ := h i (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := forall₂_exists (is := is) fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨k :: ys, .cons hk hys⟩

/-- **The answer of `must` spells its set**: every key, or path ids that stand for keys, exactly
those of the set. -/
theorem mustKeys_of_kSet {heap : eval.heap.Heap} {ks : eval.query.machine.KeySet} {S : Set Key}
    (h : KSet heap ks S) :
    match mkOf ks with
    | .All => ∀ k, k ∈ S
    | .Keys is => (∃ xs, List.Forall₂ (fun i k => PathRep heap i.val k) is.val xs) ∧
        ∀ xs, List.Forall₂ (fun i k => PathRep heap i.val k) is.val xs → ∀ k, k ∈ S ↔ k ∈ xs := by
  cases ks with
  | All =>
    have h' : S = Set.univ := h
    simp [mkOf, h']
  | Keys s =>
    obtain ⟨xs, ⟨hxs, -⟩, hk, hS⟩ := h
    simp only [mkOf]
    refine ⟨forall₂_exists fun i hi => hk i.val (hxs ▸ List.mem_map_of_mem hi), fun ys hys k => ?_⟩
    rw [hS k, forall₂_mem hys k, ← hxs]
    simp

end Lemma.Link.QueryMust
