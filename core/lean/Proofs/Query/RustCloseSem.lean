module
public import Proofs.Query.RustCloseMain

/-! Part C10a of goal 5, run 7: **the fields of `ClosedCore` that `CloseInv` with an empty work list
gives** (`closed_done`).

With the work list empty every place met is `Visited`. Then: the kind (`kindEq`), node 0 (`base0`,
`entry0`, `0 < nodes`), every global read followed placed at the end of a walk from node 0
(`globals`), the `given`s exactly those of the places met that no argument binds (`givens`, with
`givenAt_givenOf` and `givenOf_givenAt`), and none with a position `0` below the root of its node
(`noZero`, by `met_noZero`). The fields `graph` (edges), `edgeRoot`, `below`, `start`, `routed`,
`why`, `edgeWhy` and `reach` need facts of the edges made and an order of meeting that
`visit_specL` does not export yet (see c10_split.md, `c10a-run-7`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool}

/-- **The `given` of a place met is a `GivenOf`.** -/
theorem givenAt_givenOf {a : AClosed} {n : Nat} {π : Place} (hπ : π ∈ a.places n)
    (hpre : a.base n <+: Place.path π) {g : AGiven} (hg : g ∈ givenAt w a n π) :
    GivenOf w a g := by
  obtain ⟨Φ, e⟩ := π
  unfold givenAt at hg
  cases e with
  | given l fb =>
    simp only at hg
    split at hg
    · rename_i hb
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨Φ, l, fb, rfl, hπ, hb, rfl, rfl, rfl, ?_, rfl, by simp⟩
      exact (List.prefix_iff_eq_append.mp hpre).symm
    · simp at hg
  | _ => simp at hg

/-- **A `GivenOf` is the `given` of its place.** -/
theorem givenOf_givenAt {a : AClosed} {g : AGiven} (h : GivenOf w a g) :
    g ∈ givenAt w a g.node g.place := by
  obtain ⟨Φ, l, fb, hp, -, hb, hl, hfb, hd, hpath, hs, ho⟩ := h
  rw [hp]
  unfold givenAt
  simp only [hb, ↓reduceIte, List.mem_singleton]
  obtain ⟨n, place, inst, definition, label, fallback, supplied, opens⟩ := g
  simp only at hp hl hfb hd hpath hs ho ⊢
  have hi : inst = Φ.instance.path.drop (a.base n).length := by rw [hpath]; simp
  have hop : opens = decide (w.Supplies Φ l) := by
    by_cases hS : w.Supplies Φ l
    · rw [decide_eq_true hS]; exact ho.mpr hS
    · rw [decide_eq_false hS]
      cases opens
      · rfl
      · exact absurd (ho.mp rfl) hS
  rw [AGiven.mk.injEq]
  exact ⟨rfl, hp, hi, hd, hl, hfb, hs, hop⟩

/-- **What `close` gives with its work list empty**: the fields of `ClosedCore` that `CloseInv`
gives. -/
structure ClosedDone (w : World) (π₀ : Place) (T : List Key) (ps : List Place)
    (W : eval.query.world.World) (kind : ClosureKind) (a : AClosed) : Prop where
  kindEq : a.kind = kind
  nodesPos : 0 < a.nodes
  base0 : a.base 0 = []
  entry0 : a.entry 0 = none
  givenNode : ∀ g ∈ a.givens, g.node < a.nodes
  met : ∀ n σ, n < a.nodes → σ ∈ a.places n → Met w π₀ T ps W a n σ
  visited : ∀ n σ, n < a.nodes → σ ∈ a.places n → Visited w kind T a n σ
  globals : ∀ n, ∀ p ∈ a.places n, ∀ ρ, OpenRead w p ρ → Follows w kind ρ →
    ∃ es m P c, CWalk a 0 es m P ∧ c ∈ a.places m ∧ ρ = unfoldP a m P c
  givens : ∀ g, g ∈ a.givens ↔ GivenOf w a g
  noZero : ∀ g ∈ a.givens, Segment.position 0 ∉ g.inst

theorem kindRep_eq {k : eval.query.machine.Closure} {k1 k2 : ClosureKind} (h1 : KindRep k k1)
    (h2 : KindRep k k2) : k1 = k2 := by
  cases k <;> cases k1 <;> cases k2 <;> simp_all [KindRep]

/-- **`close` with its work list empty** gives `ClosedDone`. -/
theorem closed_done (E : Demand.Env w A L) {π₀ : Place} (hGM : ∀ T, GR w π₀ T → GoodMet w T)
    (hg0 : GoodP w A π₀) (hF0 : HoldF (Region w) π₀.frame)
    (hZ0 : HoldF (NoZ w.ctx.prog A) π₀.frame) {vals : List eval.request.ReqVal}
    {kind : ClosureKind} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {M : eval.query.machine.Machine} {a : AClosed}
    (h : CloseInv nodes ctx w wid π₀ vals kind W heap ps T M a) (hwk : M.work.val = []) :
    ClosedDone w π₀ T ps W kind a := by
  have hvis : ∀ n σ, n < a.nodes → σ ∈ a.places n → Visited w kind T a n σ := by
    intro n σ hn hσ
    rcases h.todo n σ hn hσ with ⟨x, hx, -⟩ | hv
    · rw [hwk] at hx; cases hx
    · exact hv
  have hlt : ∀ n σ, σ ∈ a.places n → n < a.nodes := by
    intro n σ hσ
    by_contra hn
    rw [h.clean n (by omega)] at hσ
    cases hσ
  obtain ⟨x, hx, hxe, hxb⟩ := h.mach.ctx0
  obtain ⟨hpb, -, hen⟩ := h.mach.out.ctx 0 x hx
  have hgiv : ∀ g ∈ a.givens, ∃ n σ, n < a.nodes ∧ σ ∈ a.places n ∧ g ∈ givenAt w a n σ :=
    h.givens
  have hG : GoodMet w T := hGM T h.world.run
  refine ⟨kindRep_eq h.mach.out.kind h.krep, ?_, ?_, ?_, fun g hg => ?_, h.met, hvis,
    fun n p hp ρ hq hf => (hvis n p (hlt n p hp) hp).2.1 ρ hq hf, fun g => ⟨fun hg => ?_, fun hg => ?_⟩,
    fun g hg => ?_⟩
  · have := (List.getElem?_eq_some_iff.mp hx).1
    rw [h.mach.out.nodes] at this
    exact this
  · rw [hxb] at hpb
    exact (pathRep_fun (PathRep.nil h.world.wf.1) hpb).symm
  · rw [hxe] at hen
    cases he : a.entry 0 with
    | none => rfl
    | some _ => rw [he] at hen; exact absurd hen id
  · obtain ⟨n, σ, hn, hσ, hgn⟩ := hgiv g hg
    unfold givenAt at hgn
    split at hgn
    · split at hgn
      · simp only [List.mem_singleton] at hgn; subst hgn; exact hn
      · simp at hgn
    · simp at hgn
  · obtain ⟨n, σ, hn, hσ, hgn⟩ := hgiv g hg
    exact givenAt_givenOf hσ (h.met n σ hn hσ).2.2.2 hgn
  · have hm : g.place ∈ a.places g.node := hg.choose_spec.choose_spec.choose_spec.2.1
    exact (hvis _ _ (hlt _ _ hm) hm).2.2 g (givenOf_givenAt hg)
  · obtain ⟨n, σ, hn, hσ, hgn⟩ := hgiv g hg
    obtain ⟨⟨ρ, hρ, hd⟩, -, hinn, -⟩ := h.met n σ hn hσ
    obtain ⟨hgP, -, hNZ⟩ := canon_facts E hG hg0 hF0 hZ0 hρ hd
    obtain ⟨Φ, e⟩ := σ
    unfold givenAt at hgn
    cases e with
    | given l fb =>
      simp only at hgn
      split at hgn
      · rename_i hb
        simp only [List.mem_singleton] at hgn
        subst hgn
        exact met_noZero E hgP hNZ hinn l fb rfl hb
      · simp at hgn
    | _ => simp at hgn

end Lemma.Link.QueryClose
