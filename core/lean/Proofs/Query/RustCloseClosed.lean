module
public import Proofs.Query.RustCloseSem
public import Proofs.QueryOwner

/-! Part C10a of goal 5, run 8: **`close` establishes `ClosedSem`** (`closed_sem`, `close_closedL`).

With the work list empty, `CloseInv` (every place met `Met` and `Visited`, `closed_done`) and the
order `CloseOrd` (the reasons, the edges and the walks, with the times of meeting) give every field
of `ClosedCore`:

- `graph`, `edgeRoot`, `edgeWhy`: the edges (`EdgeOK`);
- `below`: a place met in a node is a canonical place of a region whose innermost root is the root
  of its node (`region_frame`); a node with the empty root asks that the tables of its places be
  distinct (`oP (fun _ => True)`), the named premise `hTab` (below);
- `start`: the entry is met in node 0 (`CloseOrd.start`, from the entry with no position `0` on its
  path, F-C1, discharged for the entries of an answer by `entry_path`: `entry_rootless`);
- `routed`: a read routed deeper is below the root its edge enters, and its canonical place, the
  entry of the node of the edge, is the read renamed to the root of that node (`routeEdge_ok`);
- `why`: `Why0`; a global read of an earlier place, renamed along any walk to its node, is one
  (`walk_corr'`: every walk from node 0 spells a root of the class of the root of its node, so the
  global reads are closed under the renaming, `globalRead_swap`), and followed (`follows_iff`);
- `reach`: `CloseOrd.reach`;
- the others: `closed_done`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool}

/-- **A walk from node 0 spells a root that its node stands for**, from the roots of the edges
(`walk_corr` of `QueryClosure.lean`, from `edgeRoot` and `base0` alone). -/
theorem walk_corr' (E : Env w A L) {a : AClosed} (hb0 : a.base 0 = [])
    (hroot : ∀ e ∈ a.edges, ∃ dd, IsRoot w (a.base e.1 ++ e.2.1) dd ∧
      OneClass w (a.base e.1 ++ e.2.1) (a.base e.2.2) dd)
    {es : List (Nat × Key × Nat)} {n : Nat} {P : Key} (h : CWalk a 0 es n P) : Corr w a n P := by
  induction h with
  | nil => exact Or.inl ⟨hb0, rfl⟩
  | @snoc m n es P path _ he ih =>
    obtain ⟨dd, hR, hO⟩ := hroot _ he
    simp only at hR hO
    refine Or.inr ⟨dd, ?_⟩
    rcases ih with ⟨h0, rfl⟩ | ⟨dd0, hc0⟩
    · rw [h0, List.nil_append] at hO
      rw [List.nil_append]
      exact hO.symm
    · have hs : OneClass w (a.base m ++ path) (P ++ path) dd :=
        (oneClass_shift E hc0.symm hR).symm
      exact oneClass_trans E hO.symm hs

/-- **A global read renamed by two roots of one class is one.** -/
theorem openRead_swapClass (E : Env w A L) {q ρ : Place} (h : OpenRead w q ρ) {R1 R2 : Key}
    {dd : Nat} (hc : OneClass w R1 R2 dd) : OpenRead w q (rP (swapK R1 R2) ρ) := by
  obtain ⟨Φ, e⟩ := q
  obtain ⟨l, fb, rfl, -, -⟩ := openRead_given h
  obtain ⟨hog, hgr⟩ := (openRead_iff_global w Φ l fb ρ).mp h
  exact (openRead_iff_global w Φ l fb _).mpr ⟨hog, globalRead_swap E hc hgr⟩

/-- **`close` establishes `ClosedSem`**: the state of the loop of `close` with its work list empty,
with its order, is the closure of `ClosedCore`, at the times of meeting `tm` and `et`. The named
premise `hTab`: the canonical places of the run with no root on their path have distinct tables
(`ClosedCore.below` at node 0; with a root, the check of the regions gives it). -/
theorem closed_sem (E : Demand.Env w A L) {π₀ : Place} (hGM : ∀ T, GR w π₀ T → GoodMet w T)
    (hg0 : GoodP w A π₀) (hF0 : HoldF (Region w) π₀.frame)
    (hZ0 : HoldF (NoZ w.ctx.prog A) π₀.frame)
    (hTab : ∀ T ρ σ, GR w π₀ T → Asked w T π₀ ρ → Done w T ρ σ →
      (∀ k, ¬ RootAt (Place.path σ) k) → oP (fun _ => True) σ)
    {vals : List eval.request.ReqVal} {kind : ClosureKind} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {M : eval.query.machine.Machine}
    {a : AClosed} {tm : Nat → Place → Nat} {et : Nat × Key × Nat → Nat} {clk : Nat}
    (h : CloseInv nodes ctx w wid π₀ vals kind W heap ps T M a)
    (hO : CloseOrd w π₀ kind a tm et clk) (hwk : M.work.val = []) :
    ClosedCore w a π₀ kind tm et := by
  have hD := closed_done E hGM hg0 hF0 hZ0 h hwk
  have hG : GoodMet w T := hGM T h.world.run
  have hlt : ∀ n p, p ∈ a.places n → n < a.nodes := fun _ _ hp => lt_of_clean h.clean hp
  have hbelow : ∀ n, ∀ p ∈ a.places n, oP (Below (a.base n) (a.base n)) p := by
    intro n p hp
    obtain ⟨⟨ρ, hρ, hd⟩, -, hinn, hpre⟩ := hD.met n p (hlt n p hp) hp
    obtain ⟨-, hFp, -⟩ := canon_facts E hG hg0 hF0 hZ0 hρ hd
    rcases hinn with ⟨h0, hno⟩ | ⟨hr, -⟩
    · have hb : a.base n = [] := List.length_eq_zero_iff.mp h0
      rw [hb]
      exact oF_mono (fun k _ => Or.inl List.nil_prefix) (hTab T ρ p h.world.run hρ hd hno)
    · have hbel := region_frame hFp hr
      rw [← List.prefix_iff_eq_take.mp hpre] at hbel
      exact hbel
  have hroot : ∀ e ∈ a.edges, ∃ dd, IsRoot w (a.base e.1 ++ e.2.1) dd ∧
      OneClass w (a.base e.1 ++ e.2.1) (a.base e.2.2) dd := fun e he => (hO.edge e he).2.2.2.1
  have hcorr : ∀ {es : List (Nat × Key × Nat)} {n : Nat} {P : Key}, CWalk a 0 es n P →
      Corr w a n P := fun hw => walk_corr' E hD.base0 hroot hw
  refine ⟨hD.kindEq, ⟨hD.nodesPos, fun e he => ⟨(hO.edge e he).1, (hO.edge e he).2.1,
    (hO.edge e he).2.2.1⟩, hD.givenNode⟩, hD.base0, hD.entry0, hroot, hbelow, hO.start,
    fun n p hp q hr hf => ?_, hD.globals, fun n p hp => ?_,
    fun e he c hc => (hO.edge e he).2.2.2.2 c hc, fun n p hp => hO.reach n p (hlt n p hp) hp,
    hD.givens, hD.noZero⟩
  · -- routed
    have hn := hlt n p hp
    rcases (hD.visited n p hn hp).1 q hr hf with hop | ⟨π', hd, hpre, hrt⟩
    · exact Or.inr hop
    · left
      rcases hrt with ⟨-, -, hq⟩ | ⟨len, t, h1, h2, h3, h4, h5, h6⟩
      · exact Or.inl hq
      · obtain ⟨⟨ρ0, hρ0, hd0⟩, -⟩ := hD.met n p hn hp
        have hFq : HoldF (Region w) q.frame :=
          (asked_good E hG hg0 hF0 (read_asked hρ0 hd0 hr)).2.2
        have hRE : RouteEdge a n q π' (n, (q.frame.instance.path.drop (a.base n).length).take
            (len - (a.base n).length), t) := ⟨len, t, h1, h2, rfl, h4, h5⟩
        obtain ⟨-, -, -, -, -, -, hbq, hsw⟩ := routeEdge_ok E hG h.eb hn hd hFq hpre hRE
        exact Or.inr ⟨_, t, π', h3, h5, h6, hbq, hsw⟩
  · -- why
    have hn := hlt n p hp
    rcases hO.why n p hn hp with ⟨h0, hp0, hf⟩ | ⟨p', hp', ht, hr, hf⟩ | he |
        ⟨k, q, hq, ht, hop, hf⟩
    · exact .start h0 hp0 hf
    · exact .local hp' ht hr hf
    · exact .entry he
    · refine .global hq ht fun es P hw => ⟨?_, (follows_iff E (hcorr hw) (hbelow n p hp) kind).mp hf⟩
      rcases hcorr hw with ⟨h0, rfl⟩ | ⟨dd, hc⟩
      · rw [unfold_nil h0]; exact hop
      · exact openRead_swapClass E hop hc

/-- **F-C1 for the entries of an answer**: the path of the instance of the place of an entry of an
answer of `total` has no position `0` (`entry_path`), the premise `hP0` of `close_closedL` at
`π₀ = e.place`. -/
theorem entry_rootless {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    Segment.position 0 ∉ e.place.frame.instance.path :=
  entry_path hS hT.1 (TotalLaw.placedIn hT) he

end Lemma.Link.QueryClose
