module
public import Proofs.Query.RustCloseLoopInv
public import Proofs.Query.RustCloseRouteClass

/-! Part C10a of goal 5, run 8: **the order in which `close` meets its places and makes its edges**
(a ghost clock, `CloseOrd`), and **the edges it makes** (`EdgeOK`).

The clock `clk` counts the visits. A place met, or an edge made, in the visit `clk + 1` gets the
time `clk + 1` (`tmS`, `etS`); the place visited was met before, so its time is at most `clk`. Then:

- every place met has a reason, earlier (`Why0`): the entry in node 0, a read of an earlier place
  of its node, the entry of its node, or a global read of an earlier place (`OpenRead`, followed);
- every edge is between nodes, with a path, its root of the class of the root of the node it enters
  (`edgeRoot`), and, when that node has an entry, an earlier place of the node it leaves reads a
  place followed whose renaming is the entry (`EdgeWhy`). A `route` edge: `done_route` of the read
  and its canonical place (`routeEdge_ok`); a class edge: the edges of the walk (`ClassEdgeOK`),
  into a node with no entry;
- every place met is at the end of a walk from node 0 whose edges were made no later
  (`reach`).

A visit keeps `CloseOrd` (`closeOrd_step`) from what `visit_specL` gives (`VisitNew`, `VisitEdge`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The edges of `route` -/

/-- The root a read routed deeper enters: the root of its node followed by the label of the edge is
the part of its path up to its innermost root. -/
theorem base_label {B k : Key} (hpre : B <+: k) {len : Nat} (hl : B.length < len) :
    B ++ (k.drop B.length).take (len - B.length) = k.take len := by
  have hB : B = k.take B.length := List.prefix_iff_eq_take.mp hpre
  have e : k.take len = k.take B.length ++ (k.drop B.length).take (len - B.length) := by
    rw [← List.take_add]
    congr 1
    omega
  rw [e, ← hB]

/-- **An edge of `route`** from a node `n` whose root is a prefix of the read `ρ`, with its
canonical place `π'`: between nodes, with a path, its root a root of the class of the root of the
node it enters, whose entry is `π'`, the read below that root, `π'` the read renamed to the root of
the node. -/
theorem routeEdge_ok (E : Env w A L) {T : List Key} (hG : GoodMet w T) {a : AClosed}
    (hEB : EntryBase a) {n : Nat} (hn : n < a.nodes) {ρ π' : Place} (hd : Done w T ρ π')
    (hF : HoldF (Region w) ρ.frame) (hpre : a.base n <+: ρ.frame.instance.path)
    {e : Nat × Key × Nat} (hr : RouteEdge a n ρ π' e) :
    e.1 = n ∧ e.1 < a.nodes ∧ e.2.2 < a.nodes ∧ e.2.1 ≠ [] ∧
      (∃ dd, IsRoot w (a.base e.1 ++ e.2.1) dd ∧
        OneClass w (a.base e.1 ++ e.2.1) (a.base e.2.2) dd) ∧
      a.entry e.2.2 = some π' ∧ oP (Below (a.base e.1 ++ e.2.1) (a.base e.1 ++ e.2.1)) ρ ∧
      π' = rP (swapK (a.base e.1 ++ e.2.1) (a.base e.2.2)) ρ := by
  obtain ⟨len, t, h1, h2, rfl, h4, h5⟩ := hr
  have hroot : RootAt (Place.path ρ) len := by
    rcases h2 with ⟨h0, -⟩ | ⟨hr, -⟩
    · omega
    · exact hr
  have hll : len ≤ (Place.path ρ).length := hroot.le_length
  have hlab := base_label hpre h1
  obtain ⟨hiB, -, hbt⟩ := hEB t π' h4 h5
  have hBp : a.base t <+: Place.path π' := by rw [hbt]; exact List.take_prefix _ _
  obtain ⟨hbel, hsw, dd, hR, hc⟩ := done_route E hG hd hF h2 (by omega) hiB hBp
  refine ⟨rfl, hn, h4, ?_, ?_, h5, ?_, ?_⟩
  · intro e
    have := congrArg List.length e
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    change len ≤ (ρ.frame.instance.path).length at hll
    omega
  · exact ⟨dd, by rw [hlab]; exact hR, by rw [hlab]; exact hc⟩
  · rw [hlab]; exact hbel
  · rw [hlab]; exact hsw

/-! ## The order of meeting -/

/-- **Why a place of a node is met**, with the facts that do not depend on the walks to its node:
the entry in node 0; a read of an earlier place of its node; the entry of its node; a global read,
followed, of an earlier place. -/
def Why0 (w : World) (a : AClosed) (π₀ : Place) (kind : ClosureKind) (tm : Nat → Place → Nat)
    (n : Nat) (p : Place) : Prop :=
  (n = 0 ∧ p = π₀ ∧ Follows w kind π₀) ∨
  (∃ p', p' ∈ a.places n ∧ tm n p' < tm n p ∧ MayRead' w p' p ∧ Follows w kind p) ∨
  a.entry n = some p ∨
  (∃ k q, q ∈ a.places k ∧ tm k q < tm n p ∧ OpenRead w q p ∧ Follows w kind p)

/-- **An edge of the closure**: between nodes, with a path, its root a root of the class of the
root of the node it enters, made after a place of the node it leaves that reads the entry of that
node (`EdgeWhy`). -/
def EdgeOK (w : World) (a : AClosed) (kind : ClosureKind) (tm : Nat → Place → Nat)
    (et : Nat × Key × Nat → Nat) (e : Nat × Key × Nat) : Prop :=
  e.1 < a.nodes ∧ e.2.2 < a.nodes ∧ e.2.1 ≠ [] ∧
    (∃ dd, IsRoot w (a.base e.1 ++ e.2.1) dd ∧
      OneClass w (a.base e.1 ++ e.2.1) (a.base e.2.2) dd) ∧
    ∀ c, a.entry e.2.2 = some c → EdgeWhy w a kind tm et e c

/-- **The order of `close`**: the times `tm` of the places met and `et` of the edges made, at most
the clock `clk`, with the reasons, the edges and the walks they give. -/
structure CloseOrd (w : World) (π₀ : Place) (kind : ClosureKind) (a : AClosed)
    (tm : Nat → Place → Nat) (et : Nat × Key × Nat → Nat) (clk : Nat) : Prop where
  start : Follows w kind π₀ → π₀ ∈ a.places 0
  tmle : ∀ n p, n < a.nodes → p ∈ a.places n → tm n p ≤ clk
  etle : ∀ e ∈ a.edges, et e ≤ clk
  why : ∀ n p, n < a.nodes → p ∈ a.places n → Why0 w a π₀ kind tm n p
  edge : ∀ e ∈ a.edges, EdgeOK w a kind tm et e
  reach : ∀ n p, n < a.nodes → p ∈ a.places n →
    ∃ es P, CWalk a 0 es n P ∧ ∀ x ∈ es, et x ≤ tm n p

/-- The times after a visit: those of the places met before, and `clk + 1` for the others. -/
noncomputable def tmS (a : AClosed) (tm : Nat → Place → Nat) (clk : Nat) : Nat → Place → Nat :=
  fun n p => if n < a.nodes ∧ p ∈ a.places n then tm n p else clk + 1

/-- The times of the edges after a visit: those of the edges made before, and `clk + 1`. -/
noncomputable def etS (a : AClosed) (et : Nat × Key × Nat → Nat) (clk : Nat) :
    Nat × Key × Nat → Nat :=
  fun e => if e ∈ a.edges then et e else clk + 1

theorem tmS_old {a : AClosed} {tm : Nat → Place → Nat} {clk n : Nat} {p : Place}
    (hn : n < a.nodes) (hp : p ∈ a.places n) : tmS a tm clk n p = tm n p := by
  simp [tmS, hn, hp]

theorem tmS_new {a : AClosed} {tm : Nat → Place → Nat} {clk n : Nat} {p : Place}
    (h : ¬ (n < a.nodes ∧ p ∈ a.places n)) : tmS a tm clk n p = clk + 1 := by
  simp only [tmS]
  exact ite_eq_right_iff.mpr fun h' => absurd h' h

theorem etS_old {a : AClosed} {et : Nat × Key × Nat → Nat} {clk : Nat} {e : Nat × Key × Nat}
    (he : e ∈ a.edges) : etS a et clk e = et e := by
  simp [etS, he]

theorem etS_new {a : AClosed} {et : Nat × Key × Nat → Nat} {clk : Nat} {e : Nat × Key × Nat}
    (he : e ∉ a.edges) : etS a et clk e = clk + 1 := by
  simp [etS, he]

theorem etS_le {a : AClosed} {et : Nat × Key × Nat → Nat} {clk : Nat}
    (h : ∀ e ∈ a.edges, et e ≤ clk) (e : Nat × Key × Nat) : etS a et clk e ≤ clk + 1 := by
  by_cases he : e ∈ a.edges
  · rw [etS_old he]; have := h e he; omega
  · rw [etS_new he]

/-- The edges of a walk are edges of the closure. -/
theorem cWalk_edges {a : AClosed} {x m : Nat} {es : List (Nat × Key × Nat)} {P : Key}
    (h : CWalk a x es m P) : ∀ e ∈ es, e ∈ a.edges := by
  induction h with
  | nil => intro e he; cases he
  | snoc _ hm ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · simp only [List.mem_singleton] at he
      subst he
      exact hm

/-- A place of a node is in a node below the nodes, when there is no place beyond them. -/
theorem lt_of_clean {a : AClosed} (hcl : Clean a) {n : Nat} {p : Place} (hp : p ∈ a.places n) :
    n < a.nodes := by
  by_contra hc
  rw [hcl n (by omega)] at hp
  cases hp

/-- An edge of the closure stays one as the closure grows, with the times of the old places and
edges kept. -/
theorem edgeOK_mono {kind : ClosureKind} {a a' : AClosed} (hae : AExt a a') (hcl : Clean a)
    {tm tm' : Nat → Place → Nat} {et et' : Nat × Key × Nat → Nat}
    (htm : ∀ n p, n < a.nodes → p ∈ a.places n → tm' n p = tm n p) {e : Nat × Key × Nat}
    (het : et' e = et e) (h : EdgeOK w a kind tm et e) : EdgeOK w a' kind tm' et' e := by
  obtain ⟨h1, h2, h3, ⟨dd, hR, hc⟩, h5⟩ := h
  obtain ⟨b1, -, -⟩ := hae.old e.1 h1
  obtain ⟨b2, en2, -⟩ := hae.old e.2.2 h2
  refine ⟨lt_of_lt_of_le h1 hae.nodes, lt_of_lt_of_le h2 hae.nodes, h3,
    ⟨dd, by rw [b1]; exact hR, by rw [b1, b2]; exact hc⟩, fun c hc' => ?_⟩
  rw [en2] at hc'
  obtain ⟨p, q, hp, ht, hr, hf, hb, hcq⟩ := h5 c hc'
  have hpn : e.1 < a.nodes := lt_of_clean hcl hp
  refine ⟨p, q, (hae.old e.1 hpn).2.2.subset hp, ?_, hr, hf, by rw [b1]; exact hb,
    by rw [b1, b2]; exact hcq⟩
  rw [htm _ _ hpn hp, het]
  exact ht

/-- The reason of a place met stays one as the closure grows. -/
theorem why0_mono {π₀ : Place} {kind : ClosureKind} {a a' : AClosed} (hae : AExt a a')
    (hcl : Clean a) {tm tm' : Nat → Place → Nat}
    (htm : ∀ n p, n < a.nodes → p ∈ a.places n → tm' n p = tm n p) {n : Nat} (hn : n < a.nodes)
    {p : Place} (hp : p ∈ a.places n) (h : Why0 w a π₀ kind tm n p) :
    Why0 w a' π₀ kind tm' n p := by
  rcases h with h | ⟨p', hp', ht, hr, hf⟩ | h | ⟨k, q, hq, ht, hr, hf⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨p', (hae.old n hn).2.2.subset hp', ?_, hr, hf⟩)
    rw [htm n p' hn hp', htm n p hn hp]
    exact ht
  · exact Or.inr (Or.inr (Or.inl (by rw [(hae.old n hn).2.1]; exact h)))
  · have hk : k < a.nodes := lt_of_clean hcl hq
    refine Or.inr (Or.inr (Or.inr ⟨k, q, (hae.old k hk).2.2.subset hq, ?_, hr, hf⟩))
    rw [htm k q hk hq, htm n p hn hp]
    exact ht

/-- **A visit keeps the order**: the visit of `π` in `node`, met at a time at most `clk`, from `a`
to `a'`, with the places met new (`VisitNew`) and the edges made (`VisitEdge`), at the clock
`clk + 1`. -/
theorem closeOrd_step (E : Env w A L) {π₀ : Place} {kind : ClosureKind} {a a' : AClosed}
    {tm : Nat → Place → Nat} {et : Nat × Key × Nat → Nat} {clk : Nat} {node : Nat} {π : Place}
    {T' : List Key} {ps' : List Place} {W' : eval.query.world.World}
    (hO : CloseOrd w π₀ kind a tm et clk) (hnode : node < a.nodes) (hπ : π ∈ a.places node)
    (hcl : Clean a) (hae : AExt a a') (hEB : EntryBase a')
    (hG : GoodMet w T') (hreg : ∀ ρ', MayRead' w π ρ' → HoldF (Region w) ρ'.frame)
    (hnew : ∀ n σ, n < a'.nodes → σ ∈ a'.places n → (n < a.nodes ∧ σ ∈ a.places n) ∨
      VisitNew w π₀ kind π node a T' ps' W' a' n σ)
    (hedge : ∀ e ∈ a'.edges, e ∈ a.edges ∨ VisitEdge w kind π node a T' a' e) :
    CloseOrd w π₀ kind a' (tmS a tm clk) (etS a et clk) (clk + 1) := by
  have htm : ∀ n p, n < a.nodes → p ∈ a.places n → tmS a tm clk n p = tm n p :=
    fun _ _ h1 h2 => tmS_old h1 h2
  have hπt : tmS a tm clk node π < clk + 1 := by
    rw [htm _ _ hnode hπ]; have := hO.tmle _ _ hnode hπ; omega
  have hπ' : π ∈ a'.places node := (hae.old node hnode).2.2.subset hπ
  have het' : ∀ e ∈ a'.edges, etS a et clk e ≤ clk + 1 := fun e _ => etS_le hO.etle e
  -- a walk of `a` to a place met before, in `a'`
  have hwalk : ∀ n p, n < a.nodes → p ∈ a.places n → ∃ es P, CWalk a' 0 es n P ∧
      ∀ x ∈ es, etS a et clk x ≤ tm n p := by
    intro n p hn hp
    obtain ⟨es, P, hw, hle⟩ := hO.reach n p hn hp
    refine ⟨es, P, cWalk_mono (fun e he => hae.edges.subset he) hw, fun x hx => ?_⟩
    rw [etS_old (cWalk_edges hw x hx)]
    exact hle x hx
  refine ⟨fun hf => ?_, fun n p hn hp => ?_, fun e he => het' e he, fun n p hn hp => ?_,
    fun e he => ?_, fun n p hn hp => ?_⟩
  · have h0 := hO.start hf
    exact (hae.old 0 (lt_of_clean hcl h0)).2.2.subset h0
  · by_cases hold : n < a.nodes ∧ p ∈ a.places n
    · rw [htm _ _ hold.1 hold.2]; have := hO.tmle _ _ hold.1 hold.2; omega
    · rw [tmS_new hold]
  · by_cases hold : n < a.nodes ∧ p ∈ a.places n
    · exact why0_mono hae hcl htm hold.1 hold.2 (hO.why n p hold.1 hold.2)
    · have ht : tmS a tm clk n p = clk + 1 := tmS_new hold
      rcases hnew n p hn hp with h1 | ⟨ρ', hr, hf, -, -, ⟨rfl, rfl, -, -⟩ | ⟨he, -⟩⟩ |
          ⟨-, hop, hf, -⟩
      · exact absurd h1 hold
      · exact Or.inr (Or.inl ⟨π, hπ', by rw [ht]; exact hπt, hr, hf⟩)
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr ⟨node, π, hπ', by rw [ht]; exact hπt, hop, hf⟩))
  · by_cases hold : e ∈ a.edges
    · exact edgeOK_mono hae hcl htm (etS_old hold) (hO.edge e hold)
    · have hte : etS a et clk e = clk + 1 := etS_new hold
      rcases hedge e he with h1 | ⟨ρ', hr, hf, hpre, π', hd, hre⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact absurd h1 hold
      · have hn' : node < a'.nodes := lt_of_lt_of_le hnode hae.nodes
        have hpre' : a'.base node <+: ρ'.frame.instance.path := by
          rw [(hae.old node hnode).1]; exact hpre
        obtain ⟨e1, h1, h2, h3, h4, h5, h6, h7⟩ :=
          routeEdge_ok E hG hEB hn' hd (hreg ρ' hr) hpre' hre
        refine ⟨h1, h2, h3, h4, fun c hc => ?_⟩
        rw [h5] at hc
        cases hc
        refine ⟨π, ρ', by rw [e1]; exact hπ', ?_, hr, hf, h6, h7⟩
        rw [hte, e1]
        exact hπt
      · exact ⟨h1, h2, h3, h4, fun c hc => by rw [h5] at hc; cases hc⟩
  · by_cases hold : n < a.nodes ∧ p ∈ a.places n
    · obtain ⟨es, P, hw, hle⟩ := hwalk n p hold.1 hold.2
      exact ⟨es, P, hw, fun x hx => by rw [htm _ _ hold.1 hold.2]; exact hle x hx⟩
    · rw [tmS_new hold]
      have hall : ∀ es P, CWalk a' 0 es n P →
          ∃ es P, CWalk a' 0 es n P ∧ ∀ x ∈ es, etS a et clk x ≤ clk + 1 :=
        fun es P hw => ⟨es, P, hw, fun x hx => het' x (cWalk_edges hw x hx)⟩
      rcases hnew n p hn hp with h1 | ⟨ρ', -, -, -, -, ⟨rfl, -, -, -⟩ | ⟨-, lbl, hl⟩⟩ |
          ⟨-, -, -, es, P, hw⟩
      · exact absurd h1 hold
      · obtain ⟨es, P, hw, -⟩ := hwalk _ π hnode hπ
        exact hall es P hw
      · obtain ⟨es, P, hw, -⟩ := hwalk node π hnode hπ
        exact hall _ _ (CWalk.snoc hw hl)
      · exact hall es P hw

end Lemma.Link.QueryClose
