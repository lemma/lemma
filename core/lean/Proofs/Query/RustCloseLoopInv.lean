module
public import Proofs.Query.RustCloseVisitFull

/-! Part C10a of goal 5, run 7: **what the loop of `close` keeps** (`CloseInv`) and **why it ends**
(`pcount_le`).

- `Met`: a place met in a node is the canonical place of a place asked for in the run of the entry
  `π₀`, its id finished or itself asked for, its innermost root the root of its node and a prefix
  of its path: exactly the premises of `visit_specL` that are about the place.
- `Visited`: what `visit_specL` gives of a visited place: every read followed routed (or a global
  read), every global read followed placed at the end of a walk from node 0, its `given` kept.
- `CloseInv`: the state of the machine (`MachRep`, `EntryBase`, `NodesFixed`, `Clean`, `EntryIn`),
  every place met `Met`, on the work list or `Visited`, and every `given` the one of a place met.
- `pcount_le`: the places met are at most `metBound D`, a number of the finite set `D` of the
  places on the stack of the run alone. A place met is in `D` (`AskOk.inD`), and the node it is
  met in is fixed by the place, the root of the node (a prefix of the path of the place), its
  entry (a place met, so in `D`) and whether it is node 0: the index of the entries (`nodes`) and
  of the classes (`classes`, one path id per root in a heap that is hash-consed) make two nodes
  with the same root and entry one. So no room bounds the loop. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool}

/-! ## A place met, a place visited -/

/-- **A place met** in the node `n`, at the table `T`, `ps` and world `W` of the run of `π₀`. -/
def Met (w : World) (π₀ : Place) (T : List Key) (ps : List Place) (W : eval.query.world.World)
    (a : AClosed) (n : Nat) (σ : Place) : Prop :=
  (∃ ρ, Asked w T π₀ ρ ∧ Done w T ρ σ) ∧
  (∃ c : Nat, ps[c]? = some σ ∧ (W.finished.val[c]? = some true ∨ Asked w T π₀ σ)) ∧
  Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ

theorem met_mono {π₀ : Place} {T T' : List Key} {ps ps' : List Place}
    {W W' : eval.query.world.World} {a a' : AClosed} (hT : T <+: T') (hp : ps <+: ps')
    (hk : KeepsW W W') (hae : AExt a a') {n : Nat} (hn : n < a.nodes) {σ : Place}
    (h : Met w π₀ T ps W a n σ) : Met w π₀ T' ps' W' a' n σ := by
  obtain ⟨⟨ρ, h1, h2⟩, ⟨c, h3, h4⟩, h5, h6⟩ := h
  have hb := (hae.old n hn).1
  refine ⟨⟨ρ, asked_prefix hT h1, done_prefix hT h2⟩, ⟨c, getElem?_of_prefix hp h3, ?_⟩,
    by rw [hb]; exact h5, by rw [hb]; exact h6⟩
  rcases h4 with h4 | h4
  · exact Or.inl (fin_keep hk h4)
  · exact Or.inr (asked_prefix hT h4)

/-- **A place visited** in the node `n`: its reads followed routed (or global reads), its global
reads followed placed at the end of a walk from node 0, its `given` kept. -/
def Visited (w : World) (kind : ClosureKind) (T : List Key) (a : AClosed) (n : Nat) (π : Place) :
    Prop :=
  (∀ ρ', MayRead' w π ρ' → Follows w kind ρ' → OpenRead w π ρ' ∨
    ∃ π', Done w T ρ' π' ∧ a.base n <+: ρ'.frame.instance.path ∧ RoutedR a n ρ' π') ∧
  (∀ τ, OpenRead w π τ → Follows w kind τ →
    ∃ es m C σ, CWalk a 0 es m C ∧ σ ∈ a.places m ∧ τ = unfoldP a m C σ) ∧
  (∀ g ∈ givenAt w a n π, g ∈ a.givens)

/-- A walk stays one when edges are only added. -/
theorem cWalk_mono {a a' : AClosed} (he : ∀ e ∈ a.edges, e ∈ a'.edges) {x m : Nat}
    {es : List (Nat × Key × Nat)} {C : Key} (h : CWalk a x es m C) : CWalk a' x es m C := by
  induction h with
  | nil => exact .nil _
  | snoc _ hm ih => exact .snoc ih (he _ hm)

theorem givenAt_congr {a a' : AClosed} {n : Nat} (hb : a'.base n = a.base n) (π : Place) :
    givenAt w a' n π = givenAt w a n π := by
  unfold givenAt
  rw [hb]

theorem visited_mono {kind : ClosureKind} {T T' : List Key} {a a' : AClosed} (hT : T <+: T')
    (hae : AExt a a') (hcl : Clean a) {n : Nat} (hn : n < a.nodes) {π : Place}
    (h : Visited w kind T a n π) : Visited w kind T' a' n π := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun ρ' hr hf => ?_, fun τ hq hf => ?_, fun g hg => ?_⟩
  · rcases h1 ρ' hr hf with h | ⟨π', hd, hpr, hrt⟩
    · exact Or.inl h
    · exact Or.inr ⟨π', done_prefix hT hd, by rw [(hae.old n hn).1]; exact hpr,
        routedR_ext hae hn hrt⟩
  · obtain ⟨es, m, C, σ, hw, hσ, rfl⟩ := h2 τ hq hf
    have hm : m < a.nodes := by
      by_contra hm
      rw [hcl m (by omega)] at hσ
      simp at hσ
    obtain ⟨hb, -, hp⟩ := hae.old m hm
    refine ⟨es, m, C, σ, cWalk_mono (fun e he => hae.edges.subset he) hw, hp.subset hσ, ?_⟩
    simp only [unfoldP, hb]
  · rw [givenAt_congr (hae.old n hn).1] at hg
    exact hae.givens.subset (h3 g hg)

/-! ## The state of the loop -/

/-- **The state of the loop of `close`** in the run of the entry `π₀`. -/
structure CloseInv (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (π₀ : Place) (vals : List eval.request.ReqVal) (kind : ClosureKind)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (M : eval.query.machine.Machine) (a : AClosed) : Prop where
  world : CWorld nodes ctx w wid (GR w π₀) W heap ps T
  krep : KindRep M.out.closure kind
  mach : MachRep vals heap ps M a
  eb : EntryBase a
  fx : NodesFixed w T a
  clean : Clean a
  ein : EntryIn a
  met : ∀ n σ, n < a.nodes → σ ∈ a.places n → Met w π₀ T ps W a n σ
  todo : ∀ n σ, n < a.nodes → σ ∈ a.places n →
    (∃ x ∈ M.work.val, x.1.val = n ∧ ps[x.2.val]? = some σ) ∨ Visited w kind T a n σ
  givens : ∀ g ∈ a.givens, ∃ n σ, n < a.nodes ∧ σ ∈ a.places n ∧ g ∈ givenAt w a n σ

/-! ## The bound of the places met -/

/-- The places of a list of distinct ids of a table of distinct places are distinct. -/
theorem idsRep_nodup {ps : List Place} (hnd : ps.Nodup) {xs : List Nat} {πs : List Place}
    (hx : xs.Nodup) (h : IdsRep ps xs πs) : πs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons i π xs' πs' hi ht ih =>
    rw [List.nodup_cons] at hx ⊢
    exact ⟨fun hm => hx.1 ((idsRep_mem hnd ht hi).mpr hm), ih hx.2⟩

/-- The places of a node are distinct. -/
theorem places_nodup {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    (hnd : ps.Nodup) {n : Nat} (hn : n < a.nodes) : (a.places n).Nodup := by
  have hlt : n < M.out.places.val.length := by rw [h.out.placesLen]; exact hn
  obtain ⟨xs, hxs, hids⟩ := h.out.places n _ (List.getElem?_eq_getElem hlt)
  exact idsRep_nodup hnd hxs.2.1 hids

/-- **Two nodes with the same root, the same entry, both node 0 or neither, are one**: the index of
the entries, and of the classes by the path id of their root (one path id per key). -/
theorem node_eq {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    (hw : WfHeap nodes heap) (hnd : ps.Nodup) {n n' : Nat} (hn : n < a.nodes) (hn' : n' < a.nodes)
    (hb : a.base n = a.base n') (he : a.entry n = a.entry n') (hz : (n = 0) ↔ (n' = 0)) :
    n = n' := by
  have hl : n < M.out.contexts.val.length := by rw [h.out.nodes]; exact hn
  have hl' : n' < M.out.contexts.val.length := by rw [h.out.nodes]; exact hn'
  have hx := List.getElem?_eq_getElem hl
  have hx' := List.getElem?_eq_getElem hl'
  obtain ⟨p1, -, e1⟩ := h.out.ctx n _ hx
  obtain ⟨p1', -, e1'⟩ := h.out.ctx n' _ hx'
  set x := M.out.contexts.val[n]
  set x' := M.out.contexts.val[n']
  cases hen : a.entry n with
  | some c =>
    rw [hen] at e1
    rw [← he, hen] at e1'
    cases hxe : x.entry with
    | none => rw [hxe] at e1; exact absurd e1 id
    | some c1 =>
      cases hxe' : x'.entry with
      | none => rw [hxe'] at e1'; exact absurd e1' id
      | some c2 =>
        rw [hxe] at e1
        rw [hxe'] at e1'
        have hcc : c1.val = c2.val := ps_inj hnd e1 e1'
        have k1 := h.nodesAll n x c1 hx hxe
        have k2 := h.nodesAll n' x' c2 hx' hxe'
        rw [hcc, k2] at k1
        exact (Option.some.inj k1).symm
  | none =>
    rw [hen] at e1
    rw [← he, hen] at e1'
    have hxe : x.entry = none := by
      cases hq : x.entry with
      | none => rfl
      | some _ => rw [hq] at e1; exact absurd e1 id
    have hxe' : x'.entry = none := by
      cases hq : x'.entry with
      | none => rfl
      | some _ => rw [hq] at e1'; exact absurd e1' id
    by_cases h0 : n = 0
    · rw [h0, hz.mp h0]
    · have h0' : n' ≠ 0 := fun e => h0 (hz.mpr e)
      have k1 := h.classesAll n x h0 hx hxe
      have k2 := h.classesAll n' x' h0' hx' hxe'
      have hpb : x.base.val = x'.base.val := hw.2.2.1 _ _ _ p1 (by rw [hb]; exact p1')
      rw [hpb, k2] at k1
      exact (Option.some.inj k1).symm

/-- The bound of the pairs met: a place of `D`, a prefix of its path as the root, an entry (none or
a place of `D`) and whether the node is node 0. -/
noncomputable def metSet (D : Finset Place) : Finset (Place × Key × Option Place × Bool) :=
  D.biUnion fun σ => ((Place.path σ).inits.toFinset ×ˢ
    ((insert none (D.image some)) ×ˢ (Finset.univ : Finset Bool))).image
      fun t => (σ, t.1, t.2.1, t.2.2)

/-- **The bound of the places met**, from the finite set `D` alone. -/
noncomputable def metBound (D : Finset Place) : Nat := (metSet D).card

/-- The places met, as a finite set of pairs. -/
noncomputable def metPairs (a : AClosed) : Finset ((_ : Nat) × Place) :=
  (Finset.range a.nodes).sigma fun n => (a.places n).toFinset

/-- **The places met are at most `metBound D`** when every place met is in `D` below the root of its
node and every entry is a place met. -/
theorem pcount_le {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    (hw : WfHeap nodes heap) (hnd : ps.Nodup) {D : Finset Place}
    (hD : ∀ n σ, n < a.nodes → σ ∈ a.places n → σ ∈ D ∧ a.base n <+: Place.path σ)
    (hei : EntryIn a) : pcount a ≤ metBound D := by
  have hcard : pcount a = (metPairs a).card := by
    unfold pcount metPairs
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact (List.toFinset_card_of_nodup (places_nodup h hnd (Finset.mem_range.mp hn))).symm
  set f : ((_ : Nat) × Place) → Place × Key × Option Place × Bool :=
    fun x => (x.2, a.base x.1, a.entry x.1, decide (x.1 = 0)) with hf
  have hinj : Set.InjOn f (metPairs a) := by
    rintro ⟨n, σ⟩ hx ⟨n', σ'⟩ hy he
    simp only [metPairs, Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio,
      Finset.mem_coe] at hx hy
    simp only [hf, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨rfl, hb, hen, hz⟩ := he
    have := node_eq h hw hnd hx.1 hy.1 hb hen hz
    subst this
    rfl
  have hsub : (metPairs a).image f ⊆ metSet D := by
    intro y hy
    obtain ⟨⟨n, σ⟩, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset] at hx
    obtain ⟨hσD, hpre⟩ := hD n σ hx.1 hx.2
    simp only [metSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      List.mem_toFinset, List.mem_inits, Finset.mem_insert, Finset.mem_univ, and_true]
    refine ⟨σ, hσD, (a.base n, a.entry n, decide (n = 0)), ⟨hpre, ?_⟩, rfl⟩
    cases hen : a.entry n with
    | none => exact Or.inl rfl
    | some c =>
      obtain ⟨m, hm, hc⟩ := hei n c hx.1 hen
      exact Or.inr ⟨c, (hD m c hm hc).1, rfl⟩
  rw [hcard, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- **The places met counted from the Rust**: the lengths of the sets of places of the nodes. -/
def rcount (M : eval.query.machine.Machine) : Nat :=
  (M.out.places.val.map fun s => s.items.val.length).sum

theorem sum_map_range {α : Type} (f : α → Nat) (g : Nat → Nat) :
    ∀ (l : List α), (∀ n s, l[n]? = some s → f s = g n) →
      (l.map f).sum = ∑ n ∈ Finset.range l.length, g n
  | [], _ => by simp
  | s :: l, hl => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ', sum_map_range f (fun n => g (n + 1)) l
      (fun n s' hs' => hl (n + 1) s' (by simpa using hs')), hl 0 s rfl, add_comm]

theorem rcount_eq {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a) :
    rcount M = pcount a := by
  unfold rcount pcount
  rw [← h.out.placesLen]
  refine sum_map_range _ _ _ fun n s hs => ?_
  obtain ⟨xs, hxs, hids⟩ := h.out.places n s hs
  rw [← hids.length_eq, ← hxs.1, List.length_map]

end Lemma.Link.QueryClose
