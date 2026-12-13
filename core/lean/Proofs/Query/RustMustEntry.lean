module
public import Proofs.Query.MustParts
public import Proofs.Query.RustMustMainL
public import Proofs.Query.RustMustRun
public import Proofs.Query.RoomLedgerEnsureAt

/-! Part C10b of goal 5, run 2: **`must` of the machine at the place of an entry of an answer**. The
premises of the loop (`MPrem`) for the run of `must` of the entry `e`: the stack holds places that
`AskedMust` reaches, the order is `μ`, the places are those of `MDc` (`mprem_must`); `ensure` is
`ensure_askedM_L` (the ledger, rd-run-20), and a place asked for and its canonical place have one
set (`mustM_done`). Then the keys that `must` returns are exactly those of `Must` at the place
(`must_entry_spec`, `must_specL`). Left for C11: `hlen` (the parts and branches of the expressions
of the canonical places of the run are at most `K`), the premises of `ensure_askedM_L`, the world
at the start in the ledger (`MWorldL`) and the room of `must`. A finished canonical record supplies
the held member frames and given keys for its form. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.RoomLedger Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.Ren Lemma.Link.QueryCanon Lemma.Ir.Record

variable {c : Lemma.Ir.Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry}

theorem askedMust_prefix {w : World} {T T' : List Key} (hp : T <+: T') {π₀ σ : Place}
    (h : AskedMust w T π₀ σ) : AskedMust w T' π₀ σ := by
  induction h with
  | entry => exact .entry
  | need _ hd hn ih => exact .need ih (done_prefix hp hd) hn

theorem askedM_prefix {w : World} {T T' : List Key} (hp : T <+: T') {π₀ σ : Place}
    (h : AskedM w T π₀ σ) : AskedM w T' π₀ σ :=
  let ⟨ρ, h1, h2⟩ := h
  ⟨ρ, askedMust_prefix hp h1, asked_prefix hp h2⟩

/-- **The canonical places of the run of `must` of the entry `e`** (rd-run-23): the places of `MD`
that are the canonical place of a place `AskedMust` reaches in a table of the run. The stack of
`must` holds exactly such places (`mprem_must`). -/
noncomputable def MDc (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : Finset Place :=
  (MD hS hT he).filter fun π => ∃ T σ, MRun c A L e T ∧ AskedMust (c.accepting A L) T e.place σ ∧
    Done (c.accepting A L) T σ π

/-- **The places of the stack of `must` under the tables of one run** (rd-run-27, the form of LC's
`MDcT`): those of `MDc` whose table is a prefix of `Tf`. The Rust runs one order, so its stack
holds the places of its own run only: at a state with the table `T`, the places of `MDcR T`. -/
noncomputable def MDcR (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (Tf : List Key) : Finset Place :=
  (MD hS hT he).filter fun π => ∃ T σ, MRun c A L e T ∧ T <+: Tf ∧
    AskedMust (c.accepting A L) T e.place σ ∧ Done (c.accepting A L) T σ π

/-- **The premises of the loop of `must` for the run of the entry `e`**, with `hlen` the bound `K`
of the parts and branches. -/
theorem mprem_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {K : Nat} (hlen : ∀ T σ π', MRun c A L e T → AskedMust (c.accepting A L) T e.place σ →
      Done (c.accepting A L) T σ π' → formLen π'.expr ≤ K ∧ π'.expr.strictParts.length ≤ K) :
    MPrem (c.accepting A L) A (MRun c A L e) (fun T => AskedMust (c.accepting A L) T e.place)
      (fun T σ => AskedMust (c.accepting A L) T e.place σ) (μ (c.accepting A L) A)
      (MDc hS hT he) K where
  mono _ _ _ hp h := askedMust_prefix hp h
  need _ _ _ _ _ hσ hd hn := ⟨.need hσ hd hn, .need hσ hd hn⟩
  inD T σ _ hG hσ hd := Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr ⟨T, hG, Or.inr ⟨σ, mustM_stack hσ, hd⟩⟩, T, σ, hG, hσ, hd⟩
  lt T σ π' ρ ρ' hG hσ hd hn hd' := by
    have h1 := mustM_done hS hT he hG (mustM_need hσ hd hn) hd'
    have h2 := mustM_done hS hT he hG (mustM_stack hσ) hd
    rw [h1.2.2.1]
    exact (mustNeeds_props (env_accepting hS) h2.2.1 hn).2
  eq T σ π' hG hσ hd :=
    mustSet_eq (env_accepting hS) (mustM_done hS hT he hG (mustM_stack hσ) hd).2.1
  len := hlen

/-- **`must` of the machine at the place of an entry**: every key, and then every key is one of
`Must`, or path ids that stand for keys, exactly those of `Must`. -/
theorem must_entry_spec (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {nodes : List ir.program.Node} {ctx : eval.context.Ctx} (hn : WfExprs nodes)
    {P : Program} {N : Nat} {U : Univ} {heapB : eval.heap.Heap} {Dr : Place → Nat}
    {Wk : Key → Prop} {Da Kg Kel Dk Dm De Df : Place → Nat}
    (hPw : (c.accepting A L).ctx.prog = P)
    (hQW : QueryAStep.QWorld (c.accepting A L) A) (hFU : FamilyUnobserved (c.accepting A L) A)
    (FW : FamWorld (c.accepting A L) A L) (hrows : RowsPinned (c.accepting A L))
    (hrep : (c.accepting A L).ctx.Representable) (hδ : (c.accepting A L).ctx.δ = δRust)
    (hset : Setup (c.accepting A L).ctx (c.accepting A L).ctx.ann L) {Kk : Nat}
    (hKF : KeyFit (c.accepting A L) A Kk)
    {Og : Place → List SObj} (hAS : QueryAStep.OwnStepSpecG nodes ctx (c.accepting A L) A N Da Og)
    (hOg : ∀ π ∈ U.runs, ∀ x ∈ Og π, x ∈ U.obj)
    (hc : WCtx nodes ctx (c.accepting A L))
    (hann : AnnRep ctx.annotations (c.accepting A L).ctx.prog (c.accepting A L).ctx.ann)
    (hwp : WfProgram ctx.program) (hwa : WfAnnotations ctx.annotations)
    (hN : nodes = ctx.program.exprs.nodes.val) (hord : ReqOrdered ctx)
    (hwalkW : ∀ T, MRun c A L e T →
      WalkWildF nodes P A N (U.current T) heapB ctx (c.accepting A L) false T
        (FundedUnit (U.current T) (c.accepting A L) (RequestedUnit (c.accepting A L))))
    (hwalk : CurrentWalk nodes P A N U heapB ctx (c.accepting A L) false Wk)
    (hsite : SiteSpec nodes ctx (c.accepting A L))
    (hAC : AskCover nodes P A N U (c.accepting A L) false Wk (MRun c A L e) (MAsk c A L e)
)
    (startSlot : ∀ T σ, MRun c A L e T → AskedMust (c.accepting A L) T e.place σ → EnsureFunds U (c.accepting A L) (MRun c A L e) T σ)
    (hRC : ∀ T a π, MRun c A L e T → MAsk c A L e T a → Done (c.accepting A L) T a π →
      RunCover U T (c.accepting A L) Da Kg Kel Dk Dm De Df π) {K : Nat}
    (hlen : ∀ T σ π', MRun c A L e T → AskedMust (c.accepting A L) T e.place σ →
      Done (c.accepting A L) T σ π' → formLen π'.expr ≤ K ∧ π'.expr.strictParts.length ≤ K)
    (hroom : ∀ T, MRun c A L e T →
      4 * ∑ π ∈ MDcR hS hT he T, (1 + nd (c.accepting A L) π) + 3 ≤ Usize.max)
    (hKm : K ≤ Usize.max)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {place : eval.outcome.Place}
    (hM : MWorldL nodes ⟨P, A, N, U, heapB, Dr, QueryAStep.StepDone (c.accepting A L)⟩ ctx
      (c.accepting A L) false (MRun c A L e) W heap ps T)
    (hp : PlaceRep nodes heap place e.place) :
    eval.query.machine.must W heap place ⦃ r =>
      (∃ ps' T', MWorldL nodes ⟨P, A, N, U, heapB, Dr, QueryAStep.StepDone (c.accepting A L)⟩ ctx
        (c.accepting A L) false (MRun c A L e) r.2.1 r.2.2 ps' T') ∧
      (∃ ks, r.1 = mkOf ks ∧ KSet r.2.2 ks (mustSet (c.accepting A L) A e.place) ∧
        MustRun (MustAt nodes ⟨P,A,N,U,heapB,Dr,QueryAStep.StepDone (c.accepting A L)⟩ ctx
          (c.accepting A L) A (MRun c A L e) (fun T => AskedMust (c.accepting A L) T e.place)
          (μ (c.accepting A L) A) (MDc hS hT he)) PrivateKeep Recorded W heap place ks r.2.1 r.2.2) ∧
      match r.1 with
      | .All => ∀ k, Must c A L e.place k
      | .Keys ks => (∃ xs, List.Forall₂ (fun i k => PathRep r.2.2 i.val k) ks.val xs) ∧
          ∀ xs, List.Forall₂ (fun i k => PathRep r.2.2 i.val k) ks.val xs →
            ∀ k, Must c A L e.place k ↔ k ∈ xs ⦄ := by
  have hens := ensure_askedM_L hS hT he hn hM.ok.h64 hM.ok.fits hM.ok.bound hPw hQW hFU FW hrows hrep hδ hset
    hKF hAS hOg hc hann hwp hwa hN hord hwalkW hwalk hsite hAC startSlot hRC
  have hcan : ∀ T σ π', MRun c A L e T → AskedMust (c.accepting A L) T e.place σ → Done (c.accepting A L) T σ π' →
      mustSet (c.accepting A L) A σ = mustSet (c.accepting A L) A π' :=
    fun _ _ _ hG hA hd => (mustM_done hS hT he hG (mustM_stack hA) hd).1
  have hDT : ∀ T σ π', MRun c A L e T → AskedMust (c.accepting A L) T e.place σ →
      Done (c.accepting A L) T σ π' → π' ∈ MDcR hS hT he T := fun T σ π' hG hσ hd =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ((mprem_must hS hT he hlen).inD T σ π' hG hσ hd)).1,
      T, σ, hG, List.prefix_refl T, hσ, hd⟩
  refine spec_mono (must_specL hn hc hens hcan (mprem_must hS hT he hlen)
    hDT hroom hKm (fun _ _ _ run ask done => (QueryTop.strictParts_le_parts _).trans
      (QueryTop.goodParts hc.repr (mustM_done hS hT he run (mustM_stack ask) done).2.1))
    (fun _ _ _ hp h => askedMust_prefix hp h) hM hp .entry .entry) ?_
  rintro ⟨mk, W', heap'⟩ ⟨world, ks, hmk, hks, run⟩
  refine ⟨world, ⟨ks, hmk, hks, run⟩, ?_⟩
  dsimp only at hmk hks ⊢
  subst hmk
  have h := mustKeys_of_kSet hks
  cases ks with
  | All =>
    simp only [mkOf] at h ⊢
    exact fun k => (must_set_entry hS hT he k).mpr (h k)
  | Keys s =>
    simp only [mkOf] at h ⊢
    exact ⟨h.1, fun xs hxs k => (must_set_entry hS hT he k).trans (h.2 xs hxs k)⟩

end Lemma.Link.QueryMust
