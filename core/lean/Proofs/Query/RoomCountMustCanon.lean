module
public import Proofs.Query.RoomCountMustRoomL

/-! Layer 9 of the room (route B), lc-run-22: **the places of the stack of `must` are canonical
places of the table of `must`**, for the class choice of one run (`firstMet` of its table).

`MDc` (RustMustEntry) takes the places `Done` from a place `AskedMust` under any table of
`MRun`. `Demand.Run` holds every order the places may be met in, and `firstMet` of two tables of
different orders may choose different keys of a class, so a place of `MDc` is canonical for the
choice of its own table. The Rust runs one order: its tables are prefixes of the table of the world
at the end. `mdc_canon_run` gives `π ∈ KCanon .must` for the choice `firstMet Tf` of a table `Tf`
of the run, for every place of the stack under a prefix of `Tf` (`MDcT`). -/

@[expose] public section

open Classical

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.QueryTop
  Lemma.Link.QueryMust Lemma.Ir.FramesSitedProof

variable {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}

/-- **The places of the stack of `must` under the tables of one run**: those of `MDc` whose table
is a prefix of `Tf`. -/
noncomputable def MDcT (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (Tf : List Key) : Finset Place :=
  (MD hS hT he).filter fun π => ∃ T σ, MRun c A L e T ∧ T <+: Tf ∧
    AskedMust (c.accepting A L) T e.place σ ∧ Done (c.accepting A L) T σ π

/-- **A place of the stack of `must` is a canonical place of the table of `must`** for the choice
of a table `Tf` of the run, when its table is a prefix of `Tf`: it is canonical for `firstMet Tf`
(`done_prefix`, `run_must`), and the canonical place of a place on the way of `must`
(`askedMust_chain`), which `Ens .must` holds. -/
theorem mdc_canon_run (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Tf : List Key} (hRf : MRun c A L e Tf) (rec : Place → ARec → Prop) :
    ∀ π ∈ MDcT hS hT he Tf,
      π ∈ KCanon .must (c.accepting A L) (firstMet (c.accepting A L) Tf) e.place rec := by
  intro π hπ
  obtain ⟨-, T, σ, -, hp, hA, hD⟩ := Finset.mem_filter.mp hπ
  have E := env_accepting hS
  have hg : GoodP (c.accepting A L) A e.place :=
    Lemma.Ir.QueryDepthW.Rank.answer_good_accepting hS _ hT e he
  have hF := entry_region_accepting hS hT he
  obtain ⟨hG, hch, -, -, -, hcan, -⟩ := run_must hS hT he hRf
  have hA' := QueryWorld.askedMust_prefix hp hA
  have hD' := done_prefix hp hD
  have hchain := askedMust_chain E hG hg hF hA'
  obtain ⟨-, hFσ⟩ := mustChain_region E hG hch hg hF hchain
  have hc := done_canon E hG hch hFσ hD'
  refine ⟨Or.inr (Or.inl ⟨σ, ⟨σ, hchain, Relation.ReflTransGen.refl⟩, hc⟩), ?_⟩
  exact (hcan σ π ⟨σ, hA', Asked.entry⟩ hD').2

/-- **`MustCount` over the stack of one run**: `mustCount_of`'s sum for `MDcT`, from LCN's
`MustExtraNodes` for the choice of the run. -/
theorem mustCountT_of (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Tf : List Key} (hRf : MRun c A L e Tf) {rec : Place → ARec → Prop}
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a)
    (hX : MustExtraNodes c A L (firstMet (c.accepting A L) Tf) e.place rec) :
    ∑ π ∈ MDcT hS hT he Tf, (1 + nd (c.accepting A L) π) ≤
      Room.Dc c.prog A L.rows + Room.Cm * Room.rrSum c.prog A L.rows :=
  must_stack_count hS hT he (run_must hS hT he hRf).2.1 hrep hX _
    (fun π hπ => mdc_canon_run hS hT he hRf rec π hπ)

end Lemma.Link.RoomCount
