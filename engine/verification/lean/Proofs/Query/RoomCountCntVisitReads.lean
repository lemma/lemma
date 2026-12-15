module
public import Proofs.Room.ReadMax
public import Proofs.Room.SuppliedSteps
public import Proofs.Query.RustCloseVisitFullL

/-! Own reads of the finished `given` record returned to a widening query visit. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand

/-- An own read of a supplied, unbound member is a read of a factor of the value at
this exact request key, both for the concrete step and for a widening unit walk. -/
theorem supplied_own_read_iff {w : World} {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    {ρ : Place} : MayReadOwn w ⟨Φ, .given l fb⟩ ρ ↔
      ∃ f, Shape w.ctx Φ.instance.definition l m.ty rv ∧ rv.Names f ∧
        ∃ rs, UnitReads w f rs ∧ ρ ∈ rs := by
  constructor
  · intro h
    cases h with
    | step hs hv hρ =>
      cases hs with
      | step hs _ _ _ =>
        cases hs with
        | givenBound ha _ => rw [hb] at ha; cases ha
        | givenSupplied _ hD' hm' hr' hread =>
          cases hD'.symm.trans hD
          cases hm'.symm.trans hm
          cases hr'.symm.trans hr
          exact SuppliedSites.readsSup_unit E hread hv ρ hρ
        | givenFallback _ hn _ | givenPresent _ hn => cases hn.symm.trans hr
      | supplied => simp at hρ
      | keys hx => rcases hx with ⟨he, -⟩ | ⟨he, -⟩ <;> cases he
    | listOf h _ | body h _ _ => simp [Expr.bodyOp?] at h
    | pick h _ _ _ => simp [Expr.picksFrom?] at h
    | keyElem h _ _ _ | keyPlace h _ _ _ _ _ _ => rcases h with h | h <;> cases h
    | supplied _ hD' hm' hr' hsh hf hu hρ =>
      cases hD'.symm.trans hD
      cases hm'.symm.trans hm
      cases hr'.symm.trans hr
      exact ⟨_, hsh, hf, _, hu, hρ⟩
  · rintro ⟨f, hsh, hf, rs, hu, hρ⟩
    exact .supplied hb hD hm hr hsh hf hu hρ

/-- The occurrence charges a bound argument once. An unbound member uses the supplied
place cover at its definition, where the occurrence's environment was created. -/
theorem given_reads_at_occurrence {w : World} {A : Annotations} {L : Limits} {N : Nat}
    (E : Demand.Env w A L) (hN : w.rowLimit ≤ N) (hreq : ReqRowsIn w.ctx.req N)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {o : Occ} (he : o.e = .given l fb)
    (hd : o.W.d = Φ.instance.definition) :
    AtMost {ρ | MayReadOwn w ⟨Φ, o.e⟩ ρ} (o.rrOne w.ctx.prog A N) := by
  cases ha : Φ.instance.argument l with
  | none =>
    apply given_reads_le_rrOne w.ctx.prog A N he
    intro rv hr
    rw [hd]
    exact SuppliedSites.supplied_reads_atMost E hN hreq ha hr
  | some t =>
    rw [rrOne_given w.ctx.prog A N o he, he]
    exact (SuppliedSites.bound_demands_atMost (w := w) ha (fb := fb)).mono
      (fun _ h => Demands.read (Record.mayReadOwn_mayRead h)) (le_max_left _ _)

/-- A good `given` is the root of its declared member. Its planner occurrence is therefore
in the list whose maximum is `rrmax`. -/
theorem given_reads_at_rrmax {w : World} {A : Annotations} {L : Limits} {N : Nat}
    (E : Demand.Env w A L) (hN : w.rowLimit ≤ N) (hreq : ReqRowsIn w.ctx.req N)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (hg : GoodP w A ⟨Φ, .given l fb⟩) :
    AtMost {ρ | MayReadOwn w ⟨Φ, .given l fb⟩ ρ} (rrmax w.ctx.prog A N) := by
  obtain ⟨D, m, hD, hm, -, he⟩ := good_given E hg
  let r := (m.expr, A.member Φ.instance.definition m.label)
  let o := rootO w.ctx.prog A N (w.ctx.prog.framesOf A N) Φ.instance.definition r
  have hr : r ∈ D.roots A Φ.instance.definition := Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩)
  have ho : o ∈ occs w.ctx.prog A N := mem_occW hD hr (occO_self _ _ _ _ o)
  have h := given_reads_at_occurrence (Φ := Φ) (o := o) E hN hreq he rfl
  rw [show o.e = .given l fb from he] at h
  exact h.mono (fun _ hρ => hρ) (rrOne_le_rrmax ho)

end Lemma.Link.RoomCount.CntS

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

/-- Every distinct read in the returned record of an unbound, supplied `given` belongs to a
unit walk for its actual request value. The whole record fits `supRd`, even when multiple
factors read the same place. -/
theorem finRec_supplied_reads {w : World} {A : Annotations} {L : Limits} {N : Nat}
    (E : Demand.Env w A L) (hN : w.rowLimit ≤ N) (hreq : ReqRowsIn w.ctx.req N)
    {nodes : List ir.program.Node} {heap : eval.heap.Heap} {W : eval.query.world.World}
    {ps : List Place} {T : List Key} {wid : Bool} (hW : WorldRep nodes heap W w wid ps T)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    {ar : ARec} (hfin : FinRec nodes W heap ps ⟨Φ, .given l fb⟩ ar) :
    (∀ ρ ∈ ar.reads, ∃ f, Shape w.ctx Φ.instance.definition l m.ty rv ∧ rv.Names f ∧
      ∃ rs, UnitReads w f rs ∧ ρ ∈ rs) ∧ ar.reads.length ≤ supRd w.ctx.prog A N Φ.instance.definition l :=
  ⟨fun ρ hρ => (supplied_own_read_iff E hb hr hD hm).mp ((finRec_exact hW hfin).readsOwn ρ hρ),
    finRec_reads_le hW hfin (SuppliedSites.supplied_reads_atMost E hN hreq hb hr)⟩

end Lemma.Link.QueryWorld

namespace Lemma.Link.QueryClose

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Link.QueryWorld
  Lemma.Link.RoomCount.CntS

/-- The `hnR` consumed by `visit_specL` at a `given` in either closure. The visit supplies the
post-record world, the predecessor and the finished record. -/
theorem finishedVisitReads_given {nodes : List ir.program.Node} {Λ : QueryMust.Ledg} {ctx : eval.context.Ctx}
    {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (Φ : Frame) (l : Nat) (fb : Option Expr) :
    FinishedVisitReads nodes Λ ctx (c.widening A L) true e.place ⟨Φ, .given l fb⟩
      (rrmax c.prog A L.rows) := by
  classical
  intro W heap ps T pre ar hW ha hd hfin
  have E := env_widening hS
  have hg := (same_canon E (run_query hS hT he hW.run).1
    (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he) ha hd).1
  exact (List.toFinset_card_le _).trans (finRec_reads_le hW.rep hfin
    (given_reads_at_rrmax E le_rfl hS.intake.2.2 hg))

/-- The remaining read premise of `QueryRoom` ranges over non-given visits. -/
theorem finishedVisitReads_of_nonGiven {nodes : List ir.program.Node} {Λ : QueryMust.Ledg}
    {ctx : eval.context.Ctx} {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hnon : ∀ σ : Place, ¬ σ.expr.IsGiven → FinishedVisitReads nodes Λ ctx (c.widening A L) true
      e.place σ (rrmax c.prog A L.rows)) :
    ∀ σ, FinishedVisitReads nodes Λ ctx (c.widening A L) true e.place σ (rrmax c.prog A L.rows) := by
  rintro ⟨Φ, x⟩
  by_cases hg : x.IsGiven
  · obtain ⟨l, fb, rfl⟩ : ∃ l fb, x = .given l fb := by
      cases x <;> first | exact ⟨_, _, rfl⟩ | exact False.elim hg
    exact finishedVisitReads_given hS hT he Φ l fb
  · exact hnon _ hg

end Lemma.Link.QueryClose
