module
public import Proofs.Query.RoomLedgerEntryElements
public import Proofs.Query.RoomCountEntEntry

/-! The widening sources still to be counted at the first representatives of a run. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.ThunkProv Lemma.Link.QueryWorld

theorem canonical_prefix {w : World} {ch : Key → Key} {π τ : Place}
    (fixed : FixedFrom w ch 0 (Place.path π)) (pre : Place.path τ <+: Place.path π) :
    Canon w ch 0 τ τ := by
  apply canon_of_fixedFrom
  intro n root pos
  obtain ⟨suffix,hs⟩ := pre
  rw [← hs] at fixed
  simpa only [List.take_append_of_le_length root.le_length] using
    fixed n ((rootAt_append root.le_length).mpr root) pos

theorem given_read_prefix_or_supplied {w : World} {A : Annotations} {L : Limits}
    {Φ : Frame} {l : Nat} {fb : Option Expr} {τ : Place} (E : Demand.Env w A L)
    (good : GoodP w A ⟨Φ,.given l fb⟩) (held : HoldF (CW w A) Φ)
    (read : MayReadOwn w ⟨Φ,.given l fb⟩ τ) :
    Place.path τ <+: Φ.instance.path ∨ SupWalk w τ := by
  cases hb : Φ.instance.argument l with
  | some t =>
    rw [given_reads_arg (Record.mayReadOwn_mayRead read) hb] at hb
    exact Or.inl (madeL_argPre held.instance'.holds.1 l _ _ hb)
  | none =>
    cases req : w.ctx.req (Φ.keyOf l) with
    | none =>
      rcases given_read_cases req read with ⟨t,ht,-⟩ | ⟨-,x,-,rfl⟩
      · cases hb.symm.trans ht
      · exact Or.inl (List.prefix_refl _)
    | some rv =>
      obtain ⟨D,m,dd,mem,label,form⟩ := good_given E good
      have dm := FGiven.member_eq (E.hyp.setup.planned.haccepted.htyped.2.2 _ D dd).1.1 mem label
      obtain ⟨f,shape,named,rs,unit,hit⟩ := (supplied_own_read_iff E hb req dd dm).mp read
      exact Or.inr ⟨_,f,⟨Φ,l,fb,D,m,rv,rfl,hb,dd,dm,form,shape,named,req⟩,.inr ⟨rs,unit,hit⟩⟩

/-- At an actual widening table a residual raw ID is the original thunk of a
positive binder. Its captured expression comes from a list literal or a map. -/
theorem widening_residual_binder {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {e : Entry} {T : List Key} {records : Place → ARec → Prop} {τ : Place}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (run : QRun c A L e T) (rep : ∀ τ a, records τ a → ARec.Rep (c.widening A L) τ a) :
    let w := c.widening A L
    let ch := firstMet w T
    (Ens .query w ch e.place τ ∨ ∃ ρ, Ens .query w ch e.place ρ ∧ Canon w ch 0 ρ τ) →
    ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ →
    τ ∉ directSources .query w ch e.place records Set.univ (fun π τ => DirectSource w π τ ∨ KeySource w π τ ∨ PendingSource w π τ) →
    ∃ π ∈ KCanon .query w ch e.place records, PositiveSource π τ ∧ MayReadOwn w π τ ∧
      ElemSite w A τ.expr τ.frame := by
  intro w ch raw nc ns residual
  obtain ⟨π,k,far,nd,src⟩ := widening_residual_origin setup total entry run rep raw nc ns
    (fun ⟨π,h,hs⟩ => residual ⟨π,h,.inl hs⟩)
  have choice := (run_query setup total entry run).2.1
  obtain ⟨good,held⟩ := ids_cw_widening setup total entry choice rep k.1
  have fixed := fixed_of_canon (env_widening setup) (run_query setup total entry run).1
    (ids_region setup total entry choice rep k.1) k.2
  have noKey : ¬ KeySource w π τ := fun h => residual ⟨π,⟨k,trivial⟩,.inr (.inl h)⟩
  have noPending : ¬ PendingSource w π τ := fun h => residual ⟨π,⟨k,trivial⟩,.inr (.inr h)⟩
  obtain ⟨Φ,x⟩ := π
  rcases src with read | elem
  · by_cases given : ∃ l fb, x = .given l fb
    · obtain ⟨l,fb,rfl⟩ := given
      exact ((given_read_prefix_or_supplied (env_widening setup) good held read).elim
        (fun pre => nc (canonical_prefix fixed pre)) ns).elim
    cases read_class (fun l fb h => given ⟨l,fb,h⟩) read with
    | part | size | «name» | cond | body0 => exact (far rfl).elim
    | member form inst defn member => exact (nd (form ▸ DirectSource.member inst defn member)).elim
    | usize form hf hj =>
      subst x
      exact (nd (.size read far)).elim
    | key form item force keys mem => exact (noKey ⟨_,_,_,_,form,item,force,keys,mem⟩).elim
    | pick form item mem => exact (noPending (.pick form (thunk_reads_elemPl item mem))).elim
    | elem0 form bound item mem =>
      subst x
      exact (noPending (.binder bound (thunk_reads_elemPl item mem))).elim
    | @binder k' t ρ form binder mem =>
      subst x
      cases t with
      | ready => simp [Thunk.reads] at mem
      | pending y Θ =>
        obtain rfl := List.mem_singleton.mp mem
        change (Φ.bound.map (fun b => b.1.1))[k']? = some _ at binder
        rw [List.getElem?_map] at binder
        obtain ⟨⟨⟨t,j⟩,op⟩,bound,eq⟩ := Option.map_eq_some_iff.mp binder
        change t = .pending y Θ at eq
        subst t
        cases j with
        | zero =>
          obtain ⟨l,b,-,⟨-,h,-⟩ | ⟨j,impossible,-⟩⟩ := (legitA_of_cw held).binds k' _ bound
          · cases h
            exact (far rfl).elim
          · change 0 = j + 1 at impossible
            omega
        | succ j =>
          exact ⟨_,k,⟨k',j,op,rfl,bound⟩,read,
            (kind_of_cw (env_widening setup).ranked held).binds k' _ bound (Nat.succ_ne_zero _) _ _ rfl⟩
  · cases elem with
    | member hj hd hm => exact (nd (.member hj hd hm)).elim
    | picked hx item => exact (noPending (.pick (.inl hx) item)).elim
    | head hl hv => exact (noPending (.pick (.inl rfl) (.list hl hv List.mem_cons_self))).elim
    | tail hl hv ht => exact (noPending (.pick (.inl rfl) (.list hl hv (List.mem_of_getLast? ht)))).elim
    | found hl hv hk => exact (noPending (.pick (.inl rfl) (.list hl hv (List.mem_of_getElem? hk)))).elim

end Lemma.Link.QueryTop
