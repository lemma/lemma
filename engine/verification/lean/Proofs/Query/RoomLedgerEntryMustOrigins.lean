module
public import Proofs.Query.RoomLedgerEntryMustBinders

/-! Classify the original sources of the chosen accepting entry and table. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.OutcomeChain
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.BoundProof Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.RoomCount.ThunkProv Lemma.Link.QueryWorld

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {T : List Key} {rec : Place → ARec → Prop} {w : World}

theorem entry_elem_region {π σ : Place} (E : Demand.Env w A L) (good : GoodP w A π)
    (fr : FramesSitedProof.HoldF (Region w) π.frame) (src : ElemSrc w π σ) :
    FramesSitedProof.HoldF (Region w) σ.frame := by
  let W := worldCheck_region E
  have rank := E.ranked
  cases src with
  | pickList | bodyList | keyList | operand | fallback => exact fr
  | member hj hd hm => exact (FramesSitedProof.HoldV.inst_inv (Ren.hold_mayOut W rank hj (rank.project good).1 fr)).frame _
  | binderList hk => exact Ren.pending_frame (Ren.bound_frame fr hk)
  | picked hx el => exact Ren.pending_frame (Ren.hold_elem W rank el (rank.operand good (Or.inr (Or.inl hx))).1 fr)
  | head hl hv =>
    exact Ren.pending_frame (Ren.hold_elem W rank (.list hl hv List.mem_cons_self)
      (rank.operand good (Or.inr (Or.inl rfl))).1 fr)
  | tail hl hv hk =>
    exact Ren.pending_frame (Ren.hold_elem W rank (.list hl hv (List.mem_of_getLast? hk))
      (rank.operand good (Or.inr (Or.inl rfl))).1 fr)
  | found hl hv hk =>
    exact Ren.pending_frame (Ren.hold_elem W rank (.list hl hv (List.mem_of_getElem? hk))
      (rank.operand good (Or.inr (Or.inl rfl))).1 fr)
  | @cond Φ l b v ts k t hch hl hv hk =>
    have gl := (rank.operand good (Or.inr (Or.inl rfl))).1
    have mem := List.mem_of_getElem? hk
    exact fr.extend (Ren.hold_elem W rank (.list hl hv mem) gl fr) (W.list (π := ⟨Φ,l⟩) gl fr hl hv mem) _

theorem entry_canon_region (E : Demand.Env w A L) (met : GoodMet w T) {ρ π : Place}
    (good : GoodP w A ρ) (region : FramesSitedProof.HoldF (Region w) ρ.frame)
    (hc : Canon w (firstMet w T) 0 ρ π) : FramesSitedProof.HoldF (Region w) π.frame :=
  let choice := firstMet_choice E (goodMet_roots met)
  canon_keeps E choice (repsOK_good met) hc (demRaw_metGood E met choice good region .refl).2 region

theorem entry_ens_region (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (run : MRun c A L e T) {τ : Place} :
    let w := c.accepting A L
    Ens .must w (firstMet w T) e.place τ → FramesSitedProof.HoldF (Region w) τ.frame := by
  intro w ens
  obtain ⟨met,choice,-⟩ := run_must hS hT he run
  let E := env_accepting hS
  obtain ⟨base,chain,steps⟩ := ens
  induction steps with
  | refl => exact (mustChain_region E met choice (answer_good_accepting hS _ hT e he)
      (entry_region_accepting hS hT he) chain).2
  | @tail ρ σ prior step fr =>
    have good := (ids_cwm_accepting hS hT he choice (fun π a (h : ARec.Rep w π a) => h)
      (ids_of_ens (show Ens .must w (firstMet w T) e.place ρ from ⟨base,chain,prior⟩))).1
    have canonical := fun π (hc : Canon w (firstMet w T) 0 ρ π) =>
      And.intro ((canon_props E choice hc).1.mpr good) (entry_canon_region E met good fr hc)
    rcases step with (⟨π,hc,dem⟩ | ⟨R,meet,walk⟩ | ⟨π,ρ',hc,op,can⟩) | ⟨π,hc,elem⟩ | ⟨π,hc,og,gwalk⟩
    · obtain ⟨hg,hf⟩ := canonical π hc
      cases dem with
      | read own => exact demands_region E hg hf (.read (Record.mayReadOwn_mayRead own))
      | unit key walk => obtain ⟨k,v,req,-⟩ := key.reqFactor; cases req
    · exact walk_region E (toRoot_keys (meets_props E choice meet).1) walk
    · obtain ⟨hg,hf⟩ := canonical π hc
      have read := Ren.openRead_mayRead op
      exact entry_canon_region E met (E.ranked.read hg read).1 (demands_region E hg hf (.read read)) can
    · exact entry_elem_region E (canonical π hc).1 (canonical π hc).2 elem
    · cases gwalk with
      | app hi _ => exact (aInst_region E hi.1.choose_spec hi.2.1).1.frameOf _
      | list hi _ _ _ => exact (aInst_region E hi.1.choose_spec hi.2.1).1.frame _
      | size hi _ _ _ _ _ => exact (aInst_region E hi.1.choose_spec hi.2.1).1.sizeFrame

theorem entry_arg_prefix {u : World} {i : Instance} (made : MadeLM w u A i) : ArgPre i := by
  cases made with
  | root | row => exact argPre_nil
  | app =>
    intro l y Ψ ha
    obtain ⟨x,hit⟩ := argument_map ha
    cases hit
    rw [appInstW_path,List.append_assoc]
    exact List.prefix_append _ _

theorem entry_zero_path {Φ Ψ : Frame} {op l : Expr} {k : Nat}
    (sel : FrameHold.HoldF (SelectedBind w es) Φ)
    (slot : Φ.bound[k]? = some ((.pending l Ψ,0),op)) : Ψ.instance.path = Φ.instance.path := by
  rcases sel.binds k _ slot with ⟨x,b,-,⟨-,eq,-⟩ | ⟨j,bad,-⟩⟩ | ⟨x,b,-,a,-,-,v,ts,j,-,-,-,bad⟩
  · cases eq; rfl
  · cases bad
  · cases bad

theorem entry_read_paid {π τ : Place} {ch : Key → Key} {u : World}
    (fixed : FixedFrom (c.accepting A L) ch 0 (Place.path π)) (nc : ¬ Canon (c.accepting A L) ch 0 τ τ)
    (made : MadeLM (c.accepting A L) u A π.frame.instance)
    (sel : FrameHold.HoldF (SelectedBind (c.accepting A L) es) π.frame)
    (read : MayReadOwn (c.accepting A L) π τ) : paidSource .must (c.accepting A L) π τ := by
  let w := c.accepting A L
  have far : Place.path τ ≠ Place.path π := fun eq => nc (canonical_samePath fixed eq)
  obtain ⟨Φ,x⟩ := π
  by_cases given : ∃ l fb, x = .given l fb
  · obtain ⟨l,fb,rfl⟩ := given
    cases arg : Φ.instance.argument l with
    | some t =>
      rw [given_reads_arg (Record.mayReadOwn_mayRead read) arg] at arg
      exact (nc (canonical_prefix fixed (entry_arg_prefix made l _ _ arg))).elim
    | none =>
      rcases given_read_cases (w := w) (show w.ctx.req (Φ.keyOf l) = none from rfl) read with
        ⟨t,ht,-⟩ | ⟨-,y,-,rfl⟩
      · cases arg.symm.trans ht
      · exact (far rfl).elim
  cases read_class (fun l fb h => given ⟨l,fb,h⟩) read with
  | part | size | «name» | cond | body0 => exact (far rfl).elim
  | member form inst defn member => exact .inl (form ▸ DirectSource.member inst defn member)
  | usize form hf hj => subst x; exact .inl (.size read far)
  | key form item force keys mem => exact .inr (.inl ⟨_,_,_,_,form,item,force,keys,mem⟩)
  | pick form item mem => exact .inr (.inr (.inl (.pick form (thunk_reads_elemPl item mem))))
  | elem0 form bound item mem => subst x; exact .inr (.inr (.inl (.binder bound (thunk_reads_elemPl item mem))))
  | @binder k t ρ form binder mem =>
    subst x
    cases t with
    | ready => simp [Thunk.reads] at mem
    | pending y Θ =>
      obtain rfl := List.mem_singleton.mp mem
      change (Φ.bound.map (fun b => b.1.1))[k]? = some _ at binder
      rw [List.getElem?_map] at binder
      obtain ⟨⟨⟨t,j⟩,op⟩,slot,eq⟩ := Option.map_eq_some_iff.mp binder
      change t = .pending y Θ at eq
      subst t
      cases j with
      | zero => exact (far (entry_zero_path sel slot)).elim
      | succ j => exact .inr (.inr (.inr ⟨k,j,op,rfl,slot⟩))

theorem entry_elem_paid {π τ : Place} {ch : Key → Key} (fixed : FixedFrom w ch 0 (Place.path π))
    (nc : ¬ Canon w ch 0 τ τ) (sel : FrameHold.HoldF (SelectedBind w es) π.frame)
    (elem : ElemSrc w π τ) : paidSource .must w π τ := by
  have far : Place.path τ ≠ Place.path π := fun eq => nc (canonical_samePath fixed eq)
  cases elem with
  | pickList | bodyList | keyList | operand | cond | fallback => exact (far rfl).elim
  | binderList slot => exact (far (entry_zero_path sel slot)).elim
  | member hj hd hm => exact .inl (.member hj hd hm)
  | picked hx item => exact .inr (.inr (.inl (.pick (.inl hx) item)))
  | head hl hv => exact .inr (.inr (.inl (.pick (.inl rfl) (.list hl hv List.mem_cons_self))))
  | tail hl hv ht => exact .inr (.inr (.inl (.pick (.inl rfl) (.list hl hv (List.mem_of_getLast? ht)))))
  | found hl hv hk => exact .inr (.inr (.inl (.pick (.inl rfl) (.list hl hv (List.mem_of_getElem? hk)))))

theorem entry_needs_paid {π τ : Place} {ch : Key → Key} {u : World}
    (fixed : FixedFrom w ch 0 (Place.path π)) (nc : ¬ Canon w ch 0 τ τ)
    (made : MadeLM w u A π.frame.instance) (need : MustNeeds w π τ) : paidSource .must w π τ := by
  have far : Place.path τ ≠ Place.path π := fun eq => nc (canonical_samePath fixed eq)
  cases need with
  | «name» | and | or | choose | strict | operand => exact (far rfl).elim
  | bound arg => exact (nc (canonical_prefix fixed (entry_arg_prefix made _ _ _ arg))).elim
  | member hj hd hm => exact .inl (.member hj hd hm)
  | @binder Φ Ψ k y bind pos =>
    change (Φ.bound.map (fun b => b.1.1))[k]? = some _ at bind
    rw [List.getElem?_map] at bind
    obtain ⟨⟨⟨t,j⟩,op⟩,slot,eq⟩ := Option.map_eq_some_iff.mp bind
    change t = .pending y Ψ at eq
    subst t
    cases j with
    | zero =>
      apply (pos ?_).elim
      change (Φ.bound.map (fun b => b.1.2))[k]? = some 0
      rw [List.getElem?_map,slot]; rfl
    | succ j => exact .inr (.inr (.inr ⟨k,j,op,rfl,slot⟩))

/-- The selected entry and its first-representative table determine the exact ID
relation. Every raw noncanonical source is paid at its actual canonical parent. -/
theorem must_source_paid (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (run : MRun c A L e T) (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) :
    let w := c.accepting A L
    let ch := firstMet w T
    ∀ τ, (Ens .must w ch e.place τ ∨ ∃ ρ, Ens .must w ch e.place ρ ∧ Canon w ch 0 ρ τ) →
      ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ →
      τ ∈ directSources .must w ch e.place rec Set.univ (paidSource .must w) := by
  intro w ch
  have E := env_accepting hS
  obtain ⟨met,choice,-⟩ := run_must hS hT he run
  let K := KCanon .must w ch e.place rec
  have region := fun ρ (ens : Ens .must w ch e.place ρ) => entry_ens_region hS hT he run ens
  have parent {ρ π : Place} (ens : Ens .must w ch e.place ρ) (can : Canon w ch 0 ρ π) :
      π ∈ K ∧ FixedFrom w ch 0 (Place.path π) := by
    have fixed := fixed_of_canon E met (region ρ ens) can
    exact ⟨⟨ids_of_canon ens can,canon_of_fixedFrom fixed⟩,fixed⟩
  intro τ raw nc ns
  rcases raw with ens | ⟨ρ,ens,can⟩
  · obtain ⟨base,chain,steps⟩ := ens
    rcases Relation.ReflTransGen.cases_tail steps with self | ⟨ρ,prior,step⟩
    · subst τ
      rcases Relation.ReflTransGen.cases_tail chain with self | ⟨ρ,prior,π,can,need⟩
      · subst base
        exact (nc (canon_of_noZero (entry_path hS hT.1 hT.placedIn he))).elim
      · obtain ⟨k,fx⟩ := parent (show Ens .must w ch e.place ρ from ⟨ρ,prior,.refl⟩) can
        have made := (ids_cwm_accepting hS hT he choice rep k.1).2.instance'.holds.1
        exact ⟨π,⟨k,trivial⟩,entry_needs_paid fx nc made need⟩
    · have hρ : Ens .must w ch e.place ρ := ⟨base,chain,prior⟩
      rcases step with (⟨π,can,dem⟩ | ⟨R,meet,walk⟩ | ⟨π,y,can,op,can'⟩) | ⟨π,can,elem⟩ | ⟨π,can,og,walk⟩
      · obtain ⟨k,fx⟩ := parent hρ can
        cases dem with
        | read h =>
          have made := (ids_cwm_accepting hS hT he choice rep k.1).2.instance'.holds.1
          exact ⟨π,⟨k,trivial⟩,entry_read_paid fx nc made (entry_selected_binds hS hT he choice rep k.1) h⟩
        | unit key walk => obtain ⟨key,v,req,-⟩ := key.reqFactor; cases req
      · exact (nc (walk_root_canonical E met (region ρ hρ) meet walk)).elim
      · obtain ⟨good,-⟩ := ids_cwm_accepting hS hT he choice rep (ids_of_ens hρ)
        obtain ⟨k,-⟩ := parent hρ can
        have ry := demands_region E (ids_cwm_accepting hS hT he choice rep k.1).1
          (entry_canon_region E met good (region ρ hρ) can) (.read (Ren.openRead_mayRead op))
        exact (nc (canonical_of_canon E met ry can')).elim
      · obtain ⟨k,fx⟩ := parent hρ can
        exact ⟨π,⟨k,trivial⟩,entry_elem_paid fx nc (entry_selected_binds hS hT he choice rep k.1) elem⟩
      · exact (nc (gWalk_canonical walk)).elim
  · exact (nc (canonical_of_canon E met (region ρ ens) can)).elim

theorem must_source_budget [policy : ReadPolicy c.prog]
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (run : MRun c A L e T) (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) :
    let w := c.accepting A L
    letI : ReadPolicy w.ctx.prog := policy
    EntrySourceBudget .must w A L.rows (firstMet w T) e.place rec Set.univ :=
  EntrySourceBudget.of_paid (policy := policy) (must_source_paid hS hT he run rep)

end Lemma.Link.QueryTop
