module
public import Proofs.Query.RoomLedgerRegionKeys
public import Proofs.PrimitiveDefined

public import Proofs.QueryFiniteReadsBase
/-! A pinned range is made from pinned operands. Passing a value through
a force, projection, product, or range end preserves these producers. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.OutcomeChain
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger
  Lemma.Link.RoomCount.CntS Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits} {B : Key} {dd : Nat}
  {r : Key → Option ReqVal} {π ρ : Place} {a b : Value}

def RangeTrace (w : World) (A : Annotations) (r : Key → Option ReqVal) (B : Key) :
    Value → Prop
  | .range x y => (PinnedValue w A r B x ∧ RangeTrace w A r B x) ∧
      (PinnedValue w A r B y ∧ RangeTrace w A r B y)
  | _ => True

namespace RangeTrace

theorem fold_range {c : Ctx} {Φ : Frame} {op : Op} {v : Value} {vs : List Value}
    (eq : foldOut c Φ op v vs = some (.val (.range a b))) : vs = [] ∧ v = .range a b := by
  induction vs generalizing v with
  | nil => exact ⟨rfl,Outcome.val.inj (Option.some.inj eq)⟩
  | cons x xs ih =>
    rw [foldOut] at eq
    split at eq
    · rename_i u hu
      obtain ⟨_,rfl⟩ := ih eq
      exact (primitiveScalar c.δ _ _ _ hu).elim
    · exact (raise_not_val _ _ _ _ (Option.some.inj eq)).elim
    · cases eq

theorem no_keyed_range {c : Ctx} {Φ : Frame} {ix : Bool} {os : List Outcome}
    (h : strict os (keyedOut c Φ ix) = some (.val (.range a b))) : False := by
  obtain ⟨_,_,eq⟩ := strict_val_of h
  unfold keyedOut at eq
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
  split at eq
  · exact violationOf_noVal eq _ rfl
  · split at eq
    · cases ix <;> cases eq
    · cases eq

theorem frame_thunk_part (D : RegionData w A L r B dd)
    (p : RegionalPlace w A r B π) {k : Nat} {t} (hk : π.frame.binders[k]? = some t) :
    FramePart w A r B (.thunk t) := by
  obtain ⟨⟨i,bs,ow⟩,e⟩ := π
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp (show t ∈ ((Frame.mk i bs ow).bound.map (·.1.1))
    from List.mem_of_getElem? hk)
  subst t
  change z ∈ bs at hz
  have f := FramePart.frame p
  clear hk p
  induction bs with
  | nil => cases hz
  | cons x bs ih =>
    obtain ⟨⟨u,n⟩,op⟩ := x
    rcases List.mem_cons.mp hz with rfl | hz
    · exact f.child D (by simp [SObj.kids])
    · exact ih hz (f.child D (by simp [SObj.kids]))

theorem range_step (D : RegionData w A L r B dd)
    (p : RegionalPlace w A r B π) (fixed : ¬ MayBePresent w π)
    (out : MayOut w π (.val (.range a b))) :
    ∃ M rs, AStep w M π rs (.val (.range a b)) ∧ Valid w M rs := by
  have noBool : ¬ MayOut w π (.val (.bool true)) := by
    intro h
    cases pinned D.world.fam p.good fixed out h
  have yes : ∀ v, Outcome.val (.bool true) = .val v → v.Rigid := by
    rintro v h
    cases h
    exact .scalar (by simp [view])
  cases out with
  | step step valid => exact ⟨_,_,step,valid⟩
  | free h hp => exact (fixed ⟨_,h,hp⟩).elim
  | split h h' diff => exact (diff.1 (pinned D.world.fam p.good fixed h h')).elim
  | opened hb hd hm hs => exact (noBool (.opened hb hd hm hs yes)).elim
  | unknown he => exact (noBool (.unknown he yes)).elim
  | changing hb hc => exact (noBool (.changing hb hc yes)).elim
  | pickFree hx h hp | pick hx h hp => exact (noBool (.pickFree hx h hp yes)).elim
  | element hk =>
    apply False.elim
    apply noBool
    exact .unknown ⟨_,rfl,by rw [Frame.positions,List.getElem?_map,hk]; rfl⟩ yes
  | product h hp =>
    have gl := (D.env.ranked.operand p.good (.inl rfl)).1
    exact (noBool (.changing rfl ((D.world.fam.fix _ gl).mpr ⟨_,h,hp⟩) yes)).elim

/-- A pick reads its pending element directly. A present outcome at that
element would make the pick itself present. -/
theorem range_force (D : RegionData w A L r B dd)
    (p : RegionalPlace w A r B π) (fixed : ¬ MayBePresent w π)
    {t} (part : FramePart w A r B (.thunk t)) (force : ForceOut w t (.val (.range a b)))
    (closed : ∀ ρ, ¬ OpenRead w π ρ)
    (run : ∀ {M rs o}, Forces M t rs o → ∃ reads, AStep w M π reads o ∧ ∀ x ∈ rs, x ∈ reads) :
    ∃ ρ, μ w A ρ < μ w A π ∧ RegionalPlace w A r B ρ ∧ ¬ MayBePresent w ρ ∧
      MayOut w ρ (.val (.range a b)) := by
  cases force with
  | ready => cases part
  | @pending e Ψ o h =>
    obtain ⟨rs,step,sub⟩ := run (.pending (ElemReads.single_self ⟨Ψ,e⟩ _))
    have read := MayRead'.step step (ElemReads.single_reads h _) (sub _ (List.mem_singleton_self _))
    refine ⟨_,(D.env.ranked.read p.good read).2,p.localRead D read (closed _),?_,h⟩
    rintro ⟨o,hout,hp⟩
    obtain ⟨rs,step,_⟩ := run (.pending (ElemReads.single_self ⟨Ψ,e⟩ o))
    exact fixed ⟨_,.step step (ElemReads.single_reads hout _),hp⟩

theorem pick_part (D : RegionData w A L r B dd)
    {Φ : Frame} {x l : Expr} (p : RegionalPlace w A r B ⟨Φ,x⟩) (pick : x.picksFrom? = some l)
    {v ts t} (out : MayOut w ⟨Φ,l⟩ (.val v)) (ls : v.asList? = some ts) (mem : t ∈ ts) :
    FramePart w A r B (.thunk t) := by
  have good := (D.env.ranked.operand p.good (.inr (.inl pick))).1
  have site : RegionalPlace w A r B ⟨Φ,l⟩ := ⟨good,p.frame,p.path,p.below⟩
  exact site.elem D (.list out ls mem)

theorem range_head (D : RegionData w A L r B dd)
    {Φ : Frame} {l : Expr} (p : RegionalPlace w A r B ⟨Φ,.first l⟩)
    (fixed : ¬ MayBePresent w ⟨Φ,.first l⟩) {v ts t}
    (out : MayOut w ⟨Φ,l⟩ (.val v)) (ls : v.asList? = some (t :: ts))
    (force : ForceOut w t (.val (.range a b))) :
    ∃ ρ, μ w A ρ < μ w A ⟨Φ,.first l⟩ ∧ RegionalPlace w A r B ρ ∧ ¬ MayBePresent w ρ ∧
      MayOut w ρ (.val (.range a b)) := by
  refine range_force D p fixed (pick_part D p rfl out ls List.mem_cons_self) force ?_
    (fun h => ⟨_,.head out ls h,fun _ m => List.mem_cons_of_mem _ m⟩)
  rintro _ ⟨_,_,_,_,_,_,_,_,eq,_⟩
  cases eq

theorem range_tail (D : RegionData w A L r B dd)
    {Φ : Frame} {l : Expr} (p : RegionalPlace w A r B ⟨Φ,.last l⟩)
    (fixed : ¬ MayBePresent w ⟨Φ,.last l⟩) {v ts t}
    (out : MayOut w ⟨Φ,l⟩ (.val v)) (ls : v.asList? = some ts) (last : ts.getLast? = some t)
    (force : ForceOut w t (.val (.range a b))) :
    ∃ ρ, μ w A ρ < μ w A ⟨Φ,.last l⟩ ∧ RegionalPlace w A r B ρ ∧ ¬ MayBePresent w ρ ∧
      MayOut w ρ (.val (.range a b)) := by
  refine range_force D p fixed (pick_part D p rfl out ls (List.mem_of_getLast? last)) force ?_
    (fun h => ⟨_,.tail out ls last h,fun _ m => List.mem_cons_of_mem _ m⟩)
  rintro _ ⟨_,_,_,_,_,_,_,_,eq,_⟩
  cases eq

theorem range_found (D : RegionData w A L r B dd)
    {Φ : Frame} {l cond : Expr} (p : RegionalPlace w A r B ⟨Φ,.find l cond⟩)
    (fixed : ¬ MayBePresent w ⟨Φ,.find l cond⟩) {v ts t} {k : Nat}
    (out : MayOut w ⟨Φ,l⟩ (.val v)) (ls : v.asList? = some ts) (get : ts[k]? = some t)
    (hf : ∀ j t', j < k → ts[j]? = some t' →
      MayOut w ⟨Φ.extend (.find l cond) t' (j+1),cond⟩ (.val (.bool false)))
    (hc : MayOut w ⟨Φ.extend (.find l cond) t (k+1),cond⟩ (.val (.bool true)))
    (nc : ¬ w.Changes ⟨Φ,l⟩) (force : ForceOut w t (.val (.range a b))) :
    ∃ ρ, μ w A ρ < μ w A ⟨Φ,.find l cond⟩ ∧ RegionalPlace w A r B ρ ∧ ¬ MayBePresent w ρ ∧
      MayOut w ρ (.val (.range a b)) := by
  refine range_force D p fixed (pick_part D p rfl out ls (List.mem_of_getElem? get)) force ?_
    (fun h => ⟨_,.found out ls get hf hc h nc,fun _ m => List.mem_append_right _ m⟩)
  rintro _ ⟨_,_,_,_,_,_,_,_,eq,_⟩
  cases eq

theorem no_size_range {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome}
    (eq : sizeOut c Φ m u oe = some (.val (.range a b))) : False := by
  cases oe with
  | violation => cases eq
  | val v =>
    simp only [sizeOut] at eq
    split at eq
    · rename_i num h
      split at eq
      · exact raise_not_val _ _ _ _ (Option.some.inj eq)
      · cases eq; cases h
    · cases eq

theorem no_unit_range {c : Ctx} {Φ : Frame} {names exps dim vs}
    (eq : unitOut c Φ names exps dim vs = some (.val (.range a b))) : False := by
  unfold unitOut at eq
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
  split at eq
  · split at eq
    · cases eq
    · exact raise_not_val _ _ _ _ (Option.some.inj eq)
  · cases eq

theorem no_sum_range {c : Ctx} {Φ : Frame} {ty vs}
    (eq : sumOut c Φ ty vs = some (.val (.range a b))) : False := by
  unfold sumOut at eq
  obtain ⟨_,hz,hf⟩ := Option.bind_eq_some_iff.mp eq
  rw [(fold_range hf).2] at hz
  unfold zeroOf at hz
  split at hz <;> cases hz

end RangeTrace
open RangeTrace

theorem pinned_ranges (D : RegionData w A L r B dd)
    (p : RegionalPlace w A r B π) (fixed : ¬ MayBePresent w π)
    {v} (out : MayOut w π (.val v)) : RangeTrace w A r B v := by
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction generalizing v with
  | h π ih =>
    cases v with
    | bool | num | amt | text | inst | list | keyed => trivial
    | range a b =>
      have pass {ρ u} (hr : MayRead' w π ρ) (flow : Place.Flows π ρ)
          (val : MayOut w ρ (.val u)) : PinnedValue w A r B u ∧ RangeTrace w A r B u := by
        have site := p.flow D hr flow
        have np := fun h => fixed (fam_flow_top hr flow h)
        exact ⟨⟨ρ,site,np,val⟩,ih ρ (D.env.ranked.read p.good hr).2 site np val⟩
      have inheritRange (source : ∃ ρ, μ w A ρ < μ w A π ∧ RegionalPlace w A r B ρ ∧ ¬ MayBePresent w ρ ∧
          MayOut w ρ (.val (.range a b))) : RangeTrace w A r B (.range a b) := by
        obtain ⟨ρ,lt,hg,np,h⟩ := source
        exact ih ρ lt hg np h
      have project {ρ} (hr : MayRead' w π ρ) (closed : ¬ OpenRead w π ρ)
          (top : MayBePresent w ρ → MayBePresent w π)
          (val : MayOut w ρ (.val (.range a b))) : RangeTrace w A r B (.range a b) :=
        ih ρ (D.env.ranked.read p.good hr).2 (p.localRead D hr closed) (fun h => fixed (top h)) val
      obtain ⟨M,rs,step,valid⟩ := range_step D p fixed out
      have read := fun {r} (mem : r ∈ _) => MayRead'.step step valid mem
      generalize ho : Outcome.val (.range a b) = o at step
      cases step with
      | supplied _ _ _ _ sup =>
        cases sup with
        | shape => exact absurd ho.symm (raise_not_val _ _ _ _)
        | rows => cases ho
      | openReads => exact absurd ho.symm (raise_not_val _ _ _ _)
      | member hj hd hm hM =>
        subst o
        refine project (read (by simp)) ?_ (fam_member_top hj hd hm) (valid _ (by simp) _ hM)
        rintro ⟨_,_,_,_,_,_,_,_,eq,_⟩
        cases eq
      | head hl hv force =>
        subst o
        exact inheritRange (range_head D p fixed hl hv (Decide.forceOut_of_forces force (Decide.valid_tail valid)))
      | tail hl hv ht force =>
        subst o
        exact inheritRange (range_tail D p fixed hl hv ht (Decide.forceOut_of_forces force (Decide.valid_tail valid)))
      | found hl hv ht hf hc force nc =>
        subst o
        exact inheritRange (range_found D p fixed hl hv ht hf hc nc (Decide.forceOut_of_forces force
          (fun r hr => valid r (List.mem_append_right _ hr))))
      | keys _ _ _ _ h => subst o; exact (no_keyed_range h).elim
      | step rule hE hC hD =>
        cases rule with
        | boolean | number | text | self | apply | list | map => cases ho
        | «name» hd hm hM =>
          subst o
          exact (pass (read (List.mem_singleton_self _)) trivial (valid _ (List.mem_singleton_self _) _ hM)).2
        | binder hk hf =>
          subst o
          cases hf with
          | ready => cases frame_thunk_part D p hk
          | pending hM =>
            exact (pass (read (List.mem_singleton_self _)) trivial (valid _ (List.mem_singleton_self _) _ hM)).2
        | project hj hd hm hM =>
          subst o
          refine project (read (by simp)) ?_ (fam_member_top (valid _ (by simp) _ hj) hd hm)
            (valid _ (by simp) _ hM)
          rintro ⟨_,_,_,_,_,_,_,_,eq,_⟩
          cases eq
        | projectNone _ hn | mapNone _ hn | sortNone _ hn | filterNone _ hn | indexNone _ hn
        | findNone _ hn | firstNone _ hn | lastNone _ hn | sumNone _ hn | productNone _ hn
        | anyNone _ hn | allNone _ hn | uniqueNone _ hn => exact absurd ho.symm (hn _)
        | givenBound hb force =>
          cases force with
          | ready =>
            obtain ⟨_,_,eq⟩ := good_argument p.good hb
            cases eq
          | pending hM =>
            subst o
            exact (pass (read (List.mem_singleton_self _)) ⟨_,_,hb,rfl⟩ (valid _ (List.mem_singleton_self _) _ hM)).2
        | givenSupplied hb hd hm req hs =>
          have zero := p.below.subset (a := Segment.position 0) (by obtain ⟨_,_,eq⟩ := D.root.shape; rw [eq]; simp)
          exact (D.noZero _ (Option.ne_none_iff_exists'.mpr ⟨_,req⟩) (List.mem_append_left _ zero)).elim
        | givenFallback hb req hM =>
          subst o
          have hr := read (List.mem_singleton_self _)
          exact ih _ (D.env.ranked.read p.good hr).2
            ⟨(D.env.ranked.read p.good hr).1,p.frame,p.path,p.below⟩
            (fun h => fixed (fam_fallback_top hb req h)) (valid _ (List.mem_singleton_self _) _ hM)
        | givenPresent | firstEmpty | lastEmpty => exact absurd ho.symm (raise_not_val _ _ _ _)
        | sizeOf _ _ _ _ hs => subst o; exact (no_size_range hs).elim
        | unit _ _ hs =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of hs
          exact (no_unit_range hf).elim
        | prim _ hs =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of hs
          obtain ⟨res,hr,eq⟩ := Option.map_eq_some_iff.mp hf
          cases res with
          | ok => cases eq; exact (primitiveScalar _ _ _ _ hr).elim
          | error => exact absurd eq (raise_not_val _ _ _ _)
        | range gets hs =>
          subst o
          obtain ⟨lo,hi,rfl,hl,hh⟩ := gets_pair gets
          obtain ⟨vs,hvs,hf⟩ := strict_val_of hs
          obtain ⟨x,y,rfl,rfl,rfl⟩ := mapM_pair hvs
          have left := pass (read List.mem_cons_self) (.inl rfl) (valid _ List.mem_cons_self _ hl)
          have right := pass (read (by simp)) (.inr rfl) (valid _ (by simp) _ hh)
          change some (.val (orderedRange x y) : Outcome) = _ at hf
          unfold orderedRange at hf
          split at hf
          · cases hf; exact ⟨right,left⟩
          · cases hf; exact ⟨left,right⟩
        | lower gets hs | upper gets hs =>
          subst o
          obtain ⟨vs,hvs,hf⟩ := strict_val_of hs
          unfold endOut at hf
          split at hf
          · rename_i x y
            obtain ⟨ρ,mρ,hρ⟩ := RKR.gets_mem gets _ (show Outcome.val (.range x y) ∈ _ by
              rw [QuerySimStepList.mapM_value_val hvs]; simp)
            have eq := List.mem_singleton.mp mρ
            have parts := (pass (read mρ) eq (valid _ mρ _ hρ)).2
            simp only [RangeTrace] at parts
            first
            | exact (show RangeTrace w A r B x from parts.1.2) |> fun h => by cases hf; exact h
            | exact (show RangeTrace w A r B y from parts.2.2) |> fun h => by cases hf; exact h
          · cases hf
        | member _ hs =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of hs
          unfold memberOut at hf
          split at hf
          · split at hf <;> cases hf
          · cases hf
        | and _ hj | or _ hj | any _ _ _ hj | all _ _ _ hj =>
          subst o
          obtain ⟨_,eq⟩ := AbsStep.junction_val hj
          cases eq
        | choose hc =>
          subst o
          rcases chooses_out hc with ⟨s,ms,hM,hf,hx⟩ | hn
          · refine (pass (read ms) ⟨hf,?_⟩ (valid _ ms _ hM)).2
            rcases hx with h | h
            · exact .inl h
            · exact .inr (by simpa [List.map_reverse] using h)
          · exact absurd rfl (hn _)
        | violate _ hv =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of hv
          exact absurd (Option.some.inj hf) (raise_not_val _ _ _ _)
        | append _ hv =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of hv
          unfold appendOut at hf
          split at hf
          · obtain ⟨_,_,hf⟩ := Option.bind_eq_some_iff.mp hf
            obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp hf
            cases he
          · cases hf
        | filter _ _ _ hs | sort _ _ _ hs =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of hs
          cases hf
        | top _ ht =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of ht
          obtain ⟨_,_,_,_,_,_,eq⟩ := QuerySimStepStrict.topOut_inv hf
          cases eq
        | first hl hv force =>
          subst o
          exact inheritRange (range_head D p fixed (valid _ List.mem_cons_self _ hl) hv
            (Decide.forceOut_of_forces force (Decide.valid_tail valid)))
        | last hl hv ht force =>
          subst o
          exact inheritRange (range_tail D p fixed (valid _ List.mem_cons_self _ hl) hv ht
            (Decide.forceOut_of_forces force (Decide.valid_tail valid)))
        | find hl hv found =>
          subst o
          rcases AbsStep.finds_cases found (Decide.valid_tail valid) with
            ⟨k,t,get,earlier,yes,force⟩ | ⟨_,_,_,_,_,hn⟩ | ⟨eq,_⟩
          · rw [Nat.add_comm] at yes
            exact inheritRange (range_found D p fixed (valid _ List.mem_cons_self _ hl) hv get
              (AbsStep.earlier_one.mp earlier) yes (hC _ _ rfl) force)
          · exact absurd rfl (hn _)
          · exact absurd eq.symm (raise_not_val _ _ _ _)
        | sum _ _ _ h =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of h
          exact (no_sum_range hf).elim
        | product _ _ gets h =>
          subst o
          obtain ⟨vs,hvs,hf⟩ := strict_val_of h
          cases vs with
          | nil => exact absurd (Option.some.inj hf) (raise_not_val _ _ _ _)
          | cons v vs =>
            obtain ⟨rfl,rfl⟩ := fold_range hf
            obtain ⟨ρ,mρ,hρ⟩ := RKR.gets_mem gets _ (show Outcome.val (.range a b) ∈ _ by
              rw [QuerySimStepList.mapM_value_val hvs]; simp)
            obtain ⟨t,_,j,_,rfl⟩ := finB_elementPlaces_mem mρ
            exact (pass (read (List.mem_cons_of_mem _ mρ)) ⟨rfl,t,j,rfl⟩
              (valid _ (List.mem_cons_of_mem _ mρ) _ hρ)).2
        | index _ _ _ h | unique _ _ _ h => subst o; exact (no_keyed_range h).elim
        | lookup _ h =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of h
          obtain ⟨_,_,_,_,_,eq,_⟩ := QuerySimStepStrict.lookupOut_inv hf
          cases eq

end Lemma.Link.QueryTop
