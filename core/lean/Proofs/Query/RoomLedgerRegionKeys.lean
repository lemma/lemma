module
public import Proofs.Query.RoomLedgerRegionParts
public import Proofs.QueryAbsStepKeys
public import Proofs.QueryFamilyKeys

/-! The places that supply the values stored in the key of a pinned table. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.OutcomeChain
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger
  Lemma.Link.RoomCount.CntS Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits} {B : Key} {dd : Nat}
  {r : Key → Option ReqVal} {π ρ : Place} {rows : List (Instance × List Value)}
  {q : Instance × List Value} {a : Value}

theorem RegionalPlace.localRead (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    (read : MayRead' w π ρ) (localOnly : ¬ OpenRead w π ρ) : RegionalPlace w A r B ρ := by
  have E := D.env
  have law := E.wlaws (show OneClass w B B dd from ⟨D.root,D.root,rfl,Iff.rfl⟩)
  have own := ((mayRead_ren law read (p.own D.root)).resolve_right (fun h => localOnly h.1)).1
  exact ⟨(E.ranked.read p.good read).1,
    FrameHold.hold_mayRead (worldCheck_cw E E.openKey) E.ranked read p.good p.frame,
    demands_hold E (worldCheck_kc E D.req) p.good p.path (.read read),
    (oI_path _ (oF_instance _ own)).elim id id⟩

def PinnedValue (w : World) (A : Annotations) (r : Key → Option ReqVal) (B : Key)
    (a : Value) : Prop :=
  ∃ π, RegionalPlace w A r B π ∧ ¬ MayBePresent w π ∧ MayOut w π (.val a)

theorem index_key (D : RegionData w A L r B dd)
    {Φ : Frame} {l : Expr} (p : RegionalPlace w A r B ⟨Φ,.index l⟩)
    (fixed : ¬ MayBePresent w ⟨Φ,.index l⟩)
    {M rs} (step : AStep w M ⟨Φ,.index l⟩ rs (.val (.keyed rows)))
    (valid : Valid w M rs) (read : (⟨Φ,l⟩ : Place) ∈ rs)
    {v ts} (out : MayOut w ⟨Φ,l⟩ (.val v)) (ls : v.asList? = some ts)
    (hq : q ∈ rows) (ha : a ∈ q.2) : PinnedValue w A r B a := by
  have nx := fun h => fixed (fam_keys_read_top (.inr rfl) step valid read h)
  have gl := (D.env.ranked.step p.good step valid _ read).1
  have pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v :=
    fun _ => ⟨fun h => pinned D.world.fam gl nx h out,fun h => h.symm ▸ out⟩
  have ix : (Expr.index l = .unique l ∧ true = false) ∨ (Expr.index l = .index l ∧ true = true) :=
    .inr ⟨rfl,rfl⟩
  obtain ⟨table,linked,ok⟩ := (AbsStep.keys_values ix pin ls _).mp ⟨_,_,step,valid⟩
  have row : ∀ z ∈ table, ∃ t ∈ ts, AbsStep.KeyRow w t z := by
    intro z hz
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hz
    have lt : n < ts.length := by rw [linked.length_eq]; exact (List.getElem?_eq_some_iff.mp hn).1
    exact ⟨_,List.getElem_mem lt,AbsStep.idx_of_f2 linked n _ _ (List.getElem?_eq_getElem lt) hn⟩
  have parse := FKeyed.parseRows_flat w.ctx.prog table _ (FKeyed.length_flat table) (by
    intro z hz
    obtain ⟨_,_,_,ps,hp,vals⟩ := row z hz
    rw [AbsStep.keyLen_of hp,vals.length_eq])
  have eq : table = rows := by
    unfold keyedOut at ok
    rw [parse,Option.bind_some] at ok
    split at ok
    · exact (violationOf_noVal ok _ rfl).elim
    · split at ok
      · exact Value.keyed.inj (Outcome.val.inj (Option.some.inj ok))
      · cases ok
  subst table
  obtain ⟨t,mt,force,ps,hp,vals⟩ := row q hq
  have pair : ∀ v ∈ q.2, ∃ p ∈ ps, MayOut w p (.val v) := by
    intro v hv
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hv
    have lt : n < ps.length := by rw [vals.length_eq]; exact (List.getElem?_eq_some_iff.mp hn).1
    exact ⟨_,List.getElem_mem lt,AbsStep.idx_of_f2 vals n _ _ (List.getElem?_eq_getElem lt) hn⟩
  obtain ⟨κ,mκ,val⟩ := pair a ha
  obtain ⟨rk,hk⟩ := AbsStep.keysW_of_rows linked
  have all : ∀ p ∈ ps, ∃ x, MayOut w p x := by
    intro z hz
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hz
    have lt : n < q.2.length := by rw [← vals.length_eq]; exact (List.getElem?_eq_some_iff.mp hn).1
    exact ⟨_,AbsStep.idx_of_f2 vals n _ _ hn (List.getElem?_eq_getElem lt)⟩
  obtain ⟨m,rr,o,rule,valid',mem⟩ := (AbsStep.keys_reads ix pin ls κ).mpr
    ⟨(AbsStep.keysW_exists ts).mp ⟨_,_,hk⟩,.inr ⟨t,mt,.inr ⟨_,_,force,hp,all,mκ⟩⟩⟩
  refine ⟨κ,p.localRead D (.step rule valid' mem) ?_,
    fun h => fixed (fam_keys_read_top (.inr rfl) rule valid' mem h),val⟩
  rintro ⟨_,_,_,_,_,_,_,_,eq,_⟩
  cases eq

theorem RegionalPlace.flow (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    (read : MayRead' w π ρ) (flow : Place.Flows π ρ) : RegionalPlace w A r B ρ :=
  p.localRead D read fun op => Record.openGiven_noFlow (Record.openRead_openGiven op) flow

theorem regional_key (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    (fixed : ¬ MayBePresent w π) (out : MayOut w π (.val (.keyed rows)))
    (hq : q ∈ rows) (ha : a ∈ q.2) : PinnedValue w A r B a := by
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | h π ih =>
    have pass {ρ} (hr : MayRead' w π ρ) (hf : Place.Flows π ρ)
        (val : MayOut w ρ (.val (.keyed rows))) : PinnedValue w A r B a :=
      ih ρ (D.env.ranked.read p.good hr).2 (p.flow D hr hf) (fun h => fixed (fam_flow_top hr hf h)) val
    have project {ρ} (hr : MayRead' w π ρ) (closed : ¬ OpenRead w π ρ)
        (top : MayBePresent w ρ → MayBePresent w π)
        (val : MayOut w ρ (.val (.keyed rows))) : PinnedValue w A r B a :=
      ih ρ (D.env.ranked.read p.good hr).2 (p.localRead D hr closed) (fun h => fixed (top h)) val
    have ne : ¬ ElemExpr π.expr := fun h => by cases elemExpr_noList D.env.hyp p.good h out
    have nr := TS.keyed_not_rigid rows
    generalize ho : Outcome.val (.keyed rows) = o at out
    cases out with
    | free _ _ hv | split _ _ _ hv | opened _ _ _ _ hv
    | unknown _ hv | pickFree _ _ _ hv | changing _ _ hv => exact (nr (hv _ ho.symm)).elim
    | element | product => exact absurd trivial ne
    | pick hx => exact absurd (elemExpr_pick hx) ne
    | step step valid =>
      have read := fun {r} (mem : r ∈ _) => MayRead'.step step valid mem
      have actual := step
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
      | head | tail | found => exact absurd trivial ne
      | keys hx hl hvl hK hko =>
        rcases hx with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
        · exact absurd trivial ne
        · subst o
          exact index_key D p fixed actual valid List.mem_cons_self hl hvl hq ha
      | step rule hE hC hD =>
        cases rule with
        | boolean | number | text | self | binder | apply | unit | prim | range
        | lower | upper | member | and | or | find | findNone | any | anyNone | all | allNone
        | sum | sumNone | product | productNone | first | firstNone | firstEmpty
        | last | lastNone | lastEmpty | unique | uniqueNone | lookup => exact absurd trivial ne
        | «name» hd hm hM =>
          subst o
          exact pass (read (List.mem_singleton_self _)) trivial (valid _ (List.mem_singleton_self _) _ hM)
        | project hj hd hm hM =>
          subst o
          refine project (read (by simp)) ?_ (fam_member_top (valid _ (by simp) _ hj) hd hm)
            (valid _ (by simp) _ hM)
          rintro ⟨_,_,_,_,_,_,_,_,eq,_⟩
          cases eq
        | projectNone _ hn | mapNone _ hn | sortNone _ hn | filterNone _ hn | indexNone _ hn =>
          exact absurd ho.symm (hn _)
        | givenBound hb force =>
          cases force with
          | ready =>
            obtain ⟨_,_,eq⟩ := good_argument p.good hb
            cases eq
          | pending hM =>
            subst o
            exact pass (read (List.mem_singleton_self _)) ⟨_,_,hb,rfl⟩ (valid _ (List.mem_singleton_self _) _ hM)
        | givenSupplied hb hd hm req hs =>
          have zero := p.below.subset (a := Segment.position 0) (by obtain ⟨_,_,eq⟩ := D.root.shape; rw [eq]; simp)
          exact (D.noZero _ (Option.ne_none_iff_exists'.mpr ⟨_,req⟩) (List.mem_append_left _ zero)).elim
        | givenFallback hb req hM =>
          subst o
          have hr := read (List.mem_singleton_self _)
          exact ih _ (D.env.ranked.read p.good hr).2
            ⟨(D.env.ranked.read p.good hr).1,p.frame,p.path,p.below⟩
            (fun h => fixed (fam_fallback_top hb req h)) (valid _ (List.mem_singleton_self _) _ hM)
        | givenPresent => exact absurd ho.symm (raise_not_val _ _ _ _)
        | sizeOf _ _ _ _ hs =>
          subst o
          cases sizeOut_noList hs
        | choose hc =>
          subst o
          rcases chooses_out hc with ⟨s,ms,hM,hf,hx⟩ | hn
          · refine pass (read ms) ⟨hf,?_⟩ (valid _ ms _ hM)
            rcases hx with h | h
            · exact .inl h
            · exact .inr (by simpa [List.map_reverse] using h)
          · exact absurd rfl (hn _)
        | violate _ hv =>
          subst o
          obtain ⟨_,_,hf⟩ := strict_val_of hv
          exact absurd (Option.some.inj hf) (raise_not_val _ _ _ _)
        | list | map => cases ho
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
        | index hl hvl hK hio =>
          subst o
          exact index_key D p fixed actual valid List.mem_cons_self
            (valid _ List.mem_cons_self _ hl) hvl hq ha

end Lemma.Link.QueryTop
