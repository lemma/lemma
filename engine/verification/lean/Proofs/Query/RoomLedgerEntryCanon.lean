module
public import Proofs.Query.RoomCountRenRegion
public import Proofs.Query.RoomLedgerOrdinary
public import Proofs.Query.RoomLedgerWalkGlobKids
public import Proofs.Query.RoomLedgerClassWalk

/-! Canonicalization at an entry. Root walks spend the object budget before
insertion. A swap and its inverse use the representative after insertion. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Room
  Lemma.Link.RoomLedger Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.QueryClose
  Lemma.Link.QueryCanon Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}
  {Ask : List Key → Place → Prop} {U : Univ} {T : List Key} {R : Key} {entry : Place}

/-- The exact walk visits only instances above the next root. Every shorter
root is already first in the pre-insertion table. -/
theorem classWalk_objects (E : Env w A L) (rows : ReqRowsIn r L.rows)
    {M atOf ks pb} (u : UnivRun U w A M atOf ks (walkXr w A r L.rows) (walkCI w) pb)
    (mem : R ∈ U.reached T) : WalkObjects (walkUnivAt U T) w false R := by
  rw [u.reached] at mem
  obtain ⟨site,_,q,l,eq,_,roots⟩ := (mem_walkXr E rows).mp mem
  refine ⟨fun _ => .inr (root_mem_walk_robj E u T), fun i I hi atI => ?_⟩
  obtain ⟨k,rs,hk,reached⟩ := atI
  change k = R.take i at hk
  subst k
  have path := ainst_path reached
  have ci : I ∈ walkCI w T := by
    rw [mem_walkCI E, WalkInst, path]
    refine ⟨⟨⟨_,reached⟩,sited_prefix (b := R.drop i) (by rwa [List.take_append_drop])
      (aInst_boundary reached)⟩,fun m root => ?_⟩
    obtain ⟨full,le,take⟩ := rootAt_take hi.le root
    rw [take,eq]
    rw [eq] at full hi
    rcases rootAt_row full with ⟨leq,rq⟩ | ⟨_,last⟩
    · rw [List.take_append_of_le_length leq]
      exact (roots m rq).2.2
    · simp at hi
      omega
  have obj {o} (memObj : o ∈ instObjs w A I) : o ∈ U.robj T :=
    u.glob T (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨I,ci,memObj⟩))
  constructor
  · intro n next t label e found
    obtain ⟨frame,key⟩ := instObjs_app E (J := I) found
    exact ⟨.inr (obj frame),.inr (obj key)⟩
  · intro a next t
    constructor
    · intro unbound
      have pre : I.path ++ [.label a] <+: R := by
        rw [path]
        simpa [List.take_add_one,next] using List.take_prefix (i+1) R
      exact .inr (u.root mem ((rootObjs_cover R).1 _ pre))
    · intro D m hd hm hr
      exact .inr (obj (instObjs_row hd hm))

/-! Both modes use the same path and frame invariants. -/

/-- The checks at an ordinary ask also hold after a chain of must needs. -/
theorem asked_checks (E : Env w A L) {C : FrameHold.Check} (K : Keeps w A C) (pos : ReqPos r)
    (req : ∀ k v, w.ctx.req k = some v → r k = some v)
    (met : GoodMet w T) (paths : ∀ k ∈ T, PathOK w A r k)
    (good : GoodP w A entry) (path : FramesSitedProof.HoldF (KC w A r) entry.frame)
    (keys : FrameHold.HoldF C entry.frame) {p : Place} (ask : AskedM w T entry p) :
    FramesSitedProof.HoldF (KC w A r) p.frame ∧ GoodP w A p ∧ FrameHold.HoldF C p.frame := by
  obtain ⟨start,needs,asked⟩ := ask
  have ch := firstMet_choice E (goodMet_roots met)
  have chain := @askedMust_chain w A L T E met entry good (kc_region path)
  have needsGood := fun σ need => (mustChain_region E met ch good (kc_region path)
    (chain (σ := σ) need)).1
  have startPath := askedMust_kc E pos req met ch paths needsGood path needs
  obtain ⟨sg,sk⟩ := rtc_hold (fun hg hf h => mustStep_hold E K ch hg hf h) good keys (chain needs)
  have raw := @asked_demRaw w A L T E met start sg (kc_region startPath)
  refine ⟨asked_kc E pos req met ch paths (fun _ h => demRaw_good E ch sg (raw h)) startPath asked, ?_⟩
  refine rtc_hold ?_ sg sk (raw asked)
  intro x y hg hf step
  refine ⟨(step_props E ch hg step).1, ?_⟩
  rcases step with ⟨π,hc,dem⟩ | ⟨R,meet,walk⟩ | ⟨π,τ,hc,op,hc'⟩
  · exact OutcomeChain.ReachHold.demands_holdF E K.world ((canon_props E ch hc).1.mpr hg)
      (RoomCount.canon_hold K ch hc hf) dem
  · exact OutcomeChain.ReachHold.walk_holdF E K.world (toRoot_keys (meets_props E ch meet).1) walk
  · exact RoomCount.canon_hold K ch hc' (FrameHold.hold_mayRead K.world E.ranked
      (openRead_mayRead op) ((canon_props E ch hc).1.mpr hg) (RoomCount.canon_hold K ch hc hf))

/-- The frame at the actual turn, before the next swap. -/
theorem loop_keys (E : Env w A L) {C : FrameHold.Check} (K : Keeps w A C) (met : GoodMet w T) (ch : ClassChoice w (firstMet w T))
    (pos : ReqPos r) (paths : ∀ k ∈ T, PathOK w A r k) {p π s n}
    (loop : Loop w T s p n π) (good : GoodP w A p) (keys : FrameHold.HoldF C p.frame)
    (path : FramesSitedProof.HoldF (KC w A r) p.frame) :
    GoodP w A π ∧ FrameHold.HoldF C π.frame := by
  induction loop with
  | refl => exact ⟨good,keys⟩
  | @step s n s' p π first site inside below tail ih =>
    have root := (region_inst (kc_region path).instance').2.1 n first.1
    exact ih ((next_props E ch (List.take_prefix n _) (fun _ => root) below).1.mpr good)
      (next_hold K ch (fun _ => root) below keys)
      (loop_kc E pos met ch paths (.step first site inside below .refl) path)

/-- A nonidentity turn under the representative selected by this table. -/
def TurnAt (w : World) (Ask : List Key → Place → Prop) (T : List Key) (R : Key)
    (π : Place) : Prop :=
  InT w T R ∧ firstMet w T R ≠ R ∧ ∃ raw s n, Ask T raw ∧ Loop w T 0 raw s π ∧
    FirstRoot (Place.path π) s n ∧ R = (Place.path π).take n

def TurnRecord (w : World) (Ask : List Key → Place → Prop) (T : List Key) (R : Key)
    (a : ARec) : Prop :=
  ∃ π, TurnAt w Ask T R π ∧
    ARec.Rep w (rP (swapK R (firstMet w T R)) π) a ∧
    InverseSource w (rP (swapK R (firstMet w T R)) π) a

/-- Subobjects of the frame on the forward pass and of the finished record image on
the reverse pass. Only actual nonidentity turns can contribute. -/
def TurnObject (w : World) (Ask : List Key → Place → Prop) (T : List Key) (R : Key)
    (o : SObj) : Prop :=
  (∃ π, TurnAt w Ask T R π ∧ SubStar (.frame π.frame) o) ∨
    ∃ a, TurnRecord w Ask T R a ∧ ∃ x ∈ recObjs a, SubStar x o

/-- The inequality proved for both entry modes in RoomLedgerRegionCount.
No choice of memo universe or cover is required. -/
def SwapRegionBound (w : World) [ReadPolicy w.ctx.prog] (A : Annotations) (r : Key → Option ReqVal) (N : Nat)
    (Ask : List Key → Place → Prop) : Prop :=
  ∀ T, Demand.Run w Ask T → ∀ R ∈ walkXr w A r N T,
    ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      ∀ xs : Finset SObj, (∀ o ∈ xs, TurnObject w Ask T R o) →
        xs.card ≤ 3 * regC w.ctx.prog A N dd

/-- A finite sample uses only finitely many actual frame and record witnesses.
In particular the inverse side need not enumerate representations of a record. -/
theorem turn_sample (xs : Finset SObj) (sample : ∀ o ∈ xs, TurnObject w Ask T R o) :
    ∃ fs : Finset Place, ∃ rs : Finset ARec, (∀ π ∈ fs, TurnAt w Ask T R π) ∧
      (∀ a ∈ rs, TurnRecord w Ask T R a) ∧
      ∀ o ∈ xs, (∃ π ∈ fs, SubStar (.frame π.frame) o) ∨
        ∃ a ∈ rs, ∃ x ∈ recObjs a, SubStar x o := by
  induction xs using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp,by simp⟩
  | @insert o xs fresh ih =>
    obtain ⟨fs,rs,frames,records,cover⟩ := ih (fun x hx => sample x (Finset.mem_insert_of_mem hx))
    rcases sample o (Finset.mem_insert_self _ _) with ⟨π,turn,sub⟩ | ⟨a,rep,sub⟩
    · refine ⟨insert π fs,rs,(Finset.forall_mem_insert _ _ _).mpr ⟨turn,frames⟩,records,
        (Finset.forall_mem_insert _ _ _).mpr ⟨.inl ⟨π,Finset.mem_insert_self _ _,sub⟩,?_⟩⟩
      intro x hx
      rcases cover x hx with ⟨p,h,s⟩ | h
      · exact .inl ⟨p,Finset.mem_insert_of_mem h,s⟩
      · exact .inr h
    · refine ⟨fs,insert a rs,frames,(Finset.forall_mem_insert _ _ _).mpr ⟨rep,records⟩,
        (Finset.forall_mem_insert _ _ _).mpr ⟨.inr ⟨a,Finset.mem_insert_self _ _,sub⟩,?_⟩⟩
      intro x hx
      rcases cover x hx with h | ⟨b,h,s⟩
      · exact .inl h
      · exact .inr ⟨b,Finset.mem_insert_of_mem h,s⟩

/-- The two existing region counts suffice, applied separately at this table. -/
theorem SwapRegionBound.of_regions {N : Nat}
    (regions : ∀ t, Demand.Run w Ask t → ∀ R ∈ walkXr w A r N t,
      ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
        (∀ fs : Finset Place, (∀ π ∈ fs, TurnAt w Ask t R π) →
          RegionCount w.ctx.prog A N dd (subClo (fs.image fun π => SObj.frame π.frame))) ∧
        (∀ rs : Finset ARec, (∀ a ∈ rs, TurnRecord w Ask t R a) →
          RegionCount w.ctx.prog A N dd (subClo (rs.biUnion fun a => (recObjs a).toFinset)))) :
    SwapRegionBound w A r N Ask := by
  intro t run R mem dd site xs sample
  obtain ⟨fs,rs,hf,hr,cover⟩ := turn_sample xs sample
  obtain ⟨frames,records⟩ := regions t run R mem dd site
  refine (Finset.card_le_card ?_).trans (renOb_card_le (Fr := fun _ => fs) (Rs := fun _ => rs)
    (R := R) (card_le_regC (frames fs hf)) (card_le_regC (records rs hr)))
  intro o ho
  rcases cover o ho with ⟨π,h,sub⟩ | ⟨a,h,x,hx,sub⟩
  · exact Finset.mem_union_left _ (mem_subClo.mpr ⟨_,Finset.mem_image.mpr ⟨π,h,rfl⟩,sub⟩)
  · exact Finset.mem_union_right _ (mem_subClo.mpr
      ⟨x,Finset.mem_biUnion.mpr ⟨a,h,List.mem_toFinset.mpr hx⟩,sub⟩)

theorem turnObjects_finite [ReadPolicy w.ctx.prog] (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (bound : SwapRegionBound w A r L.rows Ask) (run : Demand.Run w Ask T)
    (mem : R ∈ walkXr w A r L.rows T) : {o | TurnObject w Ask T R o}.Finite := by
  obtain ⟨dd,site⟩ := sited_iff.mp ((walkXr_way E rows L.rows T).2.1 R mem)
  by_contra inf
  obtain ⟨s,sub,sz⟩ := Set.Infinite.exists_subset_card_eq inf (3 * regC w.ctx.prog A L.rows dd + 1)
  have := bound T run R mem dd site s (fun _ h => sub h)
  omega

def TurnMemo (w : World) (A : Annotations) (r : Key → Option ReqVal) (N : Nat)
    (Ask : List Key → Place → Prop) (T : List Key) (x : Sym2 Key × SObj) : Prop :=
  ∃ R ∈ walkXr w A r N T, TurnObject w Ask T R x.2 ∧ x.1 = s(R, firstMet w T R)

theorem turnMemo_mono (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (mono : ∀ {t u p}, t <+: u → Ask t p → Ask u p) {T' x} (pre : T <+: T')
    (h : TurnMemo w A r L.rows Ask T x) : TurnMemo w A r L.rows Ask T' x := by
  obtain ⟨R,mem,obj,pair⟩ := h
  have move {π} (turn : TurnAt w Ask T R π) :
      TurnAt w Ask T' R π ∧ firstMet w T' R = firstMet w T R := by
    obtain ⟨inside,diff,p,s,n,ask,loop,first,eq⟩ := turn
    have same := firstMet_pre pre inside
    exact ⟨⟨inT_pre pre inside,by rwa [same],p,s,n,mono pre ask,loop_prefix pre loop,first,eq⟩,same⟩
  refine ⟨R,walkXr_mono E rows _ _ _ pre mem,?_⟩
  rcases obj with ⟨π,turn,sub⟩ | ⟨a,⟨π,turn,rep⟩,sub⟩
  · obtain ⟨new,same⟩ := move turn
    exact ⟨.inl ⟨π,new,sub⟩,by rwa [same]⟩
  · obtain ⟨new,same⟩ := move turn
    exact ⟨.inr ⟨a,⟨π,new,by rwa [same]⟩,sub⟩,by rwa [same]⟩

theorem turnMemo_charge [ReadPolicy w.ctx.prog] (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask) (t : List Key) (run : Demand.Run w Ask t) :
    ∃ s : Finset (Sym2 Key × SObj), (∀ x, TurnMemo w A r L.rows Ask t x → x ∈ s) ∧
      s.card ≤ Hren w.ctx.prog A L.rows := by
  let ob := fun R => if h : R ∈ walkXr w A r L.rows t then
    (turnObjects_finite E rows bound run h).toFinset else ∅
  obtain ⟨way,sites,_⟩ := walkXr_way E rows L.rows t
  refine ⟨memoU (walkXr w A r L.rows t) (firstMet w t) ob,?_,
    memoU_card_le_Hren E (firstMet_choice E (goodMet_roots (met t run))) rows way sites ob ?_⟩
  · rintro ⟨pair,o⟩ ⟨R,mem,obj,eq⟩
    change pair = _ at eq
    subst pair
    apply mem_memoU mem
    simpa only [ob,dite_eq_left mem,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using obj
  · intro R mem dd site
    apply bound t run R mem dd site
    intro o ho
    simpa only [ob,dite_eq_left mem,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using ho

/-- A key is charged once justified and stable at all compatible extensions.
The same prefix argument pays both physical IDs and renamer entries. -/
def MemoHistory (w : World) (A : Annotations) (r : Key → Option ReqVal) (N : Nat)
    (Ask : List Key → Place → Prop) (T : List Key) : Set (Sym2 Key × SObj) :=
  {x | ∃ t, t <+: T ∧ Demand.Run w Ask t ∧
    ∀ u, t <+: u → Demand.Run w Ask u → TurnMemo w A r N Ask u x}

theorem memoHistory_finite (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask) (t : List Key) :
    (MemoHistory w A r L.rows Ask t).Finite := by
  obtain ⟨s,sub,_⟩ := prefix_charge (turnMemo_charge E rows met bound) t
  exact s.finite_toSet.subset (fun _ hx => sub _ hx)

noncomputable def reserveMemo (U : Univ) (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask) : Univ :=
  { U with
    memoAt := fun t => (memoHistory_finite E rows met bound t).toFinset
    memoMono := by
      intro t u pre x mem
      obtain ⟨a,prior,run,pay⟩ := (Set.Finite.mem_toFinset _).mp mem
      exact (Set.Finite.mem_toFinset _).mpr ⟨a,prior.trans pre,run,pay⟩ }

/-- The selected memo depends on the run history alone. A finer estimate
can therefore charge its entries without changing the universe. -/
theorem reserveMemo_card_for [policy : ReadPolicy w.ctx.prog] (U : Univ)
    (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : @SwapRegionBound w (.prepared w.ctx.prog) A r L.rows Ask)
    (charge : SwapRegionBound w A r L.rows Ask) (t : List Key) :
    ((reserveMemo U E rows met bound).memoAt t).card ≤ Hren w.ctx.prog A L.rows := by
  obtain ⟨s,sub,cap⟩ := prefix_charge (turnMemo_charge E rows met charge) t
  exact (Finset.card_le_card (fun x mem => sub x ((Set.Finite.mem_toFinset _).mp mem))).trans cap

theorem reserveMemo_card (U : Univ) (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask) (t : List Key) :
    ((reserveMemo U E rows met bound).memoAt t).card ≤ Hren w.ctx.prog A L.rows :=
  reserveMemo_card_for U E rows met bound bound t

theorem reserveMemo_paid (U : Univ) (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask)
    (mono : ∀ {t u p}, t <+: u → Ask t p → Ask u p) {x}
    (run : Demand.Run w Ask T) (obj : TurnMemo w A r L.rows Ask T x) :
    x ∈ (reserveMemo U E rows met bound).memoAt T :=
  (Set.Finite.mem_toFinset _).mpr ⟨T,List.prefix_refl _,run,fun _ pre _ => turnMemo_mono (Ask := Ask) E rows mono pre obj⟩

/-- At a run the reserved keys are exactly its own turns. -/
theorem reserveMemo_iff (U : Univ) (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask)
    (mono : ∀ {t u p}, t <+: u → Ask t p → Ask u p) {x}
    (run : Demand.Run w Ask T) :
    x ∈ (reserveMemo U E rows met bound).memoAt T ↔ TurnMemo w A r L.rows Ask T x := by
  refine ⟨fun mem => ?_,reserveMemo_paid U E rows met bound mono run⟩
  obtain ⟨t,pre,_,paid⟩ := (Set.Finite.mem_toFinset _).mp mem
  exact paid T pre run

/-- Neither orientation of a swap belonging only to another history can
consume a memo key here. This also applies to the saved inverse. -/
theorem reserveMemo_excludes (U : Univ) (E : Env w A L) (rows : ReqRowsIn r L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask)
    (mono : ∀ {t u p}, t <+: u → Ask t p → Ask u p)
    (run : Demand.Run w Ask T) {S : Key} (left : firstMet w T R ≠ S)
    (right : firstMet w T S ≠ R) (o : SObj) :
    (s(R,S),o) ∉ (reserveMemo U E rows met bound).memoAt T := by
  rw [reserveMemo_iff U E rows met bound mono run]
  rintro ⟨k,_,_,eq⟩
  change s(R,S) = s(k,firstMet w T k) at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,h⟩ | ⟨h,rfl⟩
  · exact left h.symm
  · exact right h.symm

/-- The state before insertion pays the entire walk. The table after it
pays the selected swap even when the representative was met long ago. -/
theorem entry_askCover {nodes wid M atOf ks pb}
    (E : Env w A L) (pos : ReqPos r) (rows : ReqRowsIn r L.rows)
    (req : ∀ k v, w.ctx.req k = some v → r k = some v)
    (good : GoodP w A entry) (path : FramesSitedProof.HoldF (KC w A r) entry.frame)
    (keys : FrameHold.HoldF (KB w A) entry.frame)
    (start : ∀ {t p}, Ask t p → AskedM w t entry p)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (model : ∀ p, CanonModel w wid (fun t => Demand.Run w Ask t ∧ Ask t p) p)
    (u : UnivRun U w A M atOf ks (walkXr w A r L.rows) (walkCI w) pb)
    (length : ∀ t, Demand.Run w Ask t → t.length ≤ Sw w.ctx.prog A L.rows)
    (objects : ∀ t, Demand.Run w Ask t → (U.robj t).card ≤ objectRoom w.ctx.prog A L.rows)
    (reached : ∀ t, Demand.Run w Ask t → (U.reached t).card ≤ U.rmax)
    (paid : ∀ {t x}, Demand.Run w Ask t → TurnMemo w A r L.rows Ask t x → x ∈ U.memoAt t) :
    AskCover nodes w.ctx.prog A L.rows U w wid (Sited w) (Demand.Run w Ask) Ask := by
  have checks := fun t (run : Demand.Run w Ask t) (paths : ∀ k ∈ t, PathOK w A r k)
    p (ask : Ask t p) => asked_checks E (keeps_kb E) pos req (met t run) paths good path keys (start ask)
  have paths := fun t (run : Demand.Run w Ask t) => run_paths E pos req met
    (fun t rt ps p a => ⟨(checks t rt ps p a).1,(checks t rt ps p a).2.1⟩) run
  refine ⟨fun t p run ask => ⟨_,model p,⟨?_,fun u h => length u h.1,fun u h => objects u h.1⟩,
    ⟨run,ask⟩,fun _ h => h.1⟩⟩
  rintro T π s n ⟨rt,ap⟩ loop first
  let R := (Place.path π).take n
  let post := ins w T R
  have gm := met T rt
  have ch := firstMet_choice E (goodMet_roots gm)
  have tablePaths := fun k hk => (paths T rt k hk).1
  obtain ⟨kc,gp,kp⟩ := checks T rt tablePaths p ap
  obtain ⟨_,⟨root,ok,_⟩,fixed,meet⟩ := state_good E gm ch loop (kc_region kc) first
  have rp : PathOK w A r R :=
    (kc_inst (loop_kc E pos gm ch tablePaths loop kc)).2.2.prefix (List.take_prefix n _)
  have count : Key.rows R ≤ w.rowLimit := (meets_props E ch meet).2.2.trans (goodP_rows gp)
  have mem := root_mem_walkXr E rows root ok fixed rp count
  obtain ⟨facts,postRun,postAsk⟩ := (model p).1 T π s n ⟨rt,ap⟩ loop first
  obtain ⟨orig,zero,inst⟩ := rootObjs_cover (w := w) R
  refine ⟨⟨sited_iff.mpr facts.1,fun k h => u.root mem (orig k h),
    fun k h => u.root mem (zero k h),fun d h => u.root mem (inst d h),
    by rw [u.reached]; exact mem,reached post postRun⟩,fun different => ?_⟩
  obtain ⟨⟨dd,same⟩,_⟩ := facts.2.2.2 different
  obtain ⟨left,right⟩ := swap_len E same (count.trans (le_of_eq E.hyp.rows))
  obtain ⟨gπ,kπ⟩ := loop_keys E (keeps_kb E) gm ch pos tablePaths loop gp kp kc
  have ch' := firstMet_choice E (goodMet_roots (met post postRun))
  have g' := (next_props E ch' (List.take_prefix n (Place.path π)) (fun _ => root)
    (fun _ => facts.2.2.1)).1.mpr gπ
  rw [next_swap different] at g'
  have k' := (keeps_kb E).swap same kπ facts.2.2.1
  have turn : TurnAt w Ask post R π :=
    ⟨inT_ins_self T R,different,p,s,n,postAsk,loop_ins loop,first,rfl⟩
  have payment (o : SObj) (h : SubStar (.frame π.frame) o ∨
      ∃ a, ARec.Rep w (rP (swapK R (firstMet w post R)) π) a ∧
        InverseSource w (rP (swapK R (firstMet w post R)) π) a ∧ ∃ x ∈ recObjs a, SubStar x o) :
      (s(R,firstMet w post R),o) ∈ U.memoAt post := by
    refine paid postRun ⟨R,walkXr_mono E rows _ _ _ (ins_prefix w T R) mem,?_,rfl⟩
    rcases h with sub | ⟨a,rep,src,sub⟩
    · exact .inl ⟨π,turn,sub⟩
    · exact .inr ⟨a,⟨π,turn,rep,src⟩,sub⟩
  refine ⟨left,right,objCover_of_sub (by trivial) (fun o h => payment o (.inl h))
    (fun _ => sub_key_kq E (sHold_frame kπ)),fun a ha src => recCover_of_sub ?_ ?_⟩
  · exact fun x hx o sub => payment o (.inr ⟨a,ha,src,x,hx,sub⟩)
  · exact fun x hx _ => sub_key_kq E (sHold_recObjs (worldCheck_kb E) E.ranked g' k' ha x hx)

end Lemma.Link.QueryTop
