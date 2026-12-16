module
public import Proofs.Query.RoomLedgerGiven
public import Proofs.Query.RoomLedgerWalkUniv
public import Proofs.Query.RoomLedgerWalkGlob
public import Proofs.Query.RoomLedgerClassWalk
public import Proofs.Query.RoomCountSupCount
public import Proofs.Query.RoomCountInst
public import Proofs.QueryOutcomeChainClosureRows

/-! The wildcard walks of shape-correct supplied amounts. A concrete factor can
match only one reached instance at each prefix in the widening world. -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Classical Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Room
  Lemma.Link.RoomLedger Lemma.Link.RoomCount

variable {w : World} {A : Annotations} {L : Limits} {U : Univ}

/-- At a supplied key the source definition is fixed by its site. A member of
a different definition with the same label cannot justify a matching shape. -/
def RequestedUnit (w : World) (R : Key) : Prop :=
  ∃ π f, UnitKeyReq w π f ∧
    MS w.ctx.evidence π.frame.instance.definition π.frame.instance.path ∧ f.1 = R

/-- The walk itself interns the root, keys and frames. Its caller also interns
the size frame of each matching final instance. No place ID is included here. -/
def FactorObject (w : World) (R : Key) (x : SObj) : Prop :=
  WalkObj w true R x ∨ ∃ I, WAt w true R I ∧ x = .frame I.sizeFrame

def UnitObjects (w : World) : Set SObj :=
  {x | ∃ R, RequestedUnit w R ∧ FactorObject w R x}

theorem requestedUnit_accepting (c : Ctx) (A : Annotations) (L : Limits) (R : Key) :
    ¬ RequestedUnit (c.accepting A L) R := by
  rintro ⟨π,f,req,-⟩
  obtain ⟨k,rv,hit,-⟩ := req.reqFactor
  cases hit

theorem unitObjects_accepting (c : Ctx) (A : Annotations) (L : Limits) :
    UnitObjects (c.accepting A L) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨R,named,-⟩
  exact requestedUnit_accepting c A L R named

theorem requestedUnit_walk (paid : ∀ x ∈ UnitObjects w, x ∈ U.obj) (R : Key) (h : RequestedUnit w R) :
    WalkObjects U w true R := by
  have obj {x} (hx : WalkObj w true R x) : x ∈ U.obj := paid x ⟨R,h,.inl hx⟩
  refine ⟨fun _ => .inl (obj .root), fun i I hi atI => ⟨?_,?_⟩⟩
  · intro n next t l e found
    exact ⟨.inl (obj (.appFrame hi atI next found)),.inl (obj (.appKey hi atI next found))⟩
  · intro l next t
    exact ⟨fun free => .inl (obj (.rowsKey hi atI next free)),
      fun D m hd hm hr => .inl (obj (.rowsFrame hi atI next hd hm hr))⟩

theorem requestedUnit_given (paid : ∀ x ∈ UnitObjects w, x ∈ U.obj) {π : Place}
    (reached : OutcomeReach.Reached w A π) :
    GivenObjects U w (RequestedUnit w) π := by
  intro f req
  obtain ⟨c,L,-,-,frame⟩ := OutcomeChain.reached_madeC reached
  have site := (OutcomeChain.regionL_inst (OutcomeChain.regionL_of_madeC frame).instance').1
  have named : RequestedUnit w f.1 := ⟨π,f,req,site,rfl⟩
  exact ⟨named,fun κ I xs hk hi => paid _ ⟨_,named,.inr ⟨I,⟨κ,xs,hk,hi⟩,rfl⟩⟩⟩

/-- At the first disagreement, a positive row would require the same list
that the position-zero root proves unsettled. A supplied row count has no
named factor and its key cannot match a different open key. -/
theorem unit_row_conflict (E : Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    {p a b : Key} {j : Nat} (rp : RowPos (p ++ .position 0 :: a))
    (roots : RootsOK w (p ++ .position 0 :: a))
    (positive : PathOK w A w.ctx.req (p ++ .position (j+1) :: b)) : False := by
  obtain ⟨q,l,rfl⟩ := rp p 0 a rfl
  obtain ⟨n,hit,-⟩ := positive.req q l j ⟨b,by simp⟩
  let R := q ++ [Segment.label l,.position 0]
  have eq : q ++ [Segment.label l] ++ .position 0 :: a = R ++ a := by simp [R]
  rw [eq] at roots
  obtain ⟨dd,root⟩ := roots R.length ((rootAt_append le_rfl).mpr (OutcomeChain.rootAt_self q l))
  rw [List.take_left] at root
  obtain ⟨Φ,l',D,m,eqKey,-,-,-,-,unsettled⟩ := root
  have same : q ++ [Segment.label l] = Φ.keyOf l' :=
    (List.append_inj' (show q ++ [Segment.label l] ++ [.position 0] = Φ.keyOf l' ++ [.position 0]
      by simpa [R] using eqKey) rfl).1
  rw [same] at hit
  rcases unsettled with ⟨k,hm,op⟩ | ⟨v,f,found,-,named,-⟩
  · have nz := req_noZero E.hyp.setup _ (by rw [hit]; simp)
    have no := absent k op
    rw [Key.eq_of_matches nz hm,hit] at no
    contradiction
  · rw [hit] at found
    cases found
    cases named

theorem unit_path_unique (E : Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    {a b q : Key} (ha : Key.Matches a q) (hb : Key.Matches b q)
    {p : Key} (ra : RowPos (p ++ a)) (rb : RowPos (p ++ b))
    (oa : RootsOK w (p ++ a)) (ob : RootsOK w (p ++ b))
    (pa : PathOK w A w.ctx.req (p ++ a)) (pb : PathOK w A w.ctx.req (p ++ b)) : a = b := by
  induction ha generalizing p b with
  | nil => cases hb; rfl
  | @cons s t a q hs rest ih =>
    cases hb with
    | @cons u _ b _ hu tail =>
      have same : s = u := by
        cases t with
        | application n => exact (seg_matches_app.mp hs).trans (seg_matches_app.mp hu).symm
        | label l => exact (seg_matches_label.mp hs).trans (seg_matches_label.mp hu).symm
        | position j =>
          rcases seg_matches_pos.mp hs with ⟨rfl,hj⟩ | ⟨rfl,hj⟩ <;>
            rcases seg_matches_pos.mp hu with ⟨rfl,hk⟩ | ⟨rfl,hk⟩
          · rfl
          · cases j with
            | zero => contradiction
            | succ j => exact (unit_row_conflict E absent rb ob pa).elim
          · cases j with
            | zero => omega
            | succ j => exact (unit_row_conflict E absent ra oa pb).elim
          · rfl
      subst u
      rw [← List.singleton_append, ← List.append_assoc] at ra rb oa ob pa pb
      exact congrArg (s :: ·) (ih tail ra rb oa ob pa pb)

theorem unit_instance_unique (E : Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    {R q : Key} {d : Nat} (site : w.ctx.evidence.site R = some d) (pre : q <+: R)
    {I J : Instance} (hi : WAt w true q I) (hj : WAt w true q J) : I = J := by
  obtain ⟨k,rs,hk,atI⟩ := hi
  obtain ⟨m,ss,hm,atJ⟩ := hj
  have si := toUnit_keys (w := w) site k ⟨q,pre,hk⟩ (aInst_boundary atI)
  have sj := toUnit_keys (w := w) site m ⟨q,pre,hm⟩ (aInst_boundary atJ)
  have facts {x i xs} (h : AInstanceAt w x i xs) (s : Sited w x) :
      RootsOK w x ∧ PathOK w A w.ctx.req x := by
    rw [← aInst_path h]
    exact ⟨(region_inst (aInst_region E h s).1).2.1,
      (aInst_hold E (worldCheck_kc E (fun _ _ h => h)) h s).1.holds.2.2⟩
  have eq := unit_path_unique E absent (p := []) (q := q) (a := k) (b := m) hk hm
    (aInst_rowPos atI) (aInst_rowPos atJ) (facts atI si).1 (facts atJ sj).1
    (facts atI si).2 (facts atJ sj).2
  subst m
  exact aInst_unique E _ le_rfl atI atJ si

/-- A position is consumed with its preceding label. At the end of the
path only the size frame is needed. -/
noncomputable def unitStepObjects (w : World) (R : Key) (p : Nat × Instance) : Finset SObj :=
  match R[p.1]? with
  | some (.application n) => insert (.key (p.2.path ++ [.application n])) (appFrames w p.2 n)
  | some (.label l) => {.frame (p.2.frame l), .key (p.2.path ++ [.label l])}
  | some (.position _) => ∅
  | none => {.frame p.2.sizeFrame}

theorem unitStepObjects_card (w : World) (R : Key) (p : Nat × Instance) :
    (unitStepObjects w R p).card ≤ 2 := by
  unfold unitStepObjects
  split
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (appFrames_card ..) 1)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp
  · simp

/-- Count by reached indices, including a possible terminal index. A unit
path longer than the row limit still pays for every prefix that can be read. -/
theorem factor_object_count (E : Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    (f : Key × Nat × Nat × Int) :
    ∃ S : Finset SObj, (GoodFactor w f → ∀ x, FactorObject w f.1 x → x ∈ S) ∧
      S.card ≤ 2 * (Kd w.ctx.prog (rhoU w.ctx.prog A L.rows) + 1) + 1 := by
  by_cases good : GoodFactor w f
  swap
  · exact ⟨∅,fun h => absurd h good,by simp⟩
  obtain ⟨dd,D,e,site,hD,he⟩ := good
  let B := Kd w.ctx.prog (rhoU w.ctx.prog A L.rows)
  let reached := fun (i : Nat) (p : Nat × Instance) =>
    p.1 = i ∧ i ≤ f.1.length ∧ WAt w true (f.1.take i) p.2
  obtain ⟨S,mem,card⟩ := card_functional (Finset.range (B+1)) reached (by
    rintro i ⟨j,I⟩ ⟨k,J⟩ ⟨eq,-,atI⟩ ⟨eq',-,atJ⟩
    exact Prod.ext (eq.trans eq'.symm)
      (unit_instance_unique E absent site (List.take_prefix i _) atI atJ))
  have step {i I} (le : i ≤ f.1.length) (atI : WAt w true (f.1.take i) I) :
      (i,I) ∈ S := by
    refine mem _ ⟨i,Finset.mem_range.mpr ?_,rfl,le,atI⟩
    obtain ⟨k,rs,hk,hi⟩ := atI
    have si := toUnit_keys (w := w) site k ⟨_,List.take_prefix i _,hk⟩ (aInst_boundary hi)
    have len := (factor_prefix E E.hyp.setup.intake.2.1 E.hyp.rows.le (f := f) ⟨dd,D,e,site,hD,he⟩ hi si
      (List.take_prefix i _) hk).2.1
    rw [wmatch_length hk,List.length_take,min_eq_left le] at len
    exact Nat.lt_succ_of_le len
  refine ⟨insert (.inst (.mk w.ctx.prog.root [] [])) (S.biUnion (unitStepObjects w f.1)),?_,?_⟩
  · intro safe x hx
    rcases hx with walk | ⟨I,atI,rfl⟩
    · cases walk with
      | root => exact Finset.mem_insert_self _ _
      | appFrame hi atI next found | appKey hi atI next found =>
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨_,step hi.le atI,by simp [unitStepObjects,next,appFrames,found]⟩
      | rowsKey hi atI next | rowsFrame hi atI next =>
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨_,step hi.le atI,by simp [unitStepObjects,next]⟩
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨_,step (i := f.1.length) (I := I) le_rfl (by simpa using atI),
        by simp [unitStepObjects]⟩
  · apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ p ∈ S, (unitStepObjects w f.1 p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum fun p _ => unitStepObjects_card ..
      _ ≤ 2 * (B + 1) := by
        rw [Finset.sum_const,smul_eq_mul]
        rw [Finset.card_range] at card
        omega

/-- A proof of this charge fixes the set extensionally. -/
def UnitBudget (w : World) (A : Annotations) (N : Nat) (cells : Nat := reqCap) : Prop :=
  ∃ S : Finset SObj, (∀ x, x ∈ S ↔ x ∈ UnitObjects w) ∧ S.card ≤ Hureq w.ctx.prog A N (cells / 24)

/-- The extra objects are exactly those of actual matching factors. The
cardinality argument can use a larger index set of all request names, even
when some shapes mismatch or the same factor occurs in several values. -/
theorem unit_object_bound (E : Env w A L) (absent : ∀ k, w.Open k → w.ctx.req k = none)
    {cells : Nat} (rep : w.ctx.RequestCostWithin cells) :
    UnitBudget w A L.rows cells := by
  by_cases used : AmountGiven w.ctx.prog
  swap
  · refine ⟨∅,fun x => ⟨fun h => (Finset.notMem_empty x h).elim,?_⟩,by simp⟩
    rintro ⟨R,⟨π,f,req,-⟩,-⟩
    exact (used req.amountGiven).elim
  obtain ⟨F,mem,card⟩ := reqFactors_le rep
  choose S cover cost using factor_object_count E absent
  let all := F.biUnion S
  refine ⟨all.filter (· ∈ UnitObjects w), fun x => ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩,?_⟩
  · obtain ⟨R,⟨π,f,req,-,rfl⟩,hx⟩ := h
    exact Finset.mem_biUnion.mpr ⟨f,mem f req.reqFactor,cover f req.good x hx⟩
  · apply (Finset.card_filter_le ..).trans
    rw [Hureq,ite_eq_left used]
    let r := rhoU w.ctx.prog A L.rows
    let B := Kd w.ctx.prog r
    calc
      all.card ≤ ∑ f ∈ F, (S f).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ F, (2 * (B+1) + 1) := Finset.sum_le_sum fun f _ => cost f
      _ = F.card * (2 * (B+1) + 1) := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ cells / 24 * ((r+1) * (B+4) + 4 * (B+1)) := Nat.mul_le_mul card (by omega)

theorem unitBudget_query {c : Ctx} (setup : Setup c A L) (rep : c.RequestRepresentable) :
    UnitBudget (c.widening A L) A L.rows :=
  unit_object_bound (env_widening setup) (fun _ op => op.1) rep.2.2.2.2.2.1

theorem unitBudget_must (c : Ctx) (A : Annotations) (L : Limits) :
    UnitBudget (c.accepting A L) A L.rows :=
  ⟨∅,by simp [unitObjects_accepting],by simp⟩

end Lemma.Link.QueryWorld
