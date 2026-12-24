module
public import Proofs.Machine.FindKnown
public import Proofs.Machine.Know
public import Proofs.Steps.GivenShapeTop
public import Proofs.Steps.GivenPathRead
public import Proofs.Steps.ListsCIter
public import Proofs.Steps.StepKeyedElement
public import Proofs.Steps.GivenCtxRanks
public import Proofs.CommonRust

/-! `NamedPaths::known_value`: what the machine knows of the paths that the supplied value of a
`given` names, with the instances on them found when the value has the shape of the member; or the
place that is needed to find one, which every rule of the `given` reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode
  Lemma.Link.PathsSpec

/-! ## The amounts of a value -/

theorem amountPaths_sub {y : ReqVal} {k : Key} (h : k ∈ amountPaths y) :
    ∃ n fs f, y = .amount n fs ∧ f ∈ fs ∧ f.1 = k := by
  cases y with
  | amount n fs =>
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact ⟨n, fs, f, rfl, hf, rfl⟩
  | _ => simp [amountPaths] at h

theorem itemPaths_sub {x : ReqVal} {k : Key} (h : k ∈ itemPaths x) :
    ∃ y n fs f, ReqVal.Sub y x ∧ y = .amount n fs ∧ f ∈ fs ∧ f.1 = k := by
  have one : ∀ v : ReqVal, k ∈ amountPaths v → ∃ y n fs f, ReqVal.Sub y v ∧ y = .amount n fs ∧
      f ∈ fs ∧ f.1 = k := by
    intro v hv
    obtain ⟨n, fs, f, rfl, hf, hk⟩ := amountPaths_sub hv
    exact ⟨_, n, fs, f, .refl, rfl, hf, hk⟩
  cases x with
  | range a b =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨n, fs, f, rfl, hf, hk⟩ := amountPaths_sub h
      exact ⟨_, n, fs, f, .single (by simp [ReqVal.parts]), rfl, hf, hk⟩
    · obtain ⟨n, fs, f, rfl, hf, hk⟩ := amountPaths_sub h
      exact ⟨_, n, fs, f, .single (by simp [ReqVal.parts]), rfl, hf, hk⟩
  | bool b => exact one _ h
  | num q => exact one _ h
  | text s => exact one _ h
  | amount n fs => exact one _ h
  | ratio n u => exact one _ h
  | list items => exact one _ h
  | rows n => exact one _ h

/-- A path that reading a value reads is the path of a unit of an amount of the value. -/
theorem pathsRead_sub {rv : ReqVal} {k : Key} (h : k ∈ rv.pathsRead) :
    ∃ y n fs f, ReqVal.Sub y rv ∧ y = .amount n fs ∧ f ∈ fs ∧ f.1 = k := by
  cases rv with
  | list items =>
    obtain ⟨x, hx, hk⟩ := List.mem_flatMap.mp h
    obtain ⟨y, n, fs, f, hy, he, hf, hk⟩ := itemPaths_sub hk
    exact ⟨y, n, fs, f, hy.tail (by simpa [ReqVal.parts] using hx), he, hf, hk⟩
  | bool b => exact itemPaths_sub h
  | num q => exact itemPaths_sub h
  | text s => exact itemPaths_sub h
  | amount n fs => exact itemPaths_sub h
  | ratio n u => exact itemPaths_sub h
  | range a b => exact itemPaths_sub h
  | rows n => exact itemPaths_sub h

/-- A path that reading a supplied value reads is a path that the request names. -/
theorem pathsRead_reqPaths {c : Ctx} {k0 : Key} {rv : ReqVal} (hr : c.req k0 = some rv) {k : Key}
    (h : k ∈ rv.pathsRead) : k ∈ c.reqPaths := by
  obtain ⟨y, n, fs, f, hy, he, hf, rfl⟩ := pathsRead_sub h
  exact .inr (.inr ⟨y, ⟨k0, rv, hr, hy⟩, n, fs, f, he, hf, List.prefix_refl _⟩)

theorem amountIds_rep {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {a : Usize}
    {y : ReqVal} (h : AmRep vals heap a y) :
    List.Forall₂ (fun (q : Usize) k => PathRep heap q.val k) (amountIds vals a)
      (amountPaths y) := by
  obtain ⟨hrep, n, fs, rfl⟩ := h
  cases hrep with
  | amount h hv hq hf =>
    simp only [amountIds, h, amountPaths]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hf.imp fun _ _ h => h.1

/-- The paths of the units of the amounts of a value, in the order that reading the value reads
them. -/
theorem amountIds_flat {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    {am : List Usize} {ys : List ReqVal} (h : List.Forall₂ (AmRep vals heap) am ys) :
    List.Forall₂ (fun (q : Usize) k => PathRep heap q.val k) (am.flatMap (amountIds vals))
      (ys.flatMap amountPaths) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (amountIds_rep h) ih

/-! ## What is known before the instances are found -/

/-- The site that is known of a path is the site of its key. -/
theorem _root_.Lemma.Link.PathsSpec.FactsRep.site_rep {c : Ctx} {heap : eval.heap.Heap}
    {f : eval.paths.PathFacts} {k : Key}
    (hf : FactsRep c heap f k) :
    match (if f.zero = true then none else f.site) with
    | none => c.evidence.site k = none
    | some d => c.evidence.site k = some d.val := by
  have hzero := hf.zero
  have hs := hf.site
  cases hz : f.zero with
  | true =>
    simp only [↓reduceIte]
    cases h : c.evidence.site k with
    | none => rfl
    | some d =>
      exact absurd (hzero.mp hz) ((site_eq_run c k d).mp h).not_zero
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnz : Segment.position 0 ∉ k := fun h => by
      have := hzero.mpr h
      rw [hz] at this
      cases this
    rw [Key.one_of_not_mem hnz] at hs
    cases hfs : f.site with
    | none =>
      rw [hfs] at hs
      simp only at hs ⊢
      cases h : c.evidence.site k with
      | none => rfl
      | some d => exact absurd ((site_eq_run c k d).mp h) (hs d)
    | some d =>
      rw [hfs] at hs
      simp only at hs ⊢
      exact (site_eq_run c k d.val).mpr hs

/-- What is known of the paths that a value names, before the instances on them are found. -/
def KnownNamed (c : Ctx) (heap : eval.heap.Heap) (kn : eval.given.KnownPaths) (rv : ReqVal) :
    Prop :=
  ∀ k, k ∈ rv.pathsRead → ∃ (q i : Usize) (kp : eval.given.KnownPath), PathRep heap q.val k ∧
    eval.paths.PathIndex.get kn.index q 0#usize = .ok (some i) ∧
    kn.paths.val[i.val]? = some kp ∧ kp.path = q ∧
    kp.reads = alloc.vec.Vec.new eval.outcome.Place ∧ ClassRep c heap kp.class k ∧
    match kp.site with
    | none => c.evidence.site k = none
    | some d => c.evidence.site k = some d.val

theorem KnownBase.named {c : Ctx} {heap : eval.heap.Heap} {kn : eval.given.KnownPaths}
    {qs : List Usize} (B : KnownBase c heap kn qs) {rv : ReqVal}
    (hq : ∀ k, k ∈ rv.pathsRead → ∃ q ∈ qs, PathRep heap q.val k) : KnownNamed c heap kn rv := by
  intro k hk
  obtain ⟨q, hqs, hp⟩ := hq k hk
  obtain ⟨o, hoe, ho⟩ := Lemma.Link.s1_spec_exists (ix_get B.ix q)
  cases o with
  | none => exact absurd hqs ho
  | some i =>
    simp only at ho
    have hlt : i.val < kn.paths.val.length := by
      rw [B.len]; exact (List.getElem?_eq_some_iff.mp ho).1
    obtain ⟨h1, h2, h3, key, f, hkey, hf, hc, hs⟩ :=
      B.ent i.val q _ ho (List.getElem?_eq_getElem hlt)
    obtain rfl := pathFun hkey _ hp
    refine ⟨q, i, _, hp, hoe, List.getElem?_eq_getElem hlt, h1, h3, ?_, ?_⟩
    · rw [hc]; exact hf.cls
    · rw [hs]; exact hf.site_rep

theorem KnownNamed.rep {nodes : List ir.program.Node} {c : Ctx} {heap : eval.heap.Heap}
    {kn : eval.given.KnownPaths} {rv : ReqVal} (h : KnownNamed c heap kn rv) {M : Memo}
    {F : Prop} (hF : ¬ F) : KnownRep nodes heap c M F kn rv := by
  intro k hk
  obtain ⟨q, i, kp, hp, hget, hkp, h1, -, hc, hs⟩ := h k hk
  exact ⟨q, i, kp, hp, hget, hkp, by rw [h1]; exact hp, hc, hs, fun hf => (hF hf).elim⟩

/-! ## The shape of the value -/

/-- `shape_of_member`: whether the value has the shape of the member. -/
theorem shape_of_member_checked {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {frame l rv : Usize} {Φ : Frame} {D : Definition} {m : MemberDecl} {ln : Nat}
    (hf : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) (hl : l.val = ln)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member ln = some m)
    {RV : ReqVal} (hRV : ReqValRep ctx.request.values.val heap rv.val RV) (hnamed : RV.Named)
    {known : eval.given.KnownPaths} {F : Prop}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known RV) :
    ∃ src raw b, eval.given.supplied_member ctx heap frame l = ok src ∧
      ctx.request.values.val[rv.val]? = some raw ∧ src.frame = frame ∧ TyRep src.ty m.ty ∧
      F1.DimCall c.prog (fun buffer state =>
      eval.given.try_shape_top buffer ctx known src raw state) b (ReqStepRoom RV) ∧
      (b = true ↔ Shape c Φ.instance.definition ln m.ty RV) := by
  have hP : ProgramRep ctx.program c.prog := hE.1.1
  have hT : TablesRep ctx.program ctx.annotations ctx.tables := hE.2.1.2.2.2.2
  obtain ⟨rvR, hid, -⟩ := rep_isAmount hRV
  obtain ⟨i2, hi2e, hi2⟩ := Lemma.Link.s1_spec_exists (gv_frame_instance hf)
  obtain ⟨d2, hd2e, hd2⟩ := Lemma.Link.s1_spec_exists (gv_instance_definition hi2)
  obtain ⟨o, hoe, ho⟩ := Lemma.Link.s1_spec_exists (given_member hP hT d2 l)
  rw [hd2.1, hD] at ho
  simp only [hl, hm] at ho
  obtain ⟨mm, rfl, hmm⟩ := ho
  obtain ⟨b, hbe, hiff⟩ := gs_shape_top gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
    hE
    { frame := frame, «instance» := i2, definition := d2, label := l, ty := mm.ty }
    Φ.instance ln m.ty hd2.1 hl ⟨D, m, hD, hm⟩ hmm.2.1 rv.val rvR RV hRV hid hnamed hK
  refine ⟨⟨frame,i2,d2,l,mm.ty⟩,rvR,b,?_,hid,rfl,hmm.2.1,hbe,hiff⟩
  simp only [eval.given.supplied_member,hi2e,hd2e,hoe,bind_ok]

theorem shape_of_member_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {frame l rv : Usize} {Φ : Frame} {D : Definition} {m : MemberDecl} {ln : Nat}
    (hf : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) (hl : l.val = ln)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member ln = some m)
    {RV : ReqVal} (hRV : ReqValRep ctx.request.values.val heap rv.val RV) (hnamed : RV.Named)
    {known : eval.given.KnownPaths} {F : Prop}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known RV) :
    ∃ b, eval.given.shape_of_member ctx heap frame l rv known = ok b ∧
      (b = true ↔ Shape c Φ.instance.definition ln m.ty RV) := by
  obtain ⟨src,raw,b,member,atIndex,_,_,call,result⟩ := shape_of_member_checked hE hf hl hD hm hRV hnamed hK
  refine ⟨b,?_,result⟩
  simp [eval.given.shape_of_member,member,HeapSpec.vec_index_ok atIndex,
    eval.given.shape_top,call.direct,eval.given.direct_shape,uncurry]

/-! ## The paths that are followed -/

/-- The path followed for a path that a value of the right shape names: every rule of the `given`
finds the instance at it, and reads the places read to find it. -/
theorem named_followed {c : Ctx} {heap : eval.heap.Heap} {M : Memo} {Φ : Frame} {i : Instance}
    {l : Nat} {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : Shape c i.definition l T rv) {k : Key}
    (hk : k ∈ rv.pathsRead) {kp : eval.given.KnownPath} (hc : ClassRep c heap kp.class k)
    (hp : PathRep heap kp.path.val k) {t : Usize} (ht : followedOf kp = some t) :
    ∃ K I R, PathRep heap t.val K ∧ K <+: k ∧ InstanceAt c M K I R ∧ ∀ x ∈ R, x ∈ rs := by
  obtain ⟨y, n, fs, f, hy, rfl, hf, rfl⟩ := pathsRead_sub hk
  unfold followedOf at ht
  cases hcl : kp.class with
  | Made =>
    rw [hcl] at ht hc
    simp only [Option.some.injEq] at ht
    subst ht
    have hm : c.PathMade f.1 := hc
    obtain ⟨o', r, hr, hsub⟩ := readsSup_named hy h hs rfl hf (.inl hm)
    cases hr with
    | inst hi _ => exact ⟨f.1, _, _, hp, List.prefix_refl _, hi, hsub⟩
    | missing hi hm' hD hmm hg hb hr hq _ => exact (made_not_missing hm hq hr).elim
  | Pending b lb =>
    rw [hcl] at ht hc
    simp only [Option.some.injEq] at ht
    subst ht
    obtain ⟨q', l', j, rest, hb, hlb, hkq, hmq, hreq, hpend⟩ := hc
    obtain ⟨o', r, hr, hsub⟩ := readsSup_named hy h hs rfl hf (.inr hpend)
    cases hr with
    | inst hi hm => exact (made_not_missing hm hkq hreq).elim
    | missing hi hm' hD hmm hg hb' hr hq _ =>
      obtain ⟨rfl, -, -⟩ := gv_pending_unique (hkq.symm.trans hq) hmq hm' hreq hr
      refine ⟨q', _, _, hb, ?_, hi, fun x hx => hsub x (List.mem_append_left _ hx)⟩
      rw [hkq, List.append_assoc]
      exact List.prefix_append _ _
  | Wrong =>
    rw [hcl] at ht
    cases ht

/-! ## What is known when the instances are found -/

/-- What the machine knows of the paths that a supplied value names: what the rule of the `given`
is given (`KnownRep`), and the places read on each path (`KnownLen`): none when the value has not
the shape of the member. -/
def KnownFull (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : Ctx) (M : Memo)
    (F : Prop) (known : eval.given.KnownPaths) (rv : ReqVal) : Prop :=
  ∀ k, k ∈ rv.pathsRead → ∃ (q i : Usize) (kp : eval.given.KnownPath), PathRep heap q.val k ∧
    eval.paths.PathIndex.get known.index q 0#usize = .ok (some i) ∧
    known.paths.val[i.val]? = some kp ∧ KnownPathRep nodes heap c M F kp k ∧
    KnownLen c M k kp.reads.val.length ∧ (¬ F → kp.reads.val.length = 0)

theorem KnownFull.rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx} {M : Memo}
    {F : Prop} {known : eval.given.KnownPaths} {rv : ReqVal}
    (h : KnownFull nodes heap c M F known rv) : KnownRep nodes heap c M F known rv := by
  intro k hk
  obtain ⟨q, i, kp, hp, hget, hkp, hrep, -⟩ := h k hk
  exact ⟨q, i, kp, hp, hget, hkp, hrep⟩

theorem KnownNamed.full {nodes : List ir.program.Node} {c : Ctx} {heap : eval.heap.Heap}
    {kn : eval.given.KnownPaths} {rv : ReqVal} (h : KnownNamed c heap kn rv) {M : Memo}
    {F : Prop} (hF : ¬ F) : KnownFull nodes heap c M F kn rv := by
  intro k hk
  obtain ⟨q, i, kp, hp, hget, hkp, h1, h0, hc, hs⟩ := h k hk
  refine ⟨q, i, kp, hp, hget, hkp, ⟨by rw [h1]; exact hp, hc, hs, fun hf => (hF hf).elim⟩, ?_,
    fun _ => by rw [h0]; rfl⟩
  rw [h0]
  exact .inr (.inr rfl)

/-- A known path that is filled from what is found stands for its key. -/
theorem filled_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx} {M : Memo}
    {ix : eval.paths.PathIndex} {found : List eval.paths.Found} {qs : List Usize}
    {As : List FAbs} (hF : FoundRep nodes heap c M ix found qs As)
    {kp0 kp : eval.given.KnownPath} (hfill : Filled found qs kp0 kp) {k : Key}
    (hp : PathRep heap kp0.path.val k) (hc : ClassRep c heap kp0.class k)
    (hsite : match kp0.site with
      | none => c.evidence.site k = none
      | some d => c.evidence.site k = some d.val)
    (h0 : kp0.reads = alloc.vec.Vec.new eval.outcome.Place)
    (hfol : ∀ t, followedOf kp0 = some t → ∃ K, PathRep heap t.val K ∧ instKey K = K)
    {F : Prop} :
    KnownPathRep nodes heap c M F kp k ∧ KnownLen c M k kp.reads.val.length := by
  obtain ⟨h1, h2, h3, h4⟩ := hfill
  have found_at : ∀ t, followedOf kp0 = some t → ∃ K j I R, PathRep heap t.val K ∧
      kp.instance = some j ∧ InstanceAt c M K I R ∧ InstanceRep nodes heap j.val I ∧
      List.Forall₂ (PlaceRep nodes heap) kp.reads.val R := by
    intro t ht
    rw [ht] at h4
    obtain ⟨n, f, hn, hf, hi, hr⟩ := h4
    have hlt : n < As.length := by
      rw [hF.lenA]; exact (List.getElem?_eq_some_iff.mp hf).1
    obtain ⟨hpA, -, hat, hinst, -, -⟩ := hF.ent n t f _ hn hf (List.getElem?_eq_getElem hlt)
    obtain ⟨K, hK, hKK⟩ := hfol t ht
    obtain rfl := pathFun hK _ hpA
    rw [hKK] at hat
    exact ⟨_, f.instance, _, _, hpA, hi, hat, hinst, hr.rep hF _ (List.getElem?_eq_getElem hlt)⟩
  refine ⟨⟨by rw [h1]; exact hp, by rw [h3]; exact hc, by rw [h2]; exact hsite, ?_⟩, ?_⟩
  · intro _
    rw [h3]
    cases hcl : kp0.class with
    | Made =>
      obtain ⟨K, j, I, R, hK, hj, hat, hinst, hr⟩ := found_at kp0.path (by simp [followedOf, hcl])
      obtain rfl := pathFun hK _ hp
      exact ⟨j, I, R, hj, hat, hinst, hr⟩
    | Pending b lb =>
      obtain ⟨K, j, I, R, hK, hj, hat, hinst, hr⟩ := found_at b (by simp [followedOf, hcl])
      exact ⟨j, K, I, R, hj, hK, hat, hinst, hr⟩
    | Wrong => trivial
  · cases hcl : kp0.class with
    | Made =>
      obtain ⟨K, j, I, R, hK, hj, hat, hinst, hr⟩ := found_at kp0.path (by simp [followedOf, hcl])
      obtain rfl := pathFun hK _ hp
      rw [hcl] at hc
      exact .inl ⟨hc, I, R, hat, hr.length_eq⟩
    | Pending b lb =>
      obtain ⟨K, j, I, R, hK, hj, hat, hinst, hr⟩ := found_at b (by simp [followedOf, hcl])
      rw [hcl] at hc
      obtain ⟨q', l, jj, rest, hb, -, hk, hm, hreq, hpend⟩ := hc
      obtain rfl := pathFun hK _ hb
      exact .inr (.inl ⟨_, l, jj, rest, I, R, hk, hm, hreq, hpend, hat, hr.length_eq⟩)
    | Wrong =>
      have hnone : followedOf kp0 = none := by simp [followedOf, hcl]
      rw [hnone] at h4
      rw [h4.2, h0]
      exact .inr (.inr rfl)

/-- The places read on every known path are those on the way to an instance in the memo, or none. -/
def KnownHeld (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : Ctx) (M : Memo)
    (known : eval.given.KnownPaths) : Prop :=
  ∀ kp ∈ known.paths.val, ∃ R, List.Forall₂ (PlaceRep nodes heap) kp.reads.val R ∧
    (R = [] ∨ ∃ K I, InstanceAt c M K I R)

/-- The places read on a known path that is filled from what is found. -/
theorem filled_reads {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx} {M : Memo}
    {ix : eval.paths.PathIndex} {found : List eval.paths.Found} {qs : List Usize}
    {As : List FAbs} (hF : FoundRep nodes heap c M ix found qs As)
    {kp0 kp : eval.given.KnownPath} (hfill : Filled found qs kp0 kp)
    (h0 : kp0.reads = alloc.vec.Vec.new eval.outcome.Place) :
    ∃ R, List.Forall₂ (PlaceRep nodes heap) kp.reads.val R ∧
      (R = [] ∨ ∃ K I, InstanceAt c M K I R) := by
  obtain ⟨-, -, -, h4⟩ := hfill
  cases ht : followedOf kp0 with
  | none =>
    rw [ht] at h4
    exact ⟨[], by rw [h4.2, h0]; exact .nil, .inl rfl⟩
  | some t =>
    rw [ht] at h4
    obtain ⟨n, f, hn, hf, -, hr⟩ := h4
    have hlt : n < As.length := by
      rw [hF.lenA]; exact (List.getElem?_eq_some_iff.mp hf).1
    obtain ⟨-, -, hat, -⟩ := hF.ent n t f _ hn hf (List.getElem?_eq_getElem hlt)
    exact ⟨_, hr.rep hF _ (List.getElem?_eq_getElem hlt), .inr ⟨_, _, hat⟩⟩

/-! ## How what is known is made -/

/-- How what is known of the paths of the value `rvu` is made from what is found: what is known of
the paths before the instances are found, and the instances on them when the value has the shape of
the member (`S`). -/
def KnownMade (c : Ctx) (heap : eval.heap.Heap) (rq : eval.request.Request) (rvu : Usize)
    (S : Prop) (found : List eval.paths.Found) (qs : List Usize)
    (known : eval.given.KnownPaths) : Prop :=
  ∃ kn0 am kn1, eval.given.KnownPaths.new = ok kn0 ∧ eval.request.Request.amounts rq rvu = ok am ∧
    Knows c heap kn0 (am.val.flatMap (amountIds rq.values.val)) kn1 ∧
    (S → known.index = kn1.index ∧
      List.Forall₂ (Filled found qs) kn1.paths.val known.paths.val) ∧
    (¬ S → known = kn1)

/-- What is known of the paths of a value is the same whenever it is made, from what is found then
or later. -/
theorem KnownMade.fun {nodes : List ir.program.Node} {c : Ctx} {heap heap' : eval.heap.Heap}
    {rq : eval.request.Request} {rvu : Usize} {S : Prop} {found found' : List eval.paths.Found}
    {qs qs' : List Usize} {known known' : eval.given.KnownPaths}
    (h : KnownMade c heap rq rvu S found qs known) (he : HeapExtends heap heap')
    (hw : WfHeap nodes heap') (hf : found <+: found') (hq : qs <+: qs') (hn : qs'.Nodup)
    (h' : KnownMade c heap' rq rvu S found' qs' known') : known = known' := by
  obtain ⟨kn0, am, kn1, hnew, ham, hk, hS, hnS⟩ := h
  obtain ⟨kn0', am', kn1', hnew', ham', hk', hS', hnS'⟩ := h'
  rw [hnew] at hnew'
  rw [ham] at ham'
  simp only [ok.injEq] at hnew' ham'
  subst hnew' ham'
  obtain rfl := Knows.det hw (hk.mono he) hk'
  by_cases hs : S
  · obtain ⟨hi, hfl⟩ := hS hs
    obtain ⟨hi', hfl'⟩ := hS' hs
    have hfl2 : List.Forall₂ (Filled found' qs') kn1.paths.val known.paths.val :=
      hfl.imp fun _ _ a => a.mono hf hq
    have hp : known.paths.val = known'.paths.val :=
      forall₂_fun (R := Filled found' qs') (fun _ _ _ a b => Filled.fun hn a b) hfl2 hfl'
    obtain ⟨ix, ps⟩ := known
    obtain ⟨ix', ps'⟩ := known'
    simp only at hi hi' hp
    rw [hi, hi', alloc.vec.Vec.ext _ _ hp]
  · rw [hnS hs, hnS' hs]

/-! ## `known_value` -/

/-- `NamedPaths::known_value` for a `given` that the request supplies: what is known of the paths
that the value names, or a place that the memo has not and that every rule of the `given` reads. -/
theorem known_value_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (hroom : HeapStepRoom heap) {self : eval.paths.NamedPaths} {ps qs : List Usize}
    {As : List FAbs} (hI : PathsInv ctx heap c self.paths ps)
    (hF : FoundRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) self.index
      self.found.val qs As)
    {place : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr} {lu rvu : Usize}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ) (hl : lu.val = l)
    {D : Definition} {m : MemberDecl} {rv : ReqVal} (hb : Φ.instance.argument l = none)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hr : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hrv : ReqValRep ctx.request.values.val heap rvu.val rv) (hsr : ReqStepRoom rv)
    {supplied : alloc.vec.Vec Usize} (collected : ctx.request.amounts rvu = ok supplied)
    {M' : Memo} {rs' : List Place} {o' : Outcome} (hle : (Memo.ofEntries es).Le M')
    (hst : Step c M' ⟨Φ, .given l fb⟩ rs' o') :
    ∃ empty cache initial, eval.given.KnownPaths.new = ok empty ∧
      self.paths.know_amounts ctx heap empty (alloc.vec.Vec.deref supplied) = ok (cache,initial) ∧
      ∃ valid, eval.given.shape_of_member ctx heap place.frame lu rvu initial = ok valid ∧
      ∃ r self' heap', eval.paths.NamedPaths.known_value {self with paths := cache}
        ctx heap memo valid initial =
        ok (r, self', heap') ∧
      Routed c heap.cells.val.length ctx heap memo {self with paths := cache} valid initial r self' heap' ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      (CellsSmall heap → CellsSmall heap') ∧ (∃ ps', PathsInv ctx heap' c self'.paths ps') ∧
      ∃ qs' As', FoundRep ctx.program.exprs.nodes.val heap' c (Memo.ofEntries es) self'.index
          self'.found.val qs' As' ∧ qs <+: qs' ∧ As <+: As' ∧
        self.found.val <+: self'.found.val ∧
        match r with
        | .Ok known => heap'.cells.val.length + self.found.val.length ≤
              heap.cells.val.length + self'.found.val.length ∧
            KnownFull ctx.program.exprs.nodes.val heap' c (Memo.ofEntries es)
              (Shape c Φ.instance.definition l m.ty rv) known rv ∧
            KnownMade c heap' ctx.request rvu (Shape c Φ.instance.definition l m.ty rv)
              self'.found.val qs' known ∧
            KnownHeld ctx.program.exprs.nodes.val heap' c (Memo.ofEntries es) known
        | .Err p => heap'.cells.val.length + self.found.val.length ≤
              heap.cells.val.length + self'.found.val.length + 1 ∧
            ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
              Memo.ofEntries es πp = none ∧
              (∀ M2, (Memo.ofEntries es).Le M2 → ∀ rs o, Step c M2 ⟨Φ, .given l fb⟩ rs o →
                πp ∈ rs) ∧
              -- it is on a path that is followed
              Shape c Φ.instance.definition l m.ty rv ∧
              ∃ (kp0 : eval.given.KnownPath) (k : Key) (t : Usize) (K : Key),
                k ∈ rv.pathsRead ∧ PathRep heap kp0.path.val k ∧ ClassRep c heap kp0.class k ∧
                followedOf kp0 = some t ∧ PathRep heap t.val K ∧
                ∀ M2, (Memo.ofEntries es).Le M2 → ∀ I R, InstanceAt c M2 K I R → πp ∈ R := by
  have hw : WfHeap ctx.program.exprs.nodes.val heap := hE.2.1.2.2.1
  have E : PEnv ctx.program.exprs.nodes.val ctx heap c := ⟨hw, gvCtxAgree hE, hE.1.2.2.1⟩
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hcells : heap.cells.val.length < Usize.max := by
    unfold HeapStepRoom at hroom
    omega
  have hnamed : rv.Named := (hE.2.2.1.2.2.1.2 _ _ hr).2
  have hsup : ∀ M2 rs o, Step c M2 ⟨Φ, .given l fb⟩ rs o →
      ReadsSup c M2 Φ Φ.instance l m.ty m.ty rv rs o := by
    intro M2 rs o h
    cases h with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied _ hD' hm' hr' h =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rw [hr] at hr'
      cases hr'
      exact h
    | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'
    | givenPresent _ hr' => rw [hr] at hr'; cases hr'
  obtain ⟨kn0, hnew, B0⟩ := KnownBase.new (c := c) (heap := heap)
  obtain ⟨am, hame, ys, ham, hys⟩ := Lemma.Link.s1_spec_exists (amounts_spec hrv hsr)
  rw [hame] at collected
  have same := ok_injective collected
  subst supplied
  obtain ⟨⟨p, kn1⟩, hkve, ps', hI', hps, hkn⟩ :=
    Lemma.Link.s1_spec_exists (know_amounts_loop_spec E hI B0 hcells am ys ham)
  simp only at hI' hkn
  obtain ⟨qk, B1, -, hin, hof⟩ := hkn.base hcells B0
  have hids := amountIds_flat ham
  rw [hys] at hids
  have hN : KnownNamed c heap kn1 rv := B1.named fun k hk => by
    obtain ⟨q, hq, hp⟩ := Lemma.Ir.FFold.forall₂_right_mem hids hk
    exact ⟨q, hin q hq, hp⟩
  -- every known path is a path that the value names
  have hkp : ∀ kp0 ∈ kn1.paths.val, ∃ k, k ∈ rv.pathsRead ∧ PathRep heap kp0.path.val k ∧
      ClassRep c heap kp0.class k ∧ kp0.reads = alloc.vec.Vec.new eval.outcome.Place ∧
      match kp0.site with
      | none => c.evidence.site k = none
      | some d => c.evidence.site k = some d.val := by
    intro kp0 hmem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    have hlt : i < qk.length := by
      rw [← B1.len]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨h1, -, h3, key, f, hkey, hf, hc, hs⟩ :=
      B1.ent i _ kp0 (List.getElem?_eq_getElem hlt) hi
    have hq : qk[i] ∈ am.val.flatMap (amountIds ctx.request.values.val) := by
      rcases hof _ (List.getElem_mem hlt) with h | h
      · cases h
      · exact h
    obtain ⟨k, hk, hp⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hids hq
    obtain rfl := pathFun hkey _ hp
    refine ⟨key, hk, by rw [h1]; exact hp, by rw [hc]; exact hf.cls, h3, ?_⟩
    rw [hs]
    exact hf.site_rep
  obtain ⟨b, hbe, hiff⟩ := shape_of_member_ok hE hfr hl hD hm hrv hnamed
    (hN.rep (nodes := ctx.program.exprs.nodes.val) (M := Memo.ofEntries es) (F := False) id)
  refine ⟨kn0,p,kn1,hnew,hkve,b,hbe,?_⟩
  cases b with
  | false =>
    have hns : ¬ Shape c Φ.instance.definition l m.ty rv := fun h => by
      have := hiff.mpr h
      cases this
    refine ⟨.Ok kn1, { self with paths := p }, heap, by
      simp [eval.paths.NamedPaths.known_value,eval.paths.NamedPaths.try_known_value,uncurry],
      ?_, heapExtends_refl heap, hw, id,
      ⟨ps', hI'⟩, qs, As, hF, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
      Nat.le_refl _, hN.full hns, ?_, fun kp hmem => ?_⟩
    · intro S ops model walk slot app frames limit state storage fits budget live
      exact ⟨state,.inl ⟨by simp [eval.paths.NamedPaths.try_known_value],live⟩⟩
    · exact ⟨kn0, am, kn1, hnew, hame, hkn, fun h => (hns h).elim, fun _ => rfl⟩
    · obtain ⟨-, -, -, -, h0, -⟩ := hkp kp hmem
      exact ⟨[], by rw [h0]; exact .nil, .inl rfl⟩
  | true =>
    have hS : Shape c Φ.instance.definition l m.ty rv := hiff.mp rfl
    have hB : ∀ q ∈ qs, q.val < heap.cells.val.length := by
      intro q hq
      obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hq
      have hlt : t < qs.length := (List.getElem?_eq_some_iff.mp ht).1
      have hltf : t < self.found.val.length := by rw [← hF.lenq]; exact hlt
      have hltA : t < As.length := by rw [hF.lenA]; exact hltf
      exact Lemma.Link.PathRep.lt (hF.ent t q _ _ ht (List.getElem?_eq_getElem hltf)
        (List.getElem?_eq_getElem hltA)).1
    have href : ∀ kp0 ∈ kn1.paths.val, ∀ t, followedOf kp0 = some t →
        ∃ K, PathRep heap t.val K ∧ t.val < heap.cells.val.length ∧ K ∈ c.reqPaths ∧
          ∃ I R, InstanceAt c M' K I R := by
      intro kp0 hmem t ht
      obtain ⟨k, hk, hp, hc, -, -⟩ := hkp kp0 hmem
      obtain ⟨K, I, R, hK, hpre, hat, -⟩ := named_followed (hsup M' rs' o' hst) hS hk hc hp ht
      exact ⟨K, hK, Lemma.Link.PathRep.lt hK, reqPaths_prefix (pathsRead_reqPaths hr hk) hpre, I, R, hat⟩
    obtain ⟨r,self1,heap1,known2,hfe,routed,hext,hw1,hsmall,hpaths,hidx,qs',As',hF',hq,
      hA,hfd,_,hmatch⟩ := find_known_ok hE (self := {self with paths := p}) hF hB
        (by unfold HeapStepRoom at hroom; omega) hle kn1 href
    simp only at hext hw1 hsmall hpaths hidx hF' hfd hmatch
    have hI1 : PathsInv ctx heap1 c self1.paths ps' := by rw [hpaths]; exact hI'.mono hext
    cases r with
    | none =>
      obtain ⟨hcl, hfill⟩ := hmatch
      refine ⟨.Ok known2, self1, heap1, hfe, routed, hext, hw1, hsmall, ⟨ps', hI1⟩, qs', As', hF', hq,
        hA, hfd, hcl, ?_, ?_, fun kp hmem => ?_⟩
      rotate_right
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
        obtain ⟨kp0, hkp0, hfl⟩ := Lemma.Link.forall₂_getElem?' hfill hi
        obtain ⟨-, -, -, -, h0, -⟩ := hkp kp0 (List.mem_of_getElem? hkp0)
        exact filled_reads hF' hfl h0
      · intro k hk
        obtain ⟨q, i, kp0, hp, hget, hkp0, h1, -, -, -⟩ := hN k hk
        obtain ⟨kp, hkpi, hfl⟩ := Lemma.Ir.forall₂_getElem? hfill hkp0
        obtain ⟨k', hk', hp', hc', h0', hs'⟩ := hkp kp0 (List.mem_of_getElem? hkp0)
        obtain rfl : k' = k := pathFun hp' _ (by rw [h1]; exact hp)
        have hfol : ∀ t, followedOf kp0 = some t → ∃ K, PathRep heap1 t.val K ∧ instKey K = K := by
          intro t ht
          obtain ⟨K, I, R, hK, -, hat, -⟩ :=
            named_followed (hsup M' rs' o' hst) hS hk' hc' hp' ht
          exact ⟨K, Lemma.Link.HeapSpec.pathRep_mono hext hK, instKey_of_instanceAt hat⟩
        obtain ⟨hrep, hlen⟩ := filled_rep (F := Shape c Φ.instance.definition l m.ty rv) hF' hfl
          (Lemma.Link.HeapSpec.pathRep_mono hext hp') (ClassRep.mono hext hc') hs' h0' hfol
        exact ⟨q, i, kp, Lemma.Link.HeapSpec.pathRep_mono hext hp, by rw [hidx]; exact hget, hkpi, hrep, hlen,
          fun h => (h hS).elim⟩
      · exact ⟨kn0, am, kn1, hnew, hame, hkn.mono hext, fun _ => ⟨hidx, hfill⟩,
          fun h => (h hS).elim⟩
    | some pl =>
      obtain ⟨hcl, πp, K, hpl, hnone, ⟨kp0, hmem, t, ht, hK⟩, hall⟩ := hmatch
      obtain ⟨k0, hk0, hp0, hc0, -, -⟩ := hkp kp0 hmem
      refine ⟨.Err pl, self1, heap1, hfe, routed, hext, hw1, hsmall, ⟨ps', hI1⟩, qs', As', hF', hq,
        hA, hfd, hcl, πp, hpl, hnone, ?_, hS, kp0, k0, t, K, hk0, hp0, hc0, ht, hK, hall⟩
      intro M2 hM2 rs o hstep
      obtain ⟨K', I, R, hK', -, hat, hsub⟩ := named_followed (hsup M2 rs o hstep) hS hk0 hc0 hp0 ht
      obtain rfl := pathFun hK _ hK'
      exact hsub _ (hall M2 hM2 I R hat)

end Lemma.Machine
