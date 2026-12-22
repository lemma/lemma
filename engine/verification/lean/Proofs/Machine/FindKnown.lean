module
public import Proofs.Machine.ReadsTo
public import Proofs.Machine.Stacks
public import Proofs.CommonRust

/-! `NamedPaths::find_known`: the instances on the paths that a supplied value names are found, each
with the places read to find it (`Filled`), or a place is needed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode
  Lemma.Link.PathsSpec

/-- The path that is followed for a known path: the path, or the path before the first list on it
that may yet be given. -/
def followedOf (kp : eval.given.KnownPath) : Option Usize :=
  match kp.class with
  | .Made => some kp.path
  | .Pending before _ => some before
  | .Wrong => none

theorem followed_eq {known : eval.given.KnownPaths} {i : Usize} {kp : eval.given.KnownPath}
    (h : known.paths.val[i.val]? = some kp) :
    eval.given.KnownPaths.followed known i = ok (followedOf kp) := by
  unfold eval.given.KnownPaths.followed
  simp only [Lemma.Link.HeapSpec.vec_index_ok h, bind_ok, followedOf]
  cases kp.class <;> rfl

/-- What is found for the path that is followed for a known path. -/
def FilledAt (found : List eval.paths.Found) (qs : List Usize) (kp0 kp : eval.given.KnownPath) :
    Option Usize → Prop
  | none => kp.instance = kp0.instance ∧ kp.reads = kp0.reads
  | some t => ∃ k f, qs[k]? = some t ∧ found[k]? = some f ∧ kp.instance = some f.instance ∧
      ReadsTo found k kp.reads.val

/-- A known path with the instance on it found: `kp0` before, `kp` after. -/
def Filled (found : List eval.paths.Found) (qs : List Usize) (kp0 kp : eval.given.KnownPath) :
    Prop :=
  kp.path = kp0.path ∧ kp.site = kp0.site ∧ kp.class = kp0.class ∧
    FilledAt found qs kp0 kp (followedOf kp0)

/-- A known path stays filled when more is found. -/
theorem Filled.mono {found found' : List eval.paths.Found} {qs qs' : List Usize}
    {kp0 kp : eval.given.KnownPath} (hf : found <+: found') (hq : qs <+: qs')
    (h : Filled found qs kp0 kp) : Filled found' qs' kp0 kp := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  cases hfo : followedOf kp0 with
  | none => rw [hfo] at h4; exact h4
  | some t =>
    rw [hfo] at h4
    obtain ⟨k, f, hk, hfk, hi, hr⟩ := h4
    exact ⟨k, f, Lemma.Link.QueryWays.pre_get hq hk, Lemma.Link.QueryWays.pre_get hf hfk, hi, hr.mono hf⟩

/-- What is found fills a known path in one way. -/
theorem Filled.fun {found : List eval.paths.Found} {qs : List Usize} (hn : qs.Nodup)
    {kp0 kp kp' : eval.given.KnownPath} (h : Filled found qs kp0 kp)
    (h' : Filled found qs kp0 kp') : kp = kp' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  obtain ⟨p, s, cl, ins, rd⟩ := kp
  obtain ⟨p', s', cl', ins', rd'⟩ := kp'
  simp only at h1 h2 h3 h1' h2' h3'
  subst h1 h2 h3
  have hr : ins = ins' ∧ rd = rd' := by
    cases hfo : followedOf kp0 with
    | none =>
      rw [hfo] at h4 h4'
      exact ⟨h4.1.trans h4'.1.symm, h4.2.trans h4'.2.symm⟩
    | some t =>
      rw [hfo] at h4 h4'
      obtain ⟨k, f, hk, hfk, hi, hr⟩ := h4
      obtain ⟨k', f', hk', hfk', hi', hr'⟩ := h4'
      have hkk : k = k' :=
        (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hk).1 hn).mp (hk.trans hk'.symm)
      subst hkk
      rw [hfk] at hfk'
      obtain rfl := Option.some.inj hfk'
      exact ⟨hi.trans hi'.symm, alloc.vec.Vec.ext _ _ (ReadsTo.fun hr hr')⟩
  obtain ⟨rfl, rfl⟩ := hr
  simp [h1', h2', h3']

theorem instKey_length_le (K : Key) : (instKey K).length ≤ K.length := by
  rcases List.eq_nil_or_concat K with rfl | ⟨p, s, rfl⟩
  · simp
  · cases s <;> simp [instKey]

/-- What `find_known` gives, from the heap `heap`, what was found (`self`, `qs`, `As`) and the
known paths `kps`: every known path is filled, or the memo has not a place that every memo that finds
the instance at one of the paths followed reads. -/
def FindKnownPost (nodes : List ir.program.Node) (c : Ctx) (M : Memo) (B : Nat)
    (heap : eval.heap.Heap) (self : eval.paths.NamedPaths) (qs : List Usize) (As : List FAbs)
    (kps : List eval.given.KnownPath) (ix0 : eval.paths.PathIndex)
    (r : core.result.Result Unit eval.outcome.Place × eval.paths.NamedPaths × eval.heap.Heap ×
      eval.paths.PathIndex × alloc.vec.Vec eval.given.KnownPath) : Prop :=
  HeapExtends heap r.2.2.1 ∧ WfHeap nodes r.2.2.1 ∧ (CellsSmall heap → CellsSmall r.2.2.1) ∧
  r.2.1.paths = self.paths ∧ r.2.2.2.1 = ix0 ∧
  ∃ qs' As', FoundRep nodes r.2.2.1 c M r.2.1.index r.2.1.found.val qs' As' ∧ qs <+: qs' ∧
    As <+: As' ∧ self.found.val <+: r.2.1.found.val ∧ (∀ q ∈ qs', q.val < B) ∧
    match r.1 with
    | .Ok _ => r.2.2.1.cells.val.length + self.found.val.length ≤
          heap.cells.val.length + r.2.1.found.val.length ∧
        List.Forall₂ (Filled r.2.1.found.val qs') kps r.2.2.2.2.val
    | .Err p => r.2.2.1.cells.val.length + self.found.val.length ≤
          heap.cells.val.length + r.2.1.found.val.length + 1 ∧
        ∃ πp K, PlaceRep nodes r.2.2.1 p πp ∧ M πp = none ∧
          (∃ kp0 ∈ kps, ∃ t, followedOf kp0 = some t ∧ PathRep heap t.val K) ∧
          ∀ M2, M.Le M2 → ∀ i2 r2, InstanceAt c M2 K i2 r2 → πp ∈ r2

/-- What the loop of `find_known` keeps. -/
structure FindKnownInv (nodes : List ir.program.Node) (c : Ctx) (M : Memo) (B : Nat)
    (heap : eval.heap.Heap) (self : eval.paths.NamedPaths) (qs : List Usize) (As : List FAbs)
    (kps : List eval.given.KnownPath) (ix0 : eval.paths.PathIndex)
    (st : eval.paths.NamedPaths × eval.heap.Heap × eval.given.KnownPaths × Usize) : Prop where
  le : st.2.2.2.val ≤ kps.length
  ext : HeapExtends heap st.2.1
  wf : WfHeap nodes st.2.1
  small : CellsSmall heap → CellsSmall st.2.1
  paths : st.1.paths = self.paths
  index : st.2.2.1.index = ix0
  len : st.2.2.1.paths.val.length = kps.length
  rest : st.2.2.1.paths.val.drop st.2.2.2.val = kps.drop st.2.2.2.val
  cells : st.2.1.cells.val.length + self.found.val.length ≤
    heap.cells.val.length + st.1.found.val.length
  ex : ∃ qs' As', FoundRep nodes st.2.1 c M st.1.index st.1.found.val qs' As' ∧ qs <+: qs' ∧
    As <+: As' ∧ self.found.val <+: st.1.found.val ∧ (∀ q ∈ qs', q.val < B) ∧
    List.Forall₂ (Filled st.1.found.val qs') (kps.take st.2.2.2.val)
      (st.2.2.1.paths.val.take st.2.2.2.val)

open eval.paths

abbrev FindReturn (S : Type) := core.result.Result (Option eval.outcome.Place) eval.storage.Stop ×
  NamedPaths × eval.heap.Heap × PathIndex × alloc.vec.Vec eval.given.KnownPath × S

def FindResult {S : Type} {ops : plan.premises.TableBuffer S eval.outcome.Place} {B : Nat}
    (model : RouteModel ops B) (nodes : List ir.program.Node) (c : Ctx) (M : Memo)
    (heap : eval.heap.Heap) (self : NamedPaths) (qs : List Usize) (As : List FAbs)
    (known : eval.given.KnownPaths) (plain : Result (FindReturn plan.occurrences.Direct))
    (r : FindReturn S) : Prop :=
  match r.1 with
  | .Err reason => model.stopped r.2.2.2.2.2 reason ∧ HeapExtends heap r.2.2.1 ∧ WfHeap nodes r.2.2.1
  | .Ok wait => model.live r.2.2.2.2.2 ∧
    plain = ok (.Ok wait,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,()) ∧
    FindKnownPost nodes c M B heap self qs As known.paths.val known.index
      ((match wait with | none => .Ok () | some p => .Err p),
        r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1)

/-- `find_known`: the instances on the known paths are found. A memo that has more finds the
instance at every path that is followed (`href`). -/
theorem find_known_loop_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {self : eval.paths.NamedPaths} {qs : List Usize} {As : List FAbs}
    (hF : FoundRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) self.index
      self.found.val qs As)
    {B : Nat} {S : Type} {ops : plan.premises.TableBuffer S eval.outcome.Place}
    (model : RouteModel ops B) {state : S} (active : model.live state) {walk : eval.paths.PathBuffer S} {slot : plan.typing.Slot S eval.paths.Found}
    {app : eval.steps.ApplicationBuffer S} {frames : eval.cells.FrameBuffer S} {limit : Nat}
    (storage : FindStorage walk slot app frames limit model.live model.stopped)
    (fits : B ≤ limit)
    (budget : heap.cells.val.length + c.requestPaths ≤ limit + self.found.val.length)
    (hB : ∀ q ∈ qs, q.val < B)
    (hroom : heap.cells.val.length + 2 * B + 4 ≤ Usize.max)
    {M' : Memo} (hle : (Memo.ofEntries es).Le M') (known : eval.given.KnownPaths)
    (href : ∀ kp0 ∈ known.paths.val, ∀ t, followedOf kp0 = some t →
      ∃ K, PathRep heap t.val K ∧ t.val < B ∧ K ∈ c.reqPaths ∧ ∃ I R, InstanceAt c M' K I R) :
    NamedPaths.find_known_loop ops walk slot app frames self ctx.program ctx.annotations ctx.tables ctx.request
      heap memo known state 0#usize ⦃ r =>
      FindResult model ctx.program.exprs.nodes.val c (Memo.ofEntries es) heap self qs As known
        (NamedPaths.find_known_loop directReads plainPaths foundSlot foundInstances directFrames
          self ctx.program ctx.annotations ctx.tables
          ctx.request heap memo known () 0#usize) r ⦄ := by
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    let start := NamedPaths.find_known_loop directReads plainPaths foundSlot foundInstances directFrames
          self ctx.program ctx.annotations ctx.tables
      ctx.request heap memo known () 0#usize
    unfold NamedPaths.find_known_loop
    apply loop.spec_decr_nat
      (measure := fun (q : NamedPaths × eval.heap.Heap × eval.given.KnownPaths × S × Usize) =>
        known.paths.val.length - q.2.2.2.2.val)
      (inv := fun q => model.live q.2.2.2.1 ∧
        start = NamedPaths.find_known_loop directReads plainPaths foundSlot foundInstances directFrames
          q.1 ctx.program ctx.annotations ctx.tables
          ctx.request q.2.1 memo q.2.2.1 () q.2.2.2.2 ∧
        FindKnownInv ctx.program.exprs.nodes.val c (Memo.ofEntries es) B heap self qs As
          known.paths.val known.index (q.1,q.2.1,q.2.2.1,q.2.2.2.2))
    · rintro ⟨self1, heap1, kn, s, i⟩ ⟨live,replay,hi, hext, hwf, hsm, hpaths, hindex, hlen, hrest, hcells,
        qs', As', hF', hq, hA, hv, hB', hfill⟩
      simp only at live replay hi hext hwf hsm hpaths hindex hlen hrest hcells hF' hv hfill ⊢
      unfold NamedPaths.find_known_loop.body
      unfold NamedPaths.find_known_loop at replay
      rw [loop.eq_def] at replay
      simp only at replay
      rw [NamedPaths.find_known_loop.body] at replay
      simp only [hctx] at replay
      by_cases hlt : i < alloc.vec.Vec.len kn.paths
      · have hil : i.val < kn.paths.val.length := by simpa using hlt
        have hil0 : i.val < known.paths.val.length := by omega
        simp only [hlt, ite_true, hctx]
        have hkpe : kn.paths.val[i.val]? = some known.paths.val[i.val] := by
          have h1 := congrArg (fun l => l[0]?) hrest
          simpa [List.getElem?_drop, List.getElem?_eq_getElem hil0] using h1
        have hmem : known.paths.val[i.val] ∈ known.paths.val := List.getElem_mem _
        have hrest1 : ∀ x, (kn.paths.val.set i.val x).drop (i.val + 1) =
            known.paths.val.drop (i.val + 1) := by
          intro x
          rw [List.drop_set_of_lt (by omega)]
          have h1 := congrArg (List.drop 1) hrest
          simpa [List.drop_drop, Nat.add_comm] using h1
        have hrest0 : kn.paths.val.drop (i.val + 1) = known.paths.val.drop (i.val + 1) := by
          have h1 := congrArg (List.drop 1) hrest
          simpa [List.drop_drop, Nat.add_comm] using h1
        have htake0 : known.paths.val.take (i.val + 1) =
            known.paths.val.take i.val ++ [known.paths.val[i.val]] :=
          List.take_succ_eq_append_getElem hil0
        simp only [hlt,ite_true,followed_eq hkpe,bind_ok] at replay
        rw [followed_eq hkpe]
        simp only [bind_ok]
        obtain ⟨i2,advance,hi2⟩ := Lemma.Link.s1_spec_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have hi2 : i2.val = i.val + 1 := by simpa using hi2
        cases hfo : followedOf known.paths.val[i.val] with
        | none =>
          simp only [hfo,advance,bind_ok] at replay
          simp only [advance,bind_ok,spec_ok]
          refine ⟨⟨live,replay,by show i2.val ≤ known.paths.val.length; omega, hext, hwf, hsm, hpaths,
            hindex, hlen, ?_, hcells, qs', As', hF', hq, hA, hv, hB', ?_⟩, by omega⟩
          · rw [hi2]; exact hrest0
          · rw [hi2, htake0, List.take_succ_eq_append_getElem hil,
              (List.getElem?_eq_some_iff.mp hkpe).2]
            exact List.rel_append hfill
              (.cons ⟨rfl, rfl, rfl, by rw [hfo]; exact ⟨rfl, rfl⟩⟩ .nil)
        | some t =>
          simp only []
          obtain ⟨K, hpK, htB, hK, I, R, hI⟩ := href _ hmem t hfo
          have hE1 : StepEnvCore ctx heap1 c memo es := Lemma.Link.ga_stepEnv_ext hE hext hwf
          have hlenq : qs'.length ≤ B := held_length_le hF'.ix.nodup hB'
          have hfl : self1.found.val.length ≤ B := by rw [← hF'.lenq]; exact hlenq
          obtain ⟨⟨decision,self2,heap2,s1⟩,call,post⟩ :=
            Lemma.Link.s1_spec_exists (find_ok hE1 hF' hB' (by omega)
              (gv_pathRep_ext hext hpK) htB hK hle hI storage live fits (by omega))
          simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          cases decision with
          | Err reason =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,FindResult]
            exact ⟨post.1,heapExtends_trans hext post.2.1,post.2.2⟩
          | Ok r1 =>
          obtain ⟨live1,find,hp2,hext2,hwf2,hsm2,qs2,As2,hF2,hq2,hA2,hv2,hB2,hres⟩ := post
          simp only at find
          simp only at hp2 hext2 hwf2 hsm2 hF2 hv2 hres
          simp only [hfo,find,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at replay
          cases r1 with
          | Err p =>
            obtain ⟨hc2, πp, hpl, hnone, hall⟩ := hres
            have hpost : FindKnownPost ctx.program.exprs.nodes.val c (Memo.ofEntries es) B heap
                self qs As known.paths.val known.index
                (core.result.Result.Err p, self2, heap2, kn.index, kn.paths) :=
              ⟨heapExtends_trans hext hext2, hwf2, fun h => hsm2 (hsm h), hp2.trans hpaths,
                hindex, qs2, As2, hF2, hq.trans hq2, hA.trans hA2, hv.trans hv2, hB2,
                by dsimp only at hc2 ⊢; omega, πp, K, hpl, hnone, ⟨_, hmem, t, hfo, hpK⟩, hall⟩
            simp only [bind_ok] at replay
            simp only [bind_ok,spec_ok]
            exact ⟨live1,replay,hpost⟩
          | Ok k =>
            obtain ⟨hc2, A2, hA2k, hA2K⟩ := hres
            have hkl : k.val < self2.found.val.length := by
              rw [← hF2.lenA]; exact (List.getElem?_eq_some_iff.mp hA2k).1
            have hfk : self2.found.val[k.val]? = some self2.found.val[k.val] :=
              List.getElem?_eq_getElem hkl
            have hklq : k.val < qs2.length := by rw [hF2.lenq]; exact hkl
            have hqk : qs2[k.val]? = some qs2[k.val] := List.getElem?_eq_getElem hklq
            obtain ⟨e1, -, e3, -, -, -⟩ := hF2.ent _ _ _ _ hqk hfk hA2k
            rw [hA2K] at e1
            have hqt : qs2[k.val] = t := UScalar.eq_of_val_eq
              (given_pathRep_inj hwf2 e1 (gv_pathRep_ext hext2 (gv_pathRep_ext hext hpK)))
            have hroomA : A2.2.2.length ≤ 2 * B := by
              have h1 := gv_instanceAt_length e3
              have h2 := instKey_length_le A2.1
              have h3 := pathRep_length_le hwf2 e1
              rw [hA2K] at h1 h2
              have h5 := hB2 _ (List.mem_of_getElem? hqk)
              omega
            rw [hqt] at hqk
            obtain ⟨⟨result,next⟩,checked,readPost⟩ := Lemma.Link.s1_spec_exists
              (reads_to_spec model live1 hF2 hA2k (by omega) hroomA)
            simp only [checked,bind_ok,uncurry]
            cases result with
            | Err reason =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from,FindResult]
              exact ⟨readPost,heapExtends_trans hext hext2,hwf2⟩
            | Ok rd =>
            obtain ⟨live',hrd,_,direct⟩ := readPost
            obtain ⟨⟨kpx,back⟩,get,hkp,hback⟩ := Lemma.Link.s1_spec_exists
              (alloc.vec.Vec.index_mut_usize_spec kn.paths i hil)
            subst hback
            let changed := kn.paths.set i {kpx with «instance» := some self2.found.val[k.val].instance}
            obtain ⟨⟨kp1,back1⟩,get1,hkp1,hback1⟩ := Lemma.Link.s1_spec_exists
              (alloc.vec.Vec.index_mut_usize_spec changed i (by simp [changed,hil]))
            subst hback1
            unfold changed at get1 hkp1
            simp only [direct,uncurry,bind_ok,
              HeapSpec.vec_index_ok hfk,alloc.vec.Vec.index_mut_slice_index,get,get1,advance] at replay
            simp only [uncurry,bind_ok,HeapSpec.vec_index_ok hfk,
              alloc.vec.Vec.index_mut_slice_index,get,get1,advance,spec_ok]
            have hkpx : kpx = known.paths.val[i.val] := by
              rw [hkp, (List.getElem?_eq_some_iff.mp hkpe).2]
            have hkp1' : kp1 = eval.given.KnownPath.mk kpx.path kpx.site kpx.class
                (some self2.found.val[k.val].instance) kpx.reads := by
              rw [hkp1]; simp
            subst hkp1'
            refine ⟨⟨live', replay, by show i2.val ≤ known.paths.val.length; omega,
              heapExtends_trans hext hext2, hwf2, fun h => hsm2 (hsm h),
              hp2.trans hpaths, hindex, by simp [hlen], ?_, by dsimp only at hc2 ⊢; omega, qs2,
              As2, hF2, hq.trans hq2, hA.trans hA2, hv.trans hv2, hB2, ?_⟩, by omega⟩
            · simp only [alloc.vec.Vec.set_val_eq, List.set_set, hi2]
              exact hrest1 _
            · simp only [alloc.vec.Vec.set_val_eq, List.set_set, hi2]
              rw [htake0, take_set_succ _ _ _ hil]
              refine List.rel_append (hfill.imp fun _ _ h => h.mono hv2 hq2) (.cons ?_ .nil)
              rw [← hkpx]
              refine ⟨rfl, rfl, rfl, ?_⟩
              rw [hkpx, hfo]
              exact ⟨k.val, _, hqk, hfk, rfl, hrd⟩
      · simp only [hlt, ite_false, spec_ok]
        have hil : kn.paths.val.length ≤ i.val := by simpa using hlt
        have hie : i.val = known.paths.val.length := by omega
        simp only [hlt,ite_false,bind_ok] at replay
        refine ⟨live,replay,hext, hwf, hsm, hpaths, hindex, qs', As', hF', hq, hA, hv, hB', hcells, ?_⟩
        have h1 : known.paths.val.take i.val = known.paths.val := by rw [hie]; simp
        have h2 : kn.paths.val.take i.val = kn.paths.val := by rw [hie, ← hlen]; simp
        rw [h1, h2] at hfill
        exact hfill
    · exact ⟨active,rfl,by simp, heapExtends_refl _, hE.2.1.2.2.1, id, rfl, rfl, rfl, rfl, le_refl _, qs,
        As, hF, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, hB, by simp⟩

/-- The same traversal returns the same dependency or the same filled
table on every granting host. A refusal retains the actual heap prefix. -/
def Routed (c : Ctx) (bound : Nat) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (self : NamedPaths) (valid : Bool) (paths : eval.given.KnownPaths)
    (answer : core.result.Result eval.given.KnownPaths eval.outcome.Place)
    (cache : NamedPaths) (out : eval.heap.Heap) : Prop :=
  ∀ {S : Type} {ops : plan.premises.TableBuffer S eval.outcome.Place}
    (model : RouteModel ops bound) {walk : eval.paths.PathBuffer S} {slot : plan.typing.Slot S eval.paths.Found}
    {app : eval.steps.ApplicationBuffer S} {frames : eval.cells.FrameBuffer S} {limit : Nat}
    {state : S}, FindStorage walk slot app frames limit model.live model.stopped → bound ≤ limit →
    heap.cells.val.length + c.requestPaths ≤ limit + self.found.val.length → model.live state → ∃ next,
    (NamedPaths.try_known_value ops walk slot app frames self ctx heap memo valid paths state =
      ok (.Ok answer,cache,out,next) ∧ model.live next) ∨
    ∃ reason held partialHeap, NamedPaths.try_known_value ops walk slot app frames self ctx heap memo valid paths state =
      ok (.Err reason,held,partialHeap,next) ∧ model.stopped next reason ∧
      HeapExtends heap partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap

theorem find_known_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {self : eval.paths.NamedPaths} {qs : List Usize} {As : List FAbs}
    (hF : FoundRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) self.index
      self.found.val qs As)
    {B : Nat} (hB : ∀ q ∈ qs, q.val < B)
    (hroom : heap.cells.val.length + 2 * B + 4 ≤ Usize.max)
    {M' : Memo} (hle : (Memo.ofEntries es).Le M') (known : eval.given.KnownPaths)
    (href : ∀ kp0 ∈ known.paths.val, ∀ t, followedOf kp0 = some t →
      ∃ K, PathRep heap t.val K ∧ t.val < B ∧ K ∈ c.reqPaths ∧ ∃ I R, InstanceAt c M' K I R) :
    ∃ (wait : Option eval.outcome.Place) (dst : NamedPaths) (out : eval.heap.Heap) (found : eval.given.KnownPaths),
      let answer : core.result.Result eval.given.KnownPaths eval.outcome.Place :=
        match wait with | none => .Ok found | some p => .Err p
      self.known_value ctx heap memo true known = ok (answer,dst,out) ∧
      Routed c B ctx heap memo self true known answer dst out ∧
      FindKnownPost ctx.program.exprs.nodes.val c (Memo.ofEntries es) B heap self qs As
        known.paths.val known.index
        ((match wait with | none => .Ok () | some p => .Err p),dst,out,found.index,found.paths) := by
  obtain ⟨⟨decision,dst,out,idx,entries,next⟩,plain,post⟩ := Lemma.Link.s1_spec_exists
    (find_known_loop_ok hE hF (directRoutes (bound := B)) (state := ()) trivial
      (directFind (heap.cells.val.length + c.requestPaths + B)) (by omega) (by omega) hB hroom hle known href)
  cases decision with
  | Err reason => exact False.elim post.1
  | Ok wait =>
    refine ⟨wait,dst,out,⟨idx,entries⟩,?_,?_,post.2.2⟩
    · unfold directReads at plain
      cases wait <;> simp [NamedPaths.known_value,NamedPaths.try_known_value,
        NamedPaths.find_known,plain,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
    · intro S ops model walk slot app frames limit state storage fits budget live
      obtain ⟨⟨result,cache,heap1,index,paths,t⟩,run,cost⟩ := Lemma.Link.s1_spec_exists
        (find_known_loop_ok hE hF model live storage fits budget hB hroom hle known href)
      refine ⟨t,?_⟩
      cases result with
      | Err reason =>
        refine .inr ⟨reason,cache,heap1,?_,cost⟩
        simp [NamedPaths.try_known_value,NamedPaths.find_known,run,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok v =>
        obtain ⟨ready,equal,_⟩ := cost
        simp only at equal
        rw [plain] at equal
        cases ok_injective equal
        refine .inl ⟨?_,ready⟩
        cases wait <;> simp [NamedPaths.try_known_value,NamedPaths.find_known,run,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]

end Lemma.Machine
