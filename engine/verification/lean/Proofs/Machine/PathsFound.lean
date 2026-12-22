module
public import Proofs.Machine.FindStorage
public import Proofs.Encode.Request
public import Proofs.Machine.Env
public import Proofs.Paths.At
public import Proofs.Steps.GivenAmountBase

/-! What `NamedPaths` has found of the paths that supplied values name (`FoundRep`), and
`NamedPaths::find`, which follows a path from the nearest path above it that is found. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode
  Lemma.Link.PathsSpec

/-- What a path found stands for: its key, the instance found for it, and the places read to find
it. -/
abbrev FAbs := Key × Instance × List Place

/-- What is found: the paths `qs`, in the order they were found, each with the instance found for
its key (`instKey`) in the memo and the places read to find it. The first is the empty path. Every
other path is a path found before it and one part, and reads what that path reads and the places
of the part. -/
structure FoundRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : Ctx) (M : Memo)
    (ix : eval.paths.PathIndex) (found : List eval.paths.Found) (qs : List Usize)
    (As : List FAbs) : Prop where
  ix : IxRep ix qs
  lenq : qs.length = found.length
  lenA : As.length = found.length
  ent : ∀ (t : Nat) (q : Usize) (f : eval.paths.Found) (A : FAbs), qs[t]? = some q →
    found[t]? = some f → As[t]? = some A →
    PathRep heap q.val A.1 ∧ A.1 ∈ c.reqPaths ∧ InstanceAt c M (instKey A.1) A.2.1 A.2.2 ∧
    InstanceRep nodes heap f.instance.val A.2.1 ∧ (t = 0 → A.1 = [] ∧ A.2.2 = []) ∧
    (0 < t → f.above.val < t ∧ ∃ A0 s rr, As[f.above.val]? = some A0 ∧ A.1 = A0.1 ++ [s] ∧
      A.2.2 = A0.2.2 ++ rr ∧ List.Forall₂ (PlaceRep nodes heap) f.reads.val rr)

/-- Distinct keys that a request names are at most the paths of the request. -/
theorem nodup_reqPaths_le {c : Ctx} (hR : c.RequestRepresentable) {ks : List Key}
    (hn : ks.Nodup) (hs : ∀ k ∈ ks, k ∈ c.reqPaths) : ks.length ≤ c.requestPaths := by
  have hfin : c.reqPaths.Finite := Encode.reqPaths_finite hR
  have hsub : (↑ks.toFinset : Set Key) ⊆ c.reqPaths := fun k hk => hs k (by simpa using hk)
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn] at this
  exact this

/-- The paths found are paths of the request, each found once. -/
theorem FoundRep.length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx}
    {M : Memo} {ix : eval.paths.PathIndex} {found : List eval.paths.Found} {qs : List Usize}
    {As : List FAbs} (h : FoundRep nodes heap c M ix found qs As) (hw : WfHeap nodes heap)
    (hR : c.RequestRepresentable) : found.length ≤ c.requestPaths := by
  have key : ∀ (i : Nat) (A : FAbs), As[i]? = some A → ∃ q : Usize, qs[i]? = some q ∧
      PathRep heap q.val A.1 ∧
      A.1 ∈ c.reqPaths := by
    intro i A hA
    have hi : i < As.length := (List.getElem?_eq_some_iff.mp hA).1
    have hif : i < found.length := by rw [← h.lenA]; exact hi
    have hiq : i < qs.length := by rw [h.lenq]; exact hif
    obtain ⟨hp, hr, -⟩ := h.ent i _ _ A (List.getElem?_eq_getElem hiq)
      (List.getElem?_eq_getElem hif) hA
    exact ⟨_, List.getElem?_eq_getElem hiq, hp, hr⟩
  have hn : (As.map (·.1)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    obtain ⟨q, hq, hp, -⟩ := key i _ (List.getElem?_eq_getElem hi)
    obtain ⟨q', hq', hp', -⟩ := key j _ (List.getElem?_eq_getElem hj)
    rw [hij] at hp
    have e : q = q' := UScalar.eq_of_val_eq (given_pathRep_inj hw hp hp')
    subst e
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1 h.ix.nodup).mp
      (hq.trans hq'.symm)
    exact Fin.ext this
  have := nodup_reqPaths_le hR hn (fun k hk => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hA
    exact (key i A hi).choose_spec.2.2)
  rw [List.length_map, h.lenA] at this
  exact this

variable {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap} {c : Ctx} {M M' : Memo}
  {ix : eval.paths.PathIndex} {found : List eval.paths.Found} {qs : List Usize} {As : List FAbs}

/-- What is found stays found when the heap grows and the memo gets entries. -/
theorem FoundRep.mono (h : FoundRep nodes heap c M ix found qs As) (he : HeapExtends heap heap')
    (hM : M.Le M') : FoundRep nodes heap' c M' ix found qs As := by
  refine ⟨h.ix, h.lenq, h.lenA, ?_⟩
  intro t q f A hq hf hA
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.ent t q f A hq hf hA
  refine ⟨gv_pathRep_ext he h1, h2, h3.mono hM, gv_instanceRep_ext he h4, h5, ?_⟩
  intro ht
  obtain ⟨h7, A0, s, rr, h8, h9, h10, h11⟩ := h6 ht
  exact ⟨h7, A0, s, rr, h8, h9, h10, gv_placesRep_ext he h11⟩

/-- The empty path is found first. -/
theorem FoundRep.zero_mem (hw : WfHeap nodes heap) (h : FoundRep nodes heap c M ix found qs As)
    (hne : found ≠ []) : 0#usize ∈ qs := by
  have hl : 0 < found.length := List.length_pos_iff.mpr hne
  have hlq : 0 < qs.length := by rw [h.lenq]; exact hl
  have hlA : 0 < As.length := by rw [h.lenA]; exact hl
  obtain ⟨h1, -, -, -, h5, -⟩ := h.ent 0 _ _ _ (List.getElem?_eq_getElem hlq)
    (List.getElem?_eq_getElem hl) (List.getElem?_eq_getElem hlA)
  rw [(h5 rfl).1] at h1
  have h0 : (qs[0]'hlq).val = 0 := given_pathRep_inj hw h1 (PathRep.nil hw.1)
  have : qs[0]'hlq = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
  rw [← this]
  exact List.getElem_mem _

/-- One path more is found: a path found and one part. -/
theorem FoundRep.snoc (h : FoundRep nodes heap c M ix found qs As) {ix' : eval.paths.PathIndex}
    {q : Usize} {f : eval.paths.Found} {Kn : Key} {J : Instance} {Rn : List Place} {A0 : FAbs}
    {g : Segment} {rr : List Place} (hix : IxRep ix' (qs ++ [q])) (hne : found ≠ [])
    (hp : PathRep heap q.val Kn) (hr : Kn ∈ c.reqPaths) (hat : InstanceAt c M (instKey Kn) J Rn)
    (hi : InstanceRep nodes heap f.instance.val J) (hab : f.above.val < found.length)
    (hA0 : As[f.above.val]? = some A0) (hk : Kn = A0.1 ++ [g]) (hrs : Rn = A0.2.2 ++ rr)
    (hrr : List.Forall₂ (PlaceRep nodes heap) f.reads.val rr) :
    FoundRep nodes heap c M ix' (found ++ [f]) (qs ++ [q]) (As ++ [(Kn, J, Rn)]) := by
  refine ⟨hix, by simp [h.lenq], by simp [h.lenA], ?_⟩
  intro t q' f' A hq hf hA
  by_cases ht : t < found.length
  · rw [List.getElem?_append_left (by rw [h.lenq]; exact ht)] at hq
    rw [List.getElem?_append_left ht] at hf
    rw [List.getElem?_append_left (by rw [h.lenA]; exact ht)] at hA
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.ent t q' f' A hq hf hA
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    intro ht0
    obtain ⟨h7, B0, s, rr', h8, h9, h10, h11⟩ := h6 ht0
    refine ⟨h7, B0, s, rr', ?_, h9, h10, h11⟩
    rw [List.getElem?_append_left (by rw [h.lenA]; omega)]
    exact h8
  · have hte : t = found.length := by
      have := (List.getElem?_eq_some_iff.mp hf).1
      simp at this
      omega
    subst hte
    rw [← h.lenq] at hq
    rw [← h.lenA] at hA
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hq hf hA
    subst hq hf hA
    have hl : 0 < found.length := List.length_pos_iff.mpr hne
    refine ⟨hp, hr, hat, hi, fun h0 => by omega, fun _ => ⟨hab, A0, g, rr, ?_, hk, hrs, hrr⟩⟩
    rw [List.getElem?_append_left (by rw [h.lenA]; exact hab)]
    exact hA0

/-- A path above a path that the request names is a path that the request names. -/
theorem reqPaths_prefix {c : Ctx} {K P : Key} (hK : K ∈ c.reqPaths) (hP : P <+: K) :
    P ∈ c.reqPaths := by
  rcases hK with rfl | ⟨k0, x, hx, hk⟩ | ⟨y, hy, n, fs, f, he, hf, hk⟩
  · exact .inl (List.prefix_nil.mp hP)
  · exact .inr (.inl ⟨k0, x, hx, hP.trans hk⟩)
  · exact .inr (.inr ⟨y, hy, n, fs, f, he, hf, hP.trans hk⟩)

/-- The steps of the way up from a path are cells at or before the path. -/
theorem WayRep.le_path {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {K : Key} {above : List (Usize × Usize × eval.heap.Seg)}
    (h : WayRep heap K above) {path : Usize} (hp : PathRep heap path.val K) :
    ∀ st ∈ above, st.1.val ≤ path.val := by
  intro st hst
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hst
  have hl : 0 < above.length := by
    have := (List.getElem?_eq_some_iff.mp hj).1; omega
  have h0 : above[0]? = some above[0] := List.getElem?_eq_getElem hl
  obtain ⟨h1, -⟩ := h.2 0 _ h0
  simp only [Nat.sub_zero, List.take_length] at h1
  have e0 : (above[0]'hl).1.val = path.val := given_pathRep_inj hw h1 hp
  rcases Nat.eq_zero_or_pos j with rfl | hjp
  · rw [h0] at hj
    obtain rfl := Option.some.inj hj
    omega
  · have := h.lt (j - 1) 0 _ st h0 (by rw [← hj]; congr 1; omega)
    omega

/-- What `find` gives, from the heap `heap` and what was found (`found`, `qs`, `As`): what is found
has grown, and it has the path, or the memo has not a place that every memo that finds the instance
at the path reads. A path found adds a cell at most, and a place needed one more. -/
def FindPost (nodes : List ir.program.Node) (c : Ctx) (M : Memo) (K : Key) (B : Nat)
    (heap : eval.heap.Heap) (found : List eval.paths.Found) (qs : List Usize) (As : List FAbs)
    (r : core.result.Result Usize eval.outcome.Place × eval.paths.PathIndex ×
      alloc.vec.Vec eval.paths.Found × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2.2.2 ∧ WfHeap nodes r.2.2.2 ∧ (CellsSmall heap → CellsSmall r.2.2.2) ∧
  ∃ qs' As', FoundRep nodes r.2.2.2 c M r.2.1 r.2.2.1.val qs' As' ∧ qs <+: qs' ∧ As <+: As' ∧
    found <+: r.2.2.1.val ∧ (∀ q ∈ qs', q.val < B) ∧
    match r.1 with
    | .Ok k => r.2.2.2.cells.val.length + found.length ≤
          heap.cells.val.length + r.2.2.1.val.length ∧
        ∃ A, As'[k.val]? = some A ∧ A.1 = K
    | .Err p => r.2.2.2.cells.val.length + found.length ≤
          heap.cells.val.length + r.2.2.1.val.length + 1 ∧
        ∃ πp, PlaceRep nodes r.2.2.2 p πp ∧ M πp = none ∧
          ∀ M2, M.Le M2 → ∀ i2 r2, InstanceAt c M2 K i2 r2 → πp ∈ r2

/-- What the loop of `find` keeps. -/
structure FindInv (nodes : List ir.program.Node) (c : Ctx) (M : Memo) (K : Key) (B : Nat)
    (heap0 : eval.heap.Heap) (found0 : List eval.paths.Found) (qs0 : List Usize)
    (As0 : List FAbs) (steps : List (Usize × Usize × eval.heap.Seg))
    (st : eval.paths.PathIndex × alloc.vec.Vec eval.paths.Found × eval.heap.Heap × Usize ×
      Usize) : Prop where
  le : st.2.2.2.2.val ≤ steps.length
  ext : HeapExtends heap0 st.2.2.1
  wf : WfHeap nodes st.2.2.1
  small : CellsSmall heap0 → CellsSmall st.2.2.1
  cells : st.2.2.1.cells.val.length + found0.length ≤
    heap0.cells.val.length + st.2.1.val.length
  ex : ∃ qs' As', FoundRep nodes st.2.2.1 c M st.1 st.2.1.val qs' As' ∧ qs0 <+: qs' ∧
    As0 <+: As' ∧ found0 <+: st.2.1.val ∧ (∀ q ∈ qs', q.val < B) ∧
    (∀ j stp, j < st.2.2.2.2.val → steps[j]? = some stp → stp.1 ∉ qs') ∧
    ∃ A, As'[st.2.2.2.1.val]? = some A ∧ A.1 = K.take (K.length - st.2.2.2.2.val)

/-- The loop of `find`: the steps of the way are followed from the path found. -/
theorem find_loop_ok {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap1 c memo es)
    (paths : eval.paths.Paths) {pi : eval.paths.PathIndex}
    {v : alloc.vec.Vec eval.paths.Found} {qs : List Usize} {As : List FAbs}
    (hF : FoundRep ctx.program.exprs.nodes.val heap1 c (Memo.ofEntries es) pi v.val qs As)
    {B : Nat} (hB : ∀ q ∈ qs, q.val < B)
    (hroom : heap1.cells.val.length + B + 3 ≤ Usize.max) {K : Key} (hK : K ∈ c.reqPaths)
    {M' : Memo} (hle : (Memo.ofEntries es).Le M') {Iref : Instance} {Rref : List Place}
    (href : InstanceAt c M' K Iref Rref)
    {steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)} (hway : WayRep heap1 K steps.val)
    (hnew : ∀ st ∈ steps.val, st.1 ∉ qs) (hsB : ∀ st ∈ steps.val, st.1.val < B) {k : Usize}
    {A : FAbs} (hk : As[k.val]? = some A) (hAk : A.1 = K.take (K.length - steps.val.length))
    {S : Type} {walk : eval.paths.PathBuffer S} {slot : plan.typing.Slot S eval.paths.Found}
    {app : eval.steps.ApplicationBuffer S} {frames : eval.cells.FrameBuffer S}
    {live : S → Prop} {stopped : S → eval.storage.Stop → Prop} {limit : Nat}
    (model : FindStorage walk slot app frames limit live stopped) {state : S} (active : live state) (fits : B ≤ limit)
    (budget : heap1.cells.val.length + c.requestPaths ≤ limit + v.val.length) :
    eval.paths.NamedPaths.find_loop1 walk slot frames paths pi v ctx.program ctx.annotations
      ctx.tables ctx.request heap1 memo state k steps steps.len ⦃ r =>
      match r.1 with
      | .Err reason => stopped r.2.2.2.2 reason ∧ HeapExtends heap1 r.2.2.2.1 ∧
          WfHeap ctx.program.exprs.nodes.val r.2.2.2.1
      | .Ok answer => live r.2.2.2.2 ∧
          eval.paths.NamedPaths.find_loop1 plainPaths foundSlot directFrames paths pi v
            ctx.program ctx.annotations ctx.tables ctx.request heap1 memo () k steps steps.len =
            ok (.Ok answer,r.2.1,r.2.2.1,r.2.2.2.1,()) ∧
          FindPost ctx.program.exprs.nodes.val c (Memo.ofEntries es) K B heap1 v.val qs As
            (answer,r.2.1,r.2.2.1,r.2.2.2.1) ⦄ := by
  have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
  have hKl : steps.val.length ≤ K.length := hway.1
  let start := eval.paths.NamedPaths.find_loop1 plainPaths foundSlot directFrames paths pi v
    ctx.program ctx.annotations ctx.tables ctx.request heap1 memo () k steps steps.len
  unfold eval.paths.NamedPaths.find_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : eval.paths.PathIndex × alloc.vec.Vec eval.paths.Found ×
      eval.heap.Heap × S × Usize × Usize) => q.2.2.2.2.2.val)
    (inv := fun q => live q.2.2.2.1 ∧
      start = eval.paths.NamedPaths.find_loop1 plainPaths foundSlot directFrames paths q.1 q.2.1
        ctx.program ctx.annotations ctx.tables ctx.request q.2.2.1 memo () q.2.2.2.2.1 steps q.2.2.2.2.2 ∧
      FindInv ctx.program.exprs.nodes.val c (Memo.ofEntries es) K B heap1 v.val qs As
        steps.val (q.1,q.2.1,q.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2))
  · rintro ⟨pi1, v1, heap2, s0, k1, i⟩ ⟨here,replay,hi, hext, hwf, hsm, hcells, qs', As', hF', hq, hA, hv, hB',
      hnew', A1, hk1, hA1⟩
    simp only at here replay hi hext hwf hsm hcells hF' hv hnew' hk1 hA1 ⊢
    unfold eval.paths.NamedPaths.find_loop1.body
    unfold eval.paths.NamedPaths.find_loop1 at replay
    rw [loop.eq_def] at replay
    simp only at replay
    rw [eval.paths.NamedPaths.find_loop1.body] at replay
    by_cases hpos : i > 0#usize
    · simp only [hpos, ite_true, hctx]
      have hip : 0 < i.val := by scalar_tac
      obtain ⟨i1, hi1e, hi1⟩ := gv_sub1 i (by omega)
      have hlt : i1.val < steps.val.length := by omega
      have hidx : steps.val[i1.val]? = some steps.val[i1.val] := List.getElem?_eq_getElem hlt
      generalize hst : steps.val[i1.val] = stp at hidx
      obtain ⟨pth, bef, s⟩ := stp
      obtain ⟨hw1, hw2, -, ⟨g, hg, hsg⟩, -, -⟩ := hway.2 i1.val _ hidx
      simp only at hw1 hw2 hsg
      have h2 : K.length - (i1.val + 1) = K.length - i.val := by omega
      rw [h2] at hg hw2
      obtain ⟨hn, hgn⟩ := List.getElem?_eq_some_iff.mp hg
      have hP : K.take (K.length - i1.val) = K.take (K.length - i.val) ++ [g] := by
        have h1 : K.length - i1.val = (K.length - i.val) + 1 := by omega
        rw [h1, List.take_succ_eq_append_getElem hn, hgn]
      rw [hP] at hw1
      have hpre : K.take (K.length - i.val) ++ [g] <+: K := by
        rw [← hP]; exact List.take_prefix _ _
      have hk1l : k1.val < v1.val.length := by
        rw [← hF'.lenA]; exact (List.getElem?_eq_some_iff.mp hk1).1
      have hfk : v1.val[k1.val]? = some v1.val[k1.val] := List.getElem?_eq_getElem hk1l
      obtain ⟨qk, hqk⟩ : ∃ qk, qs'[k1.val]? = some qk :=
        ⟨_, List.getElem?_eq_getElem (by rw [hF'.lenq]; exact hk1l)⟩
      obtain ⟨-, -, e3, e4, -, -⟩ := hF'.ent _ _ _ _ hqk hfk hk1
      rw [hA1] at e3
      have hE2 : StepEnvCore ctx heap2 c memo es := Lemma.Link.ga_stepEnv_ext hE hext hwf
      have hlenq : qs'.length ≤ B := held_length_le hF'.ix.nodup hB'
      have hvl : v1.val.length ≤ B := by rw [← hF'.lenq]; exact hlenq
      have hroom2 : heap2.cells.val.length + 2 ≤ Usize.max := by omega
      have roomNow : heap2.cells.val.length ≤ limit := by
        have := hF'.length_le hwf hE.2.2.1.2.2.1
        omega
      have frame : FrameAt frames live stopped s0 heap2 :=
        fun inst owner f out made => model.frame here _ _ _ _ _ hroom2 roomNow made
      obtain ⟨r, heap3, hrun, delivery, hext3, hlen3, hwf3, hsm3, hres⟩ :=
        follow_ok hE2 hroom2 (self := { paths := paths, index := pi1, found := v1 }) hfk e3 e4
          (gv_pathRep_ext hext hw1) (gv_pathRep_ext hext hw2) hsg hle href hpre here frame
      simp only [hpos,ite_true,hctx,hi1e,bind_ok,Lemma.Link.HeapSpec.vec_index_ok hidx,hrun,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch] at replay
      simp only [hi1e,bind_ok,Lemma.Link.HeapSpec.vec_index_ok hidx]
      obtain ⟨s1,⟨call,grant⟩ | ⟨reason,call,deny⟩⟩ := delivery
      case inr =>
        simp [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,spec_ok]
        exact ⟨deny,hext,hwf⟩
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases r with
      | Err p =>
        obtain ⟨πp, hpl, hnone, hall⟩ := hres
        have hpost : FindPost ctx.program.exprs.nodes.val c (Memo.ofEntries es) K B heap1 v.val qs
            As (core.result.Result.Err p, pi1, v1, heap3) :=
          ⟨heapExtends_trans hext hext3, hwf3, fun h => hsm3 (hsm h), qs', As',
            hF'.mono hext3 (fun _ _ h => h), hq, hA, hv, hB', by dsimp only; omega, πp, hpl,
            hnone, hall⟩
        simp only [bind_ok] at replay
        exact (spec_ok _).mpr ⟨grant,replay,hpost⟩
      | Ok fn =>
        obtain ⟨hab, J, rr, hatJ, hiJ, hrrJ⟩ := hres
        have hnotin : pth ∉ qs' := hnew' i1.val _ (by omega) hidx
        obtain ⟨⟨b, pi2⟩, hins, -, hpi2⟩ := spec_imp_exists
          (ix_insert hF'.ix pth (alloc.vec.Vec.len v1) hnotin (by omega)
            (by rw [alloc.vec.Vec.len_val]; exact hF'.lenq.symm))
        simp only at hpi2
        obtain ⟨v2, hv2e, hv2⟩ := gv_push_ok v1 fn (by omega)
        have len := hvl.trans fits
        rcases model.insert grant hF'.ix hF'.lenq len (by omega) hins hv2e with
          ⟨s2,s3,registered,stored,alive⟩ | ⟨why,s2,held,registered,stop⟩ |
          ⟨why,s2,s3,held,registered,stored,stop⟩
        case inr.inl =>
          simp [registered,uncurry,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,spec_ok]
          exact ⟨stop,heapExtends_trans hext hext3,hwf3⟩
        case inr.inr =>
          simp [registered,stored,uncurry,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,spec_ok]
          exact ⟨stop,heapExtends_trans hext hext3,hwf3⟩
        simp only [registered,stored,uncurry,bind_ok,spec_ok]
        simp only [plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.register,
          plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,uncurry,bind_ok,
          hins,hv2e] at replay
        have hpthB : pth.val < B := hsB _ (List.mem_of_getElem? hidx)
        refine ⟨⟨alive,replay,by dsimp only; omega, heapExtends_trans hext hext3, hwf3,
          fun h => hsm3 (hsm h), ?_, qs' ++ [pth],
          As' ++ [(K.take (K.length - i.val) ++ [g], J, A1.2.2 ++ rr)], ?_,
          hq.trans (List.prefix_append _ _), hA.trans (List.prefix_append _ _), ?_, ?_, ?_,
          (K.take (K.length - i.val) ++ [g], J, A1.2.2 ++ rr), ?_, ?_⟩, by omega⟩
        · dsimp only
          rw [hv2]
          simp only [List.length_append, List.length_singleton]
          omega
        · dsimp only
          rw [hv2]
          refine FoundRep.snoc (hF'.mono hext3 (fun _ _ h => h)) hpi2
            (List.ne_nil_of_length_pos (by omega)) (gv_pathRep_ext hext3 (gv_pathRep_ext hext hw1))
            (reqPaths_prefix hK hpre) hatJ hiJ (by rw [hab]; exact hk1l) (by rw [hab]; exact hk1)
            (by rw [hA1]) rfl hrrJ
        · dsimp only
          rw [hv2]
          exact hv.trans (List.prefix_append _ _)
        · intro q hq'
          rcases List.mem_append.mp hq' with hq' | hq'
          · exact hB' q hq'
          · rw [List.mem_singleton.mp hq']; exact hpthB
        · intro j stp hj hjs hmem
          have hj' : j < i1.val := hj
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hnew' j stp (by omega) hjs hmem
          · exact hway.ne hj' hjs hidx (List.mem_singleton.mp hmem).symm
        · dsimp only
          have hvA : (alloc.vec.Vec.len v1).val = As'.length := by
            rw [alloc.vec.Vec.len_val]; exact hF'.lenA.symm
          rw [hvA]
          simp
        · dsimp only
          exact hP.symm
    · simp only [hpos, ite_false, spec_ok]
      have hi0 : i.val = 0 := by scalar_tac
      simp only [hpos,ite_false,bind_ok] at replay
      refine ⟨here,replay,hext, hwf, hsm, qs', As', hF', hq, hA, hv, hB', hcells, A1, hk1, ?_⟩
      rw [hA1, hi0]
      simp
  · exact ⟨active,rfl,by simp, heapExtends_refl _, hE.2.1.2.2.1, id, le_refl _, qs, As, hF,
      List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, hB,
      fun j stp _ h => hnew _ (List.mem_of_getElem? h), A, hk, by simpa using hAk⟩

/-- What `find` gives from a heap is what it gives from a heap before it. -/
theorem FindPost.trans {nodes : List ir.program.Node} {c : Ctx} {M : Memo} {K : Key} {B : Nat}
    {heap heap1 : eval.heap.Heap} {found found1 : List eval.paths.Found} {qs qs1 : List Usize}
    {As As1 : List FAbs}
    {r : core.result.Result Usize eval.outcome.Place × eval.paths.PathIndex ×
      alloc.vec.Vec eval.paths.Found × eval.heap.Heap}
    (he : HeapExtends heap heap1) (hs : CellsSmall heap → CellsSmall heap1) (hq : qs <+: qs1)
    (hA : As <+: As1) (hf : found <+: found1)
    (hc : heap1.cells.val.length + found.length ≤ heap.cells.val.length + found1.length)
    (h : FindPost nodes c M K B heap1 found1 qs1 As1 r) :
    FindPost nodes c M K B heap found qs As r := by
  obtain ⟨r1, pi, v, heap2⟩ := r
  obtain ⟨h1, h2, h3, qs', As', h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨heapExtends_trans he h1, h2, fun x => h3 (hs x), qs', As', h4, hq.trans h5,
    hA.trans h6, hf.trans h7, h8, ?_⟩
  cases r1 with
  | Ok k => exact ⟨by have := h9.1; dsimp only at this ⊢; omega, h9.2⟩
  | Err p => exact ⟨by have := h9.1; dsimp only at this ⊢; omega, h9.2⟩

/-- `NamedPaths::find`: the position of a path in what is found, when a memo that has more finds
the instance at the path (`href`), or a place that every such memo reads and the memo has not. -/
theorem find_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {self : eval.paths.NamedPaths} {qs : List Usize} {As : List FAbs}
    (hF : FoundRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) self.index
      self.found.val qs As)
    {B : Nat} (hB : ∀ q ∈ qs, q.val < B) (hroom : heap.cells.val.length + B + 4 ≤ Usize.max)
    {path : Usize} {K : Key} (hp : PathRep heap path.val K) (hpB : path.val < B)
    (hK : K ∈ c.reqPaths) {M' : Memo} (hle : (Memo.ofEntries es).Le M') {Iref : Instance}
    {Rref : List Place} (href : InstanceAt c M' K Iref Rref)
    {S : Type} {walk : eval.paths.PathBuffer S} {slot : plan.typing.Slot S eval.paths.Found}
    {app : eval.steps.ApplicationBuffer S} {frames : eval.cells.FrameBuffer S}
    {live : S → Prop} {stopped : S → eval.storage.Stop → Prop} {limit : Nat}
    (model : FindStorage walk slot app frames limit live stopped) {state : S} (active : live state) (fits : B ≤ limit)
    (budget : heap.cells.val.length + c.requestPaths ≤ limit + self.found.val.length) :
    eval.paths.NamedPaths.find walk slot app frames self ctx heap memo path state ⦃ r =>
      match r.1 with
      | .Err reason => stopped r.2.2.2 reason ∧ HeapExtends heap r.2.2.1 ∧
          WfHeap ctx.program.exprs.nodes.val r.2.2.1
      | .Ok answer => live r.2.2.2 ∧
          eval.paths.NamedPaths.find plainPaths foundSlot foundInstances directFrames
            self ctx heap memo path () = ok (.Ok answer,r.2.1,r.2.2.1,()) ∧
          r.2.1.paths = self.paths ∧
          FindPost ctx.program.exprs.nodes.val c (Memo.ofEntries es) K B heap self.found.val qs As
            (answer,r.2.1.index,r.2.1.found,r.2.2.1) ⦄ := by
  let resume := fun {T : Type} (paths : eval.paths.PathBuffer T) (store : plan.typing.Slot T eval.paths.Found)
      (frame : eval.cells.FrameBuffer T) (h : eval.heap.Heap) (base : eval.paths.NamedPaths) (s : T) => do
    let (answer,next) ← eval.paths.ascend_to_known paths h base.index 0#usize path s
    let step ← core.result.Result.Insts.CoreOpsTry.branch answer
    match step with
    | core.ops.control_flow.ControlFlow.Continue pair =>
      let (k,steps) := pair
      let (r,pi,v,h1,t) ← eval.paths.NamedPaths.find_loop1 paths store frame base.paths base.index
        base.found ctx.program ctx.annotations ctx.tables ctx.request h memo next k steps steps.len
      ok (r,{base with index := pi, found := v},h1,t)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let fail ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (core.result.Result Usize eval.outcome.Place) (core.convert.FromSame eval.storage.Stop) residual
      ok (fail,base,h,next)
  have rest : ∀ (heap1 : eval.heap.Heap) (pi : eval.paths.PathIndex)
      (v : alloc.vec.Vec eval.paths.Found) (qs1 : List Usize) (As1 : List FAbs) (s : S),
      StepEnvCore ctx heap1 c memo es →
      FoundRep ctx.program.exprs.nodes.val heap1 c (Memo.ofEntries es) pi v.val qs1 As1 →
      v.val ≠ [] → (∀ q ∈ qs1, q.val < B) → heap1.cells.val.length + B + 3 ≤ Usize.max →
      PathRep heap1 path.val K → live s → heap1.cells.val.length + c.requestPaths ≤ limit + v.val.length →
      resume walk slot frames heap1 {self with index := pi,found := v} s ⦃ r =>
        match r.1 with
        | .Err reason => stopped r.2.2.2 reason ∧ HeapExtends heap1 r.2.2.1 ∧
            WfHeap ctx.program.exprs.nodes.val r.2.2.1
        | .Ok answer => live r.2.2.2 ∧
            resume plainPaths foundSlot directFrames heap1 {self with index := pi,found := v} () =
              ok (.Ok answer,r.2.1,r.2.2.1,()) ∧
            r.2.1.paths = self.paths ∧
            FindPost ctx.program.exprs.nodes.val c (Memo.ofEntries es) K B heap1 v.val qs1 As1
              (answer,r.2.1.index,r.2.1.found,r.2.2.1) ⦄ := by
    intro heap1 pi v qs1 As1 s hE1 hF1 hne hB1 hroom1 hp1 here cap
    have hwf1 : WfHeap ctx.program.exprs.nodes.val heap1 := hE1.2.1.2.2.1
    have few := hF1.length_le hwf1 hE1.2.2.1.2.2.1
    obtain ⟨index,_,granted,alive,deny⟩ := model.cache here
    obtain ⟨⟨route,t⟩,call,post⟩ := Lemma.Link.s1_spec_exists
      (ascend_spec index granted hwf1 (· ∈ qs1) (fun p i => qs1[i.val]? = some p)
        (ix_get hF1.ix) (hF1.zero_mem hwf1 hne) path K hp1 (by omega))
    simp [resume,call,core.result.Result.Insts.CoreOpsTry.branch]
    cases route with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact ⟨deny t reason post,heapExtends_refl _,hwf1⟩
    | Ok val =>
    obtain ⟨k,steps⟩ := val
    obtain ⟨ready,plain,hway,hnew,p0,hp0,hp0r,_⟩ := post
    simp only at hway hnew hp0 hp0r
    have hkl : k.val < qs1.length := (List.getElem?_eq_some_iff.mp hp0).1
    have hklA : k.val < As1.length := by rw [hF1.lenA, ← hF1.lenq]; exact hkl
    have hklf : k.val < v.val.length := by rw [← hF1.lenq]; exact hkl
    have hkA : As1[k.val]? = some As1[k.val] := List.getElem?_eq_getElem hklA
    have hkf : v.val[k.val]? = some v.val[k.val] := List.getElem?_eq_getElem hklf
    obtain ⟨e1, -⟩ := hF1.ent _ _ _ _ hp0 hkf hkA
    have hAk := Lists.pathFun e1 _ hp0r
    obtain ⟨⟨decision,ix,dst,out,u⟩,ran,done⟩ := Lemma.Link.s1_spec_exists
      (find_loop_ok hE1 self.paths hF1 hB1 hroom1 hK hle href hway hnew
        (fun st hst => lt_of_le_of_lt (WayRep.le_path hwf1 hway hp1 st hst) hpB) hkA hAk
        model (alive _ ready) fits cap)
    simp [ran,plain,spec_ok]
    cases decision with
    | Err reason => exact done
    | Ok answer =>
      obtain ⟨paid,run,holds⟩ := done
      simp only at run
      simp [run]
      exact ⟨paid,holds⟩
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, -⟩ := id hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  have hemp : alloc.vec.Vec.is_empty self.found = ok (decide (self.found.length = 0)) := rfl
  unfold eval.paths.NamedPaths.find
  simp only [hemp, bind_ok]
  by_cases hz : self.found.length = 0
  · have hz' : self.found.val = [] := List.length_eq_zero_iff.mp hz
    have hqs : qs = [] := List.length_eq_zero_iff.mp (by rw [hF.lenq, hz']; rfl)
    have hAs : As = [] := List.length_eq_zero_iff.mp (by rw [hF.lenA, hz']; rfl)
    subst hqs hAs
    obtain ⟨-, -, hrt, -⟩ := hP
    have hp0 : PathRep heap (0#usize).val [] := PathRep.nil hWH.1
    obtain ⟨inst, heap2, hmk, hext2, hlen2, hwf2, hinst, hsm2⟩ :=
      gv_make_instance_small hI hWH (by omega) hrt hp0 (d := ctx.program.root)
    obtain ⟨⟨b, pi1⟩, hins, -, hpi1⟩ := spec_imp_exists
      (ix_insert hF.ix 0#usize 0#usize (by simp) (by simp; scalar_tac) rfl)
    simp only at hpi1
    obtain ⟨v1, hv1e, hv1⟩ := gv_push_ok self.found
      ({ «instance» := inst, reads := .Empty, above := 0#usize } :
        eval.paths.Found) (by rw [hz']; simp; scalar_tac)
    rw [hz'] at hv1
    simp only [List.nil_append] at hv1 hpi1
    have hF1 : FoundRep ctx.program.exprs.nodes.val heap2 c (Memo.ofEntries es) pi1 v1.val
        [0#usize] [([], Instance.mk c.prog.root [] [], [])] := by
      refine ⟨hpi1, by rw [hv1]; rfl, by rw [hv1]; rfl, ?_⟩
      intro t q f A hq hf hA
      rw [hv1] at hf
      have ht : t = 0 := by
        have := (List.getElem?_eq_some_iff.mp hq).1
        simpa using this
      subst ht
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hf hA
      subst hq hf hA
      exact ⟨PathRep.nil hwf2.1, .inl rfl, by simpa using InstanceAt.root rfl, hinst,
        fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega)⟩
    have few : self.found.val.length = 0 := by rw [hz']; rfl
    obtain ⟨s1,⟨made,grant⟩ | ⟨reason,made,deny⟩⟩ :=
      model.root active _ _ _ _ (by omega) (by omega) hWH.inv.few.2.2.2.2.1 hmk
    case inr =>
      simp [hz,decide_true,made,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact ⟨deny,heapExtends_refl _,hWH⟩
    rcases model.insert grant hF.ix hF.lenq (by omega) (by omega) hins hv1e with
      ⟨s2,s3,registered,stored,alive⟩ | ⟨why,s2,held,registered,stop⟩ |
      ⟨why,s2,s3,held,registered,stored,stop⟩
    case inr.inl =>
      simp [hz,decide_true,made,registered,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact ⟨stop,hext2,hwf2⟩
    case inr.inr =>
      simp [hz,decide_true,made,registered,stored,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact ⟨stop,hext2,hwf2⟩
    simp only [hz,decide_true,ite_true,made,registered,stored,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.instance,
      plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.register,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,hmk,hins,hv1e]
    refine spec_mono (rest heap2 pi1 v1 _ _ s3 (Lemma.Link.ga_stepEnv_ext hE hext2 hwf2) hF1
      (by rw [hv1]; simp) (by
        intro q hq
        rw [List.mem_singleton.mp hq]
        show 0 < B
        omega) (by omega) (gv_pathRep_ext hext2 hp) alive
        (by rw [hv1]; simp; omega)) ?_
    rintro ⟨decision,self',heap',t⟩ post
    cases decision with
    | Err reason =>
      obtain ⟨stop,ext,wf⟩ := post
      exact ⟨stop,heapExtends_trans hext2 ext,wf⟩
    | Ok answer =>
    obtain ⟨live',plain,h1,h2⟩ := post
    refine ⟨live',plain,h1, FindPost.trans hext2 hsm2 (List.nil_prefix) (List.nil_prefix) ?_ ?_ h2⟩
    · rw [hz']; exact List.nil_prefix
    · rw [hz', hv1]; simp; omega
  · have hne : self.found.val ≠ [] := fun h => hz (by
      have := congrArg List.length h
      simpa using this)
    simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    exact rest heap self.index self.found qs As state hE hF hne hB (by omega) hp active budget


end Lemma.Machine
