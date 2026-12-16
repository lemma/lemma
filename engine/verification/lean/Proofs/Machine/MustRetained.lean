module
public import Proofs.Query.RoomCountMustCount
public import Proofs.Query.RoomCountRenKb
public import Proofs.Query.RustGraphKnownPrefix
public import Proofs.Encode.IntakePaths2

/-! The retained paths of a finite must answer originate at free givens.
Every row on such a path has a nonzero position, so just the concrete
family of the accepting-world count suffices. -/

@[expose] public section

namespace Lemma.Machine

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold
  Lemma.Ir.BoundProof Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.OutcomeChain Lemma.Link.RoomCount Lemma.Link.RoomLedger

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

namespace MustRetained

private theorem chooseDiff {Φ : Frame} {d : Expr} {k z : Key} :
    ∀ {bs}, MustChoose c A L Φ bs d k → ¬ MustChoose c A L Φ bs d z →
      ∃ p, (p = d ∨ ∃ b ∈ bs, p = b.1 ∨ p = b.2) ∧
        Must c A L ⟨Φ,p⟩ k ∧ ¬ Must c A L ⟨Φ,p⟩ z := by
  intro bs hk hz
  induction bs with
  | nil =>
    cases hk with
    | default h => exact ⟨d,.inl rfl,h,fun h => hz (.default h)⟩
  | cons b bs ih =>
    cases hk with
    | cond h => exact ⟨_,.inr ⟨_,List.mem_cons_self,.inl rfl⟩,h,fun h => hz (.cond h)⟩
    | @ways _ _ body _ _ _ hb hr =>
      by_cases yes : Must c A L ⟨Φ, body⟩ z
      · obtain ⟨p,hp,hk,hn⟩ := ih hr (fun h => hz (.ways yes h))
        refine ⟨p,?_,hk,hn⟩
        rcases hp with hd | ⟨a,ha,eq⟩
        · exact .inl hd
        · exact .inr ⟨a,List.mem_cons_of_mem _ ha,eq⟩
      · exact ⟨_,.inr ⟨_,List.mem_cons_self,.inr rfl⟩,hb,yes⟩

private def SourceAt (c : Ctx) (A : Annotations) (L : Limits) (π : Place) : Prop :=
  GoodP (c.accepting A L) A π ∧
  HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame ∧
  HoldF (KB (c.accepting A L) A) π.frame

private theorem origin (hS : Setup c A L) {k z : Key} (π : Place) (hs : SourceAt c A L π)
    (hk : Must c A L π k) (hz : ¬ Must c A L π z) :
    ∃ Φ l, SourceAt c A L ⟨Φ,.given l none⟩ ∧ Segment.position 0 ∉ Φ.instance.path ∧
      k = Φ.keyOf l := by
  have E := env_accepting hS
  have go (σ : Place) (hn : MustNeeds (c.accepting A L) π σ)
      (yes : Must c A L σ k) (no : ¬ Must c A L σ z) :
      ∃ Φ l, SourceAt c A L ⟨Φ,.given l none⟩ ∧ Segment.position 0 ∉ Φ.instance.path ∧
        k = Φ.keyOf l := by
    have H := worldCheck_cwm (w' := c.widening A L) E open_accepting (fun _ => rfl)
    exact origin hS σ ⟨(mustNeeds_props E hs.1 hn).1,
      ReachHold.mustNeeds_holdF E H hs.1 hs.2.1 hn,
      ReachHold.mustNeeds_holdF E (worldCheck_kb E) hs.1 hs.2.2 hn⟩ yes no
  cases hk with
  | given _ hp => exact ⟨_,_,hs,hp,rfl⟩
  | bound hb h => exact go _ (.bound hb) h (fun y => hz (.bound hb y))
  | «name» hD hm h => exact go _ (.name hD hm) h (fun y => hz (.name hD hm y))
  | binder ht hj h => exact go _ (.binder ht hj) h (fun y => hz (.binder ht hj y))
  | strict hp h => exact go _ (.strict hp) h (fun y => hz (.strict hp y))
  | and ne h =>
    by_contra fail
    exact hz (.and ne fun p hp => Classical.byContradiction fun no => fail (go _ (.and hp) (h p hp) no))
  | or ne h =>
    by_contra fail
    exact hz (.or ne fun p hp => Classical.byContradiction fun no => fail (go _ (.or hp) (h p hp) no))
  | choose h =>
    obtain ⟨p,hp,yes,no⟩ := chooseDiff h (fun h => hz (.choose h))
    refine go _ (.choose ?_) yes no
    simpa only [List.mem_reverse] using hp
  | operand h => exact go _ .operand h (fun y => hz (.operand y))
  | member h =>
    by_contra fail
    exact hz (.member fun j hj D m hd hm => Classical.byContradiction fun no =>
      fail (go _ (.member hj hd hm) (h j hj D m hd hm) no))
  | violate => exact (hz .violate).elim
termination_by μ (c.accepting A L) A π
decreasing_by exact (mustNeeds_props E hs.1 hn).2

private theorem sourceCount (hS : Setup c A L) (s : Finset Place)
    (src : ∀ π ∈ s, SourceAt c A L π ∧ Segment.position 0 ∉ π.frame.instance.path) :
    s.card ≤ c.prog.bound A L.rows := by
  let w := c.accepting A L
  let w' := c.widening A L
  have E := env_accepting hS
  have hch := firstMet_choice E (met := []) (by simp)
  have cw : ∀ π ∈ s, GoodP w A π ∧ HoldF (CWM w w' A) π.frame :=
    fun π h => ⟨(src π h).1.1,(src π h).1.2.1⟩
  have nz (π) (mem : π ∈ s) (j) (anc : j ∈ ancLM w w' A π.frame.instance) (q l)
      (zero : j.path = q ++ [.label l,.position 0]) : False := by
    obtain ⟨y,eq,-⟩ := ancLM_prefix _ _ rfl _ anc
    apply (src π mem).2
    rw [eq,zero]
    simp
  obtain ⟨hi,hn⟩ := instSMb_count hS cw false (fun d =>
    rowsSMb_card hS rfl hch (fun π h => (cw π h).2) false d (by
      intro j hj q l zero
      obtain ⟨⟨π,mem,anc⟩,-⟩ := mem_instSM.mp (Finset.mem_filter.mp hj).1
      exact (nz π mem j anc q l zero).elim))
  have inj : Set.InjOn (liftPM w) (↑s : Set Place) := by
    intro π₁ h₁ π₂ h₂ eq
    obtain ⟨g₁,F₁⟩ := cw π₁ h₁
    obtain ⟨g₂,F₂⟩ := cw π₂ h₂
    obtain ⟨hf,hx⟩ := Place.mk.inj eq
    have := liftFM_inj (SrcM.zeroCh hS ⟨lpm_of_cwm F₁,goodP_frame g₁⟩)
      (SrcM.zeroCh hS ⟨lpm_of_cwm F₂,goodP_frame g₂⟩) hf
    cases π₁; cases π₂; simp only at this hx; rw [this,hx]
  rw [← Finset.card_image_of_injOn inj]
  refine card_le_bound c.prog A L.rows (MfM c A L) (instSMb w w' A false s) _ hi hn ?_
  intro x hx
  obtain ⟨π,hπ,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨good,held⟩ := cw π hπ
  refine cover_must hS L.rows _ good (lpm_of_cwm held) (Finset.mem_filter.mpr ⟨instSM_self hπ,?_⟩)
  apply decide_eq_false
  rintro ⟨j,q,l,last,zero⟩
  exact nz π hπ j (List.mem_of_getLast? last) q l zero

private def keyOf (π : Place) : Key :=
  match π.expr with
  | .given l _ => π.frame.keyOf l
  | _ => []

theorem finiteKeys (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (keys : Finset Key) (spec : ∀ k, Must c A L e.place k ↔ k ∈ keys) :
    keys.card ≤ c.prog.bound A L.rows ∧
      ∀ k ∈ keys, k.length ≤ 1 + Kq c.prog A L.rows := by
  have start : SourceAt c A L e.place := ⟨answer_good_accepting hS (chOfA c A L) hT e he,
    entry_cwm_accepting hS hT he,entry_kb_accepting hS hT he⟩
  let z : Key := List.replicate (keys.sup List.length + 1) (.label 0)
  have hz : ¬ Must c A L e.place z := by
    intro must
    have h : z.length ≤ keys.sup List.length := Finset.le_sup (f := List.length) ((spec z).mp must)
    simp only [z,List.length_replicate] at h
    exact Nat.not_succ_le_self _ h
  have witness (k : Key) (mem : k ∈ keys) :
      ∃ π, (SourceAt c A L π ∧ Segment.position 0 ∉ π.frame.instance.path) ∧
        keyOf π = k ∧ k.length ≤ 1 + Kq c.prog A L.rows := by
    obtain ⟨Φ,l,source,nz,rfl⟩ := origin hS e.place start ((spec k).mpr mem) hz
    refine ⟨⟨Φ,.given l none⟩,⟨source,nz⟩,rfl,?_⟩
    have len : Φ.instance.path.length ≤ Kq c.prog A L.rows := (kb_kq (env_accepting hS) (Φ := Φ) source.2.2).2
    simpa [Frame.keyOf,Nat.add_comm] using Nat.add_le_add_right len 1
  refine ⟨?_,fun k mem => (witness k mem).choose_spec.2.2⟩
  let s := keys.attach.image fun k => (witness k.val k.property).choose
  have covered : keys ⊆ s.image keyOf := by
    intro k mem
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ (keys.mem_attach ⟨k,mem⟩),
      (witness k mem).choose_spec.2.1⟩
  refine (Finset.card_le_card covered).trans (Finset.card_image_le.trans (sourceCount hS s ?_))
  intro π mem
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mem
  exact (witness k.val k.property).choose_spec.1

end MustRetained

theorem mustRetained (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {xs : List Key} (spec : ∀ k, Must c A L e.place k ↔ k ∈ xs) :
    (∑ k ∈ xs.toFinset, k.length) ≤ Dc c.prog A L.rows * (1 + Kq c.prog A L.rows) := by
  obtain ⟨count,len⟩ := MustRetained.finiteKeys hS hT he xs.toFinset (by simpa using spec)
  have card : xs.toFinset.card ≤ Dc c.prog A L.rows := by unfold Dc Cm; omega
  exact (Finset.sum_le_card_nsmul _ _ _ len).trans (Nat.mul_le_mul_right _ card)

namespace MustRetained

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

/-- Each iteration reads from the scratch heap and interns exactly that path
into the current response heap. The input and output vectors share the order. -/
inductive Copies (scratch : eval.heap.Heap) :
    eval.heap.Heap → List Usize → eval.heap.Heap → List Usize → Prop where
  | nil {h} : Copies scratch h [] h []
  | cons {h i segs j mid is last js} :
      eval.cells.path_segments scratch i = ok segs →
      eval.cells.path_of_prefix h (alloc.vec.Vec.deref segs) segs.len = ok (j,mid) →
      Copies scratch mid is last js → Copies scratch h (i :: is) last (j :: js)

private noncomputable def fresh (h : eval.heap.Heap) (xs : List Key) : Finset Key :=
  xs.toFinset.filter fun k => ¬ ∃ i, PathRep h i k

private noncomputable def charge (h : eval.heap.Heap) (xs : List Key) : Nat :=
  ∑ k ∈ fresh h xs, k.length

variable {nodes : List ir.program.Node} {scratch base : eval.heap.Heap} {ids : List Usize}

private theorem replay {k : Key} (start : WfHeap nodes base) (held : ∃ p, PathRep base p k)
    {v : alloc.vec.Vec eval.heap.Seg} (segments : List.Forall₂ SegRep v.val k) :
    ∃ j, eval.cells.path_of_prefix base (alloc.vec.Vec.deref v) v.len = ok (j,base) ∧
      PathRep base j.val k := by
  obtain ⟨p,hp⟩ := held
  let s := alloc.vec.Vec.deref v
  have hs : List.Forall₂ SegRep s.val k := by simpa [s,alloc.vec.Vec.deref] using segments
  have len : v.len.val = k.length := segments.length_eq
  obtain ⟨⟨j,mid⟩,call,same,path⟩ := spec_imp_exists
    (QueryGraphKnown.path_of_prefix_hit start s k hs hp v.len len.le)
  change mid = base at same
  subst mid
  exact ⟨j,call,by simpa only [len,List.take_length] using path⟩

private theorem copies (wf : WfHeap nodes scratch) (exprs : WfExprs nodes)
    {xs : List Key} (paths : List.Forall₂ (fun i k => PathRep scratch i.val k) ids xs)
    (start : WfHeap nodes base)
    (room : base.cells.val.length + charge base xs < Usize.max) :
    ∃ last js, Copies scratch base ids last js ∧ HeapExtends base last ∧ WfHeap nodes last ∧
      List.Forall₂ (fun j k => PathRep last j.val k) js xs ∧
      last.cells.val.length ≤ base.cells.val.length + charge base xs := by
  induction paths generalizing base with
  | nil => exact ⟨_,_,.nil,heapExtends_refl _,start,.nil,Nat.le_add_right _ _⟩
  | @cons i k is ks hp more ih =>
    obtain ⟨v,read,segments,-⟩ := spec_imp_exists (Encode.path_segments_spec scratch wf i k hp)
    let s := alloc.vec.Vec.deref v
    have hs : List.Forall₂ SegRep s.val k := by simpa [s,alloc.vec.Vec.deref] using segments
    have len : v.len.val = k.length := segments.length_eq
    have step : ∃ j mid, eval.cells.path_of_prefix base s v.len = ok (j,mid) ∧
        HeapExtends base mid ∧ WfHeap nodes mid ∧ PathRep mid j.val k ∧
        mid.cells.val.length + charge mid ks ≤ base.cells.val.length + charge base (k :: ks) := by
      by_cases existsId : ∃ i, PathRep base i k
      · obtain ⟨j,call,path⟩ := replay start existsId segments
        refine ⟨_,_,call,heapExtends_refl _,start,path,?_⟩
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset (by
          intro x mem
          simp only [fresh,List.mem_toFinset,Finset.mem_filter,List.mem_cons] at mem ⊢
          exact ⟨.inr mem.1,mem.2⟩)
      · have hk : k ∈ fresh base (k :: ks) := Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr List.mem_cons_self,existsId⟩
        have cost : k.length ≤ charge base (k :: ks) :=
          Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hk
        obtain ⟨⟨j,mid⟩,call,ext,midWf,rep,bound⟩ := spec_imp_exists
          (Encode.path_of_prefix_spec base start exprs s k hs v.len
            (by rw [len,hs.length_eq]) (by omega))
        have path : PathRep mid j.val k := by simpa only [len,List.take_length] using rep
        have sub : fresh mid ks ⊆ (fresh base (k :: ks)).erase k := by
          intro x mem
          obtain ⟨member,absent⟩ := Finset.mem_filter.mp mem
          exact Finset.mem_erase.mpr ⟨fun eq => absent ⟨_,eq.symm ▸ path⟩,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
              (List.mem_cons_of_mem _ (List.mem_toFinset.mp member)),
              fun ⟨q,hq⟩ => absent ⟨q,pathRep_mono ext hq⟩⟩⟩
        have rest : k.length + charge mid ks ≤ charge base (k :: ks) :=
          (Nat.add_le_add_left (Finset.sum_le_sum_of_subset sub) _).trans_eq
            (Finset.add_sum_erase _ List.length hk)
        change mid.cells.val.length ≤ base.cells.val.length + v.len.val at bound
        exact ⟨j,mid,call,ext,midWf,path,by omega⟩
    obtain ⟨j,mid,call,ext,mw,path,paid⟩ := step
    obtain ⟨last,js,tail,grow,well,rep,size⟩ := ih mw (paid.trans_lt room)
    exact ⟨last,j :: js,.cons read call tail,heapExtends_trans ext grow,well,
      .cons (pathRep_mono grow path) rep,size.trans paid⟩

/-- The finite-key branch of the public must contract is sufficient for
retention. Identical paths, including those held before this call, cost zero
on every subsequent copy. -/
theorem copyKeys (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {xs : List Key} (spec : ∀ k, Must c A L e.place k ↔ k ∈ xs)
    (wf : WfHeap nodes scratch) (exprs : WfExprs nodes)
    (paths : List.Forall₂ (fun i k => PathRep scratch i.val k) ids xs)
    (start : WfHeap nodes base)
    (room : base.cells.val.length + Dc c.prog A L.rows * (1 + Kq c.prog A L.rows) < Usize.max) :
    ∃ last js, Copies scratch base ids last js ∧ HeapExtends base last ∧ WfHeap nodes last ∧
      List.Forall₂ (fun j k => PathRep last j.val k) js xs ∧
      last.cells.val.length ≤ base.cells.val.length + Dc c.prog A L.rows * (1 + Kq c.prog A L.rows) := by
  have bound : charge base xs ≤ Dc c.prog A L.rows * (1 + Kq c.prog A L.rows) :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (mustRetained hS hT he spec)
  obtain ⟨last,js,run,ext,well,rep,size⟩ := copies wf exprs paths start (by omega)
  exact ⟨last,js,run,ext,well,rep,size.trans (Nat.add_le_add_left bound _)⟩

/-- Calling must again for a root whose keys are retained can reuse the
response heap even when the new scratch ids differ. -/
theorem copyHeld {xs : List Key} (wf : WfHeap nodes scratch) (start : WfHeap nodes base)
    (paths : List.Forall₂ (fun i k => PathRep scratch i.val k) ids xs)
    (held : ∀ k ∈ xs, ∃ i, PathRep base i k) :
    ∃ js, Copies scratch base ids base js ∧
      List.Forall₂ (fun j k => PathRep base j.val k) js xs := by
  induction paths with
  | nil => exact ⟨[],.nil,.nil⟩
  | @cons i k is ks hp more ih =>
    obtain ⟨v,read,segments,-⟩ := spec_imp_exists (Encode.path_segments_spec scratch wf i k hp)
    obtain ⟨j,call,path⟩ := replay start (held k List.mem_cons_self) segments
    obtain ⟨js,tail,rep⟩ := ih (fun x mem => held x (List.mem_cons_of_mem _ mem))
    exact ⟨j :: js,.cons read call tail,.cons path rep⟩

end MustRetained
end Lemma.Machine
