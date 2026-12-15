module
public import Proofs.Query.RoomLedgerNodeCells
public import Proofs.Query.RoomLedgerRegionPlaces

/-! The prefixes a free given can intern after its last row root. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof
  Lemma.Ir.OutcomeChain Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomLedger

variable {P : Program} {A : Annotations} {N : Nat} {M : Memo} {I : Nat → Finset Instance}
  {c : Ctx} {L : Limits} {s : Finset Place}

/-- The depth charged at an occurrence is exact even for a frame that
merely makes an ancestor of a computed site. -/
theorem node_depth (P : Program) (A : Annotations) (N d : Nat) (M : Memo)
    (I : Finset Instance) (ro : Option Nat × Expr × Ann) :
    ∀ x ∈ (rootNodes M I (P.framesOf A N d) ro).zip (rootOccs P A N d ro),
      ∀ Φ ∈ x.1.2.2.2.2, Φ.bound.length = x.2.W.ops.length := by
  let J := fun (S : Finset Frame) (o : Occ) => ∀ Φ ∈ S, Φ.bound.length = o.W.ops.length
  have inv := occS_invariant (P := P) (A := A) (N := N) (M := M) false J
    (fun h _ _ => h) (fun h _ _ => h) (by
      intro S d W C e a F xs pr l b al ab F' xs' pr' h op parts Φ mem
      obtain ⟨parent,hp,j,t,rfl⟩ := mem_bodyFrames mem
      exact congrArg Nat.succ (h parent hp))
  have base : J (rootFrames I ro.1) ⟨d,rootEnv P A N d,rootEnv P A N d,ro.2.1,ro.2.2,
      P.framesOf A N d,[],false⟩ := by
    intro Φ mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    rfl
  intro x mem
  exact (forall₂_mem_zip (inv (SizeOf.sizeOf ro.2.1 + 1) _ (P.framesOf A N d) false
    _ _ _ _ _ _ _ _ base) x mem).2.2

abbrev MakeInstance := Nat → Nat → List (Nat × Expr) → Frame → Instance

/-- Count backwards from the end of the made instance path. The range
contains its application and precisely the positions introduced there. -/
noncomputable def makerKeys (mk : MakeInstance) (p : Place) : Finset SObj :=
  match p.expr with
  | .apply f n args =>
    let k := (mk f n args p.frame).path
    (Finset.range (1 + p.frame.bound.length)).image fun i =>
      SObj.key (zeroToOne (k.take (k.length - i)))
  | _ => ∅

theorem makerKeys_card (mk : MakeInstance) (p : Place) :
    (makerKeys mk p).card ≤ appParts p.expr p.frame.bound.length := by
  unfold makerKeys
  split
  · rename_i f n args h
    rw [h,appParts]
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  · simp

/-- Follow the parent until the last segment of the prefix is in
the current maker. A supplied positive row contains no zero, and a
zero row ends at a root. Neither can terminate this descent. -/
def FromMaker (P : Program) (A : Annotations) (N : Nat) (M : Memo) (I : Nat → Finset Instance)
    (mk : MakeInstance) (j : Instance) : Prop :=
  Segment.position 0 ∉ j.path ∨ RootAt j.path j.path.length ∨
    ∃ Φ Ψ f n args, j = appInstW Φ f n args ∧
      Φ.instance ∈ I Φ.instance.definition ∧ (⟨Ψ,.apply f n args⟩ : Place) ∈
        BoundProof.rootPlaces P A N M I ∧ mk f n args Ψ = j ∧ Ψ.bound.length = Φ.bound.length

theorem normObjs_le (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (mk : MakeInstance)
    (self : ∀ p ∈ s, p.frame.instance ∈ I p.frame.instance.definition)
    (source : ∀ j ∈ I j.definition, FromMaker P A N M I mk j)
    (frames : ∀ d D, P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccs P A N d ro),
        x.1.2.2.2.2.card ≤ x.2.F) :
    (normObjs s).card ≤ ((occs P A N).map pathShare).sum := by
  let makers := (BoundProof.rootPlaces P A N M I).toFinset
  have cover (m : Nat) (j : Instance) (len : j.path.length = m) (hj : j ∈ I j.definition)
      (q : Key) (pre : q <+: j.path) (zero : Segment.position 0 ∈ q)
      (after : ∀ n, RootAt j.path n → n < q.length) :
      SObj.key (zeroToOne q) ∈ makers.biUnion (makerKeys mk) := by
    induction m using Nat.strong_induction_on generalizing j with
    | ind m ih =>
      rcases source j hj with absent | root | ⟨Φ,Ψ,f,n,args,rfl,parent,mem,eq,depth⟩
      · exact (absent (pre.subset zero)).elim
      · exact (Nat.not_lt_of_ge pre.length_le (after _ root)).elim
      rw [appInstW_path] at pre len after
      have size := pre.length_le
      have madeLength := len
      simp only [List.length_append,List.length_cons,List.length_nil,Frame.positions,
        List.length_map] at len size
      by_cases small : q.length ≤ Φ.instance.path.length
      · refine ih _ (by omega) Φ.instance rfl parent
          (List.prefix_of_prefix_length_le pre ((List.prefix_append ..).trans
            (List.prefix_append ..)) small) ?_
        intro r root
        exact after r ((rootAt_append (by simp; have := root.le_length; omega)).mpr
          ((rootAt_append root.le_length).mpr root))
      refine Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr mem,?_⟩
      simp only [makerKeys,eq]
      refine Finset.mem_image.mpr ⟨m - q.length,Finset.mem_range.mpr (by omega),?_⟩
      rw [appInstW_path]
      rw [madeLength,show m - (m - q.length) = q.length by omega,
        ← List.prefix_iff_eq_take.mp pre]
  have sub : normObjs s ⊆ makers.biUnion (makerKeys mk) := by
    intro o ho
    obtain ⟨p,hp,mem⟩ := Finset.mem_biUnion.mp ho
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    obtain ⟨pre,ok⟩ := List.mem_filter.mp hq
    obtain ⟨zero,after⟩ := of_decide_eq_true ok
    exact cover _ _ rfl (self p (Finset.mem_filter.mp hp).1) q ((List.mem_inits _ _).mp pre) zero after
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  apply sum_le_occsF id P A N M I
  · exact fun p h no => (no (List.mem_toFinset.mp h)).elim
  intro d D hd ro hr x node
  have form := (rootNodes_zip_nodeOcc P A N M (I d) d ro x node).1
  refine LE.le.trans (node_sum_le_of_frame (Function.injective_id.injOn)
    (fun _ => appParts x.2.e x.2.W.ops.length) ?_) ?_
  · intro Φ h p hp eq
    change p = _ at eq
    subst p
    exact (makerKeys_card mk _).trans_eq (by simp [form,node_depth P A N d M (I d) ro x node Φ h])
  · rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
      Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (frames d D hd ro hr x node)

theorem row_origin (setup : Setup c A L) (q : Key) (l k : Nat)
    (row : k = 0 ∨ ∃ n, c.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n) :
    Segment.position 0 ∉ q ++ [.label l,.position k] ∨
      RootAt (q ++ [.label l,.position k]) (q ++ [Segment.label l,.position k]).length := by
  rcases row with rfl | ⟨n,req,pos,_⟩
  · exact .inr (rootAt_self q l)
  have no := req_noZero setup _ (by rw [req]; simp)
  have clean : Segment.position 0 ∉ q := fun h => no (List.mem_append_left _ h)
  exact .inl (by simp [clean,show 0 ≠ k by omega])

theorem liftF_depth (Φ : Frame) : (liftF Φ).bound.length = Φ.bound.length := by
  cases Φ
  simp [liftF,Frame.bound]

theorem liftFM_depth (w : World) (Φ : Frame) : (liftFM w Φ).bound.length = Φ.bound.length := by
  obtain ⟨i,bs,ow⟩ := Φ
  simpa [liftFM,shiftF,liftF,Frame.bound] using
    congrArg List.length (shiftBs_ops (w := w) i ow bs)

theorem query_origin (setup : Setup c A L) (held : ∀ p ∈ s, HoldF (CW (c.widening A L) A) p.frame) :
    let w := c.widening A L
    ∀ j ∈ instS w A s j.definition,
      FromMaker c.prog A L.rows (gMemo w A) (instS w A s) (gMk w) j := by
  intro w j hj
  by_cases maker : ∃ Φ, AppMadeL w A j Φ
  · have parent := instS_maker hj maker
    obtain ⟨f,n,args,eq,src,mem⟩ := maker_rootPlaces (chWorld_widening setup)
      setup.planned.haccepted.hshaped L.rows _ maker.choose_spec parent
    refine .inr (.inr ⟨_,_,f,n,args,eq,parent,mem,(gMk_lift src f n args).trans eq.symm,?_⟩)
    exact liftF_depth _
  by_cases root : j = .mk w.ctx.prog.root [] []
  · subst j
    exact .inl (by simp [Instance.path])
  obtain ⟨q,l,k,eq,_,row⟩ := rowsS_cases held (Finset.mem_filter.mpr ⟨hj,maker,root⟩)
  have path : j.path = q ++ [.label l,.position k] := congrArg Instance.path eq
  unfold FromMaker
  rw [path]
  exact (row_origin setup q l k (row.imp_left And.left)).imp_right Or.inl

theorem must_origin (setup : Setup c A L)
    (held : ∀ p ∈ s, HoldF (CWM (c.accepting A L) (c.widening A L) A) p.frame) (b : Bool) :
    let w := c.accepting A L
    let I := instSMb w (c.widening A L) A b s
    ∀ j ∈ I j.definition, FromMaker c.prog A L.rows (MfM c A L) I (gMkM c A L) j := by
  intro w I j hj
  by_cases maker : ∃ Φ, AppMadeLM w (c.widening A L) A j Φ
  · have parent := instSMb_maker hj maker
    obtain ⟨f,n,args,eq,src,mem⟩ := maker_rootPlacesM setup L.rows I maker.choose_spec parent
    refine .inr (.inr ⟨_,_,f,n,args,eq,parent,mem,(gMkM_lift setup src f n args).trans eq.symm,?_⟩)
    exact liftFM_depth w _
  by_cases root : j = .mk w.ctx.prog.root [] []
  · subst j
    exact .inl (by simp [Instance.path])
  obtain ⟨q,l,k,eq,_,row⟩ := rowsSM_cases held (Finset.mem_filter.mpr ⟨instSMb_sub hj,maker,root⟩)
  have path : j.path = q ++ [.label l,.position k] := congrArg Instance.path eq
  unfold FromMaker
  rw [path]
  exact (row_origin setup q l k (row.imp_left And.left)).imp_right Or.inl

end Lemma.Link.QueryTop
