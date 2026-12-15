module
public import Proofs.Query.RustSearchLeafCount
public import Proofs.Query.RustAStepRealTree
public import Proofs.Steps.GrowUnit

/-! A unit search shares the size frames of its factor witnesses. All
objects of an incomplete step persist in each extension of its memo.
Thus a cover of the leaves covers every intermediate step as well. -/

@[expose] public section

namespace Lemma.Link.QueryAStep

open Classical Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.Demand Lemma.Link.QuerySearch
  Lemma.Link.RoomLedger

variable {w : World} {π : Place} {R : Place → ARec} {gs : List Place}
  {K : List LFrame → TNode Place Outcome Lbl} {fs : List LFrame}

noncomputable def unitObjectsAt (c : Ctx) (p : Place) (fs : List LFrame) : List SObj :=
  let M := Memo.ofEntries (nodeEntries [] fs)
  GrowObjs.unitFrames M p ++ stepObjs c M p

theorem unit_objects_length (c : Ctx) (Φ : Ir.Frame) (xs : List (Expr × Nat × Nat × Int))
    (fs : List LFrame) :
    (unitObjectsAt c ⟨Φ,.unit xs⟩ fs).length ≤ xs.length + 4 := by
  simp only [unitObjectsAt,List.length_append,GrowObjs.unitFrames]
  refine Nat.add_le_add (List.length_filterMap_le ..) ?_
  unfold stepObjs
  split
  · rename_i o _
    cases o with
    | val => simp [outObjs]
    | violation ss ne =>
      cases ss with
      | nil => simp [outObjs]
      | cons s tail =>
        cases tail with
        | cons => simp [outObjs]
        | nil =>
          simp only [outObjs]
          split
          · simp only [raiseObjs,List.length_append]
            cases s.requirement <;> simp [reqInterns]
          · simp
  · simp

theorem unit_objects_mono (c : Ctx) (p : Place) (fs tail : List LFrame) :
    unitObjectsAt c p fs ⊆ unitObjectsAt c p (fs ++ tail) := by
  let M := Memo.ofEntries (nodeEntries [] fs)
  let N := Memo.ofEntries (nodeEntries [] (fs ++ tail))
  have ext (q : Place) (o : Outcome) (get : M q = some o) : N q = some o := by
    simp only [N,nodeEntries,List.filterMap_append,← List.append_assoc]
    exact ofEntries_append_some get
  intro x mem
  rcases List.mem_append.mp mem with frame | result
  · apply List.mem_append_left
    unfold GrowObjs.unitFrames at frame ⊢
    split at frame
    · rename_i xs he
      obtain ⟨f,hf,eq⟩ := List.mem_filterMap.mp frame
      refine List.mem_filterMap.mpr ⟨f,hf,?_⟩
      split at eq
      · rename_i j get
        have next := ext _ _ get
        unfold N at next
        rw [next]
        exact eq
      · cases eq
    · cases frame
  apply List.mem_append_right
  by_cases has : ∃ rs o, Step c M p rs o
  · obtain ⟨rs,o,step⟩ := has
    have other : Step c N p rs o := Step.congr step (by
      intro q hq
      obtain ⟨v,hv⟩ := step.defd q hq
      rw [hv,ext q v hv])
    rw [stepObjs_of_step step] at result
    rwa [stepObjs_of_step other]
  change x ∈ stepObjs c M p at result
  simp [stepObjs,stepOut,has] at result

/-- Concatenate the covers of the children in witness order. -/
theorem sumBelow_cover {X : Nat → SObj → Prop} {g : Nat → Nat} (n k : Nat)
    (each : ∀ i < n, ∃ s : List SObj, s.length ≤ k * g i ∧ ∀ x, X i x → x ∈ s) :
    ∃ s : List SObj, s.length ≤ k * sumBelow g n ∧ ∀ i < n, ∀ x, X i x → x ∈ s := by
  induction n with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,a,b⟩ := ih (fun i hi => each i (by omega))
    obtain ⟨t,d,e⟩ := each n (by omega)
    refine ⟨s ++ t,by rw [List.length_append,sumBelow,Nat.mul_add]; omega,?_⟩
    intro i hi x hx
    by_cases h : i = n
    · subst i; exact List.mem_append_right _ (e x hx)
    exact List.mem_append_left _ (b i (by omega) x hx)

theorem unit_subtree_cover {c : Ctx} {p : Place} {k : Nat}
    (cap : ∀ pre, (unitObjectsAt c p pre).length ≤ k)
    (nonempty : ∀ pre q ws, K pre = .branch q ws → ws ≠ [])
    (pre : List LFrame) (h : Nat) :
    ∃ s : List SObj, s.length ≤ k * leafCount K pre h ∧
      ∀ tail, ReachFrom K pre tail → tail.length ≤ h → unitObjectsAt c p (pre ++ tail) ⊆ s := by
  induction h generalizing pre with
  | zero =>
    refine ⟨_,by simpa [leafCount] using cap pre,?_⟩
    intro tail hr len
    simp only [Nat.le_zero,List.length_eq_zero_iff] at len
    simp [len]
  | succ h ih =>
    cases hk : K pre with
    | leaf v =>
      refine ⟨_,by simpa [leafCount,hk] using cap pre,?_⟩
      intro tail hr len
      have := reachFrom_leaf hr (by rw [hk]; trivial)
      simp [this]
    | branch q ws =>
      let child (i : Nat) := pre ++ [⟨q,ws,i⟩]
      let X (i : Nat) (x : SObj) := ∃ tail, ReachFrom K (child i) tail ∧ tail.length ≤ h ∧
        x ∈ unitObjectsAt c p (child i ++ tail)
      obtain ⟨s,size,sub⟩ := sumBelow_cover (X := X) (g := fun i => leafCount K (child i) h)
        ws.length k (by
          intro i hi
          obtain ⟨s,size,sub⟩ := ih (child i)
          exact ⟨s,size,by rintro x ⟨tail,hr,len,mem⟩; exact sub tail hr len mem⟩)
      refine ⟨s,by simpa only [leafCount,hk] using size,?_⟩
      intro tail hr len x hx
      cases hr with
      | nil =>
        apply sub 0 (List.length_pos_iff.mpr (nonempty _ _ _ hk))
        refine ⟨[],.nil _,Nat.zero_le _,?_⟩
        simp only [List.append_nil] at hx ⊢
        exact unit_objects_mono c p pre _ hx
      | @cons _ f tail br hi hr =>
        obtain ⟨p',ws',i⟩ := f
        cases hk.symm.trans br
        exact sub i hi x ⟨tail,hr,Nat.le_of_succ_le_succ len,by simpa [child] using hx⟩

theorem leaves_le_nodes (K : List LFrame → TNode Place Outcome Lbl) (fs : List LFrame) (h : Nat) :
    leafCount K fs h ≤ tsize K fs h := by
  induction h generalizing fs with
  | zero => exact le_rfl
  | succ h ih =>
    cases eq : K fs with
    | leaf => simp [leafCount,tsize,eq]
    | branch =>
      simp only [leafCount,tsize,eq]
      exact (sumBelow_le_of_le fun i _ => ih _).trans (Nat.le_add_left _ _)

noncomputable def passLeafMax (w : World) (π : Place) : Nat :=
  sSup {n | ∃ R gs, RunGiven w π R gs ∧ n = leafCount (SK w.ctx R gs .pass π) [] gs.length}

theorem unit_object_cover {Φ : Ir.Frame} {xs : List (Expr × Nat × Nat × Int)}
    (fin : {q | Demands w ⟨Φ,.unit xs⟩ q}.Finite) (run : RunGiven w ⟨Φ,.unit xs⟩ R gs) :
    let p : Place := ⟨Φ,.unit xs⟩
    ∃ s : List SObj, s.length ≤ (xs.length + 4) * passLeafMax w p ∧
      ∀ fs, Reach (SK w.ctx R gs .pass p) fs →
        ((nodeEntries [] fs).map (·.place)).Nodup → unitObjectsAt w.ctx p fs ⊆ s := by
  intro p
  let K := SK w.ctx R gs .pass p
  obtain ⟨s,len,cover⟩ := unit_subtree_cover (K := K) (unit_objects_length w.ctx Φ xs)
    (fun _ _ _ h => (kindOf_branch h).2.2.2) [] gs.length
  have cap : leafCount K [] gs.length ≤ passLeafMax w p := by
    refine le_csSup ?_ ⟨R,gs,run,rfl⟩
    exact ⟨asT w p .pass,by rintro n ⟨r,g,h,rfl⟩; exact (leaves_le_nodes ..).trans (tsize_le_asT fin h)⟩
  refine ⟨s,len.trans (Nat.mul_le_mul_left _ cap),?_⟩
  intro fs hr nd
  have frames := reachFrom_frames hr
  rw [nodeEntries_nil,filterMap_chosenE (fun f hf => (frames f hf).2.2)] at nd
  have sub : fs.map (·.p) ⊆ gs := by
    intro q h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact (frames f hf).1
  have len := (nd.subperm sub).length_le
  rw [List.length_map] at len
  simpa using cover fs hr len

end Lemma.Link.QueryAStep
