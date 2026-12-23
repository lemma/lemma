module
public import Proofs.Cover.Main
public import Proofs.RankKey

/-! A finite set of places for a fixed assignment. An application descends in
definition order. A supplied row comes from the finite input, even when the row
has the same definition as its parent. -/

@[expose] public section

namespace Lemma.Ir.BoundProof
open Classical

variable {M G : Memo} {S T : Finset Frame}

/-- A binder changes the frame, but keeps its owner. Restrict containment
to the owners with enough stages left to construct them. -/
def Keeps (B : Instance → Prop) (S T : Finset Frame) : Prop :=
  ∀ Φ ∈ S, B Φ.instance → Φ ∈ T

variable {B : Instance → Prop}

theorem bodyFrames_mono (agree : ∀ π o, M π = some o → G π = some o)
    (sub : Keeps B S T) (op l : Expr) : Keeps B (bodyFrames M op l S) (bodyFrames G op l T) := by
  intro Φ h good
  obtain ⟨parent,hp,member⟩ := Finset.mem_biUnion.mp h
  have same : Φ.instance = parent.instance := by
    split at member
    · split at member
      · obtain ⟨j,hj,eq⟩ := List.mem_mapIdx.mp (List.mem_toFinset.mp member)
        rw [← eq]; rfl
      · simp at member
    · simp at member
  refine Finset.mem_biUnion.mpr ⟨parent,sub _ hp (same ▸ good),?_⟩
  cases eq : M ⟨parent,l⟩ with
  | none => simp [eq] at member
  | some o => rw [agree _ _ eq,← eq]; exact member

theorem kids_mono (agree : ∀ π o, M π = some o → G π = some o)
    (sub : Keeps B S T) (b : Bool) (a : Ann) (e : Expr)
    {p α flag U} (h : (p,α,flag,U) ∈ Expr.kids M S b a e) :
    ∃ V, (p,α,flag,V) ∈ Expr.kids G T b a e ∧ Keeps B U V := by
  unfold Expr.kids at *
  split at h
  · split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with eq | eq
      · cases eq; exact ⟨T,by simp,sub⟩
      · cases eq; exact ⟨_,by simp,bodyFrames_mono agree sub _ _⟩
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨T,List.mem_map.mpr ⟨x,hx,rfl⟩,sub⟩
  · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨T,List.mem_map.mpr ⟨x,hx,rfl⟩,sub⟩

theorem occS_mono (agree : ∀ π o, M π = some o → G π = some o)
    (sub : Keeps B S T) (k : Nat) (b : Bool) (a : Ann) (e : Expr)
    {p flag α U} (h : (p,flag,α,U) ∈ Expr.occS M k S b a e) :
    ∃ V, (p,flag,α,V) ∈ Expr.occS G k T b a e ∧ Keeps B U V := by
  induction k generalizing S T b a e with
  | zero => simp [Expr.occS] at h
  | succ k ih =>
    rw [Expr.occS,List.mem_cons] at h
    rcases h with eq | part
    · cases eq; exact ⟨T,by simp [Expr.occS],sub⟩
    obtain ⟨⟨q,β,r,W⟩,child,mem⟩ := List.mem_flatMap.mp part
    obtain ⟨X,hx,sx⟩ := kids_mono agree sub b a e child
    obtain ⟨V,hv,sv⟩ := ih sx r β q mem
    refine ⟨V,?_,sv⟩
    rw [Expr.occS]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hx,hv⟩)

theorem rootNodes_mono (agree : ∀ π o, M π = some o → G π = some o)
    {I J : Finset Instance} (sub : ∀ i ∈ I, B i → i ∈ J) {ro ν Φ} (good : B (Frame.instance Φ))
    (mem : ν ∈ rootNodes M I ro) (frame : Φ ∈ ν.2.2.2) :
    ∃ μ ∈ rootNodes G J ro, μ.1 = ν.1 ∧ Φ ∈ μ.2.2.2 := by
  rcases ν with ⟨p,b,a,U⟩
  have roots : Keeps B (rootFrames I ro.1) (rootFrames J ro.1) := by
    intro Ψ h g
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (sub i hi g)
  obtain ⟨V,hv,sv⟩ := occS_mono agree roots _ false ro.2.2 ro.2.1 mem
  exact ⟨_,hv,rfl,sv _ frame good⟩

variable {P : Program} {A : Annotations} {I J : Nat → Finset Instance}

theorem rootPlaces_mono (agree : ∀ π o, M π = some o → G π = some o)
    (sub : ∀ d D, P.definitions[d]? = some D → I d ⊆ J d) :
    rootPlaces P A M I ⊆ rootPlaces P A G J := by
  intro π h
  obtain ⟨d,D,ro,ν,hd,hr,hn,Φ,hΦ,rfl⟩ := mem_rootPlaces.mp h
  obtain ⟨μ,hm,eq,hf⟩ := rootNodes_mono (B := fun _ => True) agree (fun _ h _ => sub d D hd h) trivial hn hΦ
  exact mem_rootPlaces.mpr ⟨d,D,ro,μ,hd,hr,hm,Φ,hf,by rw [eq]⟩

theorem sizeOfPlaces_mono (sub : ∀ d D, P.definitions[d]? = some D → I d ⊆ J d) :
    sizeOfPlaces P I ⊆ sizeOfPlaces P J := by
  intro π h
  obtain ⟨d,D,j,t,r,hd,hj,ht,hr,rfl⟩ := mem_sizeOfPlaces.mp h
  exact mem_sizeOfPlaces.mpr ⟨d,D,j,t,r,hd,sub d D hd hj,ht,hr,rfl⟩

variable {c : Ctx} {es : List Entry}

/-- The owner is part of a supplied row, including its lazy arguments. -/
noncomputable def inputRows (intake : c.Intake) (I : Nat → Finset Instance) (d : Nat) : Finset Instance :=
  (Finset.range c.prog.definitions.length).biUnion fun p => (I p).biUnion fun i =>
    intake.finite.toFinset.biUnion fun k =>
      match c.req k, k.getLast? with
      | some (.rows n), some (.label l) =>
        (Finset.range n).image fun j => c.prog.rowInstance i l d (j + 1)
      | _, _ => ∅

theorem inputRows_mem (intake : c.Intake) (d : Nat) {i : Instance} {n j l : Nat}
    (valid : i.definition < c.prog.definitions.length) (owner : i ∈ I i.definition)
    (rows : c.req (i.path ++ [.label l]) = some (.rows n)) (lt : j < n) :
    c.prog.rowInstance i l d (j + 1) ∈ inputRows intake I d := by
  refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr valid,Finset.mem_biUnion.mpr
    ⟨_,owner,Finset.mem_biUnion.mpr ⟨i.path ++ [.label l],intake.finite.mem_toFinset.mpr (by
      change c.req _ ≠ none
      rw [rows]; simp),?_⟩⟩⟩
  rw [rows,List.getLast?_append]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr lt)

/-- Each row consumes a supplied key. Between rows each application
strictly decreases the number of its definition. -/
noncomputable def instanceSpace (intake : c.Intake) (A : Annotations)
    (G : Memo) : Nat → Nat → Finset Instance
  | 0, _ => ∅
  | k+1, d =>
    let prev := instanceSpace intake A G k
    (if d = c.prog.root then {c.rootInstance} else ∅) ∪ inputRows intake prev d ∪
      appInsts (applyInst d) d (allNodes c.prog A G prev)

noncomputable def stages (c : Ctx) (i : Instance) : Nat :=
  (c.keysBelow [] - c.keysBelow i.path + 1) * c.prog.definitions.length

theorem instanceSpace_covers (intake : c.Intake) (scope : Scoped c.prog A)
    (agree : ∀ π o, Memo.ofEntries es π = some o → G π = some o)
    (made : ∀ e ∈ es, Made c es e.place.frame.instance)
    (cover : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A (Memo.ofEntries es) (answerInstances es) ∨
      e.place ∈ sizeOfPlaces c.prog (answerInstances es))
    (k d : Nat) (D : Definition) (hd : c.prog.definitions[d]? = some D)
    : ∀ i ∈ answerInstances es d, stages c i ≤ c.prog.dnum A d + k →
      i ∈ instanceSpace intake A G k d := by
  induction k generalizing d D with
  | zero =>
    intro i _ order
    simp only [stages,Nat.add_mul,one_mul] at order
    have := c.prog.dnum_lt_length scope (List.getElem?_eq_some_iff.mp hd).1
    omega
  | succ k ih =>
    intro i hi order
    obtain ⟨defn,e,he,eq⟩ := mem_answerInstances.mp hi
    have produced : Made c es i := eq ▸ made e he
    rw [instanceSpace]
    cases produced with
    | root =>
      change c.prog.root = d at defn
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [defn]))
    | @row a Φ l fb f n j D' m _ ha place _ hD _ _ rows lt =>
      change f = d at defn
      subst f
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      have os : Φ.instance ∈ answerInstances es Φ.instance.definition :=
        mem_answerInstances.mpr ⟨rfl,a,ha,by rw [place]⟩
      refine inputRows_mem intake d (List.getElem?_eq_some_iff.mp hD).1
        (ih _ _ hD _ os ?_) rows lt
      have drop := intake.row_lt (j := j+1) (by rw [rows]; simp)
      have higher := c.prog.dnum_lt_length scope (List.getElem?_eq_some_iff.mp hd).1
      have limit : c.keysBelow Φ.instance.path ≤ c.keysBelow [] := by
        simpa using Ctx.keysBelow_append intake.finite [] Φ.instance.path
      rw [stages, show (c.prog.rowInstance Φ.instance l d (j+1)).path =
          Φ.instance.path ++ [.label l,.position (j+1)] from rfl] at order
      have lo := Nat.mul_le_mul_right c.prog.definitions.length
        (show c.keysBelow [] - c.keysBelow Φ.instance.path + 1 ≤
          c.keysBelow [] - c.keysBelow (Φ.instance.path ++ [.label l,.position (j+1)]) by omega)
      unfold stages
      rw [Nat.add_mul,one_mul] at order
      omega
    | @apply a Φ f name args ha place =>
      change f = d at defn
      subst f
      apply Finset.mem_union_right
      rcases cover a ha with root | size
      · rw [place] at root
        obtain ⟨p,D',ro,ν,hp,hr,hn,Ψ,hΨ,eq⟩ := mem_rootPlaces.mp root
        obtain ⟨rfl,expr⟩ := Place.mk.inj eq
        obtain ⟨o,ho,oe⟩ := rootNodes_occ _ _ _ _ hn
        have higher := apply_lt scope hp (List.mem_map_of_mem hr : ro.2 ∈ D'.roots A p)
          ho (oe.trans expr.symm)
        have good : stages c Φ.instance ≤ c.prog.dnum A p + k := by
          have le := Ctx.keysBelow_append intake.finite Φ.instance.path ([.application name] ++ Φ.positions.map .position)
          have mono := Nat.mul_le_mul_right c.prog.definitions.length
            (Nat.add_le_add_right (Nat.sub_le_sub_left le (c.keysBelow [])) 1)
          rw [stages, show (applyInst d name args Φ).path = Φ.instance.path ++
            [.application name] ++ Φ.positions.map .position from rfl,List.append_assoc] at order
          unfold stages
          omega
        obtain ⟨μ,hm,em,hf⟩ := rootNodes_mono (B := fun i => stages c i ≤ c.prog.dnum A p + k)
          agree (ih p D' hp) good hn hΨ
        refine (mem_appInsts _).mpr ⟨μ,?_,?_⟩
        · exact List.mem_flatMap.mpr ⟨(D',p),List.mem_zipIdx_iff_getElem?.mpr hp,
            List.mem_flatMap.mpr ⟨ro,hr,hm⟩⟩
        · unfold nodeInsts
          rw [em,← expr]
          simp only [ite_true]
          exact Finset.mem_image_of_mem _ hf
      · obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := mem_sizeOfPlaces.mp size
        rw [place] at eq
        cases eq

end Lemma.Ir.BoundProof
