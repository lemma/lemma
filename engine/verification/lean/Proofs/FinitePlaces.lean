module
public import Proofs.Bound
public import Specification.Ir.Request

/-! A finite set of places for a fixed assignment. An application descends in
definition order. A supplied row comes from the finite input, even when the row
has the same definition as its parent. -/

@[expose] public section

namespace Lemma.Ir.BoundProof
open Classical

variable {M G : Memo} {S T : Finset Frame}

theorem bodyFrames_mono (agree : ∀ π o, M π = some o → G π = some o)
    (sub : S ⊆ T) (op l : Expr) : bodyFrames M op l S ⊆ bodyFrames G op l T := by
  intro Φ h
  obtain ⟨parent,hp,member⟩ := Finset.mem_biUnion.mp h
  refine Finset.mem_biUnion.mpr ⟨parent,sub hp,?_⟩
  cases eq : M ⟨parent,l⟩ with
  | none => simp [eq] at member
  | some o => rw [agree _ _ eq,← eq]; exact member

theorem kids_mono (agree : ∀ π o, M π = some o → G π = some o)
    (sub : S ⊆ T) (F : Nat) (b : Bool) (a : Ann) (e : Expr)
    {p α f flag U} (h : (p,α,f,flag,U) ∈ Expr.kids M S F b a e) :
    ∃ V, (p,α,f,flag,V) ∈ Expr.kids G T F b a e ∧ U ⊆ V := by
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
    (sub : S ⊆ T) (k F : Nat) (b : Bool) (a : Ann) (e : Expr)
    {p f flag α U} (h : (p,f,flag,α,U) ∈ Expr.occS M k S F b a e) :
    ∃ V, (p,f,flag,α,V) ∈ Expr.occS G k T F b a e ∧ U ⊆ V := by
  induction k generalizing S T F b a e with
  | zero => simp [Expr.occS] at h
  | succ k ih =>
    rw [Expr.occS,List.mem_cons] at h
    rcases h with eq | part
    · cases eq; exact ⟨T,by simp [Expr.occS],sub⟩
    obtain ⟨⟨q,β,g,r,W⟩,child,mem⟩ := List.mem_flatMap.mp part
    obtain ⟨X,hx,sx⟩ := kids_mono agree sub F b a e child
    obtain ⟨V,hv,sv⟩ := ih sx g r β q mem
    refine ⟨V,?_,sv⟩
    rw [Expr.occS]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hx,hv⟩)

theorem rootNodes_mono (agree : ∀ π o, M π = some o → G π = some o)
    {I J : Finset Instance} (sub : I ⊆ J) {ro F ν Φ}
    (mem : ν ∈ rootNodes M I F ro) (frame : Φ ∈ ν.2.2.2.2) :
    ∃ μ ∈ rootNodes G J F ro, μ.1 = ν.1 ∧ Φ ∈ μ.2.2.2.2 := by
  rcases ν with ⟨p,f,b,a,U⟩
  have roots : rootFrames I ro.1 ⊆ rootFrames J ro.1 := Finset.image_mono _ sub
  obtain ⟨V,hv,sv⟩ := occS_mono agree roots _ F false ro.2.2 ro.2.1 mem
  exact ⟨_,hv,rfl,sv frame⟩

variable {P : Program} {A : Annotations} {N : Nat} {I J : Nat → Finset Instance}

theorem rootPlaces_mono (agree : ∀ π o, M π = some o → G π = some o)
    (sub : ∀ d D, P.definitions[d]? = some D → I d ⊆ J d) :
    rootPlaces P A N M I ⊆ rootPlaces P A N G J := by
  intro π h
  obtain ⟨d,D,ro,ν,hd,hr,hn,Φ,hΦ,rfl⟩ := mem_rootPlaces.mp h
  obtain ⟨μ,hm,eq,hf⟩ := rootNodes_mono agree (sub d D hd) hn hΦ
  exact mem_rootPlaces.mpr ⟨d,D,ro,μ,hd,hr,hm,Φ,hf,by rw [eq]⟩

theorem sizeOfPlaces_mono (sub : ∀ d D, P.definitions[d]? = some D → I d ⊆ J d) :
    sizeOfPlaces P I ⊆ sizeOfPlaces P J := by
  intro π h
  obtain ⟨d,D,j,t,r,hd,hj,ht,hr,rfl⟩ := mem_sizeOfPlaces.mp h
  exact mem_sizeOfPlaces.mpr ⟨d,D,j,t,r,hd,sub d D hd hj,ht,hr,rfl⟩

variable {c : Ctx} {es : List Entry}

/-- A row has no captured arguments, so its path and definition identify it
even if the list's owner was reached by many different computations. -/
noncomputable def inputRows (intake : c.FiniteIntake) (d : Nat) : Finset Instance :=
  intake.finite.toFinset.biUnion fun k =>
    match c.req k with
    | some (.rows n) => (Finset.range n).image fun j => Instance.mk d (k ++ [.position (j+1)]) []
    | _ => ∅

theorem inputRows_mem (intake : c.FiniteIntake) (d : Nat) {k : Key} {n j : Nat}
    (rows : c.req k = some (.rows n)) (lt : j < n) :
    Instance.mk d (k ++ [.position (j+1)]) [] ∈ inputRows intake d := by
  refine Finset.mem_biUnion.mpr ⟨k,intake.finite.mem_toFinset.mpr (by
    change c.req k ≠ none
    rw [rows]; simp),?_⟩
  rw [rows]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr lt)

/-- Only applications need the preceding stage. Neither a row nor a root
consumes any part of the application order. -/
noncomputable def instanceSpace (intake : c.FiniteIntake) (A : Annotations) (N : Nat)
    (G : Memo) : Nat → Nat → Finset Instance
  | 0, _ => ∅
  | k+1, d =>
    (if d = c.prog.root then {c.rootInstance} else ∅) ∪ inputRows intake d ∪
      appInsts (applyInst d) d (allNodes c.prog A N G (instanceSpace intake A N G k))

theorem instanceSpace_covers (intake : c.FiniteIntake) (scope : Scoped c.prog A)
    (agree : ∀ π o, Memo.ofEntries es π = some o → G π = some o)
    (made : ∀ e ∈ es, Made c es e.place.frame.instance)
    (cover : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A N (Memo.ofEntries es) (answerInstances es) ∨
      e.place ∈ sizeOfPlaces c.prog (answerInstances es))
    (k d : Nat) (D : Definition) (hd : c.prog.definitions[d]? = some D)
    (order : c.prog.definitions.length ≤ c.prog.dnum A d + k) :
    answerInstances es d ⊆ instanceSpace intake A N G k d := by
  induction k generalizing d D with
  | zero =>
    have := c.prog.dnum_lt_length scope (List.getElem?_eq_some_iff.mp hd).1
    omega
  | succ k ih =>
    intro i hi
    obtain ⟨defn,e,he,eq⟩ := mem_answerInstances.mp hi
    have produced : Made c es i := eq ▸ made e he
    rw [instanceSpace]
    cases produced with
    | root =>
      change c.prog.root = d at defn
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [defn]))
    | @row a Φ l fb f n j D' m _ _ _ _ _ _ _ rows lt =>
      change f = d at defn
      subst f
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      simpa using inputRows_mem intake d rows lt
    | @apply a Φ f name args ha place =>
      change f = d at defn
      subst f
      apply Finset.mem_union_right
      rcases cover a ha with root | size
      · rw [place] at root
        obtain ⟨p,D',ro,ν,hp,hr,hn,Ψ,hΨ,eq⟩ := mem_rootPlaces.mp root
        obtain ⟨rfl,expr⟩ := Place.mk.inj eq
        obtain ⟨o,ho,oe⟩ := rootNodes_occ _ _ _ _ _ hn
        have higher := apply_lt scope hp (List.mem_map_of_mem hr : ro.2 ∈ D'.roots A p)
          0 ho (oe.trans expr.symm)
        obtain ⟨μ,hm,em,hf⟩ := rootNodes_mono agree (ih p D' hp (by omega)) hn hΨ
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
