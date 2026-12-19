module
public import Proofs.Encode.TyReps

/-! `RepNamed`: what the Rust data stand for is a representable program (`Ir.Program.Named`) and
representable limits. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem forall₂_exists_left' {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem usize_lt_nameLimit' (x : U32) : x.val < nameLimit := by
  have := x.hmax
  simp only [nameLimit]
  scalar_tac

theorem dimRep_named {v : alloc.vec.Vec (Usize × I64)} {d : Dimension} (h : DimRep v d) :
    Meas.Named (.dimension d) := by
  have key : ∀ m, d m ≠ 0 → ∃ p ∈ v.val, p.1.val = m ∧ d m = p.2.val := by
    intro m hm
    have h2 := h.2.2 m
    cases hf : v.val.find? (fun p => p.1.val == m) with
    | none => simp [hf] at h2; exact absurd h2 hm
    | some p =>
      simp only [hf, Option.map_some, Option.getD_some] at h2
      refine ⟨p, List.mem_of_find?_eq_some hf, ?_, h2⟩
      have := List.find?_some hf
      simpa using this
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · have hm' : d m ≠ 0 := by simpa using hm
    obtain ⟨p, hp, hpm, _⟩ := key m hm'
    rw [← hpm]
    exact lt_of_lt_of_le (h.2.1 p hp).1 measureLimit_le
  · by_cases hm : d m = 0
    · rw [hm]; constructor <;> norm_num
    · obtain ⟨p, hp, _, hd⟩ := key m hm
      rw [hd]
      have h1 := p.2.hmin
      have h2 := p.2.hmax
      simp only [IScalarTy.numBits] at h1 h2
      constructor <;> scalar_tac

theorem measRep_named {m : ir.syntax.Meas} {n : Meas} (h : MeasRep m n) : n.Named := by
  cases m <;> cases n <;> simp [MeasRep] at h <;> first | trivial | exact dimRep_named h

theorem setRep_named {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s) :
    ∀ d ∈ s, d < nameLimit := by
  intro d hd
  rw [h.2.2] at hd
  exact h.2.1 d (List.mem_toFinset.mp hd)

theorem rangeOfRep_named {m : ir.syntax.RangeOf} {n : RangeOf} (h : RangeOfRep m n) : n.Named := by
  cases m <;> cases n <;> simp [RangeOfRep] at h <;> first | trivial | exact measRep_named h

theorem partRep_named {m : ir.syntax.Part} {n : Part} (h : PartRep m n) : n.Named := by
  cases m <;> cases n <;> simp [PartRep] at h <;> first | trivial | exact measRep_named h

theorem keyPartRep_named {m : ir.syntax.KeyPart} {n : KeyPart} (h : KeyPartRep m n) : n.Named := by
  cases m <;> cases n <;> simp [KeyPartRep] at h <;> exact partRep_named h

theorem elemRep_named {m : ir.syntax.Elem} {n : Elem} (h : ElemRep m n) : n.Named := by
  cases m <;> cases n <;> simp [ElemRep] at h <;>
    first | trivial | exact measRep_named h | exact rangeOfRep_named h | exact setRep_named h | exact h.2

theorem tyRep_named {m : ir.syntax.Ty} {n : Ty} (h : TyRep m n) : n.Named := by
  cases m <;> cases n <;> simp [TyRep] at h
  · exact elemRep_named h
  · exact elemRep_named h
  · refine ⟨setRep_named h.1, fun p hp => ?_⟩
    obtain ⟨a, _, ha⟩ := forall₂_exists_left' h.2 hp
    exact keyPartRep_named ha


/-! ## Expressions -/

theorem argsRep_named {nodes : List ir.program.Node} :
    ∀ {a : List ir.program.Argument} {ars : List (Nat × Expr)}, ArgsRep nodes a ars →
      ∀ x ∈ ars, x.1 < nameLimit ∧ ∃ j, ExprRep nodes j x.2
  | _, _, .nil => by simp
  | _, _, .cons hl he hr => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hl.2, _, he⟩
    · exact argsRep_named hr x hx

theorem factorsRep_named {nodes : List ir.program.Node} :
    ∀ {a : List ir.program.Factor} {fl : List (Expr × Nat × Nat × Int)}, FactorsRep nodes a fl →
      ∀ x ∈ fl, (x.2.1 < nameLimit ∧ x.2.2.1 < nameLimit ∧ Exponent x.2.2.2) ∧ ∃ j, ExprRep nodes j x.1
  | _, _, .nil => by simp
  | _, _, .cons he hm hu hz hr => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨hm.2, hu.2, hz.2⟩, _, he⟩
    · exact factorsRep_named hr x hx

theorem branchesRep_named {nodes : List ir.program.Node} :
    ∀ {a : List ir.program.Branch} {bl : List (Expr × Expr)}, BranchesRep nodes a bl →
      ∀ x ∈ bl, (∃ j, ExprRep nodes j x.1) ∧ ∃ j, ExprRep nodes j x.2
  | _, _, .nil => by simp
  | _, _, .cons hc hv hr => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨_, hc⟩, _, hv⟩
    · exact branchesRep_named hr x hx

theorem text_named {v : alloc.vec.Vec U32} {ps : List Nat} (hp : v.val.map (·.val) = ps) :
    ∀ p ∈ ps, p < nameLimit := by
  intro p hpm
  rw [← hp] at hpm
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hpm
  exact usize_lt_nameLimit' x

theorem partsOf {nodes : List ir.program.Node} {l : List Nat} {es : List Expr}
    (h : List.Forall₂ (ExprRep nodes) l es) : ∀ p ∈ es, ∃ j, ExprRep nodes j p := by
  intro p hp
  obtain ⟨a, _, ha⟩ := forall₂_exists_left' h hp
  exact ⟨a, ha⟩

/-- The parts of two. -/
theorem parts2 {nodes : List ir.program.Node} {a b : Nat} {x y : Expr} (hx : ExprRep nodes a x)
    (hy : ExprRep nodes b y) : ∀ p ∈ [x, y], ∃ j, ExprRep nodes j p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨_, hx⟩
  · exact ⟨_, hy⟩

theorem parts1 {nodes : List ir.program.Node} {a : Nat} {x : Expr} (hx : ExprRep nodes a x) :
    ∀ p ∈ [x], ∃ j, ExprRep nodes j p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [hp]
  exact ⟨_, hx⟩

theorem parts0 {nodes : List ir.program.Node} : ∀ p ∈ ([] : List Expr), ∃ j, ExprRep nodes j p := by
  intro p hp; simp at hp

/-- A represented expression is named, and its parts are represented. -/
theorem exprRep_node {nodes : List ir.program.Node} {i : Nat} {e : Expr} (h : ExprRep nodes i e) :
    e.Named ∧ ∀ p ∈ e.parts, ∃ j, ExprRep nodes j p := by
  cases h with
  | boolean _ => exact ⟨True.intro, parts0⟩
  | number _ hv hq hs => exact ⟨hs, parts0⟩
  | text _ hp => exact ⟨text_named hp, parts0⟩
  | givenNone _ hl => exact ⟨hl.2, parts0⟩
  | givenSome _ hl he => exact ⟨hl.2, parts1 he⟩
  | self _ => exact ⟨True.intro, parts0⟩
  | «name» _ hl => exact ⟨hl.2, parts0⟩
  | binder _ hk => exact ⟨hk.2, parts0⟩
  | project _ he hl hs ht => exact ⟨⟨hl.2, setRep_named hs, tyRep_named ht⟩, parts1 he⟩
  | apply _ hd hn ha =>
    refine ⟨⟨hd.2, hn.2, fun a ha' => (argsRep_named ha a ha').1⟩, ?_⟩
    intro p hp
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hp
    exact (argsRep_named ha a ha').2
  | unit _ hf =>
    refine ⟨fun f hf' => (factorsRep_named hf f hf').1, ?_⟩
    intro p hp
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hp
    exact (factorsRep_named hf a ha').2
  | prim _ he => exact ⟨True.intro, partsOf he⟩
  | range _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | lower _ hx => exact ⟨True.intro, parts1 hx⟩
  | upper _ hx => exact ⟨True.intro, parts1 hx⟩
  | member _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | «and» _ he => exact ⟨True.intro, partsOf he⟩
  | «or» _ he => exact ⟨True.intro, partsOf he⟩
  | choose _ hd hb ht =>
    refine ⟨tyRep_named ht, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with rfl | ⟨x, hx, hp⟩
    · exact ⟨_, hd⟩
    · simp only [List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (branchesRep_named hb x hx).1
      · exact (branchesRep_named hb x hx).2
  | violate _ hg he ht => exact ⟨⟨hg.2, tyRep_named ht⟩, partsOf he⟩
  | list _ he ht => exact ⟨elemRep_named ht, partsOf he⟩
  | append _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | map _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | filter _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | sort _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | find _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | any _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | all _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | sum _ hx hy ht => exact ⟨elemRep_named ht, parts2 hx hy⟩
  | product _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | top _ hx hy => exact ⟨True.intro, parts2 hx hy⟩
  | first _ hx => exact ⟨True.intro, parts1 hx⟩
  | last _ hx => exact ⟨True.intro, parts1 hx⟩
  | unique _ hx => exact ⟨True.intro, parts1 hx⟩
  | index _ hx => exact ⟨True.intro, parts1 hx⟩
  | lookup _ hx he =>
    refine ⟨True.intro, ?_⟩
    intro p hp
    simp only [Expr.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨_, hx⟩
    · exact partsOf he p hp
  | sizeOf _ hm hu => exact ⟨⟨hm.2, hu.2⟩, parts0⟩


/-- A sub-expression of a represented expression is represented and named. -/
theorem sub_rep {nodes : List ir.program.Node} {e root : Expr} (h : Expr.Sub e root) {i : Nat}
    (hr : ExprRep nodes i root) : e.Named ∧ ∃ j, ExprRep nodes j e := by
  induction h generalizing i with
  | refl => exact ⟨(exprRep_node hr).1, _, hr⟩
  | tail _ hstep ih =>
    obtain ⟨j, hj⟩ := (exprRep_node hr).2 _ hstep
    exact ih hj

theorem measureDecl_named {m : ir.program.MeasureDecl} {n : MeasureDecl} (h : MeasureDeclRep m n) :
    n.Named := by
  cases m <;> cases n <;> simp [MeasureDeclRep] at h
  · trivial
  · intro f hf
    obtain ⟨a, _, ha⟩ := forall₂_exists_left' h hf
    exact ⟨ha.1.2, ha.2.2⟩

theorem programRep_named {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) : P.Named := by
  obtain ⟨hd, hm, hroot, -⟩ := h
  refine ⟨hroot.2, ?_, ?_, ?_⟩
  · intro m hmem
    obtain ⟨a, _, ha⟩ := forall₂_exists_left' hm hmem
    exact measureDecl_named ha
  · intro D hD
    obtain ⟨d, _, ⟨hmem, hkey, htab⟩⟩ := forall₂_exists_left' hd hD
    refine ⟨fun m hm' => ?_, fun l hl => ?_, fun t ht => ?_⟩
    · obtain ⟨a, _, ha⟩ := forall₂_exists_left' hmem hm'
      exact ⟨ha.1.2, ha.2.2.1.2, tyRep_named ha.2.1⟩
    · obtain ⟨a, _, ha⟩ := forall₂_exists_left' hkey hl
      exact ha.2
    · obtain ⟨a, _, ha⟩ := forall₂_exists_left' htab ht
      refine ⟨ha.1.2, fun r hr => ?_⟩
      obtain ⟨b, _, hb⟩ := forall₂_exists_left' ha.2 hr
      exact hb.1.2
  · intro e ⟨D, hD, hcase⟩
    obtain ⟨d, _, ⟨hmem, hkey, htab⟩⟩ := forall₂_exists_left' hd hD
    rcases hcase with ⟨m, hm', hsub⟩ | ⟨t, ht, r, hr, hsub⟩
    · obtain ⟨a, _, ha⟩ := forall₂_exists_left' hmem hm'
      exact (sub_rep hsub ha.2.2.2).1
    · obtain ⟨a, _, ha⟩ := forall₂_exists_left' htab ht
      obtain ⟨b, _, hb⟩ := forall₂_exists_left' ha.2 hr
      rcases hsub with hsub | rfl
      · exact (sub_rep hsub hb.2).1
      · exact ⟨ha.1.2, hb.1.2⟩

theorem repNamed : RepNamed :=
  fun _ _ h => programRep_named h

end Lemma.Link.Encode
