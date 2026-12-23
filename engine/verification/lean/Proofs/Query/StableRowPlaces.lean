module
public import Proofs.Query.StableRowFits
public import Proofs.WorksFinite

@[expose] public section
namespace Lemma.Ir.RowFork

open Classical Works Lemma.Link

noncomputable def wide (n : Nat) := (context n).widening (annotations n)
def start (n : Nat) := (place n).frame.start
def main (n : Nat) : Instance := .mk (n+1) [] []
def representative (n : Nat) : Instance := .mk n rowPath []
def slots (n : Nat) : List Place :=
  [⟨frame n 0,guard.expr⟩,⟨frame n 1,(rows n).expr⟩,⟨frame n 1,.list [] (.inst {n})⟩,
    place n,⟨frame n 2,field n⟩,⟨frame n 2,.first (.name 1)⟩,⟨frame n 2,.name 1⟩,
    ⟨frame n 2,.name 0⟩,⟨frame n 2,.boolean true⟩]

variable {n : Nat} {π : Place} {i : Instance}

theorem slot_parts (mem : π ∈ slots n) {p : Expr} (child : p ∈ π.expr.parts) :
    (⟨π.frame,p⟩ : Place) ∈ slots n := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [slots,place,choice,field,rows,guard,result,Expr.parts] at child ⊢ <;> grind

theorem slot_plain (mem : π ∈ slots n) :
    π.expr.bodyOp? = none ∧ (∀ f j args, π.expr ≠ .apply f j args) ∧
    (∀ a b, π.expr ≠ .append a b) ∧ suppliedCost (context n) π = 0 ∧ shapeCost π = 0 := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [guard,result,rows,place,choice,field,Expr.bodyOp?,suppliedCost,shapeCost,context]

theorem root_occ {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR (program n) (annotations n) d Γ ops oe ow e a)
    (eq : d = n+1) : (⟨(main n).frameOf ow,e⟩ : Place) ∈ slots n := by
  induction h with
  | member hD hm =>
    subst eq
    rw [root_at] at hD
    cases hD
    simp only [root,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | size hD ht _ | sizeOf hD ht _ =>
    rw [(member_bound (List.mem_of_getElem? hD)).1] at ht
    cases ht
  | part _ hp _ _ ih | fallback _ hp ih => exact slot_parts ih (List.of_mem_zip hp).1
  | operand _ hb _ ih | body _ hb _ _ _ _ ih =>
    have plain := (slot_plain ih).1
    exact absurd hb (by rw [plain]; simp)

theorem row_of {d : Nat} (h : (program n).RowOf d) : d = n := by
  obtain ⟨D,hD,m,hm,ty⟩ := h
  rcases mem_def hD with rfl | ⟨f,_,rfl⟩
  · simp only [root,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp [guard,result,flag,rows,entry] at ty
    exact ty.symm
  · obtain rfl := List.mem_singleton.mp hm
    simp [result,flag] at ty

theorem within {x : Bit} (h : x.Within (.frame (frame n 2))) :
    x = .frame (frame n 2) ∨ x = .inst (main n) := by
  cases h with
  | refl => exact .inl rfl
  | tail h child =>
    obtain rfl := List.mem_singleton.mp (show _ ∈ [Bit.inst (main n)] from child)
    cases h with
    | refl => exact .inr rfl
    | tail _ mem => cases mem

def baseFrame (n : Nat) (Φ : Frame) : Prop :=
  ∃ i ow, (i = main n ∨ i = representative n) ∧ Φ = i.frameOf ow

theorem slot_of_base {Φ : Frame} {e : Expr} (hf : baseFrame n Φ)
    (good : GoodP (wide n) (annotations n) ⟨Φ,e⟩) :
    (⟨Φ,e⟩ : Place) ∈ slots n := by
  obtain ⟨i,ow,hi,rfl⟩ := hf
  rcases hi with rfl | rfl
  · obtain ⟨_,_,_,occ⟩ := good_occR good
    exact root_occ occ rfl
  · obtain ⟨-,hf⟩ := good
    cases hf with
    | mk hi => exact (CleanEntry.goodI_not_starts (by exact id) hi ⟨[],rfl⟩).elim

theorem made_instance (h : MadeI (wide n) (annotations n) (start n) i) :
    i = main n ∨ i = representative n := by
  induction h using MadeI.rec (motive_2 := fun Φ _ => baseFrame n Φ) with
  | start h =>
    rcases within (n := n) h with eq | eq
    · cases eq
    · exact .inl (Bit.inst.inj eq)
  | root => exact .inl rfl
  | pending hd =>
    obtain rfl := row_of (n := n) hd
    exact .inr rfl
  | row _ hr => cases hr
  | apply _ hg ih => exact ((slot_plain (slot_of_base ih hg)).2.1 _ _ _ rfl).elim
  | base _ ow ih => exact ⟨_,ow,ih,rfl⟩
  | unknown _ hg hb _ ih | element _ hg hb _ _ _ _ ih =>
    have plain := (slot_plain (slot_of_base ih hg)).1
    exact absurd hb (by rw [plain]; simp)
  | _ =>
    rename_i Φ h
    rcases within (n := n) h with eq | eq
    · exact ⟨_,some 2,.inl rfl,Bit.frame.inj eq⟩
    · cases eq

theorem no_operator {e : Expr} (he : (program n).HasExpr e) : e.bodyOp? = none := by
  rcases mem_syntax.mp (has_syntax n e he) with h | ⟨d,hd,h⟩
  · simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [branchExprs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem made_slot (h : MadeP (wide n) (annotations n) (start n) π) : π ∈ slots n := by
  obtain ⟨Φ,e⟩ := π
  obtain ⟨good,hf⟩ := h
  apply slot_of_base _ good
  cases hf with
  | start h =>
    rcases within (n := n) h with eq | eq
    · exact ⟨_,some 2,.inl rfl,Bit.frame.inj eq⟩
    · cases eq
  | base h ow => exact ⟨_,ow,made_instance h,rfl⟩
  | unknown _ h hb | element _ h hb =>
    have plain := no_operator (n := n) (good_hasExpr h)
    exact absurd hb (by rw [plain]; simp)

theorem slots_bound (n : Nat) :
    {π | MadeP (wide n) (annotations n) (start n) π}.Finite ∧
    (wide n).places (annotations n) (start n) ≤ 9 := by
  have sub : {π | MadeP (wide n) (annotations n) (start n) π} ⊆ ((slots n).toFinset : Set Place) :=
    fun _ h => List.mem_toFinset.mpr (made_slot h)
  have f := (slots n).toFinset.finite_toSet
  have bound := Set.ncard_le_ncard sub f
  rw [Set.ncard_coe_finset] at bound
  exact ⟨f.subset sub,bound.trans (slots n).toFinset_card_le⟩

theorem instances_bound (n : Nat) :
    {i | MadeI (wide n) (annotations n) (start n) i}.Finite ∧
    (wide n).instances (annotations n) (start n) ≤ 2 := by
  have sub : {i | MadeI (wide n) (annotations n) (start n) i} ⊆ ({main n,representative n} : Set Instance) :=
    fun _ h => made_instance h
  have f := (Set.finite_singleton (representative n)).insert (main n)
  have bound := Set.ncard_le_ncard sub f
  refine ⟨f.subset sub,bound.trans ?_⟩
  exact (Set.ncard_insert_le _ _).trans (by simp)

end Lemma.Ir.RowFork
