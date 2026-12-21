module
public import Proofs.Plan.TypingRustForms5
public import Proofs.Plan.KeyBuild
public import Proofs.Plan.TypeBody
public import Proofs.Plan.TypesWf5
public import Proofs.Common

/-! `keys_of_definitions`, `unique` and `index` of `Typer::combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- The key parts a definition declares, if it declares a key. -/
def kpOf (P : Program) (d : Nat) : Option (List KeyPart) :=
  (P.definitions[d]?).bind fun D => if D.key = [] then none else D.keyParts

theorem typ_keyParts_iff (P : Program) (s : Finset Nat) (ps : List KeyPart) :
    KeyParts P s ps ↔ s.Nonempty ∧ ∀ d ∈ s, kpOf P d = some ps := by
  unfold KeyParts kpOf
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd => ?_⟩
    obtain ⟨D, hD, hk, hp⟩ := h2 d hd
    simp [hD, hk, hp]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd => ?_⟩
    have := h2 d hd
    cases hD : P.definitions[d]? with
    | none => simp [hD] at this
    | some D =>
      by_cases hk : D.key = []
      · simp [hD, hk] at this
      · simp [hD, hk] at this
        exact ⟨D, rfl, hk, this⟩

theorem key_candidate (P : Program) (s : Finset Nat) {d : Nat} (hd : d ∈ s)
    {ps : Option (List KeyPart)} (first : kpOf P d = ps) :
    Typing.keyParts P s =
      ps.bind (fun parts => if KeyParts P s parts then some parts else none) := by
  classical
  by_cases yes : ∃ q, KeyParts P s q
  · have eq := (typ_keyParts_iff P s yes.choose).mp yes.choose_spec
    rw [← first,eq.2 d hd]
    simp [Typing.keyParts,yes,yes.choose_spec]
  · have never : ∀ q, ¬ KeyParts P s q := not_exists.mp yes
    cases ps <;> simp [Typing.keyParts,never]

theorem candidate_read (sv : alloc.vec.Vec Usize) :
    ∃ b, core.slice.Slice.is_empty sv.deref = ok b ∧ ((b = true) = (sv.length = 0)) := by
  simp [core.slice.Slice.is_empty]

open plan.occurrences.Direct.Insts CopyTrace

abbrev directParts := plan.measures.key_parts (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)
  (Lemma_irPlanPremisesTableBuffer (Usize × I64))

theorem typ_key_parts {rd : ir.program.Definition} {D : Definition}
    {nodes : List ir.program.Node} (hdef : DefRep nodes rd D) :
    ∃ r, directParts rd () = ok (.Ok r,()) ∧
      OptRep (fun (v : alloc.vec.Vec ir.syntax.KeyPart) ps => List.Forall₂ KeyPartRep v.val ps)
        r D.keyParts := by
  obtain ⟨out,eq,call⟩ := KeyMaterial.build rd
  refine ⟨out,direct_ok (call (s := BinderStorage.elements) (state := ()) (prior := [])
    (direct_fresh _ _) (direct_fresh _ _) trivial),?_⟩
  have rep := KeyMaterial.parts_rep hdef
  rw [← eq] at rep
  generalize D.keyParts = result at rep ⊢
  cases out <;> cases result <;> simp only [OptRep,Option.map] at rep ⊢
  exact rep

abbrev directKeys := plan.typing.forms.keys_of_definitions
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)
  (Lemma_irPlanPremisesTableBuffer (Usize × I64))

theorem typ_keys_of_definitions {rp ra P A} (hI : PlanInputs rp ra P A)
    {sv : alloc.vec.Vec Usize} {sl : Finset Nat} (hs : SetRep sv sl) :
    ∃ o, directKeys rp (alloc.vec.Vec.deref sv) () = ok (.Ok o,()) ∧
      OptRep (fun (v : alloc.vec.Vec ir.syntax.KeyPart) ps => List.Forall₂ KeyPartRep v.val ps) o
        (Typing.keyParts P sl) := by
  unfold directKeys plan.typing.forms.keys_of_definitions
  obtain ⟨b,empty,size⟩ := candidate_read sv
  rw [empty]
  cases b with
  | true =>
    have zero : sv.val.length = 0 := by simpa using size.symm
    have hsl : sl = ∅ := by rw [hs.2.2]; simp [ids,List.length_eq_zero_iff.mp zero]
    exact ⟨none,by simp,by simp [Typing.keyParts,hsl,KeyParts,OptRep]⟩
  | false =>
    have pos : 0 < sv.val.length := by
      have ne : sv.length ≠ 0 := fun h => Bool.false_ne_true (size.mpr h)
      exact Nat.pos_of_ne_zero ne
    let x := sv.val[0]
    have member : x ∈ sv.val := List.getElem_mem pos
    have hx : x.val ∈ sl := by
      rw [hs.2.2]
      simp only [ids,List.mem_toFinset,List.mem_map]
      exact ⟨x,member,rfl⟩
    have xrep : NatRep x x.val := ⟨rfl, lt_of_lt_of_le (hs.2.1 _ (by
      simp only [ids,List.mem_map]; exact ⟨x,member,rfl⟩)) nodeLimit_room.2⟩
    have read := typ_slice_index sv.deref 0#usize x (by simp [x,pos])
    obtain ⟨present,missing⟩ := typ_def_of hI.1 xrep
    cases hD : P.definitions[x.val]? with
    | none =>
      have bad : ¬ x < alloc.vec.Vec.len rp.definitions :=
        fun h => (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp (missing hD))) h
      rw [key_candidate P sl hx (ps := none) (by simp [kpOf,hD])]
      exact ⟨none,by simp only [bind_ok,read,bad,ite_false,Bool.false_eq_true],trivial⟩
    | some D =>
      obtain ⟨rd,hrd,hdef⟩ := present D hD
      have lt : x < alloc.vec.Vec.len rp.definitions := (List.getElem?_eq_some_iff.mp hrd).1
      have keylen : rd.key.val.length = D.key.length := hdef.2.1.length_eq
      simp only [bind_ok,read,lt,↓reduceIte,Lemma.Machine.scan_vec_index_ok _ _ _ hrd,
        Bool.false_eq_true]
      by_cases hk : D.key = []
      · have zero : rd.key.length = 0 := by simp [alloc.vec.Vec.length,hk] at keylen ⊢; omega
        rw [key_candidate P sl hx (ps := none) (by simp [kpOf,hD,hk])]
        exact ⟨none,by simp [alloc.vec.Vec.is_empty,zero],trivial⟩
      have ne : rd.key.length ≠ 0 := fun h => hk (List.length_eq_zero_iff.mp (keylen.symm.trans h))
      rw [key_candidate P sl hx (ps := D.keyParts) (by simp [kpOf,hD,hk])]
      obtain ⟨parts,call,rep⟩ := typ_key_parts hdef
      unfold directParts at call
      simp only [alloc.vec.Vec.is_empty,ne,decide_false,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,↓reduceIte]
      cases parts with
      | none =>
        have emptyParts := typ_optRep_none rep
        exact ⟨none,by simp,by simp [emptyParts,OptRep]⟩
      | some v =>
        obtain ⟨qs,eq,valid⟩ := typ_optRep_some rep
        rw [eq]
        obtain ⟨ok1,test,accept⟩ := spec_imp_exists (Tt_set_wf hI.1 hs valid false size)
        simp only [Bool.false_eq_true,↓reduceIte] at test
        cases ok1 <;> simp [test,← accept,OptRep,valid]

/-- The type of `unique` and `index` from the least type of the operand. -/
noncomputable def uniqueRes (P : Program) (D : Nat) (index : Bool) (KL : Ty) : Option Ty :=
  match Typing.listBase P D KL with
  | none => none
  | some e0 =>
    match e0.instDefs with
    | none => none
    | some s =>
      match Typing.keyParts P s with
      | none => none
      | some ps =>
        if index then (if Ty.WF P D (.keyed s ps) then some (.keyed s ps) else none)
        else some (.elem .boolean)

abbrev directUnique := plan.typing.forms.Typer.unique_type
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

theorem typ_unique_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {l : ir.syntax.Ty}
    {KL : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (hl : TyRep l KL) (index : Bool) :
    ∃ o, directUnique self rp l index () = ok (.Ok o,()) ∧
      OptRep TyRep o (uniqueRes P D index KL) := by
  unfold directUnique plan.typing.forms.Typer.unique_type uniqueRes
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  have checked := ho
  unfold directBase at checked
  simp only [checked,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | none => rw [typ_optRep_none hor]; exact ⟨none,rfl,trivial⟩
  | some e =>
    obtain ⟨E,eq,he⟩ := typ_optRep_some hor
    rw [eq]
    cases e <;> cases E <;> simp only [ElemRep] at he
    all_goals try exact ⟨none,rfl,trivial⟩
    case' Inst.inst sv sl =>
      have ids : SetRep sv sl := he
    case' Row.row f d =>
      obtain ⟨sv,single,ids⟩ := N.single f d he
      simp only [lift,singleton_direct single,bind_ok,uncurry]
    all_goals
      obtain ⟨parts,call,rep⟩ := typ_keys_of_definitions hI ids
      unfold directKeys at call
      simp only [call,bind_ok,uncurry,Elem.instDefs]
      cases parts with
      | none => rw [typ_optRep_none rep]; exact ⟨none,rfl,trivial⟩
      | some v =>
        obtain ⟨ps,equation,valid⟩ := typ_optRep_some rep
        rw [equation]
        cases index with
        | false => exact ⟨some (.Elem .Boolean),rfl,trivial⟩
        | true =>
          obtain ⟨b,hb,iff⟩ := typ_wf N self (.Keyed _ v) (T := .keyed _ ps) hI hD ⟨ids,valid⟩
          cases b <;> simp [hb,← iff,OptRep,TyRep,ids,valid]
end Lemma.Link
