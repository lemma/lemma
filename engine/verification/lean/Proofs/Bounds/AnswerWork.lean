module
public import Proofs.Bounds.PlaceCount
public import Proofs.Bounds.ProgramSpace
public import Proofs.FiniteEvaluation
public import Proofs.Machine.TotalResponse
public import Proofs.Query.WorkStart

/-! A common charge for root evaluation, sweep and total evaluation.
The number of entries comes from the program cover. The shape and supplied
charges use the program syntax and the largest supplied value, independently
of how often that value is read. -/

@[expose] public section

namespace Lemma.Machine

open Classical Lemma.Ir Lemma.Ir.BoundProof Lemma.Link Lemma.Link.QueryContract
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {c : Ctx} {A : Annotations} {es E : List Entry} {n r : Nat}

/-- Maximum number of enclosing list operators at a written occurrence. -/
noncomputable def binderCount (P : Program) (A : Annotations) : Nat :=
  sSup {n | ∃ d Γ ops oe ow e a, OccR P A d Γ ops oe ow e a ∧ n = oe.length}

theorem binders_le {P : Program} {d Γ ops oe ow e a}
    (occ : OccR P A d Γ ops oe ow e a) : oe.length ≤ binderCount P A := by
  refine le_csSup ?_ ⟨d,Γ,ops,oe,ow,e,a,occ,rfl⟩
  obtain ⟨b,hb⟩ := ((Works.exprs_finite P).image (fun x : Expr => sizeOf x)).bddAbove
  refine ⟨b,?_⟩
  rintro k ⟨_,_,_,_,_,_,_,h,rfl⟩
  exact (Nat.le_add_left _ _).trans (Works.occR_size (fun x hx => hb ⟨x,hx,rfl⟩) h)

private theorem shape_le (setup : Setup c A) (law : TotalLaw c E) {e : Entry} (mem : e ∈ E) :
    shapeCost e.place ≤ c.prog.mostParts + binderCount c.prog A := by
  obtain ⟨_,_,_,occ⟩ := Works.good_occR (RKA.answer_good_w0 setup law (stepHyp setup) e mem)
  have parts : e.place.expr.parts.length ≤ c.prog.mostParts := Program.parts_le (Works.occR_hasExpr occ)
  have bind : e.place.frame.positions.length ≤ binderCount c.prog A := by
    simpa only [Frame.positions, Frame.operators, List.length_map] using binders_le (P := c.prog) occ
  unfold shapeCost
  split
  · rename_i h
    rw [h] at parts
    exact Nat.add_le_add (by simpa [Expr.parts] using parts) bind
  · rename_i h
    rw [h] at parts
    exact le_trans (by simpa [Expr.parts] using parts) (Nat.le_add_right _ _)
  · exact Nat.zero_le _

/-- Only one vector of captured arguments is built for a row list. -/
noncomputable def supplyLimit (c : Ctx) : Nat :=
  c.valueCost + 2 * mostOf (fun D => mostOf (fun m => m.rowArguments.length) D.members)
    c.prog.definitions

theorem suppliedCost_le (intake : c.Intake) (π : Place) : suppliedCost c π ≤ supplyLimit c := by
  unfold suppliedCost supplyLimit
  split
  · rename_i l fb eq
    cases got : c.req (π.frame.instance.path ++ [.label l]) with
    | none => exact Nat.zero_le _
    | some v =>
      refine Nat.add_le_add (Ctx.le_values intake.finite ReqVal.cost got) ?_
      unfold captureCells
      split
      · refine Nat.mul_le_mul_left _ ?_
        unfold Program.rowArguments
        cases hd : c.prog.definitions[π.frame.instance.definition]? with
        | none => exact Nat.zero_le _
        | some D =>
          rw [Option.bind_some]
          cases hm : D.member l with
          | none => exact Nat.zero_le _
          | some m =>
            simpa using (le_mostOf (fun x : MemberDecl => x.rowArguments.length) (member_mem_label hm).1).trans
              (le_mostOf (fun D : Definition => mostOf (fun x : MemberDecl => x.rowArguments.length) D.members)
                (List.mem_of_getElem? hd))
      · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Read multiplicity and list length are separate. A step may read the
same dependency repeatedly and a list may contain repeated elements. -/
structure Widths (es : List Entry) (n r : Nat) : Prop where
  rows : ∀ e ∈ es, e.outcome.listLen ≤ n
  reads : ∀ e ∈ es, e.reads.length ≤ r

theorem Widths.memo (width : Widths es n r) : ListWidth (Memo.ofEntries es) n := by
  intro π o got
  obtain ⟨_,e,he,_,rfl⟩ := RKA.entry_of_memo got
  exact width.rows e (List.mem_of_getElem? he)

theorem max_le_of_entries {f : Entry → Nat} {b : Nat}
    (cap : ∀ e ∈ es, f e ≤ b) : maxOf (es.map f) ≤ b := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    exact max_le (cap e (List.mem_cons_self ..))
      (ih fun a ha => cap a (List.mem_cons_of_mem _ ha))

/-- The arithmetic of `answerWork`, charged by the program and the
request under a bound on local rule widths. -/
noncomputable def answerLimit (c : Ctx) (A : Annotations) (n r : Nat) : Nat :=
  let places := placeCount c A n
  let shape := c.prog.mostParts + binderCount c.prog A
  let push := 18 + (supplyLimit c + shape)
  let entry := push + 18 + 4 * max r n + shape
  c.requestWork + c.requestCost + 4 * c.requestPaths + 2 * rootMembers c + 1 +
    (entry + push) * places + places * supplyLimit c +
    (entry * places + places * supplyLimit c) + 2 * (places * places) + 8 * places +
    n * (c.prog.maxKey + 1) + (r + supplyLimit c)

theorem answerWork_le (setup : Setup c A) (law : TotalLaw c E) (width : Widths E n r)
    (answer : IsAnswer c es) (sub : es ⊆ E) :
    answerWork c es ≤ answerLimit c A n r := by
  let shape := c.prog.mostParts + binderCount c.prog A
  let push := 18 + (supplyLimit c + shape)
  let entry := push + 18 + 4 * max r n + shape
  have count := answer_count setup law.1 law.placedIn width.memo
  have len := (List.Nodup.length_le_of_subset (List.Nodup.of_map _ answer.1) sub).trans count
  have shapeBound : maxOf (es.map fun e => shapeCost e.place) ≤ shape :=
    max_le_of_entries fun e he => shape_le setup law (sub he)
  have pushBound : pushRate c es ≤ push :=
    Nat.add_le_add_left (max_le_of_entries fun e he =>
      Nat.add_le_add (suppliedCost_le setup.intake _) (shape_le setup law (sub he))) _
  have entryBound : entryRate c es ≤ entry :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right pushBound _)
      (Nat.mul_le_mul_left _ (max_le_of_entries fun e he =>
        max_le_max (width.reads e (sub he)) (width.rows e (sub he))))) shapeBound
  have sum : supSum c es ≤ placeCount c A n * supplyLimit c := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ len)
    have h := List.sum_le_length_nsmul (es.map fun e => suppliedCost c e.place)
      (supplyLimit c) (by
        intro x hx
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
        exact suppliedCost_le setup.intake _)
    simpa [supSum] using h
  have rows : maxOf (es.map fun e => e.outcome.listLen * (c.prog.maxKey + 1)) ≤
      n * (c.prog.maxKey + 1) :=
    max_le_of_entries fun e he => Nat.mul_le_mul_right _ (width.rows e (sub he))
  have reads : maxOf (es.map fun e => e.reads.length + suppliedCost c e.place) ≤
      r + supplyLimit c :=
    max_le_of_entries fun e he => Nat.add_le_add (width.reads e (sub he)) (suppliedCost_le setup.intake _)
  have pair := Nat.mul_le_mul (Nat.add_le_add entryBound pushBound) len
  have single := Nat.mul_le_mul entryBound len
  have square := Nat.mul_le_mul len len
  unfold answerLimit answerWork
  dsimp only [entry, push, shape] at pair single ⊢
  omega

/-- Preparation and evaluation reuse indices. The extra initial cells are
the only term that depends on the state supplied by the caller. -/
noncomputable def workLimit (c : Ctx) (A : Annotations) (n r : Nat) : Nat :=
  max (planWork c.prog c.ann) (answerLimit c A n r)

theorem evalWork_le (setup : Setup c A) (law : TotalLaw c E) (width : Widths E n r)
    (eval : EvalLaw c es) : machineWork c es ≤ workLimit c A n r :=
  max_le_max le_rfl (answerWork_le setup law width eval.1
    (eval.subset law.1 fun π root => law.2.1 π (.root root)))

theorem sweepWork_le (setup : Setup c A) (law : TotalLaw c E) (width : Widths E n r)
    (sweep : SweepLaw c es) : machineWork c es ≤ workLimit c A n r :=
  max_le_max le_rfl (answerWork_le setup law width sweep.1 (sweep.in_total law))

theorem totalMachineWork_le (setup : Setup c A) (law : TotalLaw c E) (width : Widths E n r) :
    machineWork c E ≤ workLimit c A n r :=
  max_le_max le_rfl (answerWork_le setup law width law.1 (List.Subset.refl _))

theorem totalWork_le (setup : Setup c A) (law : TotalLaw c E) (width : Widths E n r) :
    totalWork c ≤ answerLimit c A n r := by
  have existsTotal : ∃ es, TotalLaw c es := ⟨E,law⟩
  rw [totalWork, dite_eq_left existsTotal]
  exact answerWork_le setup law width existsTotal.choose_spec.1 (existsTotal.choose_spec.subset law)

theorem workFromCells_le {b : Nat} (cost : machineWork c es ≤ b) (cells : Nat) :
    workFromCells c es cells ≤ b + (cells - (c.requestCost + c.requestPaths)) :=
  Nat.add_le_add_right cost _

end Lemma.Machine
