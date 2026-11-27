import Proofs.ValidAnnotateNotes

/-! Part 2c of `TreesValid`: a tree of an accepted program is annotated as a typed tree. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {K W : Nat}

/-- The lists and the paths of the declared types leave room for the terms of the tree: what
`Specification.Roomy` says of them, with the number of terms. A tree without terms has room. -/
structure TypesRoomy (t : ir.tree.Program) : Prop where
  lists : ∀ T ∈ declaredTypes t, ∀ n, T.list = some n →
    (n.val + 1) * (programTerms t).length ≤ Usize.max
  paths : ∀ T ∈ declaredTypes t, ∀ m path, measureOf T = some m → m.owned = .By path →
    path.labels.val.length + (programTerms t).length ≤ Usize.max

/-- The types that a tree needs can be written, with the greatest length of a declared list, and one
more. The numbers of its parts are those of lists that are there. A definition has two terms for a
parameter and at least one for a result, so its fields are within the size. A definition that gives a
scale is at a place in the tree. -/
theorem fine_of {t : ir.tree.Program} (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hr : TypesRoomy t) (hc : termCount t ≤ planning.sizes.SIZE.val) :
    ∃ K, Fine P S K (programTerms t).length :=
  ValidAnnotate.fine_of hP hS hr.lists hr.paths hc

/-- The terms of a spot are among those of the tree. -/
theorem spot_length {t : ir.tree.Program} {s : Spot} {ts : List ir.tree.Term}
    (h : s.terms t = some ts) : ts.length ≤ (programTerms t).length ∧ ∀ x ∈ ts, x ∈ programTerms t :=
  ValidAnnotate.spot_length h

/-- A spot that is not a body and not a literal argument is asked to be typed, as a tree of what is
asked. By `TypedWith` for each kind of spot, where `TreeProgram` says that its trees are of the terms of
the program: an owner is there only for a measure with a path (`Used.owners`, `ParameterFits`), and a
scale is a term of a dynamic unit (`Used.scales`, `TreeScale`). Derivations by `derives`. -/
theorem demanded {t : ir.tree.Program} (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hb : s.isBody = false) (hl : s.isLiteral = false) :
    ∃ h, Demand t P S R s h ∧ TreeTerms (s.site t) ts [h.term] ∧ Deriv P S h :=
  ValidAnnotate.demanded hP hS hT hs hb hl

/-- The scope of what is asked of a spot is that of the spot, and is fine, and is as it is when it is
capped; and so is its type. -/
theorem demand_scope {t : ir.tree.Program} (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) (hf : Fine P S K W) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) {h : Hyp}
    (hd : Demand t P S R s h) : SpotScope t R s h.scope ∧ ScopeFine P K W h.scope ∧
      capScope h.scope = h.scope ∧ HeightsOk h.scope (s.heights R) 0 ∧
      ∀ w, 1 ≤ w → w ≤ W → capTy K w h.ty = h.ty :=
  ValidAnnotate.demand_scope hP hS hT hf hs hd

/-- A tree is annotated as a typed tree. First the spots that are no bodies and no literal arguments
(`demanded`, `annotated_site` from 0). Then the bodies of a definition, from the last to the first: the
operators have the bodies in the order of the terms (`Used.operators`, `spot_terms`), and the bodies come
first with only operators of bodies before them, so the operator of a body is in a spot that is annotated
already, and owes it a derivation (`Owes`). It is in no literal argument, from the last definition to
the first: the application that uses a literal argument is then in a spot that is annotated already, and
`Owes.literals` derives it (`deriv_literal`, `literal_plain`). Its scope is that of its operator with one variable more, of
the type that is written for the elements (`written_of`), with the height of the list, and it starts at
the layer of the list. There are fewer variables than bodies, and than terms. Then the literal arguments,
each of one application at least (`Used.literals`), for all its uses (`annotated_literal`); an
application in a tree has its literals by `Owes.literals`. The annotated terms, variables and literals
make the tree `t'`, which is the same tree, and `Composes` is of it by `same_composes`. -/
theorem annotated {t : ir.tree.Program} (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) (hf : Fine P S K W)
    (hw : (programTerms t).length ≤ W) : ∃ t' A, SameTree t t' ∧ TypedTree t' P S R A :=
  ValidAnnotate.annotated hP hS hT hf hw

end Lemma.Proofs.Valid
