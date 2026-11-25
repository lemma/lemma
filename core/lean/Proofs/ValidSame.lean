import Proofs.ValidNumbering
import Proofs.ValidSameTerms

/-! Trees that are the same but for their annotations, for parts 2 and 5 of `TreesValid`. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidSame TreesAccepted

/-- The terms are the same, but for their annotations. -/
abbrev SameList (a b : List ir.tree.Term) : Prop :=
  List.Forall₂ (fun x y => SameForm x.form y.form) a b

theorem SameTree.refl (t : ir.tree.Program) : SameTree t t := by
  have terms : ∀ v : alloc.vec.Vec ir.tree.Term, SameTerms v v :=
    fun v => List.forall₂_same.mpr fun _ _ => .same
  have optional : ∀ x : Option (alloc.vec.Vec ir.tree.Term), Option.Rel SameTerms x x := fun x => by
    cases x with
    | none => exact .none
    | some e => exact .some (terms e)
  refine ⟨rfl, rfl, List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, terms _⟩,
    List.forall₂_same.mpr fun d _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact List.forall₂_same.mpr fun _ _ => terms _
  · exact List.forall₂_same.mpr fun x _ => ⟨rfl, rfl, optional _, optional _,
      List.forall₂_same.mpr fun _ _ => ⟨rfl, terms _⟩⟩
  · exact List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, terms _⟩
  · exact List.forall₂_same.mpr fun _ _ => ⟨rfl, terms _⟩
  · exact List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, terms _⟩
  · exact List.forall₂_same.mpr fun _ _ => terms _

/-- Annotations are no part of `Composes`: a projection composes whatever its definitions are. So the
same trees are of the same terms. By the mutual recursion of `TreeTerms`, over sites whose bodies and
whose literal arguments are the same but for annotations. -/
theorem same_terms {t t' : ir.tree.Program} (h : SameTree t t') (s : Spot) {ts us : List ir.tree.Term}
    (hs : SameList ts us) {Ts : List Meaning.Term} (ht : TreeTerms (s.site t) ts Ts) :
    TreeTerms (s.site t') us Ts := by
  exact tree_terms_same ht _ _ (same_site h s) hs

/-- The same of one form. -/
theorem same_composes {t t' : ir.tree.Program} (h : SameTree t t') (s : Spot) {f g : ir.tree.Form}
    (hf : SameForm f g) {parts : List Meaning.Term} {T : Meaning.Term}
    (hc : Composes (s.site t) f parts T) : Composes (s.site t') g parts T := by
  exact composes_same hc (same_site h s) hf

/-- The spots of the same trees have the same terms. -/
theorem same_spots {t t' : ir.tree.Program} (h : SameTree t t') (s : Spot) :
    Option.Rel SameList (s.terms t) (s.terms t') := by
  exact same_terms_at h s

/-- The same trees are of the same programs: by `same_terms`, and since the other fields are equal. -/
theorem same_program {t t' : ir.tree.Program} {P : Meaning.Program} (h : SameTree t t')
    (hP : TreeProgram t P) : TreeProgram t' P := by
  have hlen := h.definitions.length_eq
  refine ⟨h.root ▸ hP.root, hP.precision, fun i d' hd' => ?_, same_used h hP.used, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hs⟩ := at_left h.definitions hd'
    exact same_sizes h.definitions hs (hP.sizes i d hd)
  · rw [← h.families]
    refine ⟨hP.families.1, fun F f scales hf hc => ?_⟩
    obtain ⟨h1, h2⟩ := hP.families.2 F f scales hf hc
    exact ⟨h1, fun u s s' hs hs' => same_scale h.definitions (h2 u s s' hs hs')⟩
  · refine forall_left' (fun a b c hab hac => ?_) h.implicits hP.implicits
    exact tree_terms_same hac _ _ ⟨h.definitions, hlen, .nil, rfl⟩ hab.2.2
  · refine ⟨hlen ▸ hP.definitions.1, fun i d' D hd' hD => ?_⟩
    obtain ⟨d, hd, hs⟩ := at_left h.definitions hd'
    exact same_definition_tree h.definitions hs (hP.definitions.2 i d D hd hD)

/-- The same trees have the same declared types, kinds and so on. -/
theorem same_signature {t t' : ir.tree.Program} {S : Meaning.Signature} (h : SameTree t t')
    (hS : TreeSignature t S) : TreeSignature t' S := by
  refine ⟨fun F family hF => hS.kind F family (h.families ▸ hF), ?_, ?_, ?_, ?_⟩
  · intro f x d' q' hd' hq'
    obtain ⟨d, hd, hs⟩ := at_left h.definitions hd'
    obtain ⟨q, hq, hp⟩ := at_left hs.parameters hq'
    rw [hS.parameter f x d q hd hq, hp.declared, hs.parameters.length_eq]
  · intro f r d' o' hd' ho'
    obtain ⟨d, hd, hs⟩ := at_left h.definitions hd'
    obtain ⟨o, ho, -, hp, -⟩ := at_left hs.outlets ho'
    rw [hS.result f r d o hd ho, hp, hs.parameters.length_eq]
  · intro g i' hi'
    obtain ⟨i, hi, hp, -⟩ := at_left h.implicits hi'
    rw [hS.implicit g i hi, hp]
  · intro g i' hi'
    obtain ⟨i, hi, -, hp, -⟩ := at_left h.implicits hi'
    rw [hS.fixed g i hi, hp]

/-- The same trees declare the same types. -/
theorem same_declared {t t' : ir.tree.Program} (h : SameTree t t') :
    declaredTypes t' = declaredTypes t := by
  unfold declaredTypes
  rw [same_map (fun _ _ hi => hi.1) h.implicits, same_flat_map (fun d d' hd => ?_) h.definitions]
  rw [same_map (fun _ _ hp => hp.declared) hd.parameters, same_map (fun _ _ ho => ho.2.1) hd.outlets]

/-- What is arranged is not in the annotations. -/
theorem same_arranged {t t' : ir.tree.Program} (h : SameTree t t') (ha : Arranged t) :
    Arranged t' := by
  have counts : ∀ {ts us : List ir.tree.Term}, SameList ts us → CountUp nameOf ts →
      CountUp nameOf us := fun hs hc => by
    unfold CountUp at hc ⊢
    rw [← same_filter_map (fun _ _ hf => same_name hf) hs]
    exact hc
  refine ⟨fun d' hd' => ?_, counts (same_root_terms h) ha.rootNames, fun y hy => ?_,
    fun d' hd' => ?_, ?_, h.families ▸ ha.families⟩
  · obtain ⟨d, hd, hs⟩ := mem_right h.definitions hd'
    exact counts (same_definition_terms hs) (ha.names d hd)
  · obtain ⟨x, hx, hf⟩ := mem_right (same_program_terms h) hy
    exact same_arranged_form hf (ha.forms x hx)
  · obtain ⟨d, hd, hs⟩ := mem_right h.definitions hd'
    have := ha.providers d hd
    rwa [same_map (fun _ _ hp => hp.1) hs.providers] at this
  · rw [same_declared h]
    exact ha.types

/-- The same trees have the same counts. -/
theorem same_counts {t t' : ir.tree.Program} (h : SameTree t t') : termCount t' = termCount t ∧
    scopeCount t' = scopeCount t ∧ (programTerms t').length = (programTerms t).length := by
  have hs := same_program_terms h
  refine ⟨?_, ?_, hs.length_eq.symm⟩
  · unfold termCount
    rw [hs.length_eq, same_filter_map (fun _ _ hf => same_found hf) hs,
      same_map (f := fun d : ir.tree.Definition => d.parameters.val.length)
        (fun _ _ hd => hd.parameters.length_eq) h.definitions]
  · unfold scopeCount
    rw [same_map (f := fun d : ir.tree.Definition =>
        2 + d.parameters.val.length + d.bodies.val.length) (fun _ _ hd => by
      rw [hd.parameters.length_eq, hd.bodies.length_eq]) h.definitions]

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidSame

open Specification Arranging ir.program Valid

/-! ## Types that are too large -/

/-- The greatest number. -/
def most : Usize := UScalar.ofNatCore Usize.max (by scalar_tac)

theorem most_large : 1048576 < most.val := by
  have : 1048576 < Usize.max := by scalar_tac
  simpa [most] using this

/-- The term, with a list of the greatest length. -/
def spoil (x : ir.tree.Term) : ir.tree.Term := { x with ty := { x.ty with list := some most } }

/-- A vector, with its elements changed. -/
def mapped {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β :=
  alloc.vec.Vec.from (v.val.map f) (by rw [List.length_map]; exact v.property)

theorem mapped_val {α β : Type} (f : α → β) (v : alloc.vec.Vec α) :
    (mapped f v).val = v.val.map f := by
  simp [mapped]

def spoilTerms : alloc.vec.Vec ir.tree.Term → alloc.vec.Vec ir.tree.Term := mapped spoil

def spoilParameter (x : ir.tree.Parameter) : ir.tree.Parameter :=
  { x with
    default := x.default.map spoilTerms
    owner := x.owner.map spoilTerms
    predicates := mapped (fun c => { c with condition := spoilTerms c.condition }) x.predicates }

def spoilDefinition (d : ir.tree.Definition) : ir.tree.Definition where
  bodies := mapped (fun b => { b with terms := spoilTerms b.terms }) d.bodies
  parameters := mapped spoilParameter d.parameters
  outlets := mapped (fun o => { o with body := spoilTerms o.body }) d.outlets
  providers := mapped (fun b => { b with term := spoilTerms b.term }) d.providers
  scales := mapped (fun s => { s with term := spoilTerms s.term }) d.scales
  literals := mapped (fun l => { l with terms := spoilTerms l.terms }) d.literals

def spoilProgram (t : ir.tree.Program) : ir.tree.Program :=
  { t with
    implicits := mapped (fun i => { i with root := spoilTerms i.root }) t.implicits
    definitions := mapped spoilDefinition t.definitions }

theorem mapped_rel {α : Type} {R : α → α → Prop} {f : α → α} (hf : ∀ a, R a (f a))
    (v : alloc.vec.Vec α) : List.Forall₂ R v.val (mapped f v).val := by
  rw [mapped_val]
  exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun a _ => hf a)

theorem spoil_terms (v : alloc.vec.Vec ir.tree.Term) : SameTerms v (spoilTerms v) :=
  mapped_rel (R := fun x y : ir.tree.Term => SameForm x.form y.form) (f := spoil)
    (fun _ => by exact .same) v

theorem spoil_optional (x : Option (alloc.vec.Vec ir.tree.Term)) :
    Option.Rel SameTerms x (x.map spoilTerms) := by
  cases x with
  | none => exact .none
  | some e => exact .some (spoil_terms e)

theorem spoil_program (t : ir.tree.Program) : SameTree t (spoilProgram t) :=
  ⟨rfl, rfl, mapped_rel (fun _ => by exact ⟨rfl, rfl, spoil_terms _⟩) _,
    mapped_rel (fun _ => ⟨mapped_rel (fun _ => by exact spoil_terms _) _,
      mapped_rel (fun _ => ⟨rfl, rfl, spoil_optional _, spoil_optional _,
        mapped_rel (fun _ => by exact ⟨rfl, spoil_terms _⟩) _⟩) _,
      mapped_rel (fun _ => by exact ⟨rfl, rfl, spoil_terms _⟩) _,
      mapped_rel (fun _ => by exact ⟨rfl, spoil_terms _⟩) _,
      mapped_rel (fun _ => by exact ⟨rfl, rfl, spoil_terms _⟩) _,
      mapped_rel (fun _ => by exact spoil_terms _) _⟩) _⟩

/-- The terms are spoiled. -/
def Spoiled (ts : List ir.tree.Term) : Prop := ∀ x ∈ ts, 1048576 < lengthOf x.ty

theorem spoiled_terms (v : alloc.vec.Vec ir.tree.Term) : Spoiled (spoilTerms v).val := by
  intro x hx
  rw [spoilTerms, mapped_val] at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact most_large

theorem spoiled_flat {α : Type} {f : α → α} {g : α → List ir.tree.Term}
    (h : ∀ a, Spoiled (g (f a))) (v : alloc.vec.Vec α) : Spoiled ((mapped f v).val.flatMap g) := by
  intro x hx
  rw [mapped_val] at hx
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hb
  exact h a x hx

theorem spoiled_append {ts us : List ir.tree.Term} (h : Spoiled ts) (h' : Spoiled us) :
    Spoiled (ts ++ us) := fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)

theorem spoiled_optional (x : Option (alloc.vec.Vec ir.tree.Term)) :
    Spoiled ((x.map spoilTerms).toList.flatMap (·.val)) := by
  cases x with
  | none => intro y hy; simp at hy
  | some e =>
    intro y hy
    exact spoiled_terms e y (by simpa using hy)

theorem spoiled_parameter (x : ir.tree.Parameter) : Spoiled (parameterTerms (spoilParameter x)) := by
  unfold parameterTerms
  rw [List.flatMap_append]
  exact spoiled_append (spoiled_append (spoiled_optional _) (spoiled_optional _))
    (spoiled_flat (fun _ => by exact spoiled_terms _) _)

theorem spoiled_definition (d : ir.tree.Definition) :
    Spoiled (definitionTerms (spoilDefinition d)) := by
  unfold definitionTerms
  exact spoiled_append (spoiled_append (spoiled_append (spoiled_append (spoiled_append
    (spoiled_flat (fun _ => by exact spoiled_terms _) _) (spoiled_flat spoiled_parameter _))
    (spoiled_flat (fun _ => by exact spoiled_terms _) _)) (spoiled_flat (fun _ => by exact spoiled_terms _) _))
    (spoiled_flat (fun _ => by exact spoiled_terms _) _)) (spoiled_flat (fun _ => by exact spoiled_terms _) _)

theorem spoiled_program (t : ir.tree.Program) : Spoiled (programTerms (spoilProgram t)) :=
  spoiled_append (spoiled_flat spoiled_definition _) (spoiled_flat (fun _ => by exact spoiled_terms _) _)

/-- Every term of a program is one of a spot. -/
theorem term_spot {t : ir.tree.Program} {x : ir.tree.Term} (hx : x ∈ programTerms t) :
    ∃ s : Spot, ∃ ts, s.terms t = some ts ∧ x ∈ ts := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨spots, -, hspots, hterms⟩ := spot_terms hf
    rw [hterms] at hx
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨-, ts, hts⟩ := (hspots s).mp hs
    rw [hts] at hx
    exact ⟨s, ts, hts, hx⟩
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hi
    exact ⟨.root g, i.root.val, by simp [Spot.terms, hg], hx⟩

end Lemma.Proofs.ValidSame

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidSame TreesAccepted

/-- A tree with a term can be annotated with types that are too large: all its terms with lists of the
greatest length. Numbering writes the type of a term with it, so a program that has nothing left out has
such a type (`numbered`, `TreeAt.node`), and one that has something left out is too large. -/
theorem spoiled {t : ir.tree.Program} {P : Meaning.Program} (hP : TreeProgram t P) (ha : Arranged t)
    (hn : programTerms t ≠ []) : ∃ t' p', SameTree t t' ∧ ir.numbering.number t' = ok (some p') ∧
      ¬ Sized p' := by
  have hs := spoil_program t
  have hP' := same_program hs hP
  obtain ⟨p', hn'⟩ : ∃ p, ir.numbering.number (spoilProgram t) = ok (some p) := by
    rcases number_answers (spoilProgram t) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (meaning_whole _ P hP') h
  refine ⟨spoilProgram t, p', hs, hn', fun hsz => ?_⟩
  have size : planning.sizes.SIZE.val = 1048576 := by simp [planning.sizes.SIZE]
  have hc : Counted p' := ⟨size ▸ hsz.terms, size ▸ hsz.scopes, size ▸ hsz.definitions,
    size ▸ hsz.implicits, size ▸ hsz.families⟩
  obtain ⟨N, hN⟩ := numbered hP'.used (same_arranged hs ha) hn' hc
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨x, hx, -⟩ := forall_left (same_program_terms hs) hy
  obtain ⟨s, ts, hts, hmem⟩ := term_spot hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨term, hnode, -⟩ := (hN.trees s ts hts).node i x hi
  have : lengthOf x.ty ≤ 1048576 := (hsz.widths _ (List.mem_of_getElem? hnode)).2.1
  have := spoiled_program t x hx
  omega

end Lemma.Proofs.Valid
