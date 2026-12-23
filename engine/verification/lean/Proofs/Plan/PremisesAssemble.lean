module
public import Proofs.Plan.RowArguments
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.OccDef
public import Proofs.Plan.PremisesDeclared
public import Proofs.Plan.TypingRustMeasures

/-! `member_ok`: `Program.MemberOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem PremDecBind {R : Result Bool} {p : Prop} {K : Bool → Result Bool} {r : Prop}
    (hR : Decides R p) (hK : ∀ b, (b = true ↔ p) → Decides (K b) r) :
    Decides (Std.bind R K) r := by
  obtain ⟨b, hb, hbp⟩ := hR
  rw [hb, Std.bind_ok]
  exact hK b hbp

theorem PremDecIf {b : Bool} {X : Result Bool} {p q : Prop} (hb : b = true ↔ p)
    (hX : Decides X q) : Decides (if b = true then X else ok false) (p ∧ q) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => absurd h (by simp), fun h => absurd (hb.mpr h.1) (by simp)⟩⟩
  · simp only [↓reduceIte]
    obtain ⟨c, hc, hcq⟩ := hX
    exact ⟨c, hc, by simp at hb; simp [hb, hcq]⟩

theorem PremDecIf' {b : Bool} {X : Result Bool} {p q : Prop} (hb : b = true ↔ p)
    (hX : Decides X q) : Decides (if b = true then X else ok b) (p ∧ q) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => absurd h (by simp), fun h => absurd (hb.mpr h.1) (by simp)⟩⟩
  · simp only [↓reduceIte]
    obtain ⟨c, hc, hcq⟩ := hX
    exact ⟨c, hc, by simp at hb; simp [hb, hcq]⟩

theorem PremFindMember_lean {nodes : List ir.program.Node} {rd : ir.program.Definition}
    {D : Definition} (h : DefRep nodes rd D) (about : Usize) (l : Nat) (hl : about.val = l) :
    (∃ m' ∈ rd.members.val, m'.label = about) ↔ (D.member l).isSome = true := by
  unfold Definition.member
  rw [List.find?_isSome]
  constructor
  · rintro ⟨m', hm', hlab⟩
    obtain ⟨b, hb, hbr⟩ := Lemma.Link.QuerySearch.forall₂_mem_left h.1 hm'
    exact ⟨b, hb, by simp [← hbr.1.1, hlab, hl]⟩
  · rintro ⟨b, hb, hp⟩
    obtain ⟨m', hm', hbr⟩ := Lemma.Ir.FFold.forall₂_right_mem h.1 hb
    refine ⟨m', hm', UScalar.eq_of_val_eq ?_⟩
    have : b.label = l := by simpa using hp
    rw [hbr.1.1, this, hl]

theorem PremMemberOkWith_spec (hTyWf : Decide.tyWf) (hTyped : Decide.typedAs)
    (hOcc : Produce.occurrences) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (source : MemberSource rp index)
    {F : plan.premises.Facts} (hF : PremFactsOk rp ra P A F) (d mi : Usize) (dl : Nat)
    (D : Definition) (m : MemberDecl) (hfit : ∃ a : Ann, Ann.Fits a m.expr ∧ a.size < nodeLimit) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hm : D.members[mi.val]? = some m) (rows : RowEvidence ra A m) :
    plan.premises.member_ok_with index rp ra F d mi ⦃ r => r = true ↔ P.MemberOk A dl m ⦄ := by
  obtain ⟨hP, hW, hA, _, _, _⟩ := id hI
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hP hd hD
  obtain ⟨rm, hrm, hmr⟩ := PremMember_of_rep hdr hm
  unfold plan.premises.member_ok_with
  have hdb := (PremIndex_of_getElem? hrd).1
  have hmb : mi.val < rd.members.val.length := (PremIndex_of_getElem? hrm).1
  step as ⟨d1, hd1⟩
  have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
  subst e1
  have hidx : alloc.vec.Vec.index_usize d1.members mi = ok rm := by
    obtain ⟨x, hx, hx2⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec d1.members mi hmb)
    rw [hx, hx2]
    exact congrArg ok (PremIndex_of_getElem? hrm).2
  simp only [hidx, Std.bind_ok]
  have hTy : Decides (plan.typing.typed_with index rp ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩ rm.expr rm.ty)
      (Typed P ⟨dl, []⟩ m.expr m.ty) :=
    hTyped rp ra P A index source ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩ rm.expr rm.ty ⟨dl, []⟩ m.expr m.ty hI
      (by intro T hT; simp at hT) ⟨hd, by simp [alloc.vec.Vec.new]⟩ hmr.2.2.2.1 hmr.2.1
      hfit (by have := nodeLimit_large; simp; omega)
  have hGP := PremGivenPlacement_spec hOcc hI d mi dl D m hd hD hm
  have hIG := PremInstanceGiven_spec hI hF d mi dl D m hd hD hm
  have hFM := PremFindMember_lean hdr rm.about m.about hmr.2.2.1.1
  have hlbl : rm.label.val = m.label := hmr.1.1
  have habt : rm.about.val = m.about := hmr.2.2.1.1
  have hFind : Decides (do let o ← plan.measures.declaration index rp d rm.about; ok (core.option.Option.is_some o))
      ((D.member m.about).isSome = true) := by
    obtain ⟨o, ho, ho2⟩ := Lemma.Proofs.spec_imp_exists (PremFindMember_spec d1 rm.about)
    refine ⟨o.isSome, ?_, ?_⟩
    · rw [typ_declaration source hrd, ho]; simp [core.option.Option.is_some]
    · rw [ho2, ← hFM]
  apply PremSpec_of_decides
  refine PremDecBind (PremDecides_of_spec (PremDeclared_spec hTyWf hI d dl rm.ty rm.expr m.ty m.expr
    hd hmr.2.1 hmr.2.2.2.1)) (fun ok1 h1 => ?_)
  refine PremDecBind (PremDecIf' h1 hTy) (fun ok2 h2 => ?_)
  obtain ⟨okR,runR,hR⟩ : ∃ b,
      (if ok2 then do
          let small ← alloc.vec.Vec.is_empty rm.row_arguments
          let ans ← if small then ok ok2 else do
            let occs ← plan.occurrences.all_occurrences rp ra
            let cw ← alloc.vec.Vec.index_usize occs d
            plan.premises.row_arguments_ok index none rp ra (alloc.vec.Vec.deref cw.walk.entries) d mi
          ok (index, ans)
        else ok (index, ok2)) = ok (index, b) ∧
      (b = true ↔ ok2 = true ∧ P.RowArgumentsOk A dl m) := by
    cases ok2
    · exact ⟨false,rfl,by simp⟩
    have length := hmr.2.2.2.2.length_eq
    by_cases zero : m.rowArguments = []
    · have nil : rm.row_arguments.val.length = 0 := by simp [length,zero]
      exact ⟨true,by simp [alloc.vec.Vec.is_empty,nil],by simp [Program.RowArgumentsOk,zero]⟩
    have ne : rm.row_arguments.val.length ≠ 0 := by simpa [length] using zero
    obtain ⟨oc,call,rep⟩ := all_occurrences_spec rp ra P A hI Produce.definitionOccurrences_proof
    have lim : d.val < P.definitions.length := hd.1.symm ▸ (PremIndex_of_getElem? hD).1
    obtain ⟨cw,get,checked⟩ := Lemma.Machine.scan_forall₂_get? rep d.val dl
      (by rw [List.getElem?_eq_getElem (by simpa using lim),List.getElem_range,hd.1])
    obtain ⟨b,run,good⟩ := spec_imp_exists (row_arguments_ok_spec hI (rows zero) source
      (roots := none) (fun _ h => by cases h) (es := alloc.vec.Vec.deref cw.walk.entries)
      (by rw [deref_val]; exact (checked D hD).1.1) hd hD hm)
    refine ⟨b,?_,by simpa using good⟩
    simp [alloc.vec.Vec.is_empty,ne,call,alloc.vec.Vec.index_usize,get,run]
  simp only [runR,bind_ok,uncurry]
  rw [h2] at hR
  refine PremDecBind (PremDecIf hR (PremDecides_of_spec hGP)) (fun ok3 h3 => ?_)
  refine PremDecBind (PremDecIf h3 (PremDecides_of_spec hIG)) (fun ok4 h4 => ?_)
  refine PremDecBind (PremDecIf h4 hFind) (fun ok5 h5 => ?_)
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node hmr.2.2.2.1
  have hgv : (∃ u f, n0 = ir.program.Node.Given u f) ↔ m.expr.IsGiven := by
    rw [← PremGiven_of_rep hmr.2.2.2.1]
    constructor
    · rintro ⟨u, f, rfl⟩; exact ⟨u, f, hn0⟩
    · rintro ⟨u, f, h1⟩; rw [hn0] at h1; exact ⟨u, f, Option.some.inj h1⟩
  have hIsG : Decides (plan.premises.is_given_node rp rm.expr) m.expr.IsGiven :=
    PremDecides_of_spec (spec_mono (PremIsGiven_spec rp rm.expr n0 hn0) (fun r hr => hr.trans hgv))
  refine PremDecBind hIsG (fun b hb => ?_)
  have hlabel : rm.about = rm.label ↔ m.about = m.label := by
    constructor
    · intro h; rw [← habt, ← hlbl, h]
    · intro h; exact UScalar.eq_of_val_eq (by rw [habt, hlbl, h])
  have hdef : (D.member m.about).isSome = true → ∃ D', P.definitions[dl]? = some D' ∧
      (D'.member m.about).isSome = true := fun h => ⟨D, hD, h⟩
  by_cases hbt : b = true
  · have hg : m.expr.IsGiven := hb.mp hbt
    simp only [hbt, ↓reduceIte]
    by_cases h5t : ok5 = true
    · simp only [h5t, ↓reduceIte]
      refine ⟨decide (rm.about = rm.label), rfl, ?_⟩
      obtain ⟨⟨⟨⟨⟨⟨C1a, C1b, C1c, C1d⟩, C2⟩, args⟩, C5a, C5b⟩, C6⟩, C7a⟩ := h5.mp h5t
      constructor
      · intro hh
        have : rm.about = rm.label := by simpa using hh
        exact ⟨C1a, C1b, ⟨C1c, C1d⟩, C2, C5a, C5b, C6, hdef C7a, (fun _ => hlabel.mp this), args⟩
      · rintro ⟨_, _, _, _, _, _, _, _, h9, _⟩
        simpa using hlabel.mpr (h9 hg)
    · have hf : ok5 = false := Bool.eq_false_iff.mpr h5t
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨false, rfl, ⟨fun h => absurd h (by simp), ?_⟩⟩
      rintro ⟨C1a, C1b, ⟨C1c, C1d⟩, C2, C5a, C5b, C6, ⟨D', hD', C7a⟩, _, args⟩
      rw [hD] at hD'
      have := Option.some.inj hD'
      subst this
      exact absurd (h5.mpr ⟨⟨⟨⟨⟨⟨C1a, C1b, C1c, C1d⟩, C2⟩, args⟩, C5a, C5b⟩, C6⟩, C7a⟩) h5t
  · have hng : ¬ m.expr.IsGiven := fun h => hbt (hb.mpr h)
    have hbf : b = false := Bool.eq_false_iff.mpr hbt
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ok5, rfl, ?_⟩
    constructor
    · intro h5t
      obtain ⟨⟨⟨⟨⟨⟨C1a, C1b, C1c, C1d⟩, C2⟩, args⟩, C5a, C5b⟩, C6⟩, C7a⟩ := h5.mp h5t
      exact ⟨C1a, C1b, ⟨C1c, C1d⟩, C2, C5a, C5b, C6, hdef C7a, (fun h => absurd h hng), args⟩
    · rintro ⟨C1a, C1b, ⟨C1c, C1d⟩, C2, C5a, C5b, C6, ⟨D', hD', C7a⟩, _, args⟩
      rw [hD] at hD'
      have := Option.some.inj hD'
      subst this
      exact h5.mpr ⟨⟨⟨⟨⟨⟨C1a, C1b, C1c, C1d⟩, C2⟩, args⟩, C5a, C5b⟩, C6⟩, C7a⟩


/-- `plan.premises.member_ok` decides `Program.MemberOk`, for a member whose evidence of the
expression fits it within `nodeLimit` (`Decide.typedAs` asks it). The premises are the decisions of
the typing (`Decide.tyWf`, `Decide.typedAs`) and the occurrences and applications that the Rust
makes (`Produce.occurrences`, `Produce.applications`). -/
theorem memberOk_proof : Decide.typedAs → Decide.tyWf → Produce.occurrences →
    Produce.applications → Decide.memberOk := by
  intro hTyped hTyWf hOcc hApps rp ra P A d mi dl D m hI hd hD hm hfit rows
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ := PremFacts_lean hApps hI
  have hspec := PremMemberOkWith_spec hTyWf hTyped hOcc hI (index := none) (by intro t h; cases h)
    (F := F) ⟨hF1, hF2, hF3, hF4, hF5⟩ d mi dl D m hfit hd hD hm rows
  apply PremDecides_of_spec
  unfold plan.premises.member_ok
  rw [hF, Std.bind_ok]
  exact hspec

end Lemma.Link
