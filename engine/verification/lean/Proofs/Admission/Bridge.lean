module
public import Proofs.Admission.References
public import Proofs.Admission.Dimensions
public import Proofs.Admission.DeclarationEntry
public import Proofs.Admission.ProgramScan
public import Proofs.Admission.Expressions
public import Proofs.Admission.Identity
public import Proofs.Admission.Limbs
public import Proofs.Admission.Room

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission

variable {M : Type} {host : eval.storage.Storage M} {start finish : M}
  {p q : ir.program.Program} {a : ir.annotations.Annotations} {sizes : alloc.vec.Vec U64}

theorem checked_large (limbs : LimbHost host) {parts : math.rationals.Parts}
    (checked : plan.admission.unique_representation host start (.Number (.Large parts)) =
      ok (.Ok true,finish)) : Rational.Wf (.Large parts) := by
  unfold plan.admission.unique_representation at checked
  obtain ⟨limit,_,valid⟩ := (HeapSpec.bind_eq_ok ..).mp checked
  obtain ⟨b,good,rest⟩ := (HeapSpec.bind_eq_ok ..).mp valid
  cases b with
  | false => simp [ok.injEq] at rest
  | true =>
    have number : plan.admission.number (.Large parts) = ok true := good
    obtain ⟨num,den,pos,sign,tag,_,_⟩ := valid_large number
    simp only [ite_true] at rest
    obtain ⟨⟨decision,next⟩,call,last⟩ := (HeapSpec.bind_eq_ok ..).mp rest
    cases decision with
    | Err =>
      simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,ok.injEq] at last
    | Ok value =>
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at last
      obtain ⟨one,test,done⟩ := (HeapSpec.bind_eq_ok ..).mp last
      cases ok_injective done
      exact ⟨⟨num,den,pos,gcd_coprime limbs num den call test,sign⟩,tag⟩

theorem checked_number (limbs : LimbHost host) {node : ir.program.Node}
    (checked : plan.admission.unique_representation host start node = ok (.Ok true,finish)) :
    NodeValid node := by
  cases node <;> try exact True.intro
  case Number r =>
    cases r with
    | Large parts => exact checked_large limbs checked
    | Small x =>
      unfold plan.admission.unique_representation at checked
      obtain ⟨limit,_,valid⟩ := (HeapSpec.bind_eq_ok ..).mp checked
      obtain ⟨b,good,rest⟩ := (HeapSpec.bind_eq_ok ..).mp valid
      cases b with
      | false => simp [ok.injEq] at rest
      | true => exact checked_small good

theorem indexed_injective {nodes : List ir.program.Node} {slots : List Usize} {counts : List U64}
    (idx : Indexed nodes slots counts nodes.length) :
    ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j := by
  intro i j e left right
  have distinct := idx.unique
  rw [List.take_length] at distinct
  exact expr_identity distinct left j right

theorem indexed_program (idx : Indexed q.exprs.nodes.val q.exprs.slots.val sizes.val
    q.exprs.nodes.val.length) : WfProgram q := by
  refine ⟨⟨?_, indexed_injective idx, ?_⟩, Encode.exprsIndexAgrees_of_slotsFor idx.room idx.table⟩
  · intro i n get
    obtain ⟨k,_,measured⟩ := idx.children i (List.getElem?_eq_some_iff.mp get).choose n get
    intro j h
    have := (expanded_sound measured).1 j h
    simp only [List.length_take] at this
    omega
  · intro i n get
    apply idx.valid
    rw [List.take_length]
    exact List.mem_of_getElem? get

theorem decode_declarations (law : KeepsCells host) (physical : AdmissionHost host) {middle indexed : M} {count : Usize}
    (decl : plan.admission.declarations.declarations host start p = ok (.Ok none, middle))
    (fields : q = {p with exprs := q.exprs})
    (idx : Indexed q.exprs.nodes.val q.exprs.slots.val sizes.val q.exprs.nodes.val.length)
    (expr : plan.admission.expressions host middle p.exprs = ok (.Ok (.Ok sizes), indexed, q.exprs))
    (ev : plan.admission.evidence.evidence host indexed q a (alloc.vec.Vec.deref sizes) =
      ok (.Ok none,finish))
    (room : plan.room.count_items q a = ok (.Ok count)) :
    ∃ P, ProgramRep q P ∧ P.Representable := by
  have checks := declaration_checks decl
  obtain ⟨P,decoded⟩ := decode_program law checks fields idx ev room
  have wf := indexed_program idx
  have same := expressions_preserve_nodes expr
  refine ⟨P,decoded.rep,decoded.named wf,?_⟩
  constructor
  · refine decoded.counted wf checks fields ?_
    rcases checks.sizes with small | ⟨k,u,run,limit⟩
    · exact decoded.row_allowance wf fields same small
    · exact decoded.unit_allowance wf law fields same checks.rows run limit
  · have ds := congrArg ir.program.Program.definitions fields
    have ms := congrArg ir.program.Program.measures fields
    change q.definitions = p.definitions at ds
    change q.measures = p.measures at ms
    have raw : ProgramRep p P := by
      have rep := decoded.rep
      unfold ProgramRep at rep ⊢
      rw [ds,ms,same] at rep
      have root := congrArg ir.program.Program.root fields
      change q.root = p.root at root
      rwa [root] at rep
    have len : P.measures.length < nameLimit := raw.2.1.length_eq ▸ checks.measures
    have small : P.measures.length ≤ measuresRoom := by
      rw [← decoded.rep.2.1.length_eq]
      exact (raw_bounds_with_measures room).1
    obtain ⟨u,run⟩ := checks.dims
    exact fun k => dimensions_from physical raw (Meas.DimRoom.of_room len small) len
      (fun m hm => (decoded.measures m hm).2) 0#usize run k (Nat.zero_le _)

theorem checked_targets (law : KeepsCells host) {P : Program} (rep : ProgramRep q P)
    (ev : plan.admission.evidence.evidence host start q a (alloc.vec.Vec.deref sizes) =
      ok (.Ok none,finish)) :
    AnnAtSpots a P ∧
    (∀ m ∈ a.members.val, m.root.val < a.nodes.val.length) ∧
    (∀ s ∈ a.sizes.val, s.root.val < a.nodes.val.length) ∧
    ∀ A, AnnRep a P A → Annotations.spotNodes P A < nameLimit := by
  obtain ⟨counts,initial,final,scan⟩ :=
    scanned law (MemberDeclared a P) (UnitDeclared a P) ev
  have tab : CountTable a (alloc.vec.Vec.deref counts) :=
    ⟨by rw [deref_val]; exact scan.length,
     by rw [deref_val]; exact scan.earlier⟩
  have result := visit_program tab scan.registered rep scan.visited
  obtain ⟨spots,members,units⟩ := scan.targets result.ledger
  refine ⟨spots,members,units,fun A ann => ?_⟩
  have total := result.trees A ann
  have eq : final.trees.val = min (Annotations.spotNodes P A) (2^64-1) := by
    simp [scan.zero.2.1] at total
    exact total
  have limit := scan.trees
  unfold nameLimit at limit ⊢
  omega

/-- Structural validation and the planner's first room check supply the
representation for either verdict. No representation is assumed of the
incoming table or its hash index. -/
theorem admission_bridge (law : KeepsCells host) (physical : AdmissionHost host) {count : Usize}
    (accepted : plan.admission.validate host start p a = ok (.Ok (.Ok sizes), finish, q))
    (room : plan.room.count_items q a = ok (.Ok count)) :
    StructuralAdmission ⟨p,a⟩ ⟨q,a⟩ := by
  obtain ⟨middle,indexed,e,decl,expr,fields,ev⟩ := stages accepted
  subst q
  have nodes := expressions_preserve_nodes expr
  have width := (raw_bounds room).1
  change 4 * e.nodes.val.length ≤ Usize.max at width
  rw [nodes] at width
  have idx := expressions_indexed law width (fun _ _ _ _ h => checked_number physical.limbs h) expr
  rw [← nodes] at idx
  obtain ⟨P,rep,repr⟩ := decode_declarations law physical decl rfl idx expr ev room
  obtain ⟨spots,members,units,total⟩ := checked_targets law rep ev
  obtain ⟨counts,len,scan⟩ := evidence_prefix law ev
  exact structural_of_scan _ _ rfl rfl nodes P rep (indexed_program idx) repr
    spots members units counts len scan total

theorem validated_verdict (law : KeepsCells host) (physical : AdmissionHost host) {next : M}
    {verdict : core.result.Result Unit (alloc.vec.Vec plan.reports.Report)}
    (accepted : plan.admission.validate host start p a = ok (.Ok (.Ok sizes), finish, q))
    (call : plan.try_plan host q a finish = ok (.Ok verdict, next)) :
    StructuralAdmission ⟨p,a⟩ ⟨q,a⟩ := by
  obtain ⟨n,room⟩ := counted_before_verdict call
  exact admission_bridge law physical accepted room

end Lemma.Link.Admission
