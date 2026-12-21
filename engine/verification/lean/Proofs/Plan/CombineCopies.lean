module
public import Proofs.Plan.TypeBody
public import Proofs.Plan.MeasuresDimDecide
public import Proofs.Plan.TypingRustForms10
public import Proofs.Plan.TypesOp5
public import Proofs.Plan.CombineRoom
public import Proofs.Heap.Same

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences CopyTrace plan.premises

abbrev RuleOp (T : Type) := ∀ (M : Type), InferenceBuffer M → TableBuffer M Usize → TableBuffer M (Usize × I64) →
  TableBuffer M ir.syntax.KeyPart → M → Call T M

open Direct.Insts in
abbrev directOp {T : Type} (op : RuleOp T) :=
  op Unit Lemma_irPlanTypingInferenceBuffer (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
    (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart) ()

abbrev runRule {T M : Type} (op : RuleOp T) (host : eval.storage.Storage M) :=
  op M (InferenceBuffer.Blanket host) (TableBuffer.Blanket Usize host)
    (TableBuffer.Blanket (Usize × I64) host) (TableBuffer.Blanket ir.syntax.KeyPart host)

/-- Fixed schedules describe the planned reservations. The second form
uses the spare capacity actually observed by each operation. -/
structure RuleWrites {T : Type} (op : RuleOp T) (value : T) (post : Prop) (s : InferenceLayout) : Prop where
  scheduled : ∃ events : List Event,
    (s.Fits → post → Addressable 64 events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    InferenceHost host m live s → live state prior → Passed m prior →
    (checked m live).Returns (prior ++ events) (runRule op host state) value
  observed : ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop} {state : M} {prior : List Event},
    ObservedHost host m live s → live state prior → Passed m prior →
    ∃ events : List Event, (s.Fits → post → Addressable 64 events) ∧
      (checked m live).Returns (prior ++ events) (runRule op host state) value

theorem RuleWrites.fixed {T : Type} {op : RuleOp T} {value : T} {post : Prop} {s : InferenceLayout}
    (reserve : ∃ events : List Event,
      (s.Fits → post → Addressable 64 events) ∧
      ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
        {live : M → List Event → Prop} {state : M} {prior : List Event},
      ReadHost host m live s → live state prior → Passed m prior →
      (checked m live).Returns (prior ++ events) (runRule op host state) value) :
    RuleWrites op value post s := by
  obtain ⟨events,room,run⟩ := reserve
  exact ⟨⟨events,room,fun physical => run physical.toReadHost⟩,
    fun physical here passed => ⟨events,room,run physical.toReadHost here passed⟩⟩

def WritesIf {T : Type} (post : T → Prop) (op : RuleOp T) : Prop :=
  ∀ value, directOp op = ok (.Ok value,()) →
    ∀ s : InferenceLayout, RuleWrites op value (post value) s

abbrev RuleCall := RuleOp (Option ir.syntax.Ty)
abbrev OpWrites {T : Type} := @WritesIf T (fun _ => True)
abbrev RuleCopies := WritesIf CachedRoom

theorem rule_then {T U : Type} {post : U → Prop} (op : RuleOp T) (rest : T → RuleOp U)
    (first : OpWrites op) (h : ∀ v, directOp op = ok (.Ok v,()) → WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← op M buffer ids dims keys state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          U (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) := by
  intro value direct s
  unfold directOp at direct
  obtain ⟨⟨decision,⟨⟩⟩,call,out⟩ := (bind_eq_ok ..).mp direct
  cases decision with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at out
  | Ok v =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at out
    constructor
    · obtain ⟨before,layout,beginOp⟩ := (first v call s).scheduled
      obtain ⟨after,tail,follow⟩ := (h v call value out s).scheduled
      refine ⟨before ++ after,fun fit ok => (layout fit trivial).append (tail fit ok),?_⟩
      intro M host m live state prior physical here passed
      simp only [runRule,← List.append_assoc] at *
      apply (beginOp physical here passed).thenCall
      · intro next grant valid
        simp only [grant,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        exact follow physical valid.1 valid.2
      · intro next reason denied
        simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro M host m live state prior physical here passed
      obtain ⟨before,layout,mid,⟨grant,alive,success⟩ | ⟨reason,denied,stop⟩⟩ :=
        (first v call s).observed physical here passed
      · obtain ⟨after,tail,follow⟩ := (h v call value out s).observed physical alive success
        refine ⟨before ++ after,fun fit ok => (layout fit trivial).append (tail fit ok),?_⟩
        simp only [runRule] at grant
        simp only [runRule,← List.append_assoc,grant,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        exact follow
      · refine ⟨before,fun fit _ => layout fit trivial,mid,.inr ⟨reason,?_,stop⟩⟩
        simp only [runRule] at denied
        simp [runRule,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem op_base (t : Typer) (rp : ir.program.Program) (l : ir.syntax.Ty)
    (small : CombineRoom.operand l) :
    OpWrites (fun _ _ ids dims _ => Typer.try_list_base ids dims t rp l) := by
  intro value direct s
  apply RuleWrites.fixed
  refine ⟨s.listBase l,fun _ _ => CombineRoom.base_room s (t := l) small,?_⟩
  intro M host m live state prior physical here passed
  exact base_checked physical here passed direct

theorem op_measure (e : ir.syntax.Meas)
    (small : CombineRoom.measurement e) :
    OpWrites (fun _ _ _ dims _ => plan.types.try_meas dims e) := by
  intro value direct s
  apply RuleWrites.fixed
  have eq := direct_measure e
  unfold directOp at direct
  cases ok_injective (eq.symm.trans direct)
  refine ⟨s.copies.sizes.measure e,fun _ _ => CombineRoom.measure_room s.copies (e := e) small,?_⟩
  intro M host m live state prior physical here passed
  obtain ⟨_,d,dimensions⟩ := physical.copies.dimensions
  exact measure (c := checked m live) (s := s.copies.sizes)
    (by rw [← d]; exact checked_fresh dimensions physical.width) ⟨here,passed⟩ e

theorem op_element (e : ir.syntax.Elem)
    (small : CombineRoom.element e) :
    OpWrites (fun _ _ ids dims _ => plan.types.try_elem ids dims e) := by
  intro value direct s
  apply RuleWrites.fixed
  have eq := direct_element e
  unfold directOp at direct
  cases ok_injective (eq.symm.trans direct)
  refine ⟨s.copies.sizes.element e,fun _ _ => CombineRoom.elem_room s.copies (e := e) small,?_⟩
  intro M host m live state prior physical here passed
  obtain ⟨_,i,ids⟩ := physical.copies.ids
  obtain ⟨_,d,dimensions⟩ := physical.copies.dimensions
  exact element (c := checked m live) (s := s.copies.sizes)
    (by rw [← d]; exact checked_fresh dimensions physical.width)
    (by rw [← i]; exact checked_fresh ids physical.width) ⟨here,passed⟩ e

theorem rule_done {U : Type} {post : U → Prop} (v : U) :
    WritesIf post (fun _ _ _ _ _ state => ok (.Ok v,state)) := by
  intro value direct s
  apply RuleWrites.fixed
  change ok (core.result.Result.Ok v,()) = (ok (.Ok value,()) : Call U Unit) at direct
  cases ok_injective direct
  refine ⟨[],by simp [Addressable],?_⟩
  intro M host m live state prior physical here passed
  simp only [runRule,List.append_nil]
  exact done _ ⟨here,passed⟩

theorem rule_read {T U : Type} {post : U → Prop} (read : Result T) (rest : T → RuleOp U)
    (h : ∀ t, read = ok t → WritesIf post (rest t)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let t ← read
      rest t M buffer ids dims keys state) := by
  intro value direct
  unfold directOp at direct
  obtain ⟨t,readOk,next⟩ := (bind_eq_ok ..).mp direct
  simp only [readOk,bind_ok]
  exact h t readOk value next

theorem rule_result (v : Option ir.syntax.Ty) :
    RuleCopies (fun _ _ ids dims keys state => do
      let (decision,next) ← plan.types.try_inferred ids dims keys v state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue value => ok (.Ok value,next)
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) := by
  intro value direct s
  apply RuleWrites.fixed
  simp [directOp,inferred_direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at direct
  subst value
  refine ⟨s.copies.sizes.cached v,fun _ good => good s,?_⟩
  intro M host m live state prior physical here passed
  have copy := physical.copies.cached physical.width here passed v
  have eq : plan.types.try_cloned_ty (TableBuffer.Blanket Usize host)
      (TableBuffer.Blanket (Usize × I64) host) (TableBuffer.Blanket ir.syntax.KeyPart host) v state =
      plan.types.try_inferred (TableBuffer.Blanket Usize host)
      (TableBuffer.Blanket (Usize × I64) host) (TableBuffer.Blanket ir.syntax.KeyPart host) v state := by
    cases v <;> rfl
  rw [eq] at copy
  simp only [runRule]
  apply copy.map
  · intro next call
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · intro next reason call
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem op_slice (source : Slice Usize)
    (small : source.val.length ≤ Lemma.Ir.nameLimit) :
    OpWrites (fun _ _ ids _ _ => plan.types.copy_slice core.marker.CopyUsize ids source) := by
  obtain ⟨v,_,eq⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
    core.clone.CloneUsize source (fun x _ => rfl))
  subst source
  rw [show v.slice = v.deref by apply Slice.ext; simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]]
  intro value direct s
  apply RuleWrites.fixed
  cases ok_injective ((instance_direct v).symm.trans direct)
  refine ⟨freshEvents v.val.length s.copies.sizes.word,fun _ _ => BinderLayout.fresh small (s.copies.word.trans (by decide)),?_⟩
  intro M host m live state prior physical here passed
  obtain ⟨_,i,ids⟩ := physical.copies.ids
  exact slice core.marker.CopyUsize (c := checked m live) (state := state) (prior := prior)
    (stride := s.copies.sizes.word) (slot := TableBuffer.Blanket Usize host)
    (by rw [← i]; exact checked_fresh ids physical.width) ⟨here,passed⟩ v

theorem rule_slice {post : Option ir.syntax.Ty → Prop} (source : Slice Usize)
    (small : source.val.length ≤ Lemma.Ir.nameLimit)
    (rest : alloc.vec.Vec Usize → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← plan.types.copy_slice core.marker.CopyUsize ids source state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_slice source small) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem base_operand {t : Typer} {rp : ir.program.Program} {l : ir.syntax.Ty}
    (small : CombineRoom.operand l) {v : Option ir.syntax.Elem}
    (call : directBase t rp l () = ok (.Ok v,())) :
    ∀ e, v = some e → CombineRoom.element e := by
  intro e h
  subst v
  cases l with
  | Elem => simp [directBase,Typer.try_list_base] at call
  | List a =>
    rw [list_base_element] at call
    cases ok_injective call
    exact small
  | Keyed ids keys =>
    rw [list_base_keyed] at call
    obtain ⟨valid,_,eq⟩ := (bind_eq_ok ..).mp call
    cases valid <;> cases ok_injective eq
    exact small

theorem rule_base {post : Option ir.syntax.Ty → Prop} (t : Typer) (rp : ir.program.Program) (l : ir.syntax.Ty)
    (small : CombineRoom.operand l)
    (rest : Option ir.syntax.Elem → RuleCall) (h : ∀ v, (∀ e, v = some e → CombineRoom.element e) → WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← Typer.try_list_base ids dims t rp l state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_base t rp l small) (fun v eq => h v (base_operand (t := t) (rp := rp) small eq)) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem rule_measure {post : Option ir.syntax.Ty → Prop} (e : ir.syntax.Meas)
    (small : CombineRoom.measurement e)
    (rest : ir.syntax.Meas → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← plan.types.try_meas dims e state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_measure e small) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem rule_element {post : Option ir.syntax.Ty → Prop} (e : ir.syntax.Elem)
    (small : CombineRoom.element e)
    (rest : ir.syntax.Elem → RuleCall) (h : WritesIf post (rest e)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← plan.types.try_elem ids dims e state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_element e small) (fun v eq => by
      cases ok_injective ((direct_element e).symm.trans eq)
      exact h) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_keys (d : ir.program.Definition)
    (small : CombineRoom.definition d) :
    OpWrites (fun _ _ _ dims keys => plan.measures.key_parts keys dims d) := by
  intro value direct s
  apply RuleWrites.fixed
  obtain ⟨out,_,run⟩ := KeyMaterial.build d
  have eq := direct_ok (run (s := s.copies.sizes) (state := ()) (prior := [])
    (direct_fresh _ _) (direct_fresh _ _) trivial)
  unfold directOp at direct
  cases ok_injective (eq.symm.trans direct)
  refine ⟨KeyMaterial.writes s.copies.sizes d,fun _ _ => CombineRoom.keys_room s.copies small,?_⟩
  intro M host m live state prior physical here passed
  obtain ⟨_,di,dim⟩ := physical.copies.dimensions
  obtain ⟨_,k,keys⟩ := physical.copies.keys
  exact run (s := s.copies.sizes) (c := checked m live) (state := state) (prior := prior)
    (by rw [← di]; exact checked_fresh dim physical.width)
    (by rw [← k]; exact checked_fresh keys physical.width) ⟨here,passed⟩

theorem rule_keys {U : Type} (d : ir.program.Definition)
    (small : CombineRoom.definition d)
    (rest : Option (alloc.vec.Vec ir.syntax.KeyPart) → RuleOp U) (h : ∀ v, OpWrites (rest v)) :
    OpWrites (fun M buffer ids dims keys state => do
      let (decision,next) ← plan.measures.key_parts keys dims d state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          U (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_keys d small) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_definitions (rp : ir.program.Program) (sv : Slice Usize)
    (bound : CombineRoom.program rp) :
    OpWrites (fun _ _ _ dims keys => forms.keys_of_definitions keys dims rp sv) := by
  unfold forms.keys_of_definitions
  dsimp only
  repeat' first
    | exact rule_done _
    | apply rule_keys; swap; intro parts
    | apply rule_read; intro arg read
    | split
  rename_i i idx less d atD ne
  have lt : i.val < rp.definitions.val.length := by simpa using less
  obtain ⟨entry,h,eq⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec rp.definitions i lt)
  change rp.definitions.index_usize i = ok d at atD
  rw [atD] at h
  cases ok_injective h
  rw [eq]
  exact bound _ (List.getElem_mem _)

theorem one_room {d : Usize} {v : Slice Usize}
    (read : lift (Array.make 1#usize [d]).to_slice = ok v) : v.val.length ≤ Lemma.Ir.nameLimit := by
  cases ok_injective read
  simp [Array.to_slice,Lemma.Ir.nameLimit]

theorem rule_definitions {post : Option ir.syntax.Ty → Prop} (rp : ir.program.Program) (sv : Slice Usize)
    (bound : CombineRoom.program rp)
    (rest : Option (alloc.vec.Vec ir.syntax.KeyPart) → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← forms.keys_of_definitions keys dims rp sv state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_definitions rp sv bound) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_unique (t : Typer) (rp : ir.program.Program) (l : ir.syntax.Ty) (index : Bool)
    (bound : CombineRoom.program rp) (size : CombineRoom.operand l) :
    OpWrites (fun _ _ ids dims keys => forms.Typer.unique_type ids dims keys t rp l index) := by
  unfold forms.Typer.unique_type
  repeat' first
    | exact rule_done _
    | apply rule_slice; swap; intro copied
    | apply rule_base; swap; intro base baseSize
    | apply rule_definitions _ _ bound; intro parts
    | apply rule_read; intro arg read
    | split
  · exact one_room read
  · exact size

theorem rule_unique {post : Option ir.syntax.Ty → Prop} (t : Typer) (rp : ir.program.Program) (l : ir.syntax.Ty) (index : Bool)
    (bound : CombineRoom.program rp) (size : CombineRoom.operand l)
    (rest : Option ir.syntax.Ty → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← forms.Typer.unique_type ids dims keys t rp l index state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_unique t rp l index bound size) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_space (n : Usize)
    (small : n.val ≤ 2 * Lemma.Ir.nameLimit) :
    OpWrites (fun _ _ ids _ _ state => ids.fresh state n) := by
  intro value direct s
  apply RuleWrites.fixed
  change ok (core.result.Result.Ok (alloc.vec.Vec.new Usize),()) =
    (ok (.Ok value,()) : Call (alloc.vec.Vec Usize) Unit) at direct
  cases ok_injective direct
  refine ⟨freshEvents n.val s.copies.sizes.word,fun _ _ => CombineRoom.combined_room small (s.copies.word.trans (by decide)),?_⟩
  intro M host m live state prior physical here passed
  obtain ⟨_,i,ids⟩ := physical.copies.ids
  rw [← i]
  exact checked_fresh ids physical.width ⟨here,passed⟩ n

theorem rule_space {U : Type} (n : Usize)
    (small : n.val ≤ 2 * Lemma.Ir.nameLimit)
    (rest : alloc.vec.Vec Usize → RuleOp U) (h : ∀ v, OpWrites (rest v)) :
    OpWrites (fun M buffer ids dims keys state => do
      let (decision,next) ← ids.fresh state n
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          U (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_space n small) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_joined (a b : Slice Usize)
    (left : a.val.length ≤ Lemma.Ir.nameLimit) (right : b.val.length ≤ Lemma.Ir.nameLimit) :
    OpWrites (fun _ _ ids _ _ => forms.Typer.joined_instances ids a b) := by
  unfold forms.Typer.joined_instances
  repeat' first
    | exact rule_done _
    | apply rule_space; swap; intro space
    | apply rule_read; intro arg read
    | split
  rw [(usize_add_eq_ok.mp read).2]
  simp only [Slice.len_val]
  change a.val.length + b.val.length ≤ _
  omega

theorem op_join (t : Typer) (rp : ir.program.Program) (a b : ir.syntax.Elem)
    (left : CombineRoom.element a) (right : CombineRoom.element b) :
    OpWrites (fun _ _ ids _ _ => forms.Typer.join_elems ids t rp a b) := by
  unfold forms.Typer.join_elems
  repeat' first
    | apply op_joined
    | exact rule_done _
    | apply rule_read; intro arg read
    | split
  all_goals first
    | rw [deref_val]; exact left
    | rw [deref_val]; exact right
    | exact one_room (by assumption)

theorem rule_join {post : Option ir.syntax.Ty → Prop} (t : Typer) (rp : ir.program.Program) (a b : ir.syntax.Elem)
    (left : CombineRoom.element a) (right : CombineRoom.element b)
    (rest : Option ir.syntax.Elem → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← forms.Typer.join_elems ids t rp a b state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_join t rp a b left right) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_append (t : Typer) (rp : ir.program.Program) (a b : ir.syntax.Ty)
    (left : CombineRoom.operand a) (right : CombineRoom.operand b) :
    OpWrites (fun _ _ ids dims _ => forms.Typer.append_type ids dims t rp a b) := by
  unfold forms.Typer.append_type
  repeat' first
    | exact rule_done _
    | apply rule_base; swap; intro base baseSize
    | apply rule_join; rotate_left 2; intro joined
    | apply rule_read; intro arg read
    | split
  all_goals first | assumption | solve_by_elim

theorem rule_append {post : Option ir.syntax.Ty → Prop} (t : Typer) (rp : ir.program.Program) (a b : ir.syntax.Ty)
    (left : CombineRoom.operand a) (right : CombineRoom.operand b)
    (rest : Option ir.syntax.Ty → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← forms.Typer.append_type ids dims t rp a b state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_append t rp a b left right) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_pairs (n : Usize)
    (small : n.val ≤ 2 * Lemma.Ir.nameLimit) :
    OpWrites (fun _ _ _ dims _ state => dims.fresh state n) := by
  intro value direct s
  apply RuleWrites.fixed
  change ok (core.result.Result.Ok (alloc.vec.Vec.new (Usize × I64)),()) =
    (ok (.Ok value,()) : Call (alloc.vec.Vec (Usize × I64)) Unit) at direct
  cases ok_injective direct
  refine ⟨freshEvents n.val s.copies.sizes.dimension,fun _ _ => CombineRoom.combined_room small (s.copies.dimension.trans (by decide)),?_⟩
  intro M host m live state prior physical here passed
  obtain ⟨_,i,dimensions⟩ := physical.copies.dimensions
  rw [← i]
  exact checked_fresh dimensions physical.width ⟨here,passed⟩ n

theorem rule_pairs {U : Type} (n : Usize)
    (small : n.val ≤ 2 * Lemma.Ir.nameLimit)
    (rest : alloc.vec.Vec (Usize × I64) → RuleOp U) (h : OpWrites (rest (alloc.vec.Vec.new _))) :
    OpWrites (fun M buffer ids dims keys state => do
      let (decision,next) ← dims.fresh state n
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          U (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_pairs n small) (fun v direct => by
      change ok (core.result.Result.Ok (alloc.vec.Vec.new (Usize × I64)),()) =
        (ok (.Ok v,()) : Call (alloc.vec.Vec (Usize × I64)) Unit) at direct
      cases ok_injective direct
      exact h) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

def FactorPairs (fs : Slice ir.program.Factor) : Prop :=
  ∃ fl, List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
    (fs.val.map fun f => (f.measure,f.exponent)) fl

abbrev Combined := Option (alloc.vec.Vec (Usize × I64))

theorem op_combination {rp P} (rep : ProgramRep rp P) (fit : Ir.Program.Fits P)
    (fs : Slice ir.program.Factor) (valid : FactorPairs fs)
    (pairs : alloc.vec.Vec (Usize × I64))
    (read : forms.Typer.unit_type_loop1 fs (alloc.vec.Vec.new _) 0#usize = ok pairs) :
    OpWrites (fun _ buffer _ dims _ state =>
      plan.measures.try_comb_dim buffer.premisesTableBufferSelfVecPairUsizeWideInst
        buffer.reportsMeasureBufferInst dims state rp pairs.deref) := by
  obtain ⟨fl,hr⟩ := valid
  obtain ⟨result,call,eq⟩ := spec_imp_exists (typ_unit_loop1 fs)
  rw [read] at call
  cases ok_injective call
  obtain ⟨o,checked,_⟩ := Meas.comb_dim_checked rep fit pairs.deref fl (by
    rw [deref_val,eq]
    exact hr)
  intro value direct s
  have same := checked.1
  change directOp (fun _ buffer _ dims _ state =>
    plan.measures.try_comb_dim buffer.premisesTableBufferSelfVecPairUsizeWideInst
      buffer.reportsMeasureBufferInst dims state rp pairs.deref) = ok (.Ok o,()) at same
  rw [same] at direct
  cases ok_injective direct
  constructor
  · obtain ⟨events,layout,execute⟩ := checked.2 s
    exact ⟨events,fun room _ => layout room,fun physical here passed => execute physical here passed⟩
  · intro M host m live state prior physical here passed
    obtain ⟨events,layout,execute⟩ := checked.execute physical here passed
    exact ⟨events,fun room _ => layout room,execute⟩

theorem rule_combination {U : Type} {rp P} (rep : ProgramRep rp P) (fit : Ir.Program.Fits P)
    (fs : Slice ir.program.Factor) (valid : FactorPairs fs)
    (pairs : alloc.vec.Vec (Usize × I64))
    (read : forms.Typer.unit_type_loop1 fs (alloc.vec.Vec.new _) 0#usize = ok pairs)
    (rest : Combined → RuleOp U) (h : ∀ v, OpWrites (rest v)) :
    OpWrites (fun M buffer ids dims keys state => do
      let (decision,next) ← plan.measures.try_comb_dim buffer.premisesTableBufferSelfVecPairUsizeWideInst
        buffer.reportsMeasureBufferInst dims state rp pairs.deref
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          U (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) := by
  convert rule_then _ rest (op_combination rep fit fs valid pairs read) (fun v _ => h v) using 1
  funext M buffer ids dims keys state
  congr 1
  funext ⟨decision,next⟩
  cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_unit (t : Typer) (rp : ir.program.Program) (fs : Slice ir.program.Factor)
    (kids : Slice ir.syntax.Ty)
    {P} (rep : ProgramRep rp P) (fit : Ir.Program.Fits P)
    (valid : FactorPairs fs) (len : fs.val.length ≤ 2 * Lemma.Ir.nameLimit) :
    OpWrites (fun _ buffer _ dims _ => forms.Typer.unit_type buffer dims t rp fs kids) := by
  unfold forms.Typer.unit_type
  repeat' first
    | exact rule_done _
    | apply rule_pairs _ (by simpa using len)
    | apply rule_combination rep fit fs valid _ (by assumption); intro value
    | apply rule_read; intro arg read
    | split

theorem rule_unit {post : Option ir.syntax.Ty → Prop} (t : Typer) (rp : ir.program.Program) (fs : Slice ir.program.Factor)
    (kids : Slice ir.syntax.Ty)
    {P} (rep : ProgramRep rp P) (fit : Ir.Program.Fits P)
    (valid : FactorPairs fs) (len : fs.val.length ≤ 2 * Lemma.Ir.nameLimit)
    (rest : Option ir.syntax.Ty → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← forms.Typer.unit_type buffer dims t rp fs kids state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_unit t rp fs kids rep fit valid len) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem op_dimension (source : Slice (Usize × I64))
    (small : source.val.length ≤ Lemma.Ir.nameLimit) :
    OpWrites (fun _ _ _ dims _ => plan.types.copy_slice (BuiltinCopy (Usize × I64)) dims source) := by
  obtain ⟨v,_,eq⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
    (BuiltinClone (Usize × I64)) source (fun x _ => meas_builtin_clone _ x))
  subst source
  rw [show v.slice = v.deref by apply Slice.ext; simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]]
  intro value direct s
  apply RuleWrites.fixed
  cases ok_injective ((direct_dimension v).symm.trans direct)
  refine ⟨freshEvents v.val.length s.copies.sizes.dimension,fun _ _ => BinderLayout.fresh small (s.copies.dimension.trans (by decide)),?_⟩
  intro M host m live state prior physical here passed
  obtain ⟨_,i,ids⟩ := physical.copies.dimensions
  exact slice (BuiltinCopy (Usize × I64)) (c := checked m live) (state := state) (prior := prior)
    (stride := s.copies.sizes.dimension) (slot := TableBuffer.Blanket (Usize × I64) host)
    (by rw [← i]; exact checked_fresh ids physical.width) ⟨here,passed⟩ v

theorem rule_dimension (source : Slice (Usize × I64))
    (small : source.val.length ≤ Lemma.Ir.nameLimit)
    (rest : alloc.vec.Vec (Usize × I64) → RuleOp (Option ir.syntax.Elem)) (h : ∀ v, OpWrites (rest v)) :
    OpWrites (fun M buffer ids dims keys state => do
      let (decision,next) ← plan.types.copy_slice (BuiltinCopy (Usize × I64)) dims source state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Elem) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_dimension source small) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem ratio_input (a : ir.syntax.Elem) :
    (match a with
    | .Boolean => ok (ir.syntax.Elem.Boolean, false)
    | .Number => ok (ir.syntax.Elem.Number, false)
    | .Text => ok (ir.syntax.Elem.Text, false)
    | .Measure m => do
      let b ← match m with
        | .Ratio => ok true
        | .Dimension _ => ok false
      ok (a,b)
    | .Range _ => ok (a,false)
    | .Inst _ => ok (a,false)
    | .Row _ => ok (a,false)) = ok (a,Tt_isRatio a) := by
  cases a <;> first | rfl | rename_i m; cases m <;> simp [Tt_isRatio]

theorem indexed_room {α : Type} {s : Slice α} {i : Usize} {a : α}
    (read : s.index_usize i = ok a) {p : α → Prop} (bound : ∀ x ∈ s.val, p x) : p a := by
  simp only [Slice.index_usize] at read
  split at read
  · simp at read
  · rename_i x h
    cases ok_injective read
    exact bound _ (List.mem_of_getElem? h)

theorem kind_room {a : ir.syntax.Elem} {d : Slice (Usize × I64)}
    (read : plan.types.kind_of a = ok (some (.Dim d))) (bound : CombineRoom.element a) :
    d.val.length ≤ Lemma.Ir.nameLimit := by
  cases a <;> simp only [plan.types.kind_of] at read <;> try cases ok_injective read
  · obtain ⟨v,h,eq⟩ := (bind_eq_ok ..).mp read
    cases ok_injective h
    cases ok_injective eq
    simp [Array.to_slice,Std.Array.empty,Lemma.Ir.nameLimit]
  · rename_i m
    cases m <;> cases ok_injective read
    rw [deref_val]
    exact bound

theorem dimension_sum {a b : Slice (Usize × I64)} {n : Usize} (eq : a.len + b.len = ok n)
    (left : a.val.length ≤ Lemma.Ir.nameLimit) (right : b.val.length ≤ Lemma.Ir.nameLimit) :
    n.val ≤ 2 * Lemma.Ir.nameLimit := by
  rw [(usize_add_eq_ok.mp eq).2]
  change a.val.length + b.val.length ≤ _
  omega

theorem dimension_one {a : Slice (Usize × I64)} (left : a.val.length ≤ Lemma.Ir.nameLimit) :
    a.len.val ≤ 2 * Lemma.Ir.nameLimit := by
  change a.val.length ≤ _
  omega

theorem op_arithmetic (op : ir.syntax.Op) (es : Slice ir.syntax.Elem) (ls : Slice plan.types.Literal)
    (sizes : ∀ e ∈ es.val, CombineRoom.element e) :
    OpWrites (fun _ _ _ dims _ state => plan.types.try_op_type dims op es ls state) := by
  unfold plan.types.try_op_type
  simp (disch := (rintro ⟨decision,state⟩; cases decision <;>
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from])) only [forward_decision]
  simp only [plan.types.add_type, plan.types.mul_type, plan.types.div_type,
    plan.types.pow_type, plan.types.round_type]
  cases op <;> dsimp only
  all_goals
    repeat' first
      | exact rule_done (U := Option ir.syntax.Elem) _
      | apply rule_dimension; swap; intro copied
      | apply rule_pairs; swap
      | apply rule_read (U := Option ir.syntax.Elem)
        intro arg read
        try
          have e : ir.syntax.Elem := arg
          have size := indexed_room read sizes
          clear e
        try
          have val : ir.syntax.Elem × Bool := arg
          clear val
          have h : arg = _ := ok_injective (read.symm.trans (ratio_input _))
          subst arg
          simp only [uncurry]
      | split
  all_goals
    try first | apply dimension_sum read | apply dimension_one
  all_goals
    apply kind_room
    · assumption
    · assumption

theorem rule_arithmetic {post : Option ir.syntax.Ty → Prop} (op : ir.syntax.Op) (es : Slice ir.syntax.Elem) (ls : Slice plan.types.Literal)
    (sizes : ∀ e ∈ es.val, CombineRoom.element e)
    (rest : Option ir.syntax.Elem → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← plan.types.try_op_type dims op es ls state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_arithmetic op es ls sizes) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem elem_of_room {t : ir.syntax.Ty} {e : ir.syntax.Elem}
    (read : forms.elem_of t = ok (some e)) (small : CombineRoom.operand t) :
    CombineRoom.element e := by
  cases t <;> cases ok_injective read
  exact small

theorem one_operand {a : ir.syntax.Elem} {xs : Slice ir.syntax.Elem}
    (read : lift (Array.make 1#usize [a]).to_slice = ok xs) (small : CombineRoom.element a) :
    ∀ x ∈ xs.val, CombineRoom.element x := by
  cases ok_injective read
  simpa [Array.to_slice] using small

theorem two_operands {a b : ir.syntax.Elem} {xs : Slice ir.syntax.Elem}
    (read : lift (Array.make 2#usize [a,b]).to_slice = ok xs)
    (left : CombineRoom.element a) (right : CombineRoom.element b) :
    ∀ x ∈ xs.val, CombineRoom.element x := by
  cases ok_injective read
  simpa [Array.to_slice] using And.intro left right

theorem op_primitive (t : Typer) (rp : ir.program.Program) (op : ir.syntax.Op) (es : Slice Usize)
    (kids : Slice ir.syntax.Ty) (sizes : CombineRoom.operands kids) :
    OpWrites (fun _ _ ids dims _ => forms.Typer.prim_type ids dims t rp op es kids) := by
  unfold forms.Typer.prim_type
  dsimp only
  repeat' first
    | exact rule_done _
    | apply rule_arithmetic; swap; intro result
    | apply rule_element; swap
    | apply rule_read; intro arg read
    | split
  all_goals
    try first | apply one_operand; assumption | apply two_operands; assumption
  all_goals
    apply elem_of_room
    · assumption
    · first
      | exact indexed_room (i := 0#usize) (by assumption) sizes
      | exact indexed_room (i := 1#usize) (by assumption) sizes

theorem rule_primitive {post : Option ir.syntax.Ty → Prop} (t : Typer) (rp : ir.program.Program) (op : ir.syntax.Op) (es : Slice Usize)
    (kids : Slice ir.syntax.Ty) (sizes : CombineRoom.operands kids)
    (rest : Option ir.syntax.Ty → RuleCall) (h : ∀ v, WritesIf post (rest v)) :
    WritesIf post (fun M buffer ids dims keys state => do
      let (decision,next) ← forms.Typer.prim_type ids dims t rp op es kids state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue v => rest v M buffer ids dims keys next
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option ir.syntax.Ty) (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,next)) :=
  by
    convert rule_then _ rest (op_primitive t rp op es kids sizes) (fun v _ => h v) using 1
    funext M buffer ids dims keys state
    congr 1
    funext ⟨decision,next⟩
    cases decision <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]

def nodeBuffers : ir.program.Node → Prop
  | .Project _ _ ids _ => ids.val.length ≤ Lemma.Ir.nameLimit
  | .List _ e | .Sum _ _ e => CombineRoom.element e
  | .Unit fs => FactorPairs fs.deref ∧ fs.val.length ≤ 2 * Lemma.Ir.nameLimit
  | _ => True

theorem node_room {nodes i e n} (rep : ExprRep nodes i e) (read : nodes[i]? = some n)
    (len : e.parts.length ≤ Ir.nodeLimit) : nodeBuffers n := by
  cases rep
  all_goals
    simp only [read,Option.some.injEq] at *
    subst n
    try exact True.intro
  all_goals first
    | exact CombineRoom.set_rep (by assumption)
    | exact CombineRoom.elem_rep (by assumption)
    | rename_i fs fl hf
      refine ⟨⟨_,by rw [deref_val]; exact typ_pairs_rep _ hf⟩,?_⟩
      rw [scopeA_factors_length hf]
      simp only [Ir.Expr.parts,List.length_map] at len
      have : Ir.nodeLimit ≤ Ir.nameLimit := min_le_left _ _
      omega

theorem endpoint_room {a b : ir.syntax.Ty} {e : ir.syntax.Elem}
    (call : forms.common_endpoint a b = ok (some e)) (small : CombineRoom.operand a) :
    CombineRoom.element e := by
  unfold forms.common_endpoint at call
  obtain ⟨x,first,tail⟩ := (bind_eq_ok ..).mp call
  obtain ⟨y,_,last⟩ := (bind_eq_ok ..).mp tail
  cases x <;> cases y <;> try cases ok_injective last
  obtain ⟨yes,_,out⟩ := (bind_eq_ok ..).mp last
  cases yes <;> cases ok_injective out
  exact elem_of_room first small

theorem map_room {b : Option ir.syntax.Elem} {t : ir.syntax.Ty} {e : ir.syntax.Elem}
    (call : forms.Typer.map_type b t = ok (some e)) (small : CombineRoom.operand t) :
    CombineRoom.element e := by
  simp only [forms.Typer.map_type] at call
  split at call
  · exact elem_of_room call small
  · cases ok_injective call

theorem rule_copies (t : Typer) (index : Option eval.table.KeyTable) (rp : ir.program.Program)
    (expr scope : Usize) (kids : Slice ir.syntax.Ty)
    {P} (rep : ProgramRep rp P) (fit : Ir.Program.Fits P)
    (bound : CombineRoom.program rp) (sizes : CombineRoom.operands kids)
    (fits : ∀ n, rp.exprs.nodes.val[expr.val]? = some n → nodeBuffers n) :
    RuleCopies (fun _ buffer ids dims keys state =>
      forms.Typer.try_combine buffer ids dims keys t index rp expr scope kids state) := by
  unfold forms.Typer.try_combine
  apply rule_read
  intro node read
  have small := fits node ((vec_index_usize_eq_ok_iff ..).mp read)
  cases node
  all_goals
    repeat' first
      | exact rule_done _
      | exact rule_result _
      | apply rule_slice; swap; intro copied
      | apply rule_primitive _ _ _ _ _ sizes; intro answer
      | apply rule_unit _ _ _ _ rep fit small.1 (by rw [deref_val]; exact small.2); intro answer
      | apply rule_append; rotate_left 2; intro answer
      | apply rule_unique _ _ _ _ bound; swap; intro answer
      | apply rule_base; swap; intro base baseSize
      | apply rule_element; swap
      | apply rule_measure; swap; intro measure
      | apply rule_read; intro arg read
      | split
  all_goals
    try first
      | exact one_room read
      | rw [deref_val]; exact small
      | exact small
      | apply endpoint_room read
      | apply elem_of_room read
      | apply map_room read
  all_goals
    first
      | exact indexed_room (i := 0#usize) (by assumption) sizes
      | exact indexed_room (i := 1#usize) (by assumption) sizes

theorem step_combined {t : Typer} {index : Option eval.table.KeyTable} {rp : ir.program.Program}
    {expr scope : Usize} {kids : Slice ir.syntax.Ty} {value : Option ir.syntax.Ty}
    {post : Step → Typer → Prop}
    {P} (rep : ProgramRep rp P) (fit : Ir.Program.Fits P)
    (bound : CombineRoom.program rp) (sizes : CombineRoom.operands kids)
    (fits : ∀ n, rp.exprs.nodes.val[expr.val]? = some n → nodeBuffers n)
    (output : CachedRoom value)
    (call : directCombine t index rp expr scope kids () = ok (.Ok value,()))
    (valid : post (.Done value) t) :
    StepSpec (fun _ buffer _ ids dims keys state => do
      let (decision,next) ← forms.Typer.try_combine buffer ids dims keys t index rp expr scope kids state
      let outcome ← core.result.Result.Insts.CoreOpsTry.branch decision
      match outcome with
      | .Continue answer => ok (.Ok (.Done answer),t,next)
      | .Break residual =>
        let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Step (core.convert.FromSame eval.storage.Stop) residual
        ok (stop,t,next)) post := by
  refine ⟨.Done value,t,?_,?_,valid⟩
  · unfold directCombine at call
    simp [directStep,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · have writes := rule_copies t index rp expr scope kids rep fit bound sizes fits value call
    constructor
    · intro s
      obtain ⟨events,layout,proof⟩ := (writes s).scheduled
      refine ⟨events,fun fit => layout fit output,?_⟩
      intro M host m live state prior physical here passed
      obtain ⟨next,⟨result,alive⟩ | ⟨reason,result,deny⟩⟩ := proof physical here passed
      all_goals simp only [runRule] at result
      · exact ⟨next,.inl ⟨by simp [result,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive⟩⟩
      · exact ⟨next,.inr ⟨reason,t,by simp [result,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],deny⟩⟩
    · intro s M host m live state prior physical here passed
      obtain ⟨events,layout,proof⟩ := (writes s).observed physical.toObservedHost here passed
      refine ⟨events,fun fit => layout fit output,?_⟩
      obtain ⟨next,⟨result,alive⟩ | ⟨reason,result,deny⟩⟩ := proof
      all_goals simp only [runRule] at result
      · exact ⟨next,.inl ⟨by simp [result,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive⟩⟩
      · exact ⟨next,.inr ⟨reason,t,by simp [result,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],deny⟩⟩

end Lemma.Link.PlanRoom
