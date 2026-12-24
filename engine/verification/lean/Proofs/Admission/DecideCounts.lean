module
public import Proofs.Admission.Decide

/-! The walk over the declarations. The checks of members, of rows and of factors decide their
clauses, and `count` returns the sums of the artifact or a defect that the artifact has. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution ControlFlow plan.admission.declarations
open plan.admission (Invalid)

theorem member_decides (m : ir.program.Member) :
    Decides (member m) (m.label.val < nameLimit ∧ m.about.val < nameLimit ∧ (storedTy m.ty).Ok ∧
      m.row_arguments.val.length < nameLimit ∧
      ∀ p ∈ m.row_arguments.val, p.1.val < nameLimit ∧ p.2.val < nameLimit) := by
  obtain ⟨b,run,is⟩ := (named_decides m.label).and fun _ => (named_decides m.about).and
    fun _ => (ty_decides m.ty).and fun _ => named_decides m.row_arguments.len
  have looped : Decides (member_loop m.row_arguments b 0#usize)
      (b = true ∧ ∀ p ∈ m.row_arguments.val, p.1.val < nameLimit ∧ p.2.val < nameLimit) := by
    unfold member_loop
    refine elements_decide m.row_arguments (fun i b => (b,i))
      (fun (b,i) => member_loop.body m.row_arguments b i) _ (fun _ => rfl) ?_ ?_ b
    · intro i le
      have stop : ¬ i < m.row_arguments.len := by scalar_tac
      simp [member_loop.body,stop]
    · intro i lt
      have more : i < m.row_arguments.len := by scalar_tac
      refine ⟨_,(named_decides m.row_arguments.val[i.val].1).and fun _ =>
        named_decides m.row_arguments.val[i.val].2,?_⟩
      simp only [member_loop.body,ite_true,more,bind_ok,uncurry,Std.bind_assoc,
        vec_index_ok (List.getElem?_eq_getElem lt)]
      rfl
  unfold member
  rw [← Std.bind_assoc,run,bind_ok]
  refine looped.iff ?_
  rw [is]
  simp only [and_assoc,alloc.vec.Vec.len_val]

theorem members_decides (d : ir.program.Definition) :
    Decides (members d) (storedDefinition d).MembersOk := by
  obtain ⟨b,run,is⟩ := (named_decides d.members.len).and fun _ => named_decides d.key.len
  obtain ⟨c,keys,isKeys⟩ : Decides (members_loop0 d.key b 0#usize)
      (b = true ∧ ∀ x ∈ d.key.val, x.val < nameLimit) := by
    unfold members_loop0
    refine elements_decide d.key (fun i b => (b,i))
      (fun (b,i) => members_loop0.body d.key b i) _ (fun _ => rfl) ?_ ?_ b
    · intro i le
      have stop : ¬ i < d.key.len := by scalar_tac
      simp [members_loop0.body,stop]
    · intro i lt
      have more : i < d.key.len := by scalar_tac
      refine ⟨_,named_decides d.key.val[i.val],?_⟩
      simp only [members_loop0.body,ite_true,more,bind_ok,
        vec_index_ok (List.getElem?_eq_getElem lt)]
      rfl
  have all : Decides (members_loop1 d.members c 0#usize) (c = true ∧ ∀ m ∈ d.members.val,
      m.label.val < nameLimit ∧ m.about.val < nameLimit ∧ (storedTy m.ty).Ok ∧
      m.row_arguments.val.length < nameLimit ∧
      ∀ p ∈ m.row_arguments.val, p.1.val < nameLimit ∧ p.2.val < nameLimit) := by
    unfold members_loop1
    refine elements_decide d.members (fun i b => (b,i))
      (fun (b,i) => members_loop1.body d.members b i) _ (fun _ => rfl) ?_ ?_ c
    · intro i le
      have stop : ¬ i < d.members.len := by scalar_tac
      simp [members_loop1.body,stop]
    · intro i lt
      have more : i < d.members.len := by scalar_tac
      refine ⟨_,member_decides d.members.val[i.val],?_⟩
      simp only [members_loop1.body,ite_true,more,bind_ok,
        vec_index_ok (List.getElem?_eq_getElem lt)]
      rfl
  unfold members
  rw [← Std.bind_assoc,run,bind_ok,keys,bind_ok]
  refine all.iff ?_
  rw [isKeys,is]
  simp only [storedDefinition,Stored.Definition.MembersOk,storedMember,ids,List.length_map,
    List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,and_assoc,
    alloc.vec.Vec.len_val]

/-- A loop that stops at the first element that fails ends at the length exactly where every
element from the start passes. -/
theorem scan_decides {T : Type} (xs : alloc.vec.Vec T)
    (body : Usize → Result (ControlFlow Usize (alloc.vec.Vec T × Usize))) (good : T → Prop)
    (last : ∀ i : Usize, xs.val.length ≤ i.val → body i = ok (done (xs,i)))
    (advance : ∀ (i : Usize) (lt : i.val < xs.val.length), ∃ check,
      Decides check (good xs.val[i.val]) ∧
      body i = (do
        let valid ← check
        if valid then (do
          let j ← i + 1#usize
          ok (cont j))
        else ok (done (xs,i))))
    (i : Usize) (le : i.val ≤ xs.val.length) :
    ∃ k : Usize, loop body i = ok (xs,k) ∧
      (k = xs.len ↔ ∀ j, i.val ≤ j → ∀ lt : j < xs.val.length, good xs.val[j]) := by
  rw [loop]
  by_cases more : i.val < xs.val.length
  · obtain ⟨check,⟨b,run,is⟩,step⟩ := advance i more
    simp only [step,run,bind_ok]
    cases b with
    | false =>
      refine ⟨i,by simp,?_⟩
      constructor
      · intro eq
        scalar_tac
      · intro all
        simpa using is.mpr (all _ le_rfl more)
    | true =>
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have next : j.val = i.val + 1 := by simpa using eq
      obtain ⟨k,rest,all⟩ := scan_decides xs body good last advance j (by omega)
      refine ⟨k,by simpa [inc] using rest,all.trans ?_⟩
      constructor
      · intro h m lo hi
        by_cases same : m = i.val
        · subst m; exact is.mp rfl
        · exact h m (by omega) hi
      · intro h m lo hi
        exact h m (by omega) hi
  · refine ⟨i,by simp [last i (by omega)],?_⟩
    constructor
    · intro _ j lo hi
      omega
    · intro _
      scalar_tac
termination_by xs.val.length - i.val
decreasing_by omega

theorem scan_all {T : Type} {xs : List T} {good : T → Prop} :
    (∀ j, (0#usize : Usize).val ≤ j → ∀ lt : j < xs.length, good xs[j]) ↔ ∀ x ∈ xs, good x := by
  constructor
  · intro all x mem
    obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    exact all k (by simp) lt
  · intro all k _ lt
    exact all _ (List.getElem_mem lt)

theorem row_names_decides (t : ir.program.Table) :
    Decides (row_names t) (∀ r ∈ t.rows.val, r.name.val < nameLimit) := by
  obtain ⟨k,run,is⟩ := scan_decides t.rows (row_names_loop.body t)
    (fun r => r.name.val < nameLimit) (by
      intro i le
      have stop : ¬ i < t.rows.len := by scalar_tac
      simp [row_names_loop.body,stop]) (by
      intro i lt
      have more : i < t.rows.len := by scalar_tac
      refine ⟨_,named_decides t.rows.val[i.val].name,?_⟩
      simp only [row_names_loop.body,ite_true,more,bind_ok,
        vec_index_ok (List.getElem?_eq_getElem lt)]
      rfl) 0#usize (by simp)
  refine ⟨decide (k = t.rows.len),?_,?_⟩
  · unfold row_names row_names_loop
    simp only [run,bind_ok,uncurry]
  · rw [decide_eq_true_eq]
    exact is.trans (scan_all (good := fun r : ir.program.UnitRow => r.name.val < nameLimit))

theorem factors_decides (m : ir.program.MeasureDecl) :
    Decides (factors m) ((storedMeasure m).Named ∧ (storedMeasure m).Counted) := by
  cases m with
  | Own => exact Decides.yes.iff (by simp [storedMeasure,MeasureDecl.Named,MeasureDecl.Counted])
  | Derived fs =>
    have looped : Decides (factors_loop fs (decide (fs.len.val < nameLimit)) 0#usize)
        (decide (fs.len.val < nameLimit) = true ∧
          ∀ x ∈ fs.val, x.1.val < nameLimit ∧ Exponent x.2.val) := by
      unfold factors_loop
      refine elements_decide fs (fun i b => (b,i))
        (fun (b,i) => factors_loop.body fs b i) _ (fun _ => rfl) ?_ ?_ _
      · intro i le
        have stop : ¬ i < fs.len := by scalar_tac
        simp [factors_loop.body,stop]
      · intro i lt
        have more : i < fs.len := by scalar_tac
        refine ⟨_,(named_decides fs.val[i.val].1).and fun _ =>
          exponent_decides fs.val[i.val].2,?_⟩
        simp only [factors_loop.body,ite_true,more,bind_ok,uncurry,Std.bind_assoc,
          vec_index_ok (List.getElem?_eq_getElem lt)]
        rfl
    unfold factors
    simp only [input_named,bind_ok]
    refine looped.iff ?_
    simp only [decide_eq_true_eq,storedMeasure,MeasureDecl.Named,MeasureDecl.Counted,
      List.length_map,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
      alloc.vec.Vec.len_val]
    exact and_comm

theorem measures_decides (p : ir.program.Program) :
    Decides (measures p) (∀ m ∈ p.measures.val.map storedMeasure, m.Named ∧ m.Counted) := by
  obtain ⟨k,run,is⟩ := scan_decides p.measures (measures_loop.body p)
    (fun m => (storedMeasure m).Named ∧ (storedMeasure m).Counted) (by
      intro i le
      have stop : ¬ i < p.measures.len := by scalar_tac
      simp [measures_loop.body,stop]) (by
      intro i lt
      have more : i < p.measures.len := by scalar_tac
      refine ⟨_,factors_decides p.measures.val[i.val],?_⟩
      simp only [measures_loop.body,ite_true,more,bind_ok,
        vec_index_ok (List.getElem?_eq_getElem lt)]
      rfl) 0#usize (by simp)
  refine ⟨decide (k = p.measures.len),?_,?_⟩
  · unfold measures measures_loop
    simp only [run,bind_ok,uncurry]
  · rw [decide_eq_true_eq]
    refine (is.trans (scan_all (good := fun m => (storedMeasure m).Named ∧
      (storedMeasure m).Counted))).trans ?_
    simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]

/-! ### The walk over the definitions and their tables -/

/-- What one visit of the walk returns: it adds the tables and the rows of the element and the
element has its clause, or it names a fault at the counts before the element. -/
def Walked {T : Type} (tabs rows : T → Nat) (good : T → Prop)
    (fault : Counts → T → Invalid → Prop) (c : Counts) (x : T) (r : Option Invalid × Counts) :
    Prop :=
  match r.1 with
  | none => r.2.tables.val = c.tables.val + tabs x ∧ r.2.rows.val = c.rows.val + rows x ∧ good x
  | some reason => fault c x reason

/-- A fault at one element of a list, with the counts of the elements before it added. -/
def FaultIn {T : Type} (tabs rows : T → Nat) (fault : Counts → T → Invalid → Prop) (c : Counts)
    (xs : List T) (reason : Invalid) : Prop :=
  ∃ before x after mid, xs = before ++ x :: after ∧
    mid.tables.val = c.tables.val + (before.map tabs).sum ∧
    mid.rows.val = c.rows.val + (before.map rows).sum ∧ fault mid x reason

private abbrev Walk := Counts × Usize × Option Invalid

private def walkBody {T : Type} (xs : alloc.vec.Vec T)
    (visit : Counts → T → Result (Option Invalid × Counts)) (s : Walk) :
    Result (ControlFlow Walk (Option Invalid × Counts)) := do
  if core.option.Option.is_none s.2.2 then
    if s.2.1 < xs.len then
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) xs s.2.1
      let (e,next) ← visit s.1 x
      let j ← s.2.1 + 1#usize
      ok (cont (next,j,e))
    else ok (done (s.2.2,s.1))
  else ok (done (s.2.2,s.1))

private theorem walk_visits {T : Type} (xs : alloc.vec.Vec T)
    (visit : Counts → T → Result (Option Invalid × Counts)) (tabs rows : T → Nat)
    (good : T → Prop) (fault : Counts → T → Invalid → Prop)
    (one : ∀ c x, visit c x ⦃ r => Walked tabs rows good fault c x r ⦄)
    (c : Counts) (i : Usize) :
    loop (walkBody xs visit) (c,i,none) ⦃ r =>
      match r.1 with
      | none => r.2.tables.val = c.tables.val + ((xs.val.drop i.val).map tabs).sum ∧
          r.2.rows.val = c.rows.val + ((xs.val.drop i.val).map rows).sum ∧
          ∀ x ∈ xs.val.drop i.val, good x
      | some reason => FaultIn tabs rows fault c (xs.val.drop i.val) reason ⦄ := by
  rw [loop]
  by_cases more : i < xs.len
  · have lt : i.val < xs.val.length := by scalar_tac
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simpa using eq
    obtain ⟨⟨e,next⟩,run,h⟩ := spec_imp_exists (one c xs.val[i.val])
    have step : walkBody xs visit (c,i,none) = ok (cont (next,j,e)) := by
      simp only [walkBody,core.option.Option.is_none,Option.isNone_none,ite_true,more,
        vec_index_ok (List.getElem?_eq_getElem lt),bind_ok,run,inc,uncurry]
    simp only [step,bind_ok]
    rw [List.drop_eq_getElem_cons lt,← hj]
    cases e with
    | some reason =>
      rw [loop]
      have stop : walkBody xs visit (next,j,some reason) = ok (done (some reason,next)) := by
        simp [walkBody,core.option.Option.is_none]
      simp only [stop,bind_ok,spec_ok]
      exact ⟨[],_,_,c,rfl,by simp,by simp,h⟩
    | none =>
      obtain ⟨tab,row,here⟩ := h
      simp only at tab row
      refine spec_mono (walk_visits xs visit tabs rows good fault one next j) ?_
      rintro ⟨r,out⟩ rest
      cases r with
      | none =>
        obtain ⟨a,b,all⟩ := rest
        simp only at a b
        simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
        exact ⟨by omega,by omega,here,all⟩
      | some reason =>
        obtain ⟨before,x,after,mid,split,a,b,bad⟩ := rest
        refine ⟨xs.val[i.val]::before,x,after,mid,by simp [split],?_,?_,bad⟩
        · simp only [List.map_cons,List.sum_cons]; omega
        · simp only [List.map_cons,List.sum_cons]; omega
  · have stop : walkBody xs visit (c,i,none) = ok (done (none,c)) := by
      simp only [walkBody,core.option.Option.is_none,Option.isNone_none,ite_true,more,ite_false]
    simp only [stop,bind_ok,spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by xs.val.length - i.val
decreasing_by omega

/-- The clauses of a table: its measure and the names of its rows name something. -/
def TableOk (t : ir.program.Table) : Prop :=
  t.measure.val < nameLimit ∧ t.rows.val.length < nameLimit ∧
  ∀ r ∈ t.rows.val, r.name.val < nameLimit

/-- What a reason that a table gives says. -/
def tableFault (c : Counts) (t : ir.program.Table) : Invalid → Prop
  | .Rows => Usize.max < c.rows.val + t.rows.val.length
  | .Table => ¬ (t.measure.val < nameLimit ∧ t.rows.val.length < nameLimit)
  | .Unit => ∃ r ∈ t.rows.val, nameLimit ≤ r.name.val
  | _ => False

private theorem limit_sub (n : Usize) : ∃ k, core.num.Usize.MAX - n = ok k ∧
    k.val = Usize.max - n.val := by
  obtain ⟨k,sub,h⟩ := usize_sub_ok (x := core.num.Usize.MAX) (y := n) (by scalar_tac)
  exact ⟨k,sub,by scalar_tac⟩

theorem table_walked (c : Counts) (t : ir.program.Table) :
    c.table t ⦃ r => Walked (fun _ => 0) (fun t => t.rows.val.length) TableOk tableFault c t r ⦄
    := by
  unfold Counts.table
  obtain ⟨k,sub,hk⟩ := limit_sub c.rows
  simp only [sub,bind_ok]
  split
  · simp only [spec_ok,Walked,tableFault]
    scalar_tac
  · rename_i fits
    obtain ⟨n,add,hn⟩ := usize_add_ok (x := c.rows) (y := t.rows.len) (by scalar_tac)
    have hn : n.val = c.rows.val + t.rows.val.length := by simpa using hn
    simp only [add,bind_ok,input_named,decide_eq_true_eq]
    split
    · rename_i measure
      split
      · rename_i len
        have len : t.rows.val.length < nameLimit := by simpa using len
        obtain ⟨b,run,is⟩ := row_names_decides t
        simp only [run,bind_ok]
        cases b with
        | true =>
          simp only [ite_true,spec_ok,Walked]
          exact ⟨rfl,hn,measure,len,is.mp rfl⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false,spec_ok,Walked,tableFault]
          simpa using is
      · rename_i len
        simp only [spec_ok,Walked,tableFault]
        exact fun h => len (by simpa using h.2)
    · rename_i measure
      simp only [spec_ok,Walked,tableFault]
      exact fun h => measure h.1

/-- The rows of the tables of a definition. -/
def definitionRows (d : ir.program.Definition) : Nat :=
  (d.tables.val.map fun t => t.rows.val.length).sum

def DefinitionOk (d : ir.program.Definition) : Prop :=
  (storedDefinition d).MembersOk ∧ ∀ t ∈ d.tables.val, TableOk t

/-- What a reason that a definition gives says. -/
def definitionFault (c : Counts) (d : ir.program.Definition) (reason : Invalid) : Prop :=
  (reason = .Member ∧ ¬ (storedDefinition d).MembersOk) ∨
  (reason = .Tables ∧ Usize.max < c.tables.val + d.tables.val.length) ∨
  ∃ mid : Counts, mid.rows = c.rows ∧
    FaultIn (fun _ => 0) (fun t : ir.program.Table => t.rows.val.length) tableFault mid
      d.tables.val reason

theorem definition_walked (c : Counts) (d : ir.program.Definition) :
    c.definition d ⦃ r => Walked (fun d => d.tables.val.length) definitionRows DefinitionOk
      definitionFault c d r ⦄ := by
  unfold Counts.definition
  obtain ⟨b,run,is⟩ := members_decides d
  simp only [run,bind_ok]
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,spec_ok,Walked]
    exact .inl ⟨rfl,by simpa using is⟩
  | true =>
    obtain ⟨k,sub,hk⟩ := limit_sub c.tables
    simp only [ite_true,sub,bind_ok]
    split
    · simp only [spec_ok,Walked]
      exact .inr (.inl ⟨rfl,by scalar_tac⟩)
    · rename_i fits
      obtain ⟨n,add,hn⟩ := usize_add_ok (x := c.tables) (y := d.tables.len) (by scalar_tac)
      have hn : n.val = c.tables.val + d.tables.val.length := by simpa using hn
      simp only [add,bind_ok]
      have walk := walk_visits d.tables Counts.table (fun _ => 0) (fun t => t.rows.val.length)
        TableOk tableFault table_walked { c with tables := n } 0#usize
      refine spec_mono (show Counts.definition_loop { c with tables := n } d.tables 0#usize none
        ⦃ _ ⦄ from walk) ?_
      rintro ⟨r,out⟩ h
      cases r with
      | none =>
        simp only [UScalar.ofNatCore_val_eq,List.drop_zero] at h
        obtain ⟨a,b,all⟩ := h
        exact ⟨by simpa [hn] using a,b,is.mp rfl,all⟩
      | some reason =>
        exact .inr (.inr ⟨{ c with tables := n },rfl,by simpa using h⟩)

theorem artifact_tableCount (p : ir.program.Program) (a : ir.annotations.Annotations) :
    (artifactOf p a).tableCount = (p.definitions.val.map fun d => d.tables.val.length).sum := by
  simp [Artifact.tableCount,artifactOf,storedDefinition,Function.comp_def]

theorem artifact_rowCount (p : ir.program.Program) (a : ir.annotations.Annotations) :
    (artifactOf p a).rowCount = (p.definitions.val.map definitionRows).sum := by
  simp [Artifact.rowCount,artifactOf,storedDefinition,storedTable,
    Function.comp_def]
  rfl

/-- The walk returns the sums of the artifact, whose definitions have their clauses, or a defect
that the artifact has. -/
theorem count_verdict (p : ir.program.Program) (a : ir.annotations.Annotations) :
    count p ⟨0#usize,0#usize⟩ ⦃ r =>
      match r.1 with
      | none => r.2.tables.val = (artifactOf p a).tableCount ∧
          r.2.rows.val = (artifactOf p a).rowCount ∧ ∀ d ∈ p.definitions.val, DefinitionOk d
      | some reason => (defectOf reason).Holds (artifactOf p a) ⦄ := by
  have walk := walk_visits p.definitions Counts.definition (fun d => d.tables.val.length)
    definitionRows DefinitionOk definitionFault definition_walked ⟨0#usize,0#usize⟩ 0#usize
  refine spec_mono (show count p ⟨0#usize,0#usize⟩ ⦃ _ ⦄ from walk) ?_
  rintro ⟨r,out⟩ h
  cases r with
  | none =>
    rw [artifact_tableCount,artifact_rowCount]
    simpa using h
  | some reason =>
    simp only [UScalar.ofNatCore_val_eq,List.drop_zero] at h
    obtain ⟨before,d,after,mid,split,tab,row,bad⟩ := h
    have mem : storedDefinition d ∈ (artifactOf p a).definitions := by
      refine List.mem_map_of_mem ?_
      rw [split]; simp
    simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at tab row
    show (defectOf reason).Holds (artifactOf p a)
    rcases bad with ⟨rfl,bad⟩ | ⟨rfl,over⟩ | ⟨low,same,first,t,rest,at_,tables,_,rows,fault⟩
    · exact ⟨_,mem,bad⟩
    · show wordLimit ≤ _
      rw [artifact_tableCount,split,wordLimit_usize]
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
      omega
    · have inside : storedTable t ∈ (storedDefinition d).tables := by
        refine List.mem_map_of_mem ?_
        rw [tables]; simp
      cases reason <;> simp only [tableFault] at fault
      · show wordLimit ≤ _
        rw [artifact_rowCount,split,wordLimit_usize]
        have inner : definitionRows d =
            (first.map fun t => t.rows.val.length).sum + (t.rows.val.length +
              (rest.map fun t => t.rows.val.length).sum) := by
          rw [definitionRows,tables]
          simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
        rw [same] at rows
        omega
      · exact ⟨_,mem,_,inside,by simpa [storedTable] using fault⟩
      · obtain ⟨r,hr,big⟩ := fault
        exact ⟨_,mem,_,inside,storedRow r,List.mem_map_of_mem hr,big⟩

end Lemma.Link.Admission
