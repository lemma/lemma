module
public import Proofs.Plan.WidthInputs
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.PremisesBasic
public import Proofs.Table.Access
public import Proofs.Encode.New

/-! `plan::occurrences::roots_of`: the root expressions of a definition with their evidence, as
`Definition.rootsOf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open TableSpec in
/-- The table returns the first matching annotation, or the default for an absent label. -/
theorem root_annotation_eq {ra : ir.annotations.Annotations} {index : eval.table.KeyTable}
    (ht : KeyTableRep index (onTwo (memberAnnAt ra))) (d l : Usize) :
    plan.occurrences.root_annotation ra index d l = plan.member_ann ra d l := by
  obtain ⟨ann, ha, hr⟩ := Lemma.Proofs.spec_imp_exists (PremMemberAnn_spec ra d l)
  unfold plan.occurrences.root_annotation
  obtain ⟨o, ho, hov⟩ := Lemma.Proofs.spec_imp_exists (get_rep ht d l 0#usize)
  rw [ho, bind_ok, ha]
  rw [onTwo_zero] at hov
  unfold memberAnnAt at hov
  unfold memberRoot at hr
  cases o with
  | none =>
    rw [find?_none_of_findIdx? hov.symm] at hr
    change ann = .Default at hr
    rw [hr]
  | some i =>
    obtain ⟨x, hx, hf⟩ := find?_of_findIdx? hov.symm
    rw [hf] at hr
    change ann = .Node x.root at hr
    dsimp only
    rw [HeapSpec.vec_index_ok hx, bind_ok, hr]

/-- A root of the Rust stands for a root of the Lean: its expression and its evidence. -/
def RootEntryRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (r : plan.occurrences.Root) (x : Option Nat × Expr × Ann) : Prop :=
  ExprRep rp.exprs.nodes.val r.expr.val x.2.1 ∧ AnnRefRep ra r.ann x.2.2

/-- The roots that some members are. -/
def memberRootsL (A : Annotations) (dl : Nat) (ms : List MemberDecl) :
    List (Option Nat × Expr × Ann) :=
  ms.map (fun m => (some m.label, m.expr, A.member dl m.label))

/-- The roots that the members of a definition are. -/
def memberRoots (A : Annotations) (dl : Nat) (D : Definition) : List (Option Nat × Expr × Ann) :=
  memberRootsL A dl D.members

/-- The roots that the sizes of the units of a table are. -/
def tableRoots (A : Annotations) (dl : Nat) (t : Table) : List (Option Nat × Expr × Ann) :=
  t.rows.map fun r => (none, r.size, A.size dl t.measure r.name)

theorem rootsOf_eq (A : Annotations) (dl : Nat) (D : Definition) :
    D.rootsOf A dl = memberRoots A dl D ++ D.tables.flatMap (tableRoots A dl) := rfl

/-- The loop over the members. -/
theorem roots_members_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hann : AnnRep ra P A) (fit : Annotations.Fits P A)
    (d : Usize) (dl : Nat) (D : Definition) (rd : ir.program.Definition)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (index : eval.table.KeyTable) (ht : KeyTableRep index (onTwo (memberAnnAt ra)))
    (out : alloc.vec.Vec plan.occurrences.Root) (L0 : List (Option Nat × Expr × Ann))
    (hout : List.Forall₂ (RootEntryRep rp ra) out.val L0)
    (hb : out.val.length + D.members.length ≤ Usize.max) :
    plan.occurrences.indexed_roots_loop0 rp ra d index out 0#usize ⦃ r =>
      r.1 = rp.exprs ∧ r.2.1 = rp.definitions ∧ r.2.2.1 = rp.measures ∧ r.2.2.2.1 = rp.root ∧
        List.Forall₂ (RootEntryRep rp ra) r.2.2.2.2.val (L0 ++ memberRoots A dl D) ⦄ := by
  unfold plan.occurrences.indexed_roots_loop0 plan.occurrences.indexed_roots_loop0.body
  have hmlen : rd.members.val.length = D.members.length := hdr.1.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Root × Usize) => D.members.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.members.length ∧ q.1.val.length = out.val.length + q.2.val ∧
      List.Forall₂ (RootEntryRep rp ra) q.1.val (L0 ++ memberRootsL A dl (D.members.take q.2.val)))
  · rintro ⟨cur, i⟩ ⟨hi, hl, hcur⟩
    simp only at hi hl hcur ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : i < alloc.vec.Vec.len rd.members
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < D.members.length := by
        have := (vec_len_lt rd.members i).mp hlt; omega
      obtain ⟨mm, hmm⟩ : ∃ mm, D.members[i.val]? = some mm := ⟨D.members[i.val], by simp [hi']⟩
      obtain ⟨m, hm, hmrep⟩ := PremMember_of_rep hdr hmm
      rw [vec_idx i hm]
      simp only [bind_ok]
      have hmem : mm ∈ D.members := List.mem_of_getElem? hmm
      rw [root_annotation_eq ht]
      step with PremMemberAnn_rep hann fit d m.label dl D mm hd hD hmem hmrep.1 as ⟨ar, har⟩
      have hpush : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur
        ({ label := some m.label, expr := m.expr, ann := ar, «end» := 0#usize } : plan.occurrences.Root) hpush
        as ⟨cur1, hcur1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [hcur1, hi1]; simp [hl]; omega, ?_, by omega⟩
      rw [hcur1, hi1, List.take_add_one, hmm]
      have : memberRootsL A dl (D.members.take i.val ++ [mm]) =
          memberRootsL A dl (D.members.take i.val) ++ [(some mm.label, mm.expr, A.member dl mm.label)] := by
        simp [memberRootsL]
      simp only [Option.toList_some]
      rw [this, ← List.append_assoc]
      exact List.rel_append hcur (List.Forall₂.cons ⟨hmrep.2.2.2.1, har⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = D.members.length := by
        have : ¬ i.val < rd.members.val.length := fun h => hlt ((vec_len_lt rd.members i).mpr h)
        omega
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      rw [this, List.take_length] at hcur
      exact hcur
  · refine ⟨by simp, by simp, ?_⟩
    simpa [memberRootsL] using hout

/-- The loop over the rows of a table. -/
theorem roots_rows_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hann : AnnRep ra P A) (fit : Annotations.Fits P A)
    (d t measure : Usize) (dl : Nat) (D : Definition) (rd : ir.program.Definition)
    (rt : ir.program.Table) (tl : Table)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hrt : rd.tables.val[t.val]? = some rt)
    (htl : tl ∈ D.tables) (hrep : TableRep rp.exprs.nodes.val rt tl) (hm : NatRep measure tl.measure)
    (out : alloc.vec.Vec plan.occurrences.Root) (L0 : List (Option Nat × Expr × Ann))
    (hout : List.Forall₂ (RootEntryRep rp ra) out.val L0)
    (hb : out.val.length + tl.rows.length ≤ Usize.max) :
    plan.occurrences.table_roots_loop rp.definitions ra d t out measure 0#usize ⦃ r =>
      List.Forall₂ (RootEntryRep rp ra) r.val (L0 ++ tableRoots A dl tl) ⦄ := by
  unfold plan.occurrences.table_roots_loop plan.occurrences.table_roots_loop.body
  have hrlen : rt.rows.val.length = tl.rows.length := hrep.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Root × Usize) => tl.rows.length - q.2.val)
    (inv := fun q => q.2.val ≤ tl.rows.length ∧ q.1.val.length = out.val.length + q.2.val ∧
      List.Forall₂ (RootEntryRep rp ra) q.1.val
        (L0 ++ (tl.rows.take q.2.val).map fun r => (none, r.size, A.size dl tl.measure r.name)))
  · rintro ⟨cur, r⟩ ⟨hr, hl, hcur⟩
    simp only at hr hl hcur ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    rw [vec_idx t hrt]
    simp only [bind_ok]
    by_cases hlt : r < alloc.vec.Vec.len rt.rows
    · simp only [hlt, ↓reduceIte]
      have hr' : r.val < tl.rows.length := by
        have := (vec_len_lt rt.rows r).mp hlt; omega
      obtain ⟨ur, hur⟩ : ∃ ur, tl.rows[r.val]? = some ur := ⟨tl.rows[r.val], by simp [hr']⟩
      obtain ⟨rr, hrr, hrrep⟩ := PremRow_of_rep hrep hur
      rw [vec_idx r hrr]
      simp only [bind_ok]
      have hmem : ur ∈ tl.rows := List.mem_of_getElem? hur
      step with PremSizeAnn_rep hann fit d measure rr.name dl D tl ur hd hD htl hmem hm hrrep.1
        as ⟨ar, har⟩
      have hpush : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur
        ({ label := none, expr := rr.size, ann := ar, «end» := 0#usize } : plan.occurrences.Root) hpush
        as ⟨cur1, hcur1⟩
      step as ⟨r1, hr1⟩
      refine ⟨by omega, by rw [hcur1, hr1]; simp [hl]; omega, ?_, by omega⟩
      rw [hcur1, hr1, List.take_add_one, hur]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      rw [← List.append_assoc]
      exact List.rel_append hcur (List.Forall₂.cons ⟨hrrep.2, har⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : r.val = tl.rows.length := by
        have : ¬ r.val < rt.rows.val.length := fun h => hlt ((vec_len_lt rt.rows r).mpr h)
        omega
      rw [this, List.take_length] at hcur
      exact hcur
  · refine ⟨by simp, by simp, ?_⟩
    simpa using hout

theorem tableRoots_length (A : Annotations) (dl : Nat) (t : Table) :
    (tableRoots A dl t).length = t.rows.length := by simp [tableRoots]

theorem flatMap_take_len (A : Annotations) (dl : Nat) (ts : List Table) (k : Nat) :
    ((ts.take k).flatMap (tableRoots A dl)).length ≤ (ts.flatMap (tableRoots A dl)).length := by
  have h := congrArg (fun l => (l.flatMap (tableRoots A dl)).length) (List.take_append_drop k ts)
  simp only [List.flatMap_append, List.length_append] at h
  omega

/-- The loop over the tables. -/
theorem roots_tables_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hann : AnnRep ra P A) (fit : Annotations.Fits P A)
    (d : Usize) (dl : Nat) (D : Definition) (rd : ir.program.Definition)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (out : alloc.vec.Vec plan.occurrences.Root) (L0 : List (Option Nat × Expr × Ann))
    (hout : List.Forall₂ (RootEntryRep rp ra) out.val L0)
    (hb : out.val.length + (D.tables.flatMap (tableRoots A dl)).length ≤ Usize.max) :
    plan.occurrences.indexed_roots_loop1 rp.exprs rp.definitions rp.measures rp.root ra d out 0#usize ⦃ r =>
      List.Forall₂ (RootEntryRep rp ra) r.val (L0 ++ D.tables.flatMap (tableRoots A dl)) ⦄ := by
  unfold plan.occurrences.indexed_roots_loop1 plan.occurrences.indexed_roots_loop1.body
  have htlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Root × Usize) => D.tables.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.length ∧
      List.Forall₂ (RootEntryRep rp ra) q.1.val
        (L0 ++ (D.tables.take q.2.val).flatMap (tableRoots A dl)))
  · rintro ⟨cur, t⟩ ⟨ht, hcur⟩
    simp only at ht hcur ⊢
    have hl : cur.val.length = out.val.length +
        ((D.tables.take t.val).flatMap (tableRoots A dl)).length := by
      rw [hcur.length_eq, List.length_append, hout.length_eq]
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len rd.tables
    · simp only [hlt, ↓reduceIte]
      have ht' : t.val < D.tables.length := by
        have := (vec_len_lt rd.tables t).mp hlt; omega
      obtain ⟨tl, htl⟩ : ∃ tl, D.tables[t.val]? = some tl := ⟨D.tables[t.val], by simp [ht']⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htl
      unfold plan.occurrences.table_roots
      dsimp only
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx d hrd]
      simp only [bind_ok]
      rw [vec_idx t hrt]
      simp only [bind_ok]
      have hmem : tl ∈ D.tables := List.mem_of_getElem? htl
      have hsub : (D.tables.take (t.val + 1)).flatMap (tableRoots A dl) =
          (D.tables.take t.val).flatMap (tableRoots A dl) ++ tableRoots A dl tl := by
        rw [List.take_add_one, htl]; simp [List.flatMap_append]
      have hle := flatMap_take_len A dl D.tables (t.val + 1)
      rw [hsub, List.length_append, tableRoots_length] at hle
      step with roots_rows_spec rp ra P A hann fit d t rt.measure dl D rd rt tl hd hD hrd hrt hmem hrep
        hrep.1 cur (L0 ++ (D.tables.take t.val).flatMap (tableRoots A dl)) hcur
        (by omega) as ⟨cur1, hcur1⟩
      step as ⟨t1, ht1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ht1, hsub, ← List.append_assoc]; exact hcur1
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.length := by
        have : ¬ t.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables t).mpr h)
        omega
      rw [this, List.take_length] at hcur
      exact hcur
  · refine ⟨by simp, ?_⟩
    simpa using hout

theorem sum_flatMap_nat {α β : Type _} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, ih]

/-- The nodes of the evidence of the roots of one definition are among those of the program. -/
theorem rootsOf_size_le_spot {P : Program} {A : Annotations} {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) :
    ((D.rootsOf A dl).map fun x => x.2.2.size).sum ≤ Annotations.spotNodes P A := by
  have hmem : (D, dl) ∈ P.definitions.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hD
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : Definition × Nat =>
    (p.1.members.map fun m => (A.member p.2 m.label).size).sum +
      (p.1.tables.map fun t => (t.rows.map fun r => (A.size p.2 t.measure r.name).size).sum).sum)
    hmem)
  refine le_trans (le_of_eq ?_) hle
  simp only [Definition.rootsOf, List.map_append, List.sum_append, List.map_map]
  rw [sum_flatMap_nat]
  simp [List.map_map, Function.comp_def]

/-- Each root has at least one node of evidence at its declaration. -/
theorem roots_length_le_spot {P : Program} {A : Annotations} {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) :
    (D.rootsOf A dl).length ≤ Annotations.spotNodes P A := by
  have count : ∀ xs : List (Option Nat × Expr × Ann),
      xs.length ≤ (xs.map fun x => x.2.2.size).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx : 0 < x.2.2.size := by cases x.2.2; simp [Ann.size]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact (count (D.rootsOf A dl)).trans (rootsOf_size_le_spot hD)

def WalkInputs (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) : Prop :=
  ProgramRep rp P ∧ WfProgram rp ∧ AnnRep ra P A ∧ WfAnnotations ra ∧ P.Fits ∧
    64 * Annotations.spotNodes P A ≤ Usize.max ∧ DataRoom rp ra ∧ Annotations.Fits P A

theorem PlanInputs.walk {rp ra P A} (h : PlanInputs rp ra P A) : WalkInputs rp ra P A := by
  obtain ⟨p,w,a,wa,fit,ann,data⟩ := h
  have := nodeLimit_room.1
  have bound := ann.2.1
  exact ⟨p,w,a,wa,fit,by omega,data,ann⟩

theorem roots_count_le (A : Annotations) (dl : Nat) (P : Program)
    (ha : 64 * Annotations.spotNodes P A ≤ Usize.max) (D : Definition) (hD : P.definitions[dl]? = some D) :
    D.members.length + (D.tables.flatMap (tableRoots A dl)).length ≤ Usize.max := by
  have hs := roots_length_le_spot (A := A) hD
  rw [rootsOf_eq, List.length_append, memberRoots, memberRootsL, List.length_map] at hs
  have := nodeLimit_room.1
  omega

/-- `roots_of` gives the roots of the definition. -/
theorem roots_walk_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin' : WalkInputs rp ra P A) (d : Usize) (dl : Nat) (D : Definition)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    plan.occurrences.roots_of rp ra d ⦃ r => List.Forall₂ (RootEntryRep rp ra) r.val (D.rootsOf A dl) ⦄ := by
  have space : ra.members.val.length + 1 ≤ Usize.max := by
    have bounds := hin'.2.2.2.2.2.2.1
    unfold DataRoom at bounds
    have := nodeLimit_room.1
    have := nodeLimit_large
    omega
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep, -, fit⟩ := hin'
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  have hcount := roots_count_le A dl P harep D hD
  unfold plan.occurrences.roots_of
  obtain ⟨index, hindex, ht⟩ := Lemma.Proofs.spec_imp_exists
    (TableSpec.member_ann_table_spec ra space)
  rw [hindex, bind_ok]
  unfold plan.occurrences.indexed_roots
  have hm := roots_members_spec rp ra P A hann fit d dl D rd hd hD hrd hdr index ht (alloc.vec.Vec.new _) []
    List.Forall₂.nil (by simp; omega)
  obtain ⟨res, hres0, h⟩ := Lemma.Proofs.spec_imp_exists hm
  rw [hres0]
  simp only [bind_ok]
  obtain ⟨e, v, v1, i, out⟩ := res
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5 ⊢
  subst h1 h2 h3 h4
  have hl : out.val.length = D.members.length := by
    rw [h5.length_eq]; simp [memberRoots, memberRootsL]
  step with roots_tables_spec rp ra P A hann fit d dl D rd hd hD hrd hdr out
    (memberRoots A dl D) h5 (by omega) as ⟨res, hres⟩
  rw [rootsOf_eq]
  simpa using hres

theorem roots_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hin' : PlanInputs rp ra P A) (d : Usize) (dl : Nat) (D : Definition)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    plan.occurrences.roots_of rp ra d ⦃ r => List.Forall₂ (RootEntryRep rp ra) r.val (D.rootsOf A dl) ⦄ :=
  roots_walk_spec rp ra P A hin'.walk d dl D hd hD

end Lemma.Link
