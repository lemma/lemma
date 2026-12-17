module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q50Mid
public import Proofs.Room.U14UnitSpan

/-! `plan::room` (`query_room`), the reads of a supplied value (`Room.supRd`): `row_members` has as
many entries as `Room.rowLists` counts, `path_places` is `Room.pathPlaces`, `unit_places` is
`Room.unitPlaces`, and `supplied_reads` gives `Room.supRd` by definition and label (`mgetU`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room Lemma.Proofs Lemma.Link.RoomUnit

/-! ## The length of `row_members` -/

open Classical in
/-- `row_members` has an entry for each member that `Room.rowLists` counts. -/
theorem row_members_len_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    (p : Usize) (hp : p.val < P.definitions.length) :
    plan.room.row_members rp p ⦃ out => out.val.length = rowLists P p.val ⦄ := by
  have hD : P.definitions[p.val]? = some P.definitions[p.val] := List.getElem?_eq_getElem hp
  apply spec_mono (row_members_spec rp P hrep p P.definitions[p.val] hD)
  rintro out ⟨-, hc⟩
  have hc' : ∀ g, cntIn (ids out) g =
      (P.definitions[p.val].members.filter fun m => decide (RowOf m g)).length := by
    intro g
    rw [hc g]
    unfold Room.rowMembers
    rw [hD]
    dsimp only
    congr 1
    apply List.filter_congr
    intro m _
    rw [decide_eq_decide]
    exact Iff.rfl
  have := length_of_counts (fun g m => RowOf m g) (fun m g g' h h' => rowOf_unique m g g' h h')
    P.definitions[p.val].members (ids out) hc'
  unfold rowLists
  rw [hD]
  simp only [ids, List.length_map] at this
  rw [this]
  dsimp only
  congr 1

/-! ## `path_places` -/

/-- `path_places`: `Room.pathPlaces`. -/
theorem path_places_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx)
    (frames : Slice U128) (hfr : VRep frames.val P.definitions.length (siteFrames P A N)) :
    plan.room.path_places rp occs frames ⦃ s => s.val = cl (pathPlaces P A N) ⦄ := by
  have hprog : ProgramRep rp P := hin.1
  have hn : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  unfold pathPlaces plan.room.path_places plan.room.path_places_loop
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = cl (((List.range q.2.val).map fun q =>
        siteFrames P A N q * (appsOf P A q + rowLists P q)).sum))
  · rintro ⟨s, q⟩ ⟨hq, hs⟩
    dsimp only at hq hs ⊢
    unfold plan.room.path_places_loop.body
    by_cases hqn : q < alloc.vec.Vec.len rp.definitions
    · have hqn' : q.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hqn, ↓reduceIte]
      have hD : P.definitions[q.val]? = some P.definitions[q.val] := List.getElem?_eq_getElem hqn'
      have hz : P.definitions.zipIdx[q.val]? = some (P.definitions[q.val], q.val) := by simp [hqn']
      obtain ⟨v, hv, hvr⟩ := forall₂_getElem?' hoccs hz
      rw [slice_at q hv]
      simp only [bind_ok]
      step with applied_of_spec rp ra (alloc.vec.Vec.deref v) (P.definitions[q.val].occs A q.val 0)
        (by rw [deref_val]; exact hvr) as ⟨ap, hap⟩
      have hapl : ap.val.length = appsOf P A q.val := by
        unfold appsOf
        rw [hD]
        dsimp only
        rw [show ap.val.length = (ids ap).length by simp [ids], hap, length_filterMap_appOf]
        rfl
      step as ⟨c1, hc1⟩
      have hc1' : c1.val = cl (appsOf P A q.val) := by
        have h0 : (alloc.vec.Vec.len ap).val = ap.val.length := by simp
        have hle := usize_le_cap (alloc.vec.Vec.len ap)
        rw [h0, hapl] at hle
        rw [hc1, cast_usize_u128, h0, hapl, cl_of_le hle]
      step with row_members_len_spec rp P hprog q hqn' as ⟨rm, hrm⟩
      step as ⟨c2, hc2⟩
      have hc2' : c2.val = cl (rowLists P q.val) := by
        have h0 : (alloc.vec.Vec.len rm).val = rm.val.length := by simp
        have hle := usize_le_cap (alloc.vec.Vec.len rm)
        rw [h0, hrm] at hle
        rw [hc2, cast_usize_u128, h0, hrm, cl_of_le hle]
      step with sat_add_cl c1 c2 _ _ hc1' hc2' as ⟨per, hper⟩
      have hfl : q.val < frames.val.length := by rw [hfr.1]; exact hqn'
      rw [slice_at q (List.getElem?_eq_getElem hfl)]
      simp only [bind_ok]
      step with sat_mul_cl frames.val[q.val] per _ _ (hfr.2 _ hfl) hper as ⟨m, hm⟩
      step with sat_add_cl s m _ _ hs hm as ⟨s1, hs1⟩
      step as ⟨q1, hq1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hq1, sum_range_succ']
    · have hqn' : ¬ q.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hqn, ↓reduceIte, spec_ok]
      have hqe : q.val = P.definitions.length := by omega
      rw [hs, hqe]
  · refine ⟨by simp, ?_⟩
    simp [cl_zero]

/-! ## `unit_places` -/

theorem nameableUnits_lt (P : Program) (A : Annotations) (d l : Nat) (x : Nat × Nat × Nat)
    (hx : x ∈ Hnf.nameableUnits P A d l) : x.1 < P.definitions.length := by
  unfold Hnf.nameableUnits at hx
  rw [List.mem_eraseDups] at hx
  obtain ⟨hx, -⟩ := List.mem_filter.mp hx
  obtain ⟨dd, hdd, hx⟩ := List.mem_flatMap.mp hx
  rw [List.mem_range] at hdd
  split at hx
  · unfold Hnf.tableUnits at hx
    cases hD : P.definitions[dd]? with
    | none => rw [hD] at hx; simp at hx
    | some D =>
      rw [hD] at hx
      obtain ⟨t, -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact hdd
  · simp at hx

/-- `unit_places`: `Room.unitPlaces`. -/
theorem unit_places_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations} (N : Nat)
    {R : Program → Prop} (V : VectorEnv ctx P A R) (frames : Slice U128)
    (hfr : VRep frames.val P.definitions.length (siteFrames P A N)) (d l : Usize)
    (hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m)
    (hroom : defRowsFrom ctx.program.definitions.val 0 + 1 ≤ Usize.max) :
    plan.room.unit_places ctx frames d l ⦃ s => s.val = cl (unitPlaces P A N d.val l.val) ⦄ := by
  unfold plan.room.unit_places
  obtain ⟨u, hu, hu1, -, -⟩ := spec_imp_exists (unit_candidates_spec V d l hm hroom)
  rw [hu, bind_ok]
  unfold unitPlaces
  rw [← hu1]
  have hlt : ∀ x ∈ u.val, x.1.val < P.definitions.length := fun x hx =>
    nameableUnits_lt P A d.val l.val (vals3 x) (by rw [← hu1]; exact List.mem_map_of_mem hx)
  unfold plan.room.unit_places_loop
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => u.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ u.val.length ∧
      q.1.val = cl (((u.val.take q.2.val).map vals3 |>.map fun x => siteFrames P A N x.1).sum))
  · rintro ⟨s, i⟩ ⟨hi, hs⟩
    dsimp only at hi hs ⊢
    unfold plan.room.unit_places_loop.body
    by_cases hil : i < alloc.vec.Vec.len u
    · have hil' : i.val < u.val.length := by
        have := alloc.vec.Vec.len_val u; scalar_tac
      simp only [hil, ↓reduceIte]
      have hx : u.val[i.val]? = some u.val[i.val] := List.getElem?_eq_getElem hil'
      have hmem := hlt _ (List.getElem_mem hil')
      rcases hxe : u.val[i.val] with ⟨i2, b2, c2⟩
      rw [hxe] at hmem hx
      dsimp only at hmem
      rw [HeapSpec.vec_index_ok hx]
      simp only [bind_ok]
      change (do
        let i3 ← Slice.index_usize frames i2
        let s1 ← plan.bound.sat_add s i3
        let i4 ← i + 1#usize
        ok (cont (s1, i4)) : Result (ControlFlow (U128 × Usize) U128)) ⦃ _ ⦄
      have hfl : i2.val < frames.val.length := by rw [hfr.1]; exact hmem
      rw [slice_at i2 (List.getElem?_eq_getElem hfl)]
      simp only [bind_ok]
      step with sat_add_cl s frames.val[i2.val] _ _ hs (hfr.2 _ hfl) as ⟨s1, hs1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hs1, hi1, List.take_add_one, hx]
      simp [vals3]
    · have hil' : ¬ i.val < u.val.length := by
        have := alloc.vec.Vec.len_val u; scalar_tac
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = u.val.length := by omega
      rw [hs, hie, List.take_length]
  · refine ⟨by simp, ?_⟩
    simp [cl_zero]

/-! ## `member_reads` and `supplied_reads` -/

/-- The entry of a member in the table of `supplied_reads`: its label and `Room.supRd` of it, when
it is the first of its label. -/
noncomputable def supEntry (P : Program) (A : Annotations) (N d : Nat) (m : MemberDecl) :
    Nat × Nat :=
  (m.label, cl (if (Hnf.amountDim m.ty).isSome then unitPlaces P A N d m.label + pathPlaces P A N
    else 0))

theorem site_graph_room {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : BudgetInputs rp ra P A) (t : eval.context.Tables)
    (hcnt : t.application_of.entries.val.length ≤ TableSpec.prefixCount rp rp.definitions.val.length) :
    t.application_of.entries.val.length + memBefore P P.definitions.length + 1 < Usize.max := by
  have space := hin.2.2.2.2.2.2
  have hm := Encode.sum_forall₂_length (f := fun D : ir.program.Definition => D.members.val.length)
    (g := fun D : Definition => D.members.length) (fun _ _ h => h.1.length_eq) hin.1.1
  unfold memBefore
  rw [List.take_length, ← hm]
  rcases space.sites with h | h
  · have := room_usize_max h
    have := prefixCount_le_roots
      (Encode.searchOk_of_room hin.1 hin.2.1.1 hin.2.2.2.2.1.2.2.1 A space.search)
      rp.definitions.val.length
    rw [List.take_length] at this
    have := roots_le_spotNodes hin.1 A
    have hlen := hin.2.2.2.2.2.1.2.1
    have hmem := memBefore_le_spotNodes P A
    unfold memBefore at hmem
    rw [List.take_length, ← hm] at hmem
    unfold nameLimit at hlen
    omega
  · omega

/-- `member_reads`: the label of the member and its entry. -/
theorem member_reads_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A)
    (t : eval.context.Tables) (hT : TablesRep rp ra t)
    (hcnt : t.application_of.entries.val.length ≤ TableSpec.prefixCount rp rp.definitions.val.length) (req : eval.request.Request)
    (frames : Slice U128) (hfr : VRep frames.val P.definitions.length (siteFrames P A N))
    (paths : U128) (hp : paths.val = cl (pathPlaces P A N)) (d i : Usize)
    (D : Definition) (hD : P.definitions[d.val]? = some D) (m : MemberDecl)
    (hm : D.members[i.val]? = some m) :
    plan.room.member_reads (RoomSpan.spanCtx rp ra t req) frames paths d i ⦃ r =>
      (r.1.val, r.2.val) = supEntry P A N d.val m ⦄ := by
  have space := hin.2.2.2.2.2.2
  have V : VectorEnv (RoomSpan.spanCtx rp ra t req) P A Walkable := by
    refine ⟨hin.1, hin.2.2.2.2.1, hin.2.2.1, hin.2.2.2.1, hT,
      appAgree_of (RoomSpan.spanCtx rp ra t req) hin.1 hin.2.1.1 hT, ?_⟩
    exact site_graph_room hin t hcnt
  have hprog := hin.1
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hprog.1 hD
  obtain ⟨rm, hrm, hmrep⟩ := Lemma.Link.forall₂_getElem?' hdr.1 hm
  unfold plan.room.member_reads
  have hpd : (RoomSpan.spanCtx rp ra t req).program = rp := rfl
  rw [hpd, HeapSpec.vec_index_ok hrd, bind_ok, HeapSpec.vec_index_ok hrm, bind_ok]
  rw [amount_dimension_eq, bind_ok]
  have hlab : rm.label.val = m.label := hmrep.1.1
  have hdr' := amount_dimension_rep hmrep.2.1
  have shape : (rTyDim rm.ty).isSome = (Hnf.amountDim m.ty).isSome := by
    cases ho : rTyDim rm.ty <;> cases hdm : Hnf.amountDim m.ty <;>
      first | rfl | rw [ho, hdm] at hdr'; exact hdr'.elim
  unfold supEntry
  simp only [core.option.Option.is_some, shape]
  by_cases holds : (Hnf.amountDim m.ty).isSome = true
  · simp only [holds, ↓reduceIte]
    have hmem : ∃ D' m', P.definitions[d.val]? = some D' ∧ D'.member rm.label.val = some m' := by
      refine ⟨D, ?_, hD, ?_⟩
      · exact (D.members.find? fun y => decide (y.label = rm.label.val)).get (by
          rw [List.find?_isSome]
          exact ⟨m, List.mem_of_getElem? hm, by simp [hlab]⟩)
      · simp [Definition.member]
    have rows : defRowsFrom rp.definitions.val 0 + 1 ≤ Usize.max := by
      unfold defRowsFrom
      rw [List.drop_zero]
      exact space.rows
    step with unit_places_spec N V frames hfr d rm.label hmem rows as ⟨u1, hu1⟩
    step with sat_add_cl u1 paths _ _ hu1 hp as ⟨s1, hs1⟩
    rw [hs1, hlab]
    exact ⟨rfl, rfl⟩
  · simp [holds, hlab, cl_zero]

/-- The value of a label in a row whose entries stand for the entries of the members. -/
theorem rfind_rows (row : List (Usize × U128)) (ms : List MemberDecl) (g : MemberDecl → Nat × Nat)
    (hg : ∀ m, (g m).1 = m.label)
    (h : row.map (fun p => (p.1.val, p.2.val)) = ms.map g) (l : Nat) :
    ((rfind row l).map (·.val)) = ((ms.find? (·.label = l)).map fun m => (g m).2) := by
  unfold rfind
  have h1 : ((row.find? fun p => decide (p.1.val = l)).map fun p => (p.1.val, p.2.val)) =
      ((row.map fun p => (p.1.val, p.2.val)).find? fun q => decide (q.1 = l)) := by
    rw [List.find?_map]; rfl
  rw [h, List.find?_map] at h1
  have h2 : (ms.find? ((fun q : Nat × Nat => decide (q.1 = l)) ∘ g)) = ms.find? (·.label = l) := by
    congr 1; funext m; simp [hg]
  rw [h2] at h1
  have := congrArg (Option.map Prod.snd) h1
  simp only [Option.map_map] at this
  rw [Option.map_map]
  exact this

/-- The loop over the members of `d`: a row with the entry of each member. -/
theorem sup_row_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A)
    (t : eval.context.Tables) (hT : TablesRep rp ra t)
    (hcnt : t.application_of.entries.val.length ≤ TableSpec.prefixCount rp rp.definitions.val.length) (req : eval.request.Request)
    (frames : Slice U128) (hfr : VRep frames.val P.definitions.length (siteFrames P A N))
    (paths : U128) (hp : paths.val = cl (pathPlaces P A N)) (d : Usize)
    (D : Definition) (hD : P.definitions[d.val]? = some D)
    (row : alloc.vec.Vec (Usize × U128)) (i : Usize) (hi : i.val ≤ D.members.length)
    (hrow : row.val.map (fun p => (p.1.val, p.2.val)) =
      (D.members.take i.val).map (supEntry P A N d.val)) :
    plan.room.supplied_reads_loop0_loop0 rp.definitions frames t req rp ra paths d row i ⦃ r =>
      r.val.map (fun p => (p.1.val, p.2.val)) = D.members.map (supEntry P A N d.val) ⦄ := by
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hD
  have hml : rd.members.val.length = D.members.length := hdr.1.length_eq
  unfold plan.room.supplied_reads_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × U128) × Usize) => D.members.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.members.length ∧ q.1.val.map (fun p => (p.1.val, p.2.val)) =
      (D.members.take q.2.val).map (supEntry P A N d.val))
  · rintro ⟨r, j⟩ ⟨hj, hr⟩
    dsimp only at hj hr ⊢
    unfold plan.room.supplied_reads_loop0_loop0.body
    rw [HeapSpec.vec_index_ok hrd, bind_ok]
    by_cases hjl : j < alloc.vec.Vec.len rd.members
    · have hjl' : j.val < D.members.length := by
        have := alloc.vec.Vec.len_val rd.members; scalar_tac
      simp only [hjl, ↓reduceIte]
      have hm : D.members[j.val]? = some D.members[j.val] := List.getElem?_eq_getElem hjl'
      obtain ⟨pr, hpr, hprv⟩ := spec_imp_exists (member_reads_spec rp ra P A N hin t hT hcnt req
        frames hfr paths hp d j D hD D.members[j.val] hm)
      unfold RoomSpan.spanCtx at hpr
      rw [hpr, bind_ok]
      have hrl : r.val.length < Usize.max := by
        have h1 := congrArg List.length hr
        simp only [List.length_map, List.length_take] at h1
        have h2 : rd.members.val.length ≤ Usize.max := rd.members.property
        omega
      step with alloc.vec.Vec.push_spec r pr hrl as ⟨r1, hr1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hr1, hj1, List.map_append, hr, List.take_add_one, hm]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hprv]
    · have hjl' : ¬ j.val < D.members.length := by
        have := alloc.vec.Vec.len_val rd.members; scalar_tac
      simp only [hjl, ↓reduceIte, spec_ok]
      have hje : j.val = D.members.length := by omega
      rw [hr, hje, List.take_length]
  · exact ⟨hi, hrow⟩

/-- The rows of `supplied_reads`: one for each definition. -/
def SupRows (P : Program) (A : Annotations) (N : Nat) (out : List (alloc.vec.Vec (Usize × U128)))
    (n : Nat) : Prop :=
  out.length = n ∧ ∀ k D, k < n → P.definitions[k]? = some D →
    ∃ r, out[k]? = some r ∧ r.val.map (fun p => (p.1.val, p.2.val)) = D.members.map (supEntry P A N k)

theorem supplied_reads_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A)
    (t : eval.context.Tables) (hT : TablesRep rp ra t)
    (hcnt : t.application_of.entries.val.length ≤ TableSpec.prefixCount rp rp.definitions.val.length) (req : eval.request.Request)
    (frames : Slice U128) (hfr : VRep frames.val P.definitions.length (siteFrames P A N))
    (paths : U128) (hp : paths.val = cl (pathPlaces P A N)) :
    plan.room.supplied_reads_loop0 rp frames t req rp ra paths
      (alloc.vec.Vec.new (alloc.vec.Vec (Usize × U128))) 0#usize ⦃ out =>
      SupRows P A N out.val P.definitions.length ⦄ := by
  have hdl : rp.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  unfold plan.room.supplied_reads_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × U128)) × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧ SupRows P A N q.1.val q.2.val)
  · rintro ⟨o, d⟩ ⟨hd, ho1, ho2⟩
    dsimp only at hd ho1 ho2 ⊢
    unfold plan.room.supplied_reads_loop0.body
    by_cases hdn : d < alloc.vec.Vec.len rp.definitions
    · have hdn' : d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte]
      have hD : P.definitions[d.val]? = some P.definitions[d.val] := List.getElem?_eq_getElem hdn'
      step with sup_row_spec rp ra P A N hin t hT hcnt req frames hfr paths hp d _ hD
        (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.new]) as ⟨row, hrow⟩
      have hol : o.val.length < Usize.max := by
        have h2 : rp.definitions.val.length ≤ Usize.max := rp.definitions.property
        omega
      step with alloc.vec.Vec.push_spec o row hol as ⟨o1, hoo⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, by omega⟩
      unfold SupRows
      refine ⟨?_, ?_⟩
      · rw [hoo, hd1]; simp [ho1]
      · intro k D hk hkD
        rw [hoo]
        by_cases hkd : k < d.val
        · obtain ⟨r, hr, hrv⟩ := ho2 k D hkd hkD
          exact ⟨r, by rw [List.getElem?_append_left (by omega)]; exact hr, hrv⟩
        · have hke : k = d.val := by omega
          subst hke
          rw [hD] at hkD
          obtain rfl := Option.some.inj hkD
          exact ⟨row, by rw [List.getElem?_append_right (by omega)]; simp [ho1], hrow⟩
    · have hdn' : ¬ d.val < P.definitions.length := by
        have := alloc.vec.Vec.len_val rp.definitions; scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      have hde : d.val = P.definitions.length := by omega
      exact ⟨ho1.trans hde, fun k D hk hkD => ho2 k D (by omega) hkD⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], fun k D hk => by simp at hk⟩

/-- **`supplied_reads`**: `Room.supRd` by definition and label. -/
theorem supplied_reads_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (hoccs : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx)
    (frames : Slice U128) (hfr : VRep frames.val P.definitions.length (siteFrames P A N)) :
    plan.room.supplied_reads rp ra occs frames ⦃ out =>
      ∀ dd l, (mgetU out.val dd l).val = cl (supRd P A N dd l) ⦄ := by
  obtain ⟨t, ht, hT, hcnt⟩ := tables_of_budget hin
  unfold plan.room.supplied_reads
  rw [ht, bind_ok]
  simp only [eval.request.Request.new, bind_ok]
  step with path_places_spec rp ra P A N hin occs hoccs frames hfr as ⟨paths, hp⟩
  apply spec_mono (supplied_reads_loop_spec rp ra P A N hin t hT hcnt _ frames hfr paths hp)
  rintro out ⟨hol, hrows⟩ dd l
  unfold mgetU trow supRd
  cases hD : P.definitions[dd]? with
  | none =>
    have hdl : ¬ dd < P.definitions.length := by
      intro h; rw [List.getElem?_eq_getElem h] at hD; cases hD
    have : out.val[dd]? = none := List.getElem?_eq_none (by omega)
    simp [this, rfind, cl_zero]
  | some D =>
    have hdl : dd < P.definitions.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hD; cases hD
    obtain ⟨r, hr, hrv⟩ := hrows dd D hdl hD
    rw [hr]
    have hf := rfind_rows r.val D.members (supEntry P A N dd) (fun m => rfl) hrv l
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    unfold Definition.member
    cases hfm : D.members.find? (fun m => decide (m.label = l)) with
    | none =>
      rw [hfm] at hf
      have : rfind r.val l = none := by
        cases h : rfind r.val l with
        | none => rfl
        | some x => rw [h] at hf; cases hf
      simp [this, cl_zero]
    | some m =>
      rw [hfm] at hf
      have hlab : m.label = l := by simpa using List.find?_some hfm
      cases h : rfind r.val l with
      | none => rw [h] at hf; cases hf
      | some x =>
        rw [h] at hf
        simp only [Option.map_some, Option.some.injEq] at hf
        simp only [Option.getD_some]
        rw [hf]
        unfold supEntry
        rw [hlab]

end Lemma.Link.RoomQ
