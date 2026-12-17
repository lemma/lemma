module
public import Proofs.Machine.BytesHnfMember
public import Proofs.Room.Q35Small

/-! The two site computations in a consultation agree by determinism.
The unit catalogue pays for both outer vectors. Distinct axes, including
the target's own axes, pay separately for each inner allocation. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Closure
open Lemma.Link.QueryGraphKnown Lemma.Link.QueryWorld Lemma.Link.RoomUnit
open Lemma.Link.Meas Lemma.eval.query.graph Lemma.eval.table

namespace Lemma.Machine

theorem unitCatalogue (P : Program) : allUnits P = Room.U P := by
  rw [RoomQ.U_range,allUnits,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  unfold Hnf.tableUnits Lemma.Link.rowsAt
  cases P.definitions[i]? <;> simp [List.length_flatMap]

theorem unitInserts {xs t first} (run : UnitHistory xs t) (new : KeyTable.new = ok first) :
    Inserts first t := by
  induction run with
  | start eq =>
    rw [new,Result.ok.injEq] at eq
    subst first
    exact .refl
  | insert _ call ih => exact ih.step call

def DenseRoom (columns : alloc.vec.Vec Usize) (v : alloc.vec.Vec eval.query.hnf.Integer) : Prop :=
  v.val.length = columns.val.length ∧ GraphRoom v.val.length 32 ∧
    ∀ x ∈ v.val, MagnitudeRoom x.magnitude

/-- Zero and each possible clone in the inner scan fit independently of
whether that column occurs. Distinct keys rule out repeated contributions. -/
theorem denseRoom {columns : alloc.vec.Vec Usize} {v w}
    (size : columns.val.length ≤ nameLimit) (run : DenseCall columns v w)
    (nd : (keysN w.val).Nodup) (bound : ∀ p ∈ w.val, Small (wint p.2).natAbs) :
    DenseRoom columns v := by
  have len := (QueryHnf.rowRep_length run.2).trans (List.length_map _)
  refine ⟨len,nameRoom (len.le.trans size) (by decide),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hx
  obtain ⟨z,hz,rep⟩ := Lemma.Link.forall₂_getElem? run.2 hi
  obtain ⟨c,-,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hz)
  apply magnitudeRoom rep.1
  rw [← rep.natAbs]
  by_cases mem : c.val ∈ keysN w.val
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    rw [← eq,RoomUnit.wval_of_mem nd hp]
    exact bound p hp
  rw [RoomUnit.wval_of_not_mem mem]
  exact small_of_le (e := 0) (by simp) (by have := wideLimbs_bounds.1; omega)

theorem targetRoom {dim : Slice (Usize × I64)} {D} (rep : DimListRep dim.val D)
    {t : Sparse} (run : List.Forall₂ TgtOk t.val dim.val) :
    SparseRoom nameLimit t.val ∧ (keysN t.val).Nodup ∧ ∀ p ∈ t.val, Small (wint p.2).natAbs := by
  have order : Srt t.val := by
    change (keysN t.val).Pairwise (· < ·)
    rw [keysN_tgt run]
    exact rep.1
  have info : ∀ p ∈ t.val, p.1.val < nameLimit ∧ Natural.Wf p.2.magnitude ∧
      Small (wint p.2).natAbs := by
    intro p hp
    obtain ⟨x,hx,key,wf,val⟩ := tgt_mem run hp
    refine ⟨by rw [key]; exact (rep.2.1 x hx).1,wf,?_⟩
    rw [val]
    apply small_of_le (e := 63) _ (by have := wideLimbs_bounds.1; omega)
    scalar_tac
  have le := order.length_le (fun p hp => (info p hp).1)
  exact ⟨⟨le,nameRoom le (by decide),fun p hp =>
    wideRoom (info p hp).2.1 le_rfl (info p hp).2.2⟩,
    order.imp (fun h => Nat.ne_of_lt h),fun p hp => (info p hp).2.2⟩

def VectorStorage (W : eval.query.world.World) (c : Ctx) (d l : Usize)
    (dim : Slice (Usize × I64)) (u : UnitVectors) : Prop :=
  u.units.val.length ≤ Room.U c.prog ∧ GraphRoom u.units.val.length 24 ∧
  ∃ edges flags first seen dims target columns,
    SiteStorage W edges ∧ site_definitions W.ctx edges.deref = ok flags ∧
    GraphRoom flags.val.length 1 ∧ KeyTable.new = ok first ∧
    UInv (nq c.prog c.ann d.val l.val) (siteRest flags.val W.ctx.program.definitions.val 0)
      u.units.val seen ∧ IndexHistory first seen ∧
    unit_vectors_loop0 W.ctx.program u.units (alloc.vec.Vec.with_capacity _ u.units.len) 0#usize = ok dims ∧
    dims.val.length = u.units.val.length ∧ GraphRoom dims.val.length 24 ∧
    List.Forall₂ (fun v x => WideWork W.ctx.program c.prog x.2.1 v) dims.val u.units.val ∧
    unit_vectors_loop1 dim (alloc.vec.Vec.new _) 0#usize = ok target ∧
    SparseRoom nameLimit target.val ∧
    unit_vectors_loop2 dims target (alloc.vec.Vec.new _) 0#usize = ok columns ∧
    CInv (dims.val.flatMap (fun w => keysN w.val) ++ keysN target.val) columns.val ∧
    columns.val.length ≤ nameLimit ∧ GraphRoom columns.val.length 8 ∧
    u.vectors.val.length = u.units.val.length ∧ GraphRoom u.vectors.val.length 24 ∧
    List.Forall₂ (DenseCall columns) u.vectors.val dims.val ∧
    (∀ x ∈ u.vectors.val, DenseRoom columns x) ∧
    DenseCall columns u.target target ∧ DenseRoom columns u.target

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
  {W : eval.query.world.World} {w : World} {L : Limits} {ps : List Place}

theorem vectorStorage (env : CEnv nodes W w L heap ps) {edges} (sites : SiteStorage W edges)
    {d l : Usize} (dim : Slice (Usize × I64)) (u : UnitVectors) (D : Dimension)
    (rep : DimListRep dim.val D)
    (names : u.units.val.map vals3 = Hnf.nameableUnits w.ctx.prog w.ctx.ann d.val l.val)
    (run : VectorRun W.ctx w.ctx.prog w.ctx.ann d l dim u) :
    VectorStorage W w.ctx d l dim u := by
  have V := vEnv_of_w env.wc env.wh env.rep.2.1
  obtain ⟨-,⟨rank,e,flags,first,seen,-,eq,mark,new,-,inv⟩,dims,target,cols,ds,wide,ts,tgt,
    cs,cinv,-,rows,final⟩ := run
  rw [sites.call,Result.ok.injEq] at eq
  subst e
  obtain ⟨flags',marked,-,flagRoom⟩ := sites.definitions
  rw [mark,Result.ok.injEq] at marked
  subst flags'
  have num : u.units.val.length ≤ Room.U w.ctx.prog := by
    rw [← List.length_map (f := vals3),names,← unitCatalogue]
    exact nameableUnits_length_le ..
  have total : Room.U w.ctx.prog < nameLimit := V.rep.2.2.1.2.2.2.2.1
  have size := num.trans total.le
  have entries : seen.entries.val.length = u.units.val.length := by
    rw [← inv.2.1,List.length_map]
  have history := indexHistory (room_usize_max V.rep.1) new (unitInserts inv.2.2.2.2 new)
    (entries.le.trans (size.trans (by decide)))
  have width := cinv_length cinv
  have len := rows.length_eq.trans wide.length_eq
  obtain ⟨sparse,nd,small⟩ := targetRoom rep tgt
  have targetCall : DenseCall cols u.target target := by
    obtain ⟨r,call,rr⟩ := spec_imp_exists (dense_spec target.deref cols.deref
      (by rw [deref_val]; intro p hp; obtain ⟨x,-,h⟩ := tgt_mem tgt hp; exact h.2.1)
      (by simpa using nd))
    rw [final,Result.ok.injEq] at call
    subst r
    exact ⟨final,by simpa using rr⟩
  refine ⟨num,nameRoom size (by decide),edges,flags,first,seen,dims,target,cols,sites,mark,
    flagRoom,new,inv,history,ds,wide.length_eq,nameRoom (wide.length_eq.le.trans size) (by decide),
    wide.imp (fun _ _ h => wideWork V.prog V.rep.2 (.of_wide V.rep.1 V.rep.2.2.1.2.1) h.1 h.2.1),ts,sparse,cs,cinv,width,
    nameRoom width (by decide),len,nameRoom (len.le.trans size) (by decide),rows,?_,
    targetCall,denseRoom width targetCall nd small⟩
  have all : ∀ v ∈ dims.val, ∃ x ∈ u.units.val, DimOk w.ctx.prog v x :=
    fun v hv => dimOk_mem (wide.imp (fun _ _ h => h.2)) hv
  have sized : ∀ v ∈ dims.val, ∀ x, DenseCall cols x v → DenseRoom cols x := by
    intro v hv x call
    obtain ⟨unit,-,ok,-⟩ := all v hv
    exact denseRoom width call (ok.1.imp (fun h => Nat.ne_of_lt h))
      (fun p hp => small_le (fuelSmall (.of_wide V.rep.1 V.rep.2.2.1.2.1) le_rfl) (ok.2 p hp).2.2.2)
  intro x hx
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hx
  obtain ⟨v,hv,call⟩ := Lemma.Link.forall₂_getElem? rows hi
  exact sized v (List.mem_of_getElem? hv) x call

/-- The test result is determined by the two dense inputs in this unit run.
This refinement also applies to a nameable_units call outside a graph pass. -/
def SpanStorage (W : eval.query.world.World) (c : Ctx) (d l : Usize)
    (dim : Slice (Usize × I64)) (u : UnitVectors) : Prop :=
  VectorStorage W c d l dim u ∧ (∀ x, ∃ w, WideInput x w) ∧
  ∃ b, HnfBytes.MemberStorage u.vectors u.target b

theorem SpanStorage.member {c d l dim u b} (s : SpanStorage W c d l dim u)
    (test : eval.query.hnf.member u.vectors.deref u.target.deref = ok b) :
    HnfBytes.MemberStorage u.vectors u.target b := by
  obtain ⟨-,-,result,stored⟩ := s
  rw [stored.1,Result.ok.injEq] at test
  exact test ▸ stored

theorem spanStorage {c : Ctx} {d l out} (limit : Room.U c.prog < nameLimit)
    (run : NameRun W.ctx c.prog c.ann d l out (VectorStorage W c d l)) :
    NameRun W.ctx c.prog c.ann d l out (SpanStorage W c d l) := by
  obtain ⟨D,m,rm,hd,hm,lookup,decl,skip | amount⟩ := run
  · exact ⟨D,m,rm,hd,hm,lookup,decl,.inl skip⟩
  obtain ⟨dimv,dim,u,b,ad,am,rep,call,trace,storage,names,rows,target,room,test,value,eq⟩ := amount
  refine ⟨D,m,rm,hd,hm,lookup,decl,.inr ⟨dimv,dim,u,b,ad,am,rep,call,trace,⟨storage,wideInput,b,?_⟩,
    names,rows,target,room,test,value,eq⟩⟩
  obtain ⟨count,-,edges,flags,first,seen,dims,sparse,cols,-,-,-,-,-,-,-,-,-,-,-,-,-,-,
    width,-,len,-,-,-,-,size⟩ := storage
  exact HnfBytes.memberStorage (len.le.trans (count.trans limit.le)) (size.1.le.trans width)
    rows target (unitVectors_width c.prog c.ann d.val l.val dim) room test

/-- Consultations that return early, consultations that reuse an earlier
walk, and the actual call for a fresh open member. The member lookup is
on the concrete given of this pass, before any test on the span. -/
def UnitVisit (W : eval.query.world.World) (c : Ctx) (ends : Ends) (v : Consultation) : Prop :=
  let d := v.x.definition
  let l := v.x.label
  W.ctx.member d l = ok none ∨
    ∃ m, W.ctx.member d l = ok (some m) ∧
      (v.x.open = false ∨ (v.x.open = true ∧ keyGet v.walked d.val l.val 0 ≠ none) ∨
        (v.x.open = true ∧ keyGet v.walked d.val l.val 0 = none ∧
        ∃ units start, nameable_units W.ctx d l = ok units ∧ GraphRoom units.val.length 24 ∧
          NameRun W.ctx c.prog c.ann d l units (SpanStorage W c d l) ∧
          site_walk W.ctx start 0#usize units.deref W.rows_limit ends = ok v.out))

theorem unitVisit (env : CEnv nodes W w L heap ps) {edges} (sites : SiteStorage W edges)
    {cl a v ends} (rep : QueryClose.ClosedRep W.ctx.request.values.val heap ps cl a)
    (issued : Consulted nodes W w L heap cl a ends v) : UnitVisit W w.ctx ends v := by
  obtain ⟨g,get,given⟩ := Lemma.Link.forall₂_getElem? rep.givens issued.concrete
  rw [issued.abstractGiven,Option.some.injEq] at get
  subst g
  obtain ⟨-,-,-,hd,hl,-,-,hop⟩ := given
  have V := vEnv_of_w env.wc env.wh env.rep.2.1
  obtain ⟨opt,lookup,decl⟩ := spec_imp_exists (given_member V.prog V.tables v.x.definition v.x.label)
  cases opt with
  | none => exact .inl lookup
  | some m =>
    refine .inr ⟨m,lookup,?_⟩
    by_cases op : v.x.open = true
    · right
      by_cases fresh : keyGet v.walked v.x.definition.val v.x.label.val 0 = none
      · refine .inr ⟨op,fresh,?_⟩
        have mem : ∃ D md, w.ctx.prog.definitions[v.x.definition.val]? = some D ∧
            D.member v.x.label.val = some md := by
          split at decl
          · cases decl
          · split at decl
            · cases decl
            · exact ⟨_,_,by assumption,by assumption⟩
        obtain ⟨units,call,names,run⟩ := spec_imp_exists
          (nameable_units_run V env.set.planned.hhnf v.x.definition v.x.label mem
            (VectorStorage W w.ctx v.x.definition v.x.label) (vectorStorage env sites))
        rw [hd,hl] at mem fresh
        obtain ⟨du,lu,out,e,leads,start,d,l,eq,-,-,-,walk,-⟩ :=
          issued.site mem (hop.symm.trans op) fresh
        have de : du = v.x.definition := UScalar.eq_of_val_eq (d.trans hd.symm)
        have le : lu = v.x.label := UScalar.eq_of_val_eq (l.trans hl.symm)
        rw [de,le,call,Result.ok.injEq] at eq
        subst out
        have size := units_length_le names
        rw [unitCatalogue] at size
        exact ⟨units,start,call,nameRoom (size.trans V.rep.2.2.1.2.2.2.2.1.le) (by decide),
          spanStorage V.rep.2.2.1.2.2.2.2.1 run,walk⟩
      exact .inl ⟨op,fresh⟩
    exact .inl (by simpa using op)

end Lemma.Machine
