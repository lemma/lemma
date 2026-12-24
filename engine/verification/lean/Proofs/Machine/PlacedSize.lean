module
public import Proofs.Machine.ScanSwept
public import Proofs.Machine.PlaceRoom
public import Proofs.F1.Units

/-! `try_size_places`, the places of the size of each unit of the tables of
an instance (`PlacedIn.size`), added to the places found so far, and the loop of `add_value_places`
over the instances inside a value. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The places of the size of the units of a table of measure `m`, in the size frame of an instance. -/
def rowPlacesS (J : Instance) (m : Nat) (rows : List UnitRow) : List Place :=
  rows.map fun r => ⟨J.sizeFrame, .sizeOf m r.name⟩

/-- The places of the size of every unit of every table of a definition, for an instance. -/
def sizePlacesS (J : Instance) (D : Definition) : List Place :=
  D.tables.flatMap fun T => rowPlacesS J T.measure T.rows

/-- The cell that makes the size frame of an instance is in the heap when the heap has the frame. -/
theorem size_frame_cell_found {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {inst : Usize} {J : Instance} {f : Nat}
    (hi : InstanceRep nodes heap inst.val J) (hf : FrameRep nodes heap f J.sizeFrame) :
    ∃ j : Nat, heap.cells.val[j]? = some (.FrameRoot inst none) := by
  have hf' : FrameRep nodes heap f (.mk J [] none) := hf
  cases hf' with
  | root hc hj ho =>
    rename_i j o
    have hjinst : j = inst :=
      UScalar.eq_of_val_eq (hw.2.2.2.2.2.1 j.val inst.val J hj hi)
    have ho' : o = none := by
      cases o with
      | none => rfl
      | some u => exact absurd ho (by simp [OptNatRep])
    exact ⟨f, by rw [hc, hjinst, ho']⟩

theorem asp_rows_spec {ctx : eval.context.Ctx} (hI : GvInternAt ctx.program.exprs.nodes.val)
    (hn : WfExprs ctx.program.exprs.nodes.val)
    (hTs : TablesRep ctx.program ctx.annotations ctx.tables)
    {inst : Usize} {J : Instance}
    {rt : ir.program.Table} {T : Table}
    (hT : TableRep ctx.program.exprs.nodes.val rt T)
    (hsz : ∀ r ∈ T.rows, ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf T.measure r.name))
    (heap : eval.heap.Heap) (places : eval.machine.PlaceSet) {ps0 : List Place}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val J)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap.cells.val.length + Bd + 1 < Usize.max)
    (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure T.rows) →
      l.length ≤ ps0.length + Bd)
    {M : Type} {cells slots : Nat} (w : SweepWriter M cells slots) (state : M) (live : w.live state)
    (cellRoom : heap.cells.val.length + Bd ≤ cells) (placeRoom : ps0.length + Bd ≤ slots) :
    eval.machine.add_table_sizes_loop w.frames w.table w.slot ctx.program ctx.annotations ctx.tables ctx.request
      heap places inst rt state 0#usize ⦃ z => w.Returns z fun r =>
      ∃ ps', PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2 ps' ∧
        ps'.Nodup ∧ (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure T.rows) ∧
        HeapExtends heap r.1 ∧ WfHeap ctx.program.exprs.nodes.val r.1 ∧
        CellsSmall r.1 ∧ r.1.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  have hdl : rt.rows.val.length = T.rows.length := List.Forall₂.length_eq hT.2
  unfold eval.machine.add_table_sizes_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.machine.PlaceSet × M × Usize) =>
      T.rows.length - q.2.2.2.val)
    (inv := fun q => w.live q.2.2.1 ∧ q.2.2.2.val ≤ T.rows.length ∧ HeapExtends heap q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      InstanceRep ctx.program.exprs.nodes.val q.1 inst.val J ∧
      ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure (T.rows.take q.2.2.2.val)) ∧
        q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length)
  · rintro ⟨h1, pl1, host, k⟩ ⟨active,hk, hext1, hw1, hcs1, hi1, psk, hpsk, hndk, hmem, hlenk⟩
    simp only at active hk hext1 hw1 hcs1 hi1 hpsk hndk hmem hlenk ⊢
    unfold eval.machine.add_table_sizes_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure T.rows := by
      intro π hπ
      rcases (hmem π).mp hπ with h | h
      · exact Or.inl h
      · exact Or.inr (by
          simp only [rowPlacesS, List.mem_map] at h ⊢
          obtain ⟨m, hm, rfl⟩ := h
          exact ⟨m, List.mem_of_mem_take hm, rfl⟩)
    have hpskle : psk.length ≤ ps0.length + Bd := hcard psk hndk hsubk
    by_cases hlt : k.val < T.rows.length
    · have hkl : k < alloc.vec.Vec.len rt.rows := by simpa [hdl] using hlt
      simp only [not_le.mpr hkl, ite_false]
      have hroom : h1.cells.val.length + 2 ≤ Usize.max := by omega
      obtain ⟨f, h2, hmf, hext12, hlen12, hw2, hfr, hsm, hfound⟩ :=
        gv_make_frame hI hw1 hroom hi1 (o := none) (ol := none) trivial
      refine spec_bind (w.intern active hroom (by omega) hmf) ?_
      rintro ⟨result,mid,dst⟩ post
      cases result
      case Err =>
        simp [SweepWriter.Returns,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      rename_i root
      obtain ⟨granted,eq,same⟩ := post
      dsimp only at granted same
      subst root dst
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨d, hd⟩ : ∃ d, T.rows[k.val]? = some d :=
        ⟨T.rows[k.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨ur, hur, hurd⟩ := scan_forall₂_get? hT.2 k.val d hd
      simp only [scan_vec_index_ok _ _ _ hur, bind_ok]
      step with Lemma.Link.TableSpec.size_of_expr_rep (ctx := ctx) hTs hT.1 hurd.1
        (hsz d (List.mem_of_getElem? hd)) as ⟨x, hx⟩
      have hcs2 : CellsSmall h2 := hsm hcs1
      have hpsk2 := placeSetRep_mono hext12 hpsk
      have hp2 : PlaceRep ctx.program.exprs.nodes.val h2 { frame := f, expr := x }
          ⟨J.sizeFrame, .sizeOf T.measure d.name⟩ := ⟨hfr, hx⟩
      have hroomA : (⟨J.sizeFrame, .sizeOf T.measure d.name⟩ : Place) ∉ psk →
          psk.length + 2 ≤ Usize.max := by
        intro hout
        have := hcard (psk ++ [⟨J.sizeFrame, .sizeOf T.measure d.name⟩])
          (scan_nodup_snoc hndk hout) (by
          intro π hπ
          rcases List.mem_append.mp hπ with hπ | hπ
          · exact hsubk π hπ
          · simp only [List.mem_singleton] at hπ
            subst hπ
            exact Or.inr (List.mem_map.mpr ⟨d, List.mem_of_getElem? hd, rfl⟩))
        simp only [List.length_append, List.length_singleton] at this
        omega
      obtain ⟨⟨added,pl2⟩,call,hpl2⟩ := spec_imp_exists (placeSet_add_spec hn hw2 hpsk2 hp2 hroomA)
      dsimp only at hpl2
      have small : pl1.places.val.length ≤ slots := by
        rw [List.Forall₂.length_eq hpsk.1]; omega
      refine spec_bind (w.add granted small (by rw [tableHolds_length hpsk.2.1,List.length_map]) call) ?_
      rintro ⟨result,found,next⟩ post
      cases result
      case Err =>
        simp [SweepWriter.Returns,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      obtain ⟨alive,_,same⟩ := post
      dsimp only at same alive
      subst found
      simp only [uncurry,bind_ok]
      step as ⟨k1, hk1⟩
      have htake : rowPlacesS J T.measure (T.rows.take k1.val) =
          rowPlacesS J T.measure (T.rows.take k.val) ++ [⟨J.sizeFrame, .sizeOf T.measure d.name⟩] := by
        rw [hk1, List.take_add_one, hd]
        simp [rowPlacesS]
      have hext2 : HeapExtends heap h2 := HeapSpec.heapExtends_trans hext1 hext12
      have hi2 : InstanceRep ctx.program.exprs.nodes.val h2 inst.val J :=
        Lemma.Link.HeapSpec.heapExtends_instance hext12 hi1
      rcases hpl2 with ⟨hv, hin⟩ | ⟨-, hout, hps2⟩
      · -- the place is there: its frame is there, so the heap is unchanged
        obtain ⟨q, hq, hqrep⟩ := Lemma.Ir.FFold.forall₂_right_mem hpsk.1 hin
        have hframe : FrameRep ctx.program.exprs.nodes.val h1 q.frame.val J.sizeFrame := hqrep.1
        have hheap : h2 = h1 := hfound (size_frame_cell_found hw1 hi1 hframe)
        subst hheap
        refine ⟨alive, by omega, hext2, hw2, hcs2, hi2, ⟨psk, by rw [hv]; exact hpsk, hndk, fun π => ?_,
          hlenk⟩, by omega⟩
        rw [hmem π, htake]
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h)
        · intro h
          rcases h with h | h
          · exact Or.inl h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inr h
            · simp only [List.mem_singleton] at h
              subst h
              exact (hmem _).mp hin
      · refine ⟨alive, by omega, hext2, hw2, hcs2, hi2,
          ⟨psk ++ [⟨J.sizeFrame, .sizeOf T.measure d.name⟩], hps2, scan_nodup_snoc hndk hout,
            fun π => ?_, ?_⟩, by omega⟩
        · rw [List.mem_append, hmem π, htake]
          simp only [List.mem_singleton, List.mem_append]
          tauto
        · simp only [List.length_append, List.length_singleton]
          omega
    · have hkl : ¬ k < alloc.vec.Vec.len rt.rows := by simpa [hdl] using hlt
      simp only [le_of_not_gt hkl, ite_true, spec_ok, SweepWriter.Returns]
      have hkn : k.val = T.rows.length := by omega
      refine ⟨active, psk, hpsk, hndk, fun π => ?_, hext1, hw1, hcs1, hlenk⟩
      rw [hmem π, hkn, List.take_length]
  · refine ⟨live, by simp, HeapSpec.heapExtends_refl _, hw, hcs, hi, ⟨ps0, hps, hnd, fun π => ?_, by simp⟩⟩
    simp [rowPlacesS]

theorem asp_tables_spec {ctx : eval.context.Ctx} (hI : GvInternAt ctx.program.exprs.nodes.val)
    (hn : WfExprs ctx.program.exprs.nodes.val)
    (hTs : TablesRep ctx.program ctx.annotations ctx.tables)
    {inst : Usize} {J : Instance} {rd : ir.program.Definition} {D : Definition}
    (hdef : List.Forall₂ (TableRep ctx.program.exprs.nodes.val) rd.tables.val D.tables)
    (hsz : ∀ T ∈ D.tables, ∀ r ∈ T.rows,
      ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf T.measure r.name))
    (heap : eval.heap.Heap) (places : eval.machine.PlaceSet) {ps0 : List Place}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val J)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap.cells.val.length + Bd + 1 < Usize.max)
    (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ sizePlacesS J D) →
      l.length ≤ ps0.length + Bd)
    {M : Type} {cells slots : Nat} (w : SweepWriter M cells slots) (state : M) (live : w.live state)
    (cellRoom : heap.cells.val.length + Bd ≤ cells) (placeRoom : ps0.length + Bd ≤ slots) :
    eval.machine.try_size_places_loop w.frames w.table w.slot ctx.program ctx.annotations ctx.tables ctx.request
      heap places inst state rd 0#usize ⦃ z => w.Returns z fun r =>
      ∃ ps', PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2 ps' ∧
        ps'.Nodup ∧ (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ sizePlacesS J D) ∧
        HeapExtends heap r.1 ∧ WfHeap ctx.program.exprs.nodes.val r.1 ∧
        CellsSmall r.1 ∧ r.1.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  have hdl : rd.tables.val.length = D.tables.length := List.Forall₂.length_eq hdef
  unfold eval.machine.try_size_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.machine.PlaceSet × M × Usize) =>
      D.tables.length - q.2.2.2.val)
    (inv := fun q => w.live q.2.2.1 ∧ q.2.2.2.val ≤ D.tables.length ∧ HeapExtends heap q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      InstanceRep ctx.program.exprs.nodes.val q.1 inst.val J ∧
      ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ sizePlacesS J ⟨D.members, D.key, D.tables.take q.2.2.2.val⟩) ∧
        q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length)
  · rintro ⟨h1, pl1, host, k⟩ ⟨active,hk, hext1, hw1, hcs1, hi1, psk, hpsk, hndk, hmem, hlenk⟩
    simp only at active hk hext1 hw1 hcs1 hi1 hpsk hndk hmem hlenk ⊢
    unfold eval.machine.try_size_places_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ π ∈ sizePlacesS J D := by
      intro π hπ
      rcases (hmem π).mp hπ with h | h
      · exact Or.inl h
      · exact Or.inr (by
          simp only [sizePlacesS, List.mem_flatMap] at h ⊢
          obtain ⟨T, hT, h⟩ := h
          exact ⟨T, List.mem_of_mem_take hT, h⟩)
    have hpskle : psk.length ≤ ps0.length + Bd := hcard psk hndk hsubk
    by_cases hlt : k.val < D.tables.length
    · have hkl : k < alloc.vec.Vec.len rd.tables := by simpa [hdl] using hlt
      simp only [not_le.mpr hkl, ite_false]
      obtain ⟨T, hT⟩ : ∃ T, D.tables[k.val]? = some T :=
        ⟨D.tables[k.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨rt, hrt, hrtT⟩ := scan_forall₂_get? hdef k.val T hT
      have hTmem : T ∈ D.tables := List.mem_of_getElem? hT
      simp only [scan_vec_index_ok _ _ _ hrt, bind_ok]
      have hrows := asp_rows_spec hI hn hTs hrtT (hsz T hTmem) h1 pl1 hw1 hcs1 hi1
        hpsk hndk (Bd := ps0.length + Bd - psk.length) (by omega) (by omega) (by
          intro l hl hsub
          have := hcard l hl (by
            intro π hπ
            rcases hsub π hπ with h | h
            · exact hsubk π h
            · exact Or.inr (by
                simp only [sizePlacesS, List.mem_flatMap]
                exact ⟨T, hTmem, h⟩))
          omega) w host active (by omega) (by omega)
      refine spec_bind hrows ?_
      rintro ⟨result,h2,pl2,next⟩ post
      cases result
      case Err =>
        simp [SweepWriter.Returns,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      obtain ⟨alive,ps',hps',hnd',hmem',hext12,hw2,hcs2,hlen'⟩ := post
      dsimp only at alive hps' hext12 hw2 hcs2 hlen'
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨k1, hk1⟩
      have htake : sizePlacesS J ⟨D.members, D.key, D.tables.take k1.val⟩ =
          sizePlacesS J ⟨D.members, D.key, D.tables.take k.val⟩ ++ rowPlacesS J T.measure T.rows := by
        rw [hk1, List.take_add_one, hT]
        simp [sizePlacesS]
      refine ⟨alive, by omega, HeapSpec.heapExtends_trans hext1 hext12, hw2, hcs2,
        Lemma.Link.HeapSpec.heapExtends_instance hext12 hi1, ⟨ps', hps', hnd', fun π => ?_, by omega⟩, by omega⟩
      rw [hmem' π, hmem π, htake, List.mem_append]
      tauto
    · have hkl : ¬ k < alloc.vec.Vec.len rd.tables := by simpa [hdl] using hlt
      simp only [le_of_not_gt hkl, ite_true, spec_ok, SweepWriter.Returns]
      have hkn : k.val = D.tables.length := by omega
      refine ⟨active, psk, hpsk, hndk, fun π => ?_, hext1, hw1, hcs1, hlenk⟩
      rw [hmem π, hkn, List.take_length]
  · refine ⟨live, by simp, HeapSpec.heapExtends_refl _, hw, hcs, hi, ⟨ps0, hps, hnd, fun π => ?_, by simp⟩⟩
    simp [sizePlacesS]

theorem try_size_places_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (sizes : SizeNodesRust ctx.program P) (hn : WfExprs ctx.program.exprs.nodes.val)
    (hTs : TablesRep ctx.program ctx.annotations ctx.tables)
    (heap : eval.heap.Heap) (places : eval.machine.PlaceSet) (inst : Usize)
    {J : Instance} {D : Definition} {ps0 : List Place}
    (hD : P.definitions[J.definition]? = some D)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val J)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap.cells.val.length + Bd + 1 < Usize.max)
    (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ sizePlacesS J D) →
      l.length ≤ ps0.length + Bd)
    {M : Type} {cells slots : Nat} (w : SweepWriter M cells slots) (state : M) (live : w.live state)
    (cellRoom : heap.cells.val.length + Bd ≤ cells) (placeRoom : ps0.length + Bd ≤ slots) :
    eval.machine.try_size_places w.frames w.table w.slot ctx heap places inst state ⦃ z => w.Returns z fun r =>
      ∃ ps', PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2 ps' ∧
        ps'.Nodup ∧ (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ sizePlacesS J D) ∧
        HeapExtends heap r.1 ∧ WfHeap ctx.program.exprs.nodes.val r.1 ∧
        CellsSmall r.1 ∧ r.1.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  unfold eval.machine.try_size_places
  step with gv_instance_definition hi as ⟨d, hd⟩
  step with scan_ctx_definition hp hd hD as ⟨o, rd, ho, hrd⟩
  subst ho
  simp only
  exact asp_tables_spec (gvInternAt_of hn) hn hTs hrd.2.2
    (fun T hT r hr => sizes D (List.mem_of_getElem? hD) T hT r hr)
    heap places hw hcs hi hps hnd hBd hBp hcard w state live cellRoom placeRoom

/-- The places of the size of the units of the instance that a cell of the heap is. -/
def InstSizes (nodes : List ir.program.Node) (heap : eval.heap.Heap) (P : Program)
    (y : Usize) (π : Place) : Prop :=
  ∃ (J : Instance) (D : Definition), InstanceRep nodes heap y.val J ∧
    P.definitions[J.definition]? = some D ∧ π ∈ sizePlacesS J D

theorem instSizes_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap} {P : Program}
    {y : Usize} {J : Instance} {D : Definition} (hy : InstanceRep nodes heap y.val J)
    (hD : P.definitions[J.definition]? = some D) {π : Place} :
    InstSizes nodes heap P y π ↔ π ∈ sizePlacesS J D := by
  constructor
  · rintro ⟨J', D', hJ', hD', hm⟩
    have hJJ : J' = J := instanceFun hJ' J hy
    subst hJJ
    rw [hD] at hD'
    cases hD'
    exact hm
  · intro hm
    exact ⟨J, D, hy, hD, hm⟩

/-- What the loop of `add_value_places` over the instances ends with: the places it started with
and distinct places of the sizes of the units of the instances, in a heap that has a cell more for
each new one at most. It adds them all, or it stops when the heap or the places are more than an
eighth of the indices. -/
def SizesPost (nodes : List ir.program.Node) (heap0 : eval.heap.Heap) (P : Program)
    (insts : List Usize) (ps0 : List Place)
    (r : core.result.Result Unit eval.storage.Stop × eval.heap.Heap × eval.machine.PlaceSet) :
    Prop :=
  HeapExtends heap0 r.2.1 ∧ WfHeap nodes r.2.1 ∧ CellsSmall r.2.1 ∧
    ∃ psk : List Place, PlaceSetRep nodes r.2.1 r.2.2 psk ∧ psk.Nodup ∧
      (∀ π ∈ psk, π ∈ ps0 ∨ ∃ y ∈ insts, InstSizes nodes heap0 P y π) ∧
      (∀ π ∈ ps0, π ∈ psk) ∧
      r.2.1.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length ∧
      psk.length ≤ max ps0.length (heapRoom + Usize.max / 2) ∧
      match r.1 with
      | .Ok _ => ∀ π, (∃ y ∈ insts, InstSizes nodes heap0 P y π) → π ∈ psk
      | .Err s => s = .Index ∧
          (heapRoom < r.2.1.cells.val.length ∨ heapRoom < psk.length)

/-- The loop of `add_value_places` over the instances inside a value: the places of the size of
their units. -/
theorem sizes_loop_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (present : SizeNodesRust ctx.program P)
    (hn : WfExprs ctx.program.exprs.nodes.val)
    (hTs : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsz : ∀ (J : Instance) (D : Definition), D ∈ P.definitions →
      (sizePlacesS J D).length + 2 ≤ Usize.max / 2)
    (heap0 : eval.heap.Heap) (instances : alloc.vec.Vec Usize)
    (places : eval.machine.PlaceSet) {ps0 : List Place}
    (hw : WfHeap ctx.program.exprs.nodes.val heap0) (hcs : CellsSmall heap0)
    (hv : ∀ y ∈ instances.val, ∃ (J : Instance) (D : Definition),
      InstanceRep ctx.program.exprs.nodes.val heap0 y.val J ∧
      P.definitions[J.definition]? = some D)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap0 places ps0)
    (hnd : ps0.Nodup) :
    ∀ {limit : Nat}, heap0.cells.val.length ≤ limit →
    (∀ J D, D ∈ P.definitions → (sizePlacesS J D).length ≤ limit) →
    (∀ l : List Place, l.Nodup →
      (∀ π ∈ l, π ∈ ps0 ∨ ∃ y ∈ instances.val, InstSizes ctx.program.exprs.nodes.val heap0 P y π) →
      l.length ≤ limit) →
    ∀ {M : Type} (writer : SweepWriter M (sweepCells limit) (sweepPlaces limit))
      (state : M), writer.live state →
    eval.machine.add_sizes writer.frames writer.table writer.slot ctx
      heap0 places instances.deref state ⦃ r =>
      (writer.live r.2.2.2 ∧ SizesPost ctx.program.exprs.nodes.val heap0 P instances.val ps0
        (r.1,r.2.1,r.2.2.1)) ∨ ∃ reason, r.1 = .Err reason ∧ writer.failed reason ⦄ := by
  intro limit start sizes covered M writer state live
  unfold eval.machine.add_sizes eval.machine.add_sizes_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.machine.PlaceSet × M × Usize) =>
      instances.val.length - q.2.2.2.val)
    (inv := fun q => writer.live q.2.2.1 ∧ q.2.2.2.val ≤ instances.val.length ∧ HeapExtends heap0 q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ y ∈ instances.val.take q.2.2.2.val,
          InstSizes ctx.program.exprs.nodes.val heap0 P y π) ∧
        q.1.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length ∧
        psk.length ≤ max ps0.length (heapRoom + Usize.max / 2))
  · rintro ⟨h1, pl1, host, k⟩ ⟨active,hk, hext1, hw1, hcs1, psk, hpsk, hndk, hmem, hlenk, hbigk⟩
    simp only at active hk hext1 hw1 hcs1 hpsk hndk hmem hlenk hbigk ⊢
    unfold eval.machine.add_sizes_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ ∃ y ∈ instances.val,
        InstSizes ctx.program.exprs.nodes.val heap0 P y π := by
      intro π hπ
      rcases (hmem π).mp hπ with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_of_mem_take hy, h⟩
    have hps0k : ∀ π ∈ ps0, π ∈ psk := fun π hπ => (hmem π).mpr (Or.inl hπ)
    have hpl : pl1.places.length = psk.length := List.Forall₂.length_eq hpsk.1
    by_cases hlt : k.val < instances.val.length
    · have hkl : k < Slice.len instances.deref := by simpa using hlt
      simp only [not_le.mpr hkl, ite_false]
      obtain ⟨r1, hr1, hpost1⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len h1.cells))
      rw [hr1]
      cases r1 with
      | Err s1 =>
        have hpost : SizesPost ctx.program.exprs.nodes.val heap0 P instances.val ps0
            (.Err s1, h1, pl1) :=
          ⟨hext1, hw1, hcs1, psk, hpsk, hndk, hsubk, hps0k, hlenk, hbigk, hpost1.1,
            Or.inl (by simpa using hpost1.2)⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact .inl ⟨active,hpost⟩
      | Ok u1 =>
        have hroom1 : h1.cells.val.length ≤ heapRoom := by
          have h : (alloc.vec.Vec.len h1.cells).val ≤ heapRoom := hpost1
          rw [alloc.vec.Vec.len_val] at h
          exact h
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨r2, hr2, hpost2⟩ := spec_imp_exists
          (room_spec (alloc.vec.Vec.len pl1.places))
        rw [hr2]
        cases r2 with
        | Err s2 =>
          have hpost : SizesPost ctx.program.exprs.nodes.val heap0 P instances.val ps0
              (.Err s2, h1, pl1) :=
            ⟨hext1, hw1, hcs1, psk, hpsk, hndk, hsubk, hps0k, hlenk, hbigk, hpost2.1,
              Or.inr (by have := hpost2.2; simp only [alloc.vec.Vec.len_val] at this; omega)⟩
          simp [
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact .inl ⟨active,hpost⟩
        | Ok u2 =>
          have hroom2 : psk.length ≤ heapRoom := by
            have : (alloc.vec.Vec.len pl1.places).val ≤ heapRoom := hpost2
            simp only [alloc.vec.Vec.len_val] at this
            omega
          simp only [bind_ok]
          obtain ⟨y, hy⟩ : ∃ y, instances.val[k.val]? = some y :=
            ⟨instances.val[k.val], List.getElem?_eq_getElem hlt⟩
          have hymem : y ∈ instances.val := List.mem_of_getElem? hy
          rw [HeapSpec.slice_index_ok (v := instances.deref) (u := k) (x := y) (by rw [deref_val]; exact hy), bind_ok]
          obtain ⟨J, D, hyJ, hD⟩ := hv y hymem
          have hDs := hsz J D (List.mem_of_getElem? hD)
          have sizeBound := sizes J D (List.mem_of_getElem? hD)
          have liveBound := covered psk hndk hsubk
          have hyJ1 : InstanceRep ctx.program.exprs.nodes.val h1 y.val J :=
            Lemma.Link.HeapSpec.heapExtends_instance hext1 hyJ
          have hcard' : ∀ l : List Place, l.Nodup →
              (∀ π ∈ l, π ∈ psk ∨ π ∈ sizePlacesS J D) →
              l.length ≤ psk.length + (sizePlacesS J D).length :=
            fun l hl hsub => nodup_length_le_add hl hsub
          refine spec_bind (try_size_places_spec (ctx := ctx) hp present hn hTs h1 pl1 y hD hw1 hcs1 hyJ1 hpsk hndk
            (Bd := (sizePlacesS J D).length) (by omega) (by omega) hcard' writer host active
            (by unfold sweepCells; omega) (by unfold sweepPlaces mergedPlaceRoom; omega)) ?_
          rintro ⟨result,h2,pl2,next⟩ post
          cases result
          case Err reason =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            exact .inr post
          obtain ⟨alive,ps',hps',hnd',hmem',hext12,hw2,hcs2,hlen2⟩ := post
          dsimp only at alive hps' hext12 hw2 hcs2 hlen2
          simp only [bind_ok,uncurry]
          step as ⟨k1, hk1⟩
          have htake : instances.val.take k1.val = instances.val.take k.val ++ [y] := by
            rw [hk1, List.take_add_one, hy]; simp
          have hps'l : ps'.length ≤ psk.length + (sizePlacesS J D).length :=
            hcard' ps' hnd' (fun π hπ => (hmem' π).mp hπ)
          refine ⟨alive, by omega, HeapSpec.heapExtends_trans hext1 hext12, hw2, hcs2,
            ⟨ps', hps', hnd', fun π => ?_, by omega, by omega⟩, by omega⟩
          rw [hmem' π, hmem π, htake]
          constructor
          · intro h
            rcases h with (h | ⟨y', hy', h⟩) | h
            · exact Or.inl h
            · exact Or.inr ⟨y', List.mem_append_left _ hy', h⟩
            · exact Or.inr ⟨y, List.mem_append_right _ (by simp), (instSizes_iff hyJ hD).mpr h⟩
          · intro h
            rcases h with h | ⟨y', hy', h⟩
            · exact Or.inl (Or.inl h)
            · rcases List.mem_append.mp hy' with hy' | hy'
              · exact Or.inl (Or.inr ⟨y', hy', h⟩)
              · simp only [List.mem_singleton] at hy'
                subst hy'
                exact Or.inr ((instSizes_iff hyJ hD).mp h)
    · have hkl : ¬ k < Slice.len instances.deref := by simpa using hlt
      simp only [le_of_not_gt hkl, ite_true, spec_ok]
      have hkn : k.val = instances.val.length := by omega
      refine .inl ⟨active,hext1, hw1, hcs1, psk, hpsk, hndk, hsubk, hps0k, hlenk, hbigk, fun π hπ => ?_⟩
      rw [hmem π, hkn, List.take_length]
      exact Or.inr hπ
  · refine ⟨live, by simp, HeapSpec.heapExtends_refl _, hw, hcs,
      ⟨ps0, hps, hnd, fun π => ?_, by simp, by omega⟩⟩
    simp

end Lemma.Machine
