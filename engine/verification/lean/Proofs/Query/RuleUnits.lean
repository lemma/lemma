module
public import Proofs.Query.DirectChildren
public import Proofs.Query.WalkCalls
public import Proofs.Query.CollectionStore

public import Proofs.Query.WalkAlong
public import Proofs.Query.RuleUnsettled
public import Proofs.Machine.ReadsRoom
public import Proofs.Steps.GivenSizeNodes

/-! **The units that a supplied value names** (`world.rs`): `named` gives them, and `unit_ways` the
ways of what reading them reads (`UnitReads`), by a walk along the path of each. -/

@[expose] public section

open Classical
open Lemma.plan.occurrences.Direct.Insts

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.PathsSpec

variable {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The units of a value -/

theorem amountFactors_names {v : ReqVal} {f : Key × Nat × Nat × Int}
    (h : f ∈ Machine.amountFactors v) : v.Names f := by
  cases v <;> simp only [Machine.amountFactors, List.not_mem_nil] at h
  exact .amount h

theorem itemFactors_names {v : ReqVal} {f : Key × Nat × Nat × Int}
    (h : f ∈ Machine.itemFactors v) : v.Names f := by
  unfold Machine.itemFactors at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact .rangeLo (amountFactors_names h)
    · exact .rangeHi (amountFactors_names h)
  · exact amountFactors_names h

/-- A unit that reading a value reads is named by the value. -/
theorem factorsRead_names {v : ReqVal} {f : Key × Nat × Nat × Int} (h : f ∈ v.factorsRead) :
    v.Names f := by
  unfold ReqVal.factorsRead at h
  split at h
  · obtain ⟨x, hx, hf⟩ := List.mem_flatMap.mp h
    exact .item hx (itemFactors_names hf)
  · exact itemFactors_names h

theorem names_amountFactors {d l : Nat} {E : Elem} {rv : ReqVal} (hs : Shape c d l (.elem E) rv)
    (hr : ∀ r, E ≠ .range r) {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    f ∈ Machine.amountFactors rv := by
  cases hs with
  | amount => cases hf with | amount h => exact h
  | range => exact absurd rfl (hr _)
  | _ => cases hf

theorem names_itemFactors {d l : Nat} {E : Elem} {rv : ReqVal} (hs : Shape c d l (.elem E) rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) : f ∈ Machine.itemFactors rv := by
  cases hs with
  | @range r a b ha hb =>
    have hr : ∀ r', r.elem ≠ .range r' := by cases r <;> simp [RangeOf.elem]
    cases hf with
    | rangeLo h => exact List.mem_append_left _ (names_amountFactors ha hr h)
    | rangeHi h => exact List.mem_append_right _ (names_amountFactors hb hr h)
  | amount => cases hf with | amount h => exact h
  | _ => cases hf

/-- Reading a value of the shape of a member reads every unit that it names. -/
theorem names_factorsRead {d l : Nat} {T : Ty} {rv : ReqVal} (hs : Shape c d l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) : f ∈ rv.factorsRead := by
  cases hs with
  | list he hi =>
    cases hf with
    | item hx h => exact List.mem_flatMap.mpr ⟨_, hx, names_itemFactors (hi _ hx) h⟩
  | amount h1 h2 h3 h4 => exact names_itemFactors (.amount h1 h2 h3 h4) hf
  | range ha hb => exact names_itemFactors (.range ha hb) hf
  | _ => cases hf

theorem factorsRead_length {rv : ReqVal} (h : ReqStepRoom rv) :
    rv.factorsRead.length ≤ Usize.max / 32 := by
  have e : rv.factorsRead.length = rv.pathsRead.length := by
    rw [← Machine.factorsRead_paths, List.length_map]
  rw [e]
  have item : ∀ x : ReqVal, x.pathsRead = itemPaths x → ReqStepRoom x →
      x.pathsRead.length ≤ Usize.max / 32 := by
    intro x hx hr
    rw [hx, Machine.itemPaths_length]
    have am : ∀ y, ReqVal.Sub y x → amountUnits y ≤ stepRoom := by
      intro y hy
      have := hr y hy
      cases y <;> simp_all [amountUnits]
    cases x with
    | range a b =>
      have h1 := am a (.single (by simp [ReqVal.parts]))
      have h2 := am b (.single (by simp [ReqVal.parts]))
      simp only [itemUnits]
      omega
    | _ =>
      have h1 := am _ .refl
      simp only [itemUnits]
      omega
  cases rv with
  | list items =>
    rw [gvr_paths_length]
    have := (h _ .refl).2
    omega
  | _ => exact item _ rfl h

/-- What `named` gives for a unit that a value names: its path, its measure and its name. -/
def NamedRep (heap : eval.heap.Heap) (e : Usize × Usize × Usize) (f : Key × Nat × Nat × Int) :
    Prop := PathRep heap e.1.val f.1 ∧ NatRep e.2.1 f.2.1 ∧ NatRep e.2.2 f.2.2.1

abbrev NamedUnit := Usize × Usize × Usize

/-- Each named unit is a separate occurrence, even for repeated amounts. -/
theorem named_factors_spec {M : Type} {slots : plan.typing.Slot M NamedUnit}
    {active : M → Prop} {denied : M → eval.storage.Stop → Prop} {bound : Nat}
    (write : QueryLists.KeyStore slots active denied bound) (room : bound ≤ Usize.max)
    (fs : alloc.vec.Vec eval.request.ReqFactor) (out : alloc.vec.Vec NamedUnit)
    (t : M) (live : active t) (hroom : out.val.length + fs.val.length ≤ bound) :
    eval.query.world.append_named slots (alloc.vec.Vec.deref fs) out t ⦃ z =>
      (z.1 = .Ok () ∧ active z.2.2 ∧
        z.2.1.val = out.val ++ fs.val.map fun rf => (rf.path,rf.measure,rf.unit)) ∨
      ∃ reason, z.1 = .Err reason ∧ denied z.2.2 reason ⦄ := by
  unfold eval.query.world.append_named eval.query.world.append_named_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec NamedUnit × M × Usize => fs.val.length - q.2.2.val)
    (inv := fun q => active q.2.1 ∧ q.2.2.val ≤ fs.val.length ∧
      q.1.val = out.val ++ (fs.val.take q.2.2.val).map fun rf => (rf.path,rf.measure,rf.unit))
  · rintro ⟨o,s,j⟩ ⟨valid,hj,he⟩
    dsimp only at valid hj he ⊢
    unfold eval.query.world.append_named_loop.body
    have length := Slice.len_val (alloc.vec.Vec.deref fs)
    simp only [Slice.length,deref_val] at length
    by_cases hlt : j < Slice.len (alloc.vec.Vec.deref fs)
    · have hlt' : j.val < fs.val.length := by scalar_tac
      have get : (alloc.vec.Vec.deref fs).val[j.val]? = some fs.val[j.val] := by
        rw [deref_val,List.getElem?_eq_getElem hlt']
      simp only [hlt, ↓reduceIte,Lemma.Link.typ_slice_index _ _ _ get,bind_ok]
      have hol : o.val.length = out.val.length + j.val := by rw [he]; simp; omega
      refine spec_bind (write.append room s o _ valid (by omega)) ?_
      rintro ⟨res,s1,o1⟩ (⟨rfl,ho1,valid1⟩ | ⟨reason,rfl,stop⟩)
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        obtain ⟨j1,hj1e,hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        rw [hj1e,bind_ok,spec_ok]
        refine ⟨⟨valid1,by dsimp only; omega,?_⟩,by dsimp only; omega⟩
        dsimp only
        rw [ho1,he,hj1',List.take_succ_eq_append_getElem hlt',List.map_append,List.append_assoc]
        rfl
      ·
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
        exact .inr ⟨reason,rfl,stop⟩
    · simp only [hlt, ↓reduceIte,spec_ok]
      have hje : fs.val.length ≤ j.val := by scalar_tac
      rw [he,List.take_of_length_le hje]
      exact .inl ⟨trivial,valid,rfl⟩
  · exact ⟨live,by simp,by simp⟩

theorem named_loop_spec {M : Type} {slots : plan.typing.Slot M NamedUnit}
    {active : M → Prop} {denied : M → eval.storage.Stop → Prop} {bound : Nat}
    (write : QueryLists.KeyStore slots active denied bound) (room : bound ≤ Usize.max)
    (rq : eval.request.Request) (am : alloc.vec.Vec Usize) (ys : List ReqVal)
    (ham : List.Forall₂ (Machine.AmRep rq.values.val heap) am.val ys)
    (hlen : (ys.flatMap Machine.amountFactors).length ≤ bound) (s : M) (live : active s) :
    eval.query.world.try_named_loop slots rq s am (alloc.vec.Vec.new NamedUnit) 0#usize ⦃ r =>
      (∃ out, r.1 = .Ok out ∧ active r.2 ∧
        List.Forall₂ (NamedRep heap) out.val (ys.flatMap Machine.amountFactors)) ∨
      ∃ reason, r.1 = .Err reason ∧ denied r.2 reason ⦄ := by
  have hal := ham.length_eq
  have hamax := alloc.vec.Vec.len_ineq am
  unfold eval.query.world.try_named_loop
  apply loop.spec_decr_nat
    (measure := fun q : M × alloc.vec.Vec NamedUnit × Usize => am.val.length - q.2.2.val)
    (inv := fun q => active q.1 ∧ q.2.2.val ≤ am.val.length ∧
      List.Forall₂ (NamedRep heap) q.2.1.val ((ys.take q.2.2.val).flatMap Machine.amountFactors))
  · rintro ⟨t, o, k⟩ ⟨valid, hk, hf⟩
    dsimp only at hk hf ⊢
    unfold eval.query.world.try_named_loop.body
    by_cases hlt : k < alloc.vec.Vec.len am
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < am.val.length := by simpa using hlt
      have hkey := List.getElem?_eq_getElem hlt'
      obtain ⟨y, hy, hay, n, fl, rfl⟩ := Lemma.Ir.forall₂_getElem? ham hkey
      rw [HeapSpec.vec_index_ok hkey, bind_ok]
      cases hay with
      | @amount _ r v _ _ hv h1 h2 h3 =>
      rw [HeapSpec.vec_index_ok hv, bind_ok]
      simp only
      have htake : (ys.take (k.val + 1)).flatMap Machine.amountFactors =
          (ys.take k.val).flatMap Machine.amountFactors ++ fl := by
        rw [List.take_add_one, hy, List.flatMap_append]
        simp [Machine.amountFactors]
      have hle : ((ys.take (k.val + 1)).flatMap Machine.amountFactors).length ≤ bound := by
        refine le_trans ?_ hlen
        conv_rhs => rw [← List.take_append_drop (k.val + 1) ys, List.flatMap_append,
          List.length_append]
        omega
      have hol := hf.length_eq
      have hvl := h3.length_eq
      rw [htake, List.length_append] at hle
      refine spec_bind (named_factors_spec write room v o t valid (by omega)) ?_
      rintro ⟨res,o1,s1⟩ (⟨rfl,valid1,ho1⟩ | ⟨reason,rfl,stop⟩)
      case inr =>
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
        exact .inr ⟨reason,rfl,stop⟩
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      obtain ⟨k1, hk1e, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      rw [hk1e, bind_ok, spec_ok]
      refine ⟨⟨valid1,by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [ho1, hk1', htake]
      refine List.rel_append hf ?_
      rw [List.forall₂_map_left_iff]
      exact h3.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : ys.length ≤ k.val := by
        have : am.val.length ≤ k.val := by simpa using hlt
        omega
      rw [List.take_of_length_le hke] at hf
      exact .inl ⟨o,rfl,valid,hf⟩
  · exact ⟨live,by simp,by simp [alloc.vec.Vec.new]⟩

/-- **`named`**: the units that reading the value reads, in order. -/
theorem named_spec (ctx : eval.context.Ctx) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep ctx.request.values.val heap rv.val RV) (hroom : ReqStepRoom RV) :
    eval.query.world.try_named (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) ctx rv ()
      ⦃ r => ∃ out, r = (.Ok out,()) ∧
      List.Forall₂ (NamedRep heap) out.val RV.factorsRead ⦄ := by
  have hlen := factorsRead_length hroom
  obtain ⟨am,ys,call,ham,hys⟩ := Machine.try_amounts_ok hRV hroom
  rw [← hys] at hlen ⊢
  unfold eval.query.world.try_named
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_mono (named_loop_spec (QueryLists.direct_store _) (by omega)
    ctx.request am ys ham hlen () trivial) ?_
  rintro ⟨res,⟨⟩⟩ (⟨out,rfl,-,rep⟩ | ⟨reason,-,bad⟩)
  · exact ⟨out,rfl,rep⟩
  · contradiction

/-! ## What reading a unit reads -/

/-- What reading the unit `f` reads. -/
def UnitRead (w : Late.World) (f : Key × Nat × Nat × Int) (ρ : Place) : Prop :=
  ∃ rs, Late.UnitReads w f rs ∧ ρ ∈ rs

/-- A unit that a value of a shape names: its path is a site, and the program has the node of its
size. -/
structure UnitOk (nodes : List ir.program.Node) (c : Ctx) (f : Key × Nat × Nat × Int) : Prop where
  site : ∃ d, Site c.prog c.evidence f.1 d
  size : ∃ i, ExprRep nodes i (.sizeOf f.2.1 f.2.2.1)

theorem unitOk_of_shape (hS : Setup c c.ann) (A : At nodes c (wide c) R E id.val π pi W heap ps) {d l : Nat}
    {T : Ty} {rv : ReqVal} (h : Shape c d l T rv) {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    UnitOk nodes c f := by
  obtain ⟨⟨dd, e, hs, he, -⟩, -⟩ := RKP.shape_names h hf
  refine ⟨⟨dd, (c.sitesRight _ _).mp hs⟩, ?_⟩
  obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨i, mU, uU, hi, hm, hu⟩ :=
    sizeNodes_of_program (c := c) (A.env (stage_wide hS)).agree.prog dd D f.2.1 f.2.2.1 e hD hsz
  exact ⟨i, A.known.core.nodesEq ▸ .sizeOf hi hm hu⟩

/-- **`World::size_read`**: the place of the size of a unit of an instance, in a set. -/
theorem size_read_spec (A : At nodes c (wide c) R E id.val π pi W heap ps) {i e : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) {m u : Nat} (he : ExprRep nodes e.val (.sizeOf m u))
    {own : eval.query.table.IdSet} {T : Place → Prop} (ho : PlacesOf ps own T) :
    Lemma.Link.WorldStorage.directSize W heap i e own ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun _ ps' =>
        Grew nodes heap r.2.2.1 1 ∧
        PlacesOf ps' r.2.2.2 fun σ => T σ ∨ σ = ⟨I.sizeFrame, .sizeOf m u⟩ ⦄ := by
  have hbig := usize_big
  unfold Lemma.Link.WorldStorage.directSize eval.query.world.World.try_size_read
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
    Link.WorldStorage.try_insert_eq,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
  refine spec_bind (table_room_spec _) ?_
  intro r hr
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, uncurry,spec_ok]
    subst hr
    rfl
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,Std.bind_assoc,uncurry]
  have hlen : heap.cells.val.length ≤ heapRoom := by simpa using hr
  refine spec_bind (kd_make_frame_spec heap i none I none A.known.wf (by omega) hI trivial) ?_
  rintro ⟨f, heap1⟩ ⟨hg1, hf⟩
  dsimp only at hg1 hf
  obtain ⟨M1, A1⟩ := A.grew hg1
  refine spec_bind (insert_id_spec A1 (q := { frame := f, expr := e })
    (ρ := ⟨I.sizeFrame, .sizeOf m u⟩) ⟨hf, he⟩ ho) ?_
  rintro ⟨r, W1, own1⟩ hr1
  simp only [spec_ok]
  refine (hr1.after M1).mono fun _ ps' h => ⟨hg1, h⟩

/-- **`World::unit_reads_of`**: the way of what reading a unit along a path reads. -/
theorem unit_reads_of_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hnl : ¬ LeafW (wide c) π)
    {f : Key × Nat × Nat × Int} (hok : UnitOk nodes c f) {p m u : Usize}
    (hf : NamedRep heap (p, m, u) f) :
    Link.WorldStorage.directUnit W heap p m u ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2 fun k ps' =>
        WayOf ps' r.2.1.ways k.val (UnitRead (wide c) f) ⦄ := by
  obtain ⟨⟨d, hsite⟩, hnode⟩ := hok
  obtain ⟨hp, hm, hu⟩ := hf
  dsimp only at hp hm hu
  have hPl := planned_of hS
  have hIn := hS.intake
  have hiff : ∀ ρ, (∃ rs, Late.UnitReads (wide c) f rs ∧ ρ ∈ rs) ↔ _ := fun ρ => by
    simp only [wide, Late.unitReads_whole]
    exact Walk.unitReads_iff (w := c.widening c.ann) hPl hIn (f := f) (ρ := ρ)
  unfold Link.WorldStorage.directUnit eval.query.world.World.try_unit_reads_of
  simp only [Link.WorldStorage.try_walk_eq,Link.WorldStorage.try_size_eq,
    Link.QueryTable.direct_new_ids,Link.QueryTable.direct_insert_id,Std.bind_assoc,
    uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (Pₘ := fun r => Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun k ps' =>
    WayOf ps' r.2.1.ways k.val (UnitRead (wide c) f)) ?_ ?_
  case refine_2 =>
    rintro ⟨r,t,g,⟨⟩⟩ post
    exact (spec_ok _).mpr post
  refine spec_bind (walk_spec hS hrep A hnl (rowsTyped_of_site hS hsite) hp) ?_
  rintro ⟨r, W1, heap1⟩ hr1
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    exact hr1.err
  | Ok k =>
  simp only [bind_ok]
  obtain ⟨ps1, n1, M1, K1, -, wk, hk, hwk⟩ := hr1
  dsimp only at M1 K1 hk hwk
  have A1 := A.next M1 K1
  have hN := K1.core.nodesEq
  refine spec_bind (TableSpec.size_of_expr_rep (A1.env (stage_wide hS)).agree.tables hm hu (by rw [hN]; exact hnode)) ?_
  intro e he
  rw [hN] at he
  refine spec_bind idSet_new_spec ?_
  intro s0 hs0
  refine spec_bind idSet_new_spec ?_
  intro s1 hs1
  rw [HeapSpec.vec_index_ok hk, bind_ok]
  refine spec_bind ((WaysOf.empty hs1).insert K1.core.waysRoom hwk.2) ?_
  rintro ⟨_, before⟩ hb
  dsimp only at hb
  rcases hwk.1 with ⟨hst, hno⟩ | ⟨⟨i, way⟩, I, rs, hst, hi, hI, hway⟩
  · rw [hst]
    simp only
    refine spec_bind (add_way_spec A1 (PlacesOf.empty hs0) hb) ?_
    rintro ⟨r, W2, ⟨⟩⟩ hr
    simp only [uncurry, spec_ok]
    refine (hr.after M1).mono fun _ ps' ⟨_, h⟩ => h.congr fun σ => ?_
    unfold UnitRead
    rw [hiff σ]
    constructor
    · rintro (h | h | h)
      · exact h.elim
      · exact h.elim
      · exact Or.inr h
    · rintro (⟨I, rs, h, -⟩ | h)
      · exact (hno I rs h).elim
      · exact Or.inr (Or.inr h)
  · rw [hst]
    dsimp only at hI hway ⊢
    refine spec_bind (size_read_spec A1 hI he (PlacesOf.empty hs0)) ?_
    rintro ⟨r, W2, heap2, own1⟩ hr
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err.after M1
    | Ok _ =>
    simp only [bind_ok]
    obtain ⟨ps2, n2, M2, K2, -, hown⟩ := hr
    dsimp only at M2 K2 hown
    have A2 := A1.next M2 K2
    have hb2 := hb.mono M2.step.places K1.core.ways K2.core.ways M2.step.ways
    refine spec_bind (hb2.insert K2.core.waysRoom (WayOf.move K1.core M2 hway)) ?_
    rintro ⟨_, before1⟩ hb1
    dsimp only at hb1
    refine spec_bind (add_way_spec A2 hown hb1) ?_
    rintro ⟨r, W3, ⟨⟩⟩ hr
    simp only [uncurry, spec_ok]
    refine (hr.after (M1.trans M2)).mono fun _ ps' ⟨_, h⟩ => h.congr fun σ => ?_
    unfold UnitRead
    rw [hiff σ]
    constructor
    · rintro ((h | h) | (h | h) | h)
      · exact h.elim
      · exact Or.inl ⟨I, rs, hi, Or.inr h⟩
      · exact h.elim
      · exact Or.inr h
      · exact Or.inl ⟨I, rs, hi, Or.inl h⟩
    · rintro (⟨I', rs', hi', h⟩ | h)
      · obtain ⟨e1, e2⟩ := Walk.ainst_unique hPl hIn hi _ _ hi'
        rw [e1, e2] at h
        rcases h with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr h))

/-! ## `unit_ways` -/

theorem unit_loop_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (hnl : ¬ LeafW (wide c) π) {fs : Slice (Usize × Usize × Usize)}
    {us : List (Key × Nat × Nat × Int)} (hok : ∀ f ∈ us, UnitOk nodes c f) :
    ∀ (n : Nat) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
      (ways : eval.query.table.IdSet) (k : Usize), us.length - k.val = n →
      k.val ≤ us.length → At nodes c (wide c) R E id.val π pi W heap ps →
      List.Forall₂ (NamedRep heap) fs.val us →
      WaysOf ps W.ways ways (fun ρ => ∃ f ∈ us.take k.val, UnitRead (wide c) f ρ) →
      eval.query.world.World.try_unit_ways_loop Lemma_irEvalQueryWorldRecordBuffer
        Lemma_irEvalTableIndexBuffer Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
        (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
        (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer W heap fs () ways k ⦃ r =>
        Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun s ps' =>
          WaysOf ps' r.2.1.ways s fun ρ => ∃ f ∈ us, UnitRead (wide c) f ρ ⦄ := by
  intro n
  induction n with
  | zero =>
    intro W heap ps ways k hn hk A hfs hw
    unfold eval.query.world.World.try_unit_ways_loop
    rw [loop.eq_def]
    refine spec_bind ?_ (fun _ h => h)
    dsimp only
    unfold eval.query.world.World.try_unit_ways_loop.body
    have hl := hfs.length_eq
    have hlt : k ≥ Slice.len fs := by simp; omega
    simp only [hlt, ↓reduceIte, spec_ok]
    rw [List.take_of_length_le (by omega)] at hw
    exact A.ok hw
  | succ n ih =>
    intro W heap ps ways k hn hk A hfs hw
    unfold eval.query.world.World.try_unit_ways_loop
    rw [loop.eq_def]
    refine spec_bind ?_ (fun _ h => h)
    dsimp only
    unfold eval.query.world.World.try_unit_ways_loop.body
    have hl := hfs.length_eq
    have hlt' : k.val < fs.val.length := by omega
    have hlt : ¬ k ≥ Slice.len fs := by simp; omega
    simp only [hlt, ↓reduceIte, Link.WorldStorage.try_unit_eq, direct_insert_id,
      Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
    refine spec_bind (world_room_spec A.known.core) ?_
    intro r hr
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      subst hr
      rfl
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨e, hkey⟩ : ∃ e, fs.val[k.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
    obtain ⟨f, hf, hnamed⟩ := Lemma.Ir.forall₂_getElem? hfs hkey
    rw [HeapSpec.slice_index_ok hkey, bind_ok]
    obtain ⟨p, m, u⟩ := e
    simp only [uncurry]
    refine spec_bind (unit_reads_of_spec hS hrep A hnl (hok f (List.mem_of_getElem? hf)) hnamed) ?_
    rintro ⟨r, W1, heap1⟩ hr1
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr1.err
    | Ok way =>
    simp only [bind_ok]
    obtain ⟨ps1, n1, M1, K1, hway⟩ := hr1
    dsimp only at M1 K1 hway
    have A1 := A.next M1 K1
    have hw1 := hw.mono M1.step.places A.known.core.ways K1.core.ways M1.step.ways
    refine spec_bind (hw1.insert K1.core.waysRoom hway) ?_
    rintro ⟨_, ways1⟩ hw2
    dsimp only at hw2
    have hfmax := fs.property
    obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
    have hk1' : k1.val = k.val + 1 := by simpa using hk1v
    rw [hk1, bind_ok, spec_ok]
    refine spec_mono (ih W1 heap1 ps1 ways1 k1 (by omega) (by omega) A1
      (hfs.imp fun _ _ h => ⟨Lemma.Link.HeapSpec.pathRep_mono M1.step.heap h.1, h.2⟩) (WaysOf.congr hw2 fun σ => ?_)) ?_
    · rw [hk1', List.take_add_one, hf]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨g, hg, h⟩ | h)
        · exact ⟨g, Or.inl hg, h⟩
        · exact ⟨f, Or.inr rfl, h⟩
      · rintro ⟨g, hg | rfl, h⟩
        · exact Or.inl ⟨g, hg, h⟩
        · exact Or.inr h
    · intro r hr
      exact hr.after M1

/-- **`World::unit_ways`**: the ways of what reading the units reads. -/
theorem unit_ways_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (hnl : ¬ LeafW (wide c) π) {fs : Slice (Usize × Usize × Usize)}
    {us : List (Key × Nat × Nat × Int)} (hok : ∀ f ∈ us, UnitOk nodes c f)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hfs : List.Forall₂ (NamedRep heap) fs.val us) :
    Link.WorldStorage.directUnitWays W heap fs ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2 fun s ps' =>
        WaysOf ps' r.2.1.ways s fun ρ => ∃ f ∈ us, UnitRead (wide c) f ρ ⦄ := by
  unfold Link.WorldStorage.directUnitWays eval.query.world.World.try_unit_ways
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind idSet_new_spec ?_
  intro s0 hs0
  refine spec_bind (unit_loop_spec hS hrep hnl hok _ W heap ps s0 0#usize rfl (by simp) A hfs
    (WaysOf.congr (WaysOf.empty hs0) fun σ => by simp)) ?_
  rintro ⟨r,t,g,⟨⟩⟩ h
  exact (spec_ok _).mpr h

end Lemma.Link.WorldEnsure
