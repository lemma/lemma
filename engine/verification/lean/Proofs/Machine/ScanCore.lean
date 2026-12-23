module
public import Proofs.Machine.ScanSwept
public import Proofs.Machine.ScanValue

/-! `swept_by_value` gives the places of `FoundBy`, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

open Classical in
/-- Distinct places that the answer of reference has are no more than it has entries. -/
theorem nodup_places_length_le {E : List Entry} {l : List Place} (hnd : l.Nodup)
    (hsub : ∀ π ∈ l, ∃ e ∈ E, e.place = π) : l.length ≤ E.length := by
  have hsub' : l.toFinset ⊆ (E.map (·.place)).toFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx ⊢
    exact hsub x hx
  have h1 := Finset.card_le_card hsub'
  have h2 : (E.map (·.place)).toFinset.card ≤ (E.map (·.place)).length :=
    List.toFinset_card_le _
  rw [List.toFinset_card_of_nodup hnd] at h1
  simpa using h1.trans h2

/-- An instance inside the value is an instance that a reached cell holds. -/
theorem inside_inst_found {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {w : Value} (hx : ValueRep nodes heap x.val w) {J : Instance} (h : Inside w (.inst J)) :
    ∃ y j, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y ∧ InstanceRep nodes heap j.val J := by
  rcases inside_reach hx h with ⟨y, hy, hv⟩ | ⟨J', hJ', y, j, hy, hj, hJ⟩
  · cases hv with
    | inst hc hj =>
      rename_i j
      exact ⟨y, j, hy, by simp [heldInstsOf, hc, partsOf], hj⟩
  · cases hJ'
    exact ⟨y, j, hy, hj, hJ⟩

/-- What `swept_by_value` ends with: distinct places that the value gives (`FoundBy`), in a heap
that has a cell more for each at most. It returns them all, or it stops when the heap or the places
are more than an eighth of the indices. -/
def SweptValPost (x : Usize) (nodes : List ir.program.Node) (c : Ctx) (heap : eval.heap.Heap) (w : Value)
    (r : core.result.Result (alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec Usize) eval.storage.Stop ×
      eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧ CellsSmall r.2 ∧
    ∃ psk : List Place, psk.Nodup ∧ (∀ π ∈ psk, FoundBy c w π) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + psk.length ∧
      psk.length ≤ heapRoom + Usize.max / 2 ∧
      match r.1 with
      | .Ok out => List.Forall₂ (PlaceRep nodes r.2) out.1.val psk ∧
          (∀ π, FoundBy c w π → π ∈ psk) ∧ heap.cells.val.length ≤ heapRoom ∧
          ∀ j, j ∈ out.2.val ↔ ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y
      | .Err s => s = .Index ∧
          (heapRoom < r.2.cells.val.length ∨ heapRoom < psk.length)

structure SweepReader (M : Type) (limit : Nat) extends
    SweepWriter M (sweepCells limit) (sweepPlaces limit) where
  search : eval.context.SearchBuffer M
  read : ∀ {state} {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize} {w : Value},
    live state → WfExprs nodes → WfHeap nodes heap → heap.cells.val.length ≤ heapRoom →
    heap.cells.val.length ≤ limit → ValueRep nodes heap x.val w →
    eval.machine.try_scan_value table slot search heap x state ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok scan => live r.2 ∧ ScanResult nodes heap x w scan ⦄

def directReaderFor (limit : Nat) : SweepReader Unit limit where
  toSweepWriter := directSweep _ _
  search := (directScan 0).search
  read := by
    intro state nodes heap x w active hn hw room within hx
    exact try_scan_value_spec heap (directScan _) state active hn hw (by have h : 2 ^ 32 - 1 ≤ Usize.max := (by scalar_tac); omega) hx

abbrev directReader := directReaderFor Usize.max

theorem swept_by_value_using {M : Type} {limit : Nat} (writer : SweepReader M limit) (state : M) (live : writer.live state) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {x : Usize} {w : Value}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hmem : ∀ D ∈ c.prog.definitions, D.members.length + 2 ≤ Usize.max / 2)
    (start : heap.cells.val.length ≤ limit)
    (members : ∀ D ∈ c.prog.definitions, D.members.length ≤ limit)
    (covered : ∀ l : List Place, l.Nodup → l.length ≤ heapRoom →
      (∀ π ∈ l, FoundBy c w π) → l.length ≤ limit)
    (hx : ValueRep ctx.program.exprs.nodes.val heap x.val w)
    (hdef : ∀ j, Inside w (.inst j) → ∃ D, c.prog.definitions[j.definition]? = some D) :
    eval.machine.swept_by_value writer.frames writer.table writer.slot writer.search ctx heap x state ⦃ r =>
      (writer.live r.2.2 ∧ SweptValPost x ctx.program.exprs.nodes.val c heap w (r.1,r.2.1)) ∨
      ∃ reason, r.1 = .Err reason ∧ writer.failed reason ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := hwf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := hwf.2.2.1
  have hword : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold eval.machine.swept_by_value
  obtain ⟨r0, hr0, hpost0⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len heap.cells))
  dsimp only
  rw [hr0]
  cases r0 with
  | Err s0 =>
    have hpost : SweptValPost x ctx.program.exprs.nodes.val c heap w (.Err s0, heap) :=
      ⟨HeapSpec.heapExtends_refl _, hw, hcs, [], List.nodup_nil, by simp, by simp, by simp,
        hpost0.1,
        Or.inl (by simpa using hpost0.2)⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact .inl ⟨live,hpost⟩
  | Ok u0 =>
  have hroom0 : heap.cells.val.length ≤ heapRoom := by
    have h : (alloc.vec.Vec.len heap.cells).val ≤ heapRoom := hpost0
    rw [alloc.vec.Vec.len_val] at h
    exact h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (writer.read live hn hw hroom0 start hx) ?_
  rintro ⟨result,mid⟩ post
  cases result with
  | Err reason =>
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact .inr post
  | Ok scan =>
  obtain ⟨active,⟨ps0,hps0,hnd0,hmem0⟩,hndI,himemI⟩ := post
  simp only [uncurry,bind_ok]
  -- every instance of the scan is an instance inside the value, of a defined definition
  have hinst : ∀ y ∈ scan.instances.val, ∃ (J : Instance) (D : Definition),
      InstanceRep ctx.program.exprs.nodes.val heap y.val J ∧
      c.prog.definitions[J.definition]? = some D ∧ Inside w (.inst J) := by
    intro y hy
    obtain ⟨y', hr, hj⟩ := (himemI y).mp hy
    obtain ⟨w', hv, hin⟩ := reach_inside hx hr
    obtain ⟨J, hJ, -⟩ := insts_rep hv hj
    have hins : Inside w (.inst J) := reach_inst_inside hx hr hj hJ
    obtain ⟨D, hD⟩ := hdef J hins
    exact ⟨J, D, hJ, hD, hins⟩
  have hfound' : ∀ π, (π ∈ ps0 ∨ ∃ y ∈ scan.instances.val,
      InstPlaces ctx.program.exprs.nodes.val heap c.prog y π) → FoundBy c w π := by
    intro π hπ
    rcases hπ with h | ⟨y, hy, J, D, hJ, hD, hm⟩
    · exact Or.inl ((hmem0 π).mp h)
    · obtain ⟨J', D', hJ', hD', hins⟩ := hinst y hy
      have hJJ : J' = J := instanceFun hJ' J hJ
      subst hJJ
      obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp hm
      exact Or.inr ⟨J', D, m, hins, hD, hmm, rfl⟩
  have hps0len : ps0.length ≤ heapRoom := by
    cases hps0e : ps0 with
    | nil => simp
    | cons π0 rest =>
      obtain ⟨ts, -, -, -, hwl, -⟩ := (hmem0 π0).mp (by rw [hps0e]; simp)
      have hsmall : ts.length ≤ stepRoom :=
        asList_len_of_small hcs hx (by rw [hwl]; rfl)
      have hinj : (ps0.map fun π : Place => Thunk.pending π.expr π.frame).Nodup := by
        refine List.Nodup.map (fun a b hab => ?_) hnd0
        cases a; cases b
        simp only [Thunk.pending.injEq] at hab
        simp [hab.1, hab.2]
      have hsub : ∀ t ∈ ps0.map fun π : Place => Thunk.pending π.expr π.frame, t ∈ ts := by
        intro t ht
        obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp ht
        obtain ⟨ts', t', e, Φ, hwl', ht', hte, hπe⟩ := (hmem0 π).mp hπ
        rw [hwl] at hwl'
        cases hwl'
        rw [hπe, ← hte]
        exact ht'
      have := (List.Nodup.subperm hinj hsub).length_le
      rw [List.length_map] at this
      rw [← hps0e]
      omega
  have hloop := swept_loop_spec (gvInternAt_of hn) hrep.1 hn hmem heap scan.instances scan.places
    hw hcs
    (fun y hy => by
      obtain ⟨J, D, hJ, hD, -⟩ := hinst y hy
      exact ⟨J, D, hJ, hD⟩)
    hps0 hnd0 hps0len start members
    (fun l nd small subset => covered l nd small (fun π h => hfound' π (subset π h)))
    writer.toSweepWriter mid active
  refine spec_bind hloop ?_
  rintro ⟨res,heap1,last⟩ (⟨alive,hext,hw',hcs',psk,hndk,hsubk,hlenk,hbig,hres⟩ | ⟨reason,eq,denial⟩)
  case inr =>
    dsimp only at eq
    subst res
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact .inr denial
  dsimp only at hext hw' hcs' hlenk hres
  have count : heap1.cells.val.length ≤ heap.cells.val.length + psk.length := by omega
  have found : ∀ π ∈ psk, FoundBy c w π := fun π hπ => hfound' π (hsubk π hπ)
  cases res with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact .inl ⟨alive,hext,hw',hcs',psk,hndk,found,count,hbig,hres⟩
  | Ok out =>
    simp only [uncurry,bind_ok,spec_ok]
    refine .inl ⟨alive,hext,hw',hcs',psk,hndk,found,count,hbig,hres.1,fun π h => hres.2 π ?_,hroom0,himemI⟩
    rcases h with ⟨ts, t, e, Φ, hl, ht, hp, hπ⟩ | ⟨J, D, m, hin, hD, hm, hπ⟩
    · exact Or.inl ((hmem0 π).mpr ⟨ts, t, e, Φ, hl, ht, hp, hπ⟩)
    · obtain ⟨y, j, hr, hj, hJ⟩ := inside_inst_found hx hin
      refine Or.inr ⟨j, (himemI j).mpr ⟨y, hr, hj⟩, J, D, hJ, hD, ?_⟩
      rw [hπ]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩

theorem swept_by_value_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {x : Usize} {w : Value}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hmem : ∀ D ∈ c.prog.definitions, D.members.length + 2 ≤ Usize.max / 2)
    (hx : ValueRep ctx.program.exprs.nodes.val heap x.val w)
    (hdef : ∀ j, Inside w (.inst j) → ∃ D, c.prog.definitions[j.definition]? = some D) :
    eval.machine.swept_by_value directReader.frames directReader.table directReader.slot directReader.search ctx heap x () ⦃ r =>
      SweptValPost x ctx.program.exprs.nodes.val c heap w (r.1,r.2.1) ⦄ := by
  refine spec_mono (swept_by_value_using directReader () trivial hwf hrep hcs hmem
    heap.cells.property (fun D hD => by have := hmem D hD; omega)
    (fun l _ small _ => by omega) hx hdef) ?_
  rintro r (⟨_,post⟩ | ⟨_,_,absurd⟩)
  · exact post
  · exact False.elim absurd

end Lemma.Machine
