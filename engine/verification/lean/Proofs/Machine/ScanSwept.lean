module
public import Proofs.Machine.ScanWith
public import Proofs.Machine.PlaceRoom

/-! `add_member_places` of an instance of a definition of the
program, and the loop of `swept_by_value` over the instances. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem try_member_places_spec {ctx : eval.context.Ctx} (hI : GvInternAt ctx.program.exprs.nodes.val) {P : Program}
    (hp : ProgramRep ctx.program P) (hn : WfExprs ctx.program.exprs.nodes.val)
    (heap : eval.heap.Heap) (found : eval.machine.PlaceSet) (inst : Usize)
    {J : Instance} {D : Definition} {ps0 : List Place}
    (hD : P.definitions[J.definition]? = some D)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val J)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap found ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap.cells.val.length + Bd + 1 < Usize.max)
    (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) →
      l.length ≤ ps0.length + Bd)
    {M : Type} {cells slots : Nat} (w : SweepWriter M cells slots) (state : M) (live : w.live state)
    (cellRoom : heap.cells.val.length + Bd ≤ cells) (placeRoom : ps0.length + Bd ≤ slots) :
    eval.machine.try_member_places w.frames w.table w.slot ctx heap found inst state ⦃ z => w.Returns z fun r =>
      ∃ ps', PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2 ps' ∧
        ps'.Nodup ∧ (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) ∧
        HeapExtends heap r.1 ∧ WfHeap ctx.program.exprs.nodes.val r.1 ∧
        CellsSmall r.1 ∧ r.1.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  unfold eval.machine.try_member_places
  step with gv_instance_definition hi as ⟨d, hd⟩
  step with scan_ctx_definition hp hd hD as ⟨o, rd, ho, hrd⟩
  subst ho
  simp only
  exact wmp_loop_spec hI hrd.1 hn heap found hw hcs hi hps hnd hBd hBp hcard w state live cellRoom placeRoom

/-- The places of the members of the instance that a cell of the heap is. -/
def InstPlaces (nodes : List ir.program.Node) (heap : eval.heap.Heap) (P : Program)
    (y : Usize) (π : Place) : Prop :=
  ∃ (J : Instance) (D : Definition), InstanceRep nodes heap y.val J ∧
    P.definitions[J.definition]? = some D ∧ π ∈ memberPlacesS J D.members

theorem instPlaces_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap} {P : Program}
    {y : Usize} {J : Instance} {D : Definition} (hy : InstanceRep nodes heap y.val J)
    (hD : P.definitions[J.definition]? = some D) {π : Place} :
    InstPlaces nodes heap P y π ↔ π ∈ memberPlacesS J D.members := by
  constructor
  · rintro ⟨J', D', hJ', hD', hm⟩
    have hJJ : J' = J := instanceFun hJ' J hy
    subst hJJ
    rw [hD] at hD'
    cases hD'
    exact hm
  · intro hm
    exact ⟨J, D, hy, hD, hm⟩

open Classical in
/-- Distinct items of two lists are no more than the two have. -/
theorem nodup_length_le_add {α : Type} {l a b : List α} (hl : l.Nodup)
    (h : ∀ x ∈ l, x ∈ a ∨ x ∈ b) : l.length ≤ a.length + b.length := by
  have hsub : l.toFinset ⊆ a.toFinset ∪ b.toFinset := by
    intro x hx
    simp only [List.mem_toFinset, Finset.mem_union] at hx ⊢
    exact h x hx
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup hl] at h1
  have h2 := List.toFinset_card_le a
  have h3 := List.toFinset_card_le b
  omega

/-- What the loop of `swept_by_value` ends with: distinct places among those it started with and
those of the members of the instances, in a heap that has a cell more for each new one at most. It
returns them all, or it stops when the heap or the places are more than an eighth of the indices. -/
def SweptPost (nodes : List ir.program.Node) (heap0 : eval.heap.Heap) (P : Program)
    (v : alloc.vec.Vec Usize) (ps0 : List Place)
    (r : core.result.Result (alloc.vec.Vec eval.outcome.Place) eval.storage.Stop ×
      eval.heap.Heap) : Prop :=
  HeapExtends heap0 r.2 ∧ WfHeap nodes r.2 ∧ CellsSmall r.2 ∧
    ∃ psk : List Place, psk.Nodup ∧
      (∀ π ∈ psk, π ∈ ps0 ∨ ∃ y ∈ v.val, InstPlaces nodes heap0 P y π) ∧
      r.2.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length ∧
      psk.length ≤ heapRoom + Usize.max / 2 ∧
      match r.1 with
      | .Ok out => List.Forall₂ (PlaceRep nodes r.2) out.val psk ∧
          ∀ π, (π ∈ ps0 ∨ ∃ y ∈ v.val, InstPlaces nodes heap0 P y π) → π ∈ psk
      | .Err s => s = .Index ∧
          (heapRoom < r.2.cells.val.length ∨ heapRoom < psk.length)

/-- A storage denial is distinct from failure of an explicit index check.
The latter keeps the partial semantic bound needed to justify the stop. -/
def SweepWriter.Expanded {M : Type} {cells slots : Nat} (w : SweepWriter M cells slots)
    (r : core.result.Result (alloc.vec.Vec eval.outcome.Place) eval.storage.Stop × eval.heap.Heap × M)
    (post : core.result.Result (alloc.vec.Vec eval.outcome.Place) eval.storage.Stop × eval.heap.Heap → Prop) : Prop :=
  (w.live r.2.2 ∧ post (r.1,r.2.1)) ∨ ∃ reason, r.1 = .Err reason ∧ w.failed reason

/-- At the merge, the old set and the scan's initial pending places each
occupy at most one heap allowance. Members of the last instance can add
at most half the index space before the next room check. -/
abbrev mergedPlaceRoom : Nat := heapRoom + (heapRoom + Usize.max / 2)

/-- At each expansion the live heap, prior distinct places and the
declarations in one definition each fit the work allowance. The original
index bounds still apply when the work exceeds the machine's capacity. -/
def sweepCells (work : Nat) := min (heapRoom + Usize.max / 2) (3 * work)
def sweepPlaces (work : Nat) := min mergedPlaceRoom (3 * work)

theorem swept_loop_spec {ctx : eval.context.Ctx} (hI : GvInternAt ctx.program.exprs.nodes.val) {P : Program}
    (hp : ProgramRep ctx.program P) (hn : WfExprs ctx.program.exprs.nodes.val)
    (hmem : ∀ D ∈ P.definitions, D.members.length + 2 ≤ Usize.max / 2)
    (heap0 : eval.heap.Heap) (v : alloc.vec.Vec Usize) (places : eval.machine.PlaceSet)
    {ps0 : List Place} (hw : WfHeap ctx.program.exprs.nodes.val heap0)
    (hcs : CellsSmall heap0)
    (hv : ∀ y ∈ v.val, ∃ (J : Instance) (D : Definition),
      InstanceRep ctx.program.exprs.nodes.val heap0 y.val J ∧
      P.definitions[J.definition]? = some D)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap0 places ps0)
    (hnd : ps0.Nodup) (hps0 : ps0.length ≤ heapRoom)
    {limit : Nat} (start : heap0.cells.val.length ≤ limit)
    (members : ∀ D ∈ P.definitions, D.members.length ≤ limit)
    (covered : ∀ l : List Place, l.Nodup → l.length ≤ heapRoom →
      (∀ π ∈ l, π ∈ ps0 ∨ ∃ y ∈ v.val, InstPlaces ctx.program.exprs.nodes.val heap0 P y π) →
      l.length ≤ limit)
    {M : Type} (w : SweepWriter M (sweepCells limit) (sweepPlaces limit))
    (state : M) (live : w.live state) :
    eval.machine.expand_members w.frames w.table w.slot ctx heap0 places (alloc.vec.Vec.deref v) state ⦃ r =>
      w.Expanded r (SweptPost ctx.program.exprs.nodes.val heap0 P v ps0) ⦄ := by
  unfold eval.machine.expand_members eval.machine.expand_members_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.machine.PlaceSet × M × Usize) =>
      v.val.length - q.2.2.2.val)
    (inv := fun q => w.live q.2.2.1 ∧ q.2.2.2.val ≤ v.val.length ∧ HeapExtends heap0 q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧
        psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ y ∈ v.val.take q.2.2.2.val,
          InstPlaces ctx.program.exprs.nodes.val heap0 P y π) ∧
        q.1.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length ∧
        psk.length ≤ heapRoom + Usize.max / 2)
  · rintro ⟨h1, pl1, host, k⟩ ⟨active,hk, hext1, hw1, hcs1, psk, hpsk, hndk, hmemk, hlenk, hbig⟩
    simp only at active hk hext1 hw1 hcs1 hpsk hndk hmemk hlenk hbig ⊢
    unfold eval.machine.expand_members_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ ∃ y ∈ v.val,
        InstPlaces ctx.program.exprs.nodes.val heap0 P y π := by
      intro π hπ
      rcases (hmemk π).mp hπ with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_of_mem_take hy, h⟩
    have hpl : pl1.places.length = psk.length := List.Forall₂.length_eq hpsk.1
    by_cases hlt : k.val < v.val.length
    · have hkl : k < Slice.len (alloc.vec.Vec.deref v) := by simpa using hlt
      simp only [not_le.mpr hkl, ite_false]
      obtain ⟨r1, hr1, hpost1⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len h1.cells))
      rw [hr1]
      cases r1 with
      | Err s1 =>
        have hpost : SweptPost ctx.program.exprs.nodes.val heap0 P v ps0 (.Err s1, h1) :=
          ⟨hext1, hw1, hcs1, psk, hndk, hsubk, hlenk, hbig, hpost1.1, Or.inl (by simpa using hpost1.2)⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact .inl ⟨active,hpost⟩
      | Ok u1 =>
        have hroom1 : h1.cells.val.length ≤ heapRoom := by simpa using hpost1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨r2, hr2, hpost2⟩ := spec_imp_exists
          (room_spec (alloc.vec.Vec.len pl1.places))
        rw [hr2]
        cases r2 with
        | Err s2 =>
          have hpost : SweptPost ctx.program.exprs.nodes.val heap0 P v ps0 (.Err s2, h1) :=
            ⟨hext1, hw1, hcs1, psk, hndk, hsubk, hlenk, hbig, hpost2.1,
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
          obtain ⟨y, hy⟩ : ∃ y, v.val[k.val]? = some y :=
            ⟨v.val[k.val], List.getElem?_eq_getElem hlt⟩
          have hymem : y ∈ v.val := List.mem_of_getElem? hy
          rw [HeapSpec.slice_index_ok (v := alloc.vec.Vec.deref v) (u := k) (x := y) (by rw [deref_val]; exact hy), bind_ok]
          obtain ⟨J, D, hyJ, hD⟩ := hv y hymem
          have hDm := hmem D (List.mem_of_getElem? hD)
          have memberBound := members D (List.mem_of_getElem? hD)
          have liveBound := covered psk hndk hroom2 hsubk
          have hyJ1 : InstanceRep ctx.program.exprs.nodes.val h1 y.val J :=
            Lemma.Link.HeapSpec.heapExtends_instance hext1 hyJ
          have hcard' : ∀ l : List Place, l.Nodup →
              (∀ π ∈ l, π ∈ psk ∨ π ∈ memberPlacesS J D.members) →
              l.length ≤ psk.length + D.members.length := by
            intro l hl hsub
            have := nodup_length_le_add hl hsub
            simpa [memberPlacesS] using this
          refine spec_bind (try_member_places_spec hI hp hn h1 pl1 y hD hw1 hcs1 hyJ1 hpsk hndk
            (Bd := D.members.length) (by omega) (by omega) hcard' w host active (by unfold sweepCells; omega) (by unfold sweepPlaces mergedPlaceRoom; omega)) ?_
          rintro ⟨result,h2,pl2,next⟩ post
          cases result
          case Err reason =>
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            exact .inr ⟨reason,rfl,post⟩
          obtain ⟨alive,ps',hps',hnd',hmem',hext12,hw2,hcs2,hlen2⟩ := post
          dsimp only at alive hps' hext12 hw2 hcs2 hlen2
          simp only [bind_ok,uncurry]
          step as ⟨k1, hk1⟩
          have htake : v.val.take k1.val = v.val.take k.val ++ [y] := by
            rw [hk1, List.take_add_one, hy]; simp
          have hps'len : ps'.length ≤ psk.length + D.members.length :=
            hcard' ps' hnd' (fun π hπ => (hmem' π).mp hπ)
          refine ⟨alive, by omega, HeapSpec.heapExtends_trans hext1 hext12, hw2, hcs2, ⟨ps', hps', hnd',
            fun π => ?_, by omega, by omega⟩, by omega⟩
          rw [hmem' π, hmemk π, htake]
          constructor
          · intro h
            rcases h with (h | ⟨y', hy', h⟩) | h
            · exact Or.inl h
            · exact Or.inr ⟨y', List.mem_append_left _ hy', h⟩
            · exact Or.inr ⟨y, List.mem_append_right _ (by simp), (instPlaces_iff hyJ hD).mpr h⟩
          · intro h
            rcases h with h | ⟨y', hy', h⟩
            · exact Or.inl (Or.inl h)
            · rcases List.mem_append.mp hy' with hy' | hy'
              · exact Or.inl (Or.inr ⟨y', hy', h⟩)
              · simp only [List.mem_singleton] at hy'
                subst hy'
                exact Or.inr ((instPlaces_iff hyJ hD).mp h)
    · have hkl : ¬ k < Slice.len (alloc.vec.Vec.deref v) := by simpa using hlt
      simp only [le_of_not_gt hkl, ite_true, spec_ok]
      have hkn : k.val = v.val.length := by omega
      refine .inl ⟨active,hext1, hw1, hcs1, psk, hndk, hsubk, hlenk, hbig, hpsk.1, fun π hπ => ?_⟩
      rw [hmemk π, hkn, List.take_length]
      exact hπ
  · refine ⟨live, by simp, HeapSpec.heapExtends_refl _, hw, hcs, ⟨ps0, hps, hnd, fun π => ?_, by simp,
      by omega⟩⟩
    simp

end Lemma.Machine
