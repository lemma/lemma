module
public import Proofs.Machine.SweepWriter
public import Proofs.Machine.ScanMembers

/-! `add_member_places` and the loop over the members. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem wmp_loop_spec {nodes : List ir.program.Node} (hI : GvInternAt nodes) {rd : ir.program.Definition}
    {D : Definition} (hdef : List.Forall₂ (MemberRep nodes) rd.members.val D.members)
    (hn : WfExprs nodes) {inst : Usize} {J : Instance} (heap : eval.heap.Heap)
    (places : eval.machine.PlaceSet) {ps0 : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hi : InstanceRep nodes heap inst.val J)
    (hps : PlaceSetRep nodes heap places ps0) (hnd : ps0.Nodup)
    {Bd : Nat} (hBd : heap.cells.val.length + Bd + 1 < Usize.max) (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) →
      l.length ≤ ps0.length + Bd)
    {M : Type} {cells slots : Nat} (w : SweepWriter M cells slots) (state : M) (live : w.live state)
    (cellRoom : heap.cells.val.length + Bd ≤ cells) (placeRoom : ps0.length + Bd ≤ slots) :
    eval.machine.try_member_places_loop w.frames w.table w.slot heap places inst state rd 0#usize ⦃ z => w.Returns z fun r =>
      ∃ ps', PlaceSetRep nodes r.1 r.2 ps' ∧ ps'.Nodup ∧
        (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) ∧
        HeapExtends heap r.1 ∧ WfHeap nodes r.1 ∧ CellsSmall r.1 ∧
        r.1.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  have hdl : rd.members.val.length = D.members.length := List.Forall₂.length_eq hdef
  unfold eval.machine.try_member_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.machine.PlaceSet × M × Usize) =>
      D.members.length - q.2.2.2.val)
    (inv := fun q => w.live q.2.2.1 ∧ q.2.2.2.val ≤ D.members.length ∧ HeapExtends heap q.1 ∧
      WfHeap nodes q.1 ∧ CellsSmall q.1 ∧
      InstanceRep nodes q.1 inst.val J ∧
      ∃ psk, PlaceSetRep nodes q.1 q.2.1 psk ∧ psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ memberPlacesS J (D.members.take q.2.2.2.val)) ∧
        q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length)
  · rintro ⟨h1, pl1, host, k⟩ ⟨active,hk, hext1, hw1, hcs1, hi1, psk, hpsk, hndk, hmem, hlenk⟩
    simp only at active hk hext1 hw1 hcs1 hi1 hpsk hndk hmem hlenk ⊢
    unfold eval.machine.try_member_places_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ π ∈ memberPlacesS J D.members := by
      intro π hπ
      rcases (hmem π).mp hπ with h | h
      · exact Or.inl h
      · exact Or.inr (by
          simp only [memberPlacesS, List.mem_map] at h ⊢
          obtain ⟨m, hm, rfl⟩ := h
          exact ⟨m, List.mem_of_mem_take hm, rfl⟩)
    have hpskle : psk.length ≤ ps0.length + Bd := hcard psk hndk hsubk
    by_cases hlt : k.val < D.members.length
    · have hkl : k < alloc.vec.Vec.len rd.members := by simpa [hdl] using hlt
      simp only [not_le.mpr hkl, ite_false]
      obtain ⟨d, hd⟩ : ∃ d, D.members[k.val]? = some d :=
        ⟨D.members[k.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨m, hm, hmd⟩ := scan_forall₂_get? hdef k.val d hd
      simp only [scan_vec_index_ok _ _ _ hm, bind_ok]
      have hroom1 : h1.cells.val.length + 2 ≤ Usize.max := by omega
      obtain ⟨f,h2,hmf,hext12,hlen12,hw2,hfr,hsm,hfound⟩ :=
        gv_make_frame hI hw1 hroom1 hi1 (o := some m.label) (ol := some d.label) hmd.1
      refine spec_bind (w.intern active hroom1 (by omega) hmf) ?_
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
      have hcs2 : CellsSmall h2 := hsm hcs1
      have hp2 : PlaceRep nodes h2 ⟨f,m.expr⟩ ⟨J.frame d.label,d.expr⟩ := ⟨hfr,hmd.2.2.2.1⟩
      have hpsk2 := placeSetRep_mono hext12 hpsk
      have hroomA : (⟨J.frame d.label, d.expr⟩ : Place) ∉ psk → psk.length + 2 ≤ Usize.max := by
        intro hout
        have := hcard (psk ++ [⟨J.frame d.label, d.expr⟩]) (scan_nodup_snoc hndk hout) (by
          intro π hπ
          rcases List.mem_append.mp hπ with hπ | hπ
          · exact hsubk π hπ
          · simp only [List.mem_singleton] at hπ
            subst hπ
            refine Or.inr (List.mem_map.mpr ⟨d, ?_, rfl⟩)
            exact List.mem_of_getElem? hd)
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
      have htake : memberPlacesS J (D.members.take k1.val) =
          memberPlacesS J (D.members.take k.val) ++ [⟨J.frame d.label, d.expr⟩] := by
        rw [hk1, List.take_add_one, hd]
        simp [memberPlacesS]
      have hext2 : HeapExtends heap h2 := HeapSpec.heapExtends_trans hext1 hext12
      have hi2 : InstanceRep nodes h2 inst.val J := Lemma.Link.HeapSpec.heapExtends_instance hext12 hi1
      rcases hpl2 with ⟨hv, hin⟩ | ⟨-, hout, hps2⟩
      · -- the place is there: the frame is there, so the heap is unchanged
        obtain ⟨q, hq, hqrep⟩ := Lemma.Ir.FFold.forall₂_right_mem hpsk.1 hin
        have hframe : FrameRep nodes h1 q.frame.val (J.frame d.label) := hqrep.1
        obtain ⟨jf, hjf⟩ := scan_frame_cell_found hw1 hi1 hmd.1 hframe
        have hheap : h2 = h1 := hfound ⟨jf,hjf⟩
        subst hheap
        refine ⟨alive, by omega, hext2, hw2, hcs2, hi2, ⟨psk, by rw [hv]; exact hpsk, hndk,
          fun π => ?_, hlenk⟩, by omega⟩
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
      · refine ⟨alive, by omega, hext2, hw2, hcs2, hi2, ⟨psk ++ [⟨J.frame d.label, d.expr⟩], ?_, ?_,
          fun π => ?_, ?_⟩, by omega⟩
        · exact hps2
        · exact scan_nodup_snoc hndk hout
        · rw [List.mem_append, hmem π, htake]
          simp only [List.mem_singleton, List.mem_append]
          tauto
        · simp only [List.length_append, List.length_singleton]
          omega
    · have hkl : ¬ k < alloc.vec.Vec.len rd.members := by simpa [hdl] using hlt
      simp only [le_of_not_gt hkl, ite_true, spec_ok, SweepWriter.Returns]
      have hkn : k.val = D.members.length := by omega
      refine ⟨active, psk, hpsk, hndk, fun π => ?_, hext1, hw1, hcs1, hlenk⟩
      rw [hmem π, hkn, List.take_length]
  · refine ⟨live, by simp, HeapSpec.heapExtends_refl _, hw, hcs, hi, ⟨ps0, hps, hnd, fun π => ?_, by simp⟩⟩
    simp [memberPlacesS]

end Lemma.Machine
