module
public import Proofs.Machine.ScanIds

/-! Package M3 (the sweep scan): `absorb`, what a value is made of added to the walk. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- A list of distinct ids below `N` has at most `N` of them. -/
theorem scan_nodup_length_le (l : List Usize) (N : Nat) (hnd : l.Nodup) (hlt : ∀ y ∈ l, y.val < N) :
    l.length ≤ N := by
  have h1 : (l.map (·.val)).Nodup := by
    refine List.Nodup.map ?_ hnd
    intro a b hab
    exact UScalar.eq_of_val_eq hab
  have h2 : (l.map (·.val)).toFinset ⊆ Finset.range N := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hlt y hy
  have h3 := Finset.card_le_card h2
  rw [List.toFinset_card_of_nodup h1] at h3
  simpa using h3

theorem scan_nodup_snoc {α : Type} {l : List α} {y : α} (hnd : l.Nodup) (hy : y ∉ l) :
    (l ++ [y]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hnd, List.nodup_singleton _, ?_⟩
  intro z hz z' hz' h
  simp only [List.mem_singleton] at hz'
  subst hz'
  subst h
  exact hy hz

theorem scan_idsOf_length (s : eval.stacks.IdStack) (B : Nat) (h : IdStackOk s B) :
    (idsOf s).length = s.top.val := by
  simp only [idsOf, List.length_take]
  have := h.1
  omega

theorem absorb_loop0_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) (parts : eval.machine.Parts)
    {pl : List Place} (hpl : List.Forall₂ (PlaceRep nodes cells) parts.places.val pl)
    (places : alloc.vec.Vec eval.outcome.Place) {ps : List Place}
    (hps : List.Forall₂ (PlaceRep nodes cells) places.val ps) (hnd : ps.Nodup)
    (hlen : places.val.length + parts.places.val.length ≤ Usize.max) :
    eval.machine.absorb_loop0 parts places 0#usize ⦃ r =>
      r.1 = parts.values ∧ r.2.1 = parts.instances ∧
      ∃ ps', List.Forall₂ (PlaceRep nodes cells) r.2.2.val ps' ∧ ps'.Nodup ∧
        (∀ π, π ∈ ps' ↔ π ∈ ps ∨ π ∈ pl) ∧
        (parts.places.val = [] → r.2.2.val = places.val) ⦄ := by
  have hpll : parts.places.val.length = pl.length := List.Forall₂.length_eq hpl
  unfold eval.machine.absorb_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) =>
      parts.places.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.places.val.length ∧
      q.1.val.length ≤ places.val.length + q.2.val ∧
      (parts.places.val = [] → q.1.val = places.val) ∧
      ∃ psk, List.Forall₂ (PlaceRep nodes cells) q.1.val psk ∧ psk.Nodup ∧
        ∀ π, π ∈ psk ↔ π ∈ ps ∨ π ∈ pl.take q.2.val)
  · rintro ⟨a, j⟩ ⟨hj, hal, hnil, psk, hpsk, hndk, hmem⟩
    simp only at hj hal hnil hpsk hndk hmem ⊢
    unfold eval.machine.absorb_loop0.body
    by_cases hlt : j.val < parts.places.val.length
    · have hjl : j < alloc.vec.Vec.len parts.places := by simpa using hlt
      simp only [hjl, ite_true]
      have hp : parts.places.val[j.val]? = some parts.places.val[j.val] :=
        List.getElem?_eq_getElem hlt
      generalize hpdef : parts.places.val[j.val] = p at hp
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Place)
          parts.places j = ok p := scan_vec_index_ok _ _ _ hp
      simp only [hidx, bind_ok]
      have hjpl : j.val < pl.length := by omega
      have hrel : PlaceRep nodes cells p pl[j.val] := by
        have := (List.forall₂_iff_get.mp hpl).2 j.val hlt hjpl
        rw [← hpdef]; exact this
      have hadd := add_place_spec hn hw hpsk hrel (by omega)
      step with hadd as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      have htake : pl.take j1.val = pl.take j.val ++ [pl[j.val]] := by
        rw [hj1, List.take_add_one, List.getElem?_eq_getElem hjpl]; simp
      rcases ha1 with ⟨hv, hin⟩ | ⟨hv, hout⟩
      · refine ⟨by omega, by rw [hv]; omega, fun h => absurd hlt (by simp [h]), ⟨psk, by rw [hv]; exact hpsk, hndk, fun π => ?_⟩, by omega⟩
        rw [hmem π, htake]
        constructor
        · intro h; rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h)
        · intro h; rcases h with h | h
          · exact Or.inl h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inr h
            · simp only [List.mem_singleton] at h
              subst h; exact (hmem _).mp hin |>.elim (fun h => Or.inl h) (fun h => Or.inr h)
      · refine ⟨by omega, by simp [hv]; omega, fun h => absurd hlt (by simp [h]), ⟨psk ++ [pl[j.val]], ?_, ?_, fun π => ?_⟩, by omega⟩
        · rw [hv]; exact List.rel_append hpsk (List.Forall₂.cons hrel List.Forall₂.nil)
        · exact scan_nodup_snoc hndk hout
        · rw [List.mem_append, hmem π, htake]
          simp only [List.mem_singleton, List.mem_append]
          tauto
    · have hjl : ¬ j < alloc.vec.Vec.len parts.places := by simpa using hlt
      simp only [hjl, ite_false, spec_ok]
      have hjn : j.val = parts.places.val.length := by omega
      refine ⟨trivial, trivial, psk, hpsk, hndk, fun π => ?_, hnil⟩
      rw [hmem π, hjn, hpll, List.take_length]
  · refine ⟨by simp, by simp, fun _ => rfl, ps, hps, hnd, fun π => ?_⟩
    simp

theorem absorb_loop1_spec (N : Nat) (hN : N < Usize.max) (v : alloc.vec.Vec Usize)
    (hv : ∀ y ∈ v.val, y.val < N) (seen : alloc.vec.Vec Usize) (work : eval.stacks.IdStack)
    (hS : seen.val.Nodup) (hSlt : ∀ y ∈ seen.val, y.val < N) (hok : IdStackOk work N)
    (hW : (idsOf work).length ≤ seen.val.length) :
    eval.machine.absorb_loop1 v seen work 0#usize ⦃ r =>
      ∃ new, r.1.val = seen.val ++ new ∧ r.1.val.Nodup ∧
        (∀ y ∈ new, y ∈ v.val ∧ y ∉ seen.val) ∧ (∀ y ∈ v.val, y ∈ r.1.val) ∧
        IdStackOk r.2 N ∧ idsOf r.2 = idsOf work ++ new ⦄ := by
  unfold eval.machine.absorb_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × eval.stacks.IdStack × Usize) =>
      v.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ v.val.length ∧
      ∃ new, q.1.val = seen.val ++ new ∧ q.1.val.Nodup ∧ (∀ y ∈ q.1.val, y.val < N) ∧
        (∀ y ∈ new, y ∈ v.val.take q.2.2.val ∧ y ∉ seen.val) ∧
        (∀ y ∈ v.val.take q.2.2.val, y ∈ q.1.val) ∧
        IdStackOk q.2.1 N ∧ idsOf q.2.1 = idsOf work ++ new)
  · rintro ⟨a, w, j⟩ ⟨hj, new, hanew, hnd, hlt, hnew, hall, hokw, hw⟩
    simp only at hj hanew hnd hlt hnew hall hokw hw ⊢
    unfold eval.machine.absorb_loop1.body
    by_cases hjv : j.val < v.val.length
    · have hjl : j < alloc.vec.Vec.len v := by simpa using hjv
      simp only [hjl, ite_true]
      have hp : v.val[j.val]? = some v.val[j.val] := List.getElem?_eq_getElem hjv
      generalize hydef : v.val[j.val] = y at hp
      have hyN : y.val < N := hv y (by rw [← hydef]; exact List.getElem_mem hjv)
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v j = ok y :=
        scan_vec_index_ok _ _ _ hp
      simp only [hidx, bind_ok]
      have hh := has_id_spec (alloc.vec.Vec.deref a) y
      step with hh as ⟨b, hb⟩
      rw [scan_deref_val] at hb
      have htake : v.val.take (j.val + 1) = v.val.take j.val ++ [y] := by
        rw [List.take_add_one, hp]; simp
      by_cases hbt : b = true
      · simp only [hbt, ite_true, bind_ok]
        step as ⟨j1, hj1⟩
        have hya : y ∈ a.val := hb.mp hbt
        refine ⟨by omega, ⟨new, hanew, hnd, hlt, ?_, ?_, hokw, hw⟩, by omega⟩
        · intro z hz
          rw [hj1, htake]
          exact ⟨List.mem_append_left _ (hnew z hz).1, (hnew z hz).2⟩
        · intro z hz
          rw [hj1, htake] at hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hall z hz
          · simp only [List.mem_singleton] at hz; subst hz; exact hya
      · have hbf : b = false := by simpa using hbt
        subst hbf
        simp only [Bool.false_eq_true, ite_false]
        have hya : y ∉ a.val := fun hm => by simpa using hb.mpr hm
        have hnd' : (a.val ++ [y]).Nodup := scan_nodup_snoc hnd hya
        have hlt' : ∀ z ∈ a.val ++ [y], z.val < N := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hlt z hz
          · simp only [List.mem_singleton] at hz; subst hz; exact hyN
        have hlen := scan_nodup_length_le _ N hnd' hlt'
        simp only [List.length_append, List.length_singleton] at hlen
        step with alloc.vec.Vec.push_spec a y (by omega) as ⟨a1, ha1⟩
        have hwl := scan_idsOf_length w N hokw
        have hal : a.val.length = seen.val.length + new.length := by rw [hanew]; simp
        have hlt2 : w.top.val < N := by
          rw [hw] at hwl
          simp only [List.length_append] at hwl
          omega
        step with idstack_push w N y hokw hlt2 hN as ⟨w1, hw1, hw2, hw3⟩
        step as ⟨j1, hj1⟩
        have hyseen : y ∉ seen.val := fun hm => hya (by rw [hanew]; exact List.mem_append_left _ hm)
        refine ⟨by omega, ⟨new ++ [y], by rw [ha1, hanew]; simp, by rw [ha1]; exact hnd',
          by rw [ha1]; exact hlt', ?_, ?_, hw1, by rw [hw3, hw]; simp⟩, by omega⟩
        · intro z hz
          rw [hj1, htake]
          rcases List.mem_append.mp hz with hz | hz
          · exact ⟨List.mem_append_left _ (hnew z hz).1, (hnew z hz).2⟩
          · simp only [List.mem_singleton] at hz; subst hz
            exact ⟨List.mem_append_right _ (by simp), hyseen⟩
        · intro z hz
          rw [hj1, htake] at hz
          rw [ha1]
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ (hall z hz)
          · simp only [List.mem_singleton] at hz; subst hz; simp
    · have hjl : ¬ j < alloc.vec.Vec.len v := by simpa using hjv
      simp only [hjl, ite_false, spec_ok]
      have hjn : j.val = v.val.length := by omega
      refine ⟨new, hanew, hnd, ?_, ?_, hokw, hw⟩
      · intro y hy
        have := (hnew y hy).1
        rw [hjn, List.take_length] at this
        exact ⟨this, (hnew y hy).2⟩
      · intro y hy
        apply hall
        rw [hjn, List.take_length]
        exact hy
  · refine ⟨by simp, [], by simp, hS, hSlt, by simp, by simp, hok, by simp⟩

theorem absorb_loop2_spec (N : Nat) (hN : N < Usize.max) (v : alloc.vec.Vec Usize)
    (hv : ∀ y ∈ v.val, y.val < N) (instances : alloc.vec.Vec Usize)
    (hI : instances.val.Nodup) (hIlt : ∀ y ∈ instances.val, y.val < N) :
    eval.machine.absorb_loop2 v instances 0#usize ⦃ r =>
      r.val.Nodup ∧ ∀ y, y ∈ r.val ↔ y ∈ instances.val ∨ y ∈ v.val ⦄ := by
  unfold eval.machine.absorb_loop2
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => v.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ v.val.length ∧ q.1.val.Nodup ∧ (∀ y ∈ q.1.val, y.val < N) ∧
      ∀ y, y ∈ q.1.val ↔ y ∈ instances.val ∨ y ∈ v.val.take q.2.val)
  · rintro ⟨a, j⟩ ⟨hj, hnd, hlt, hmem⟩
    simp only at hj hnd hlt hmem ⊢
    unfold eval.machine.absorb_loop2.body
    by_cases hjv : j.val < v.val.length
    · have hjl : j < alloc.vec.Vec.len v := by simpa using hjv
      simp only [hjl, ite_true]
      have hp : v.val[j.val]? = some v.val[j.val] := List.getElem?_eq_getElem hjv
      generalize hydef : v.val[j.val] = y at hp
      have hyN : y.val < N := hv y (by rw [← hydef]; exact List.getElem_mem hjv)
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v j = ok y :=
        scan_vec_index_ok _ _ _ hp
      simp only [hidx, bind_ok]
      have hlen := scan_nodup_length_le _ N hnd hlt
      have hadd := add_id_spec a y (by omega)
      step with hadd as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      have htake : v.val.take j1.val = v.val.take j.val ++ [y] := by
        rw [hj1, List.take_add_one, hp]; simp
      rcases ha1 with ⟨hv1, hin⟩ | ⟨hv1, hout⟩
      · refine ⟨by omega, by rw [hv1]; exact hnd, by rw [hv1]; exact hlt, fun z => ?_, by omega⟩
        rw [hv1, hmem z, htake]
        constructor
        · intro h; rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h)
        · intro h; rcases h with h | h
          · exact Or.inl h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inr h
            · simp only [List.mem_singleton] at h
              subst h; exact (hmem _).mp hin
      · refine ⟨by omega, by rw [hv1]; exact scan_nodup_snoc hnd hout, ?_, fun z => ?_, by omega⟩
        · intro z hz
          rw [hv1] at hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hlt z hz
          · simp only [List.mem_singleton] at hz; subst hz; exact hyN
        · rw [hv1, List.mem_append, hmem z, htake]
          simp only [List.mem_singleton, List.mem_append]
          tauto
    · have hjl : ¬ j < alloc.vec.Vec.len v := by simpa using hjv
      simp only [hjl, ite_false, spec_ok]
      have hjn : j.val = v.val.length := by omega
      refine ⟨hnd, fun z => ?_⟩
      rw [hmem z, hjn, List.take_length]
  · exact ⟨by simp, hI, hIlt, fun z => by simp⟩

theorem absorb_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) (N : Nat) (hN : N < Usize.max)
    (scan : eval.machine.Scan) (parts : eval.machine.Parts)
    {ps pl : List Place} (hP : List.Forall₂ (PlaceRep nodes cells) scan.places.val ps)
    (hpnd : ps.Nodup) (hpl : List.Forall₂ (PlaceRep nodes cells) parts.places.val pl)
    (hPlen : scan.places.val.length + parts.places.val.length ≤ Usize.max)
    (hI : scan.instances.val.Nodup) (hIlt : ∀ y ∈ scan.instances.val, y.val < N)
    (hpI : ∀ y ∈ parts.instances.val, y.val < N)
    (hS : scan.seen.val.Nodup) (hSlt : ∀ y ∈ scan.seen.val, y.val < N)
    (hpv : ∀ y ∈ parts.values.val, y.val < N)
    (hok : IdStackOk scan.work N) (hW : (idsOf scan.work).length ≤ scan.seen.val.length) :
    eval.machine.absorb scan parts ⦃ r =>
      (∃ ps', List.Forall₂ (PlaceRep nodes cells) r.places.val ps' ∧ ps'.Nodup ∧
        ∀ π, π ∈ ps' ↔ π ∈ ps ∨ π ∈ pl) ∧
      (parts.places.val = [] → r.places.val = scan.places.val) ∧
      r.instances.val.Nodup ∧
      (∀ y, y ∈ r.instances.val ↔ y ∈ scan.instances.val ∨ y ∈ parts.instances.val) ∧
      ∃ new, r.seen.val = scan.seen.val ++ new ∧ r.seen.val.Nodup ∧
        (∀ y ∈ new, y ∈ parts.values.val ∧ y ∉ scan.seen.val) ∧
        (∀ y ∈ parts.values.val, y ∈ r.seen.val) ∧
        IdStackOk r.work N ∧ idsOf r.work = idsOf scan.work ++ new ⦄ := by
  unfold eval.machine.absorb
  step with absorb_loop0_spec hn hw parts hpl scan.places hP hpnd hPlen as ⟨v, v1, places, hv, hv1, ps', hps', hnd', hmem', hpn⟩
  step with absorb_loop1_spec N hN v (by rw [hv]; exact hpv) scan.seen scan.work hS hSlt hok hW as
    ⟨seen, work, new, hseen, hsnd, hnew, hall, hokw, hwork⟩
  step with absorb_loop2_spec N hN v1 (by rw [hv1]; exact hpI) scan.instances hI hIlt as ⟨instances, hind, himem⟩
  subst hv hv1
  exact ⟨⟨ps', hps', hnd', hmem'⟩, hpn, hind, himem, new, hseen, hsnd, hnew, hall, hokw, hwork⟩

end Lemma.Machine
