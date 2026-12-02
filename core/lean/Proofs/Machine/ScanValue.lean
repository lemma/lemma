module
public import Proofs.Machine.ScanSem

/-! Package M3 (the sweep scan): `scan_value`, the places of the pending elements of a list and the
instances that the value reaches, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem scan_partsOf_places_false (cells : List eval.heap.Cell) (c : eval.heap.Cell) :
    (partsOf cells false c).1 = [] := by
  cases c <;> simp [partsOf]

/-- The place of a pending thunk. -/
def pendingPlace : Thunk → Option Place
  | .pending e Φ => some ⟨Φ, e⟩
  | .ready _ => none

theorem pending_places_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell} :
    ∀ (l : List Usize) (ts : List Thunk),
      List.Forall₂ (ThunkRep nodes cells) (l.map (·.val)) ts →
      List.Forall₂ (PlaceRep nodes cells) (l.filterMap (pendingOf cells)) (ts.filterMap pendingPlace)
  | [], ts, h => by
    simp only [List.map_nil] at h
    cases h
    exact List.Forall₂.nil
  | t :: l, ts, h => by
    simp only [List.map_cons] at h
    cases h with
    | cons hr hrest =>
      rename_i th ts'
      have ih := pending_places_rep l ts' hrest
      cases hr with
      | ready hc hv =>
        simp [List.filterMap_cons, pendingOf, hc, pendingPlace, ih]
      | pending hc he hf =>
        simp only [List.filterMap_cons, pendingOf, hc, pendingPlace]
        exact List.Forall₂.cons ⟨hf, he⟩ ih

theorem pendingPlace_mem {ts : List Thunk} {π : Place} :
    π ∈ ts.filterMap pendingPlace ↔ ∃ (t : Thunk) (e : Expr) (Φ : Frame),
      t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩ := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases t with
    | ready w => simp [pendingPlace] at h
    | pending e Φ =>
      simp only [pendingPlace, Option.some.injEq] at h
      exact ⟨_, e, Φ, ht, rfl, h.symm⟩
  · rintro ⟨t, e, Φ, ht, rfl, rfl⟩
    exact ⟨_, ht, rfl⟩

theorem scan_value_loop_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap.cells.val)
    (hN : heap.cells.val.length < Usize.max) {x : Usize} (scan : eval.machine.Scan)
    {ps : List Place} (hPr : List.Forall₂ (PlaceRep nodes heap.cells.val) scan.places.val ps)
    (hpnd : ps.Nodup)
    (hS : scan.seen.val.Nodup) (hSlt : ∀ y ∈ scan.seen.val, y.val < heap.cells.val.length)
    (hSr : ∀ y ∈ scan.seen.val, ReadyReach heap.cells.val x y ∧ ∃ w', ValueRep nodes heap.cells.val y.val w')
    (hxS : x ∈ scan.seen.val)
    (hok : IdStackOk scan.work heap.cells.val.length)
    (hW : (idsOf scan.work).length ≤ scan.seen.val.length)
    (hWS : ∀ y ∈ idsOf scan.work, y ∈ scan.seen.val)
    (hI : scan.instances.val.Nodup) (hIlt : ∀ y ∈ scan.instances.val, y.val < heap.cells.val.length)
    (hIs : ∀ j ∈ scan.instances.val, ∃ y ∈ scan.seen.val, j ∈ heldInstsOf heap.cells.val y)
    (hcl : ∀ y ∈ scan.seen.val, y ∉ idsOf scan.work →
      (∀ k ∈ readyKidsOf heap.cells.val y, k ∈ scan.seen.val) ∧
      ∀ j ∈ heldInstsOf heap.cells.val y, j ∈ scan.instances.val) :
    eval.machine.scan_value_loop heap scan ⦃ r =>
      r.1 = scan.places ∧ r.2.1.val.Nodup ∧
      ∀ j, j ∈ r.2.1.val ↔ ∃ y, ReadyReach heap.cells.val x y ∧ j ∈ heldInstsOf heap.cells.val y ⦄ := by
  unfold eval.machine.scan_value_loop
  apply loop.spec_decr_nat
    (measure := fun (s : eval.machine.Scan) =>
      (heap.cells.val.length - s.seen.val.length) + s.work.top.val)
    (inv := fun s => s.places = scan.places ∧ s.seen.val.Nodup ∧
      (∀ y ∈ s.seen.val, y.val < heap.cells.val.length) ∧
      (∀ y ∈ s.seen.val, ReadyReach heap.cells.val x y ∧ ∃ w', ValueRep nodes heap.cells.val y.val w') ∧
      x ∈ s.seen.val ∧ IdStackOk s.work heap.cells.val.length ∧
      (idsOf s.work).length ≤ s.seen.val.length ∧ (∀ y ∈ idsOf s.work, y ∈ s.seen.val) ∧
      s.instances.val.Nodup ∧ (∀ y ∈ s.instances.val, y.val < heap.cells.val.length) ∧
      (∀ j ∈ s.instances.val, ∃ y ∈ s.seen.val, j ∈ heldInstsOf heap.cells.val y) ∧
      (∀ y ∈ s.seen.val, y ∉ idsOf s.work →
        (∀ k ∈ readyKidsOf heap.cells.val y, k ∈ s.seen.val) ∧
        ∀ j ∈ heldInstsOf heap.cells.val y, j ∈ s.instances.val))
  · rintro ⟨P, I, S, W⟩ ⟨hP, hS, hSlt, hSr, hxS, hok, hW, hWS, hI, hIlt, hIs, hcl⟩
    simp only at hP hS hSlt hSr hxS hok hW hWS hI hIlt hIs hcl ⊢
    subst hP
    unfold eval.machine.scan_value_loop.body
    step with idstack_is_empty W as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ite_true, spec_ok]
      have hnil : idsOf W = [] := by
        have := scan_idsOf_length W _ hok
        have hb' : W.top.val = 0 := by
          have h1 := hb
          rw [hbt] at h1
          simpa using h1.symm
        rw [hb'] at this
        exact List.length_eq_zero_iff.mp this
      refine ⟨trivial, hI, fun j => ⟨fun hj => ?_, fun ⟨y, hy, hj⟩ => ?_⟩⟩
      · obtain ⟨y, hy, hjy⟩ := hIs j hj
        exact ⟨y, (hSr y hy).1, hjy⟩
      · have hreach : ∀ y, ReadyReach heap.cells.val x y → y ∈ S.val := by
          intro y hy
          induction hy with
          | refl => exact hxS
          | step _ hk ih => exact (hcl _ ih (by simp [hnil])).1 _ hk
        exact (hcl y (hreach y hy) (by simp [hnil])).2 j hj
    · have hbf : b = false := by simpa using hbt
      subst hbf
      simp only [Bool.false_eq_true, ite_false]
      have htop : W.top.val ≠ 0 := by
        intro h0
        have h1 : decide (W.top.val = 0) = true := by simp [h0]
        rw [← hb] at h1
        exact absurd h1 (by simp)
      step with idstack_pop W heap.cells.val.length hok htop as ⟨xp, W', hokW', hitems, htop', hids⟩
      have hxpW : xp ∈ idsOf W := by rw [hids]; simp
      have hxpS : xp ∈ S.val := hWS xp hxpW
      obtain ⟨hxpR, w', hxpV⟩ := hSr xp hxpS
      obtain ⟨cell, hcell⟩ : ∃ cell, heap.cells.val[xp.val]? = some cell :=
        ⟨heap.cells.val[xp.val]'(hSlt xp hxpS), List.getElem?_eq_getElem (hSlt xp hxpS)⟩
      have hth : ∀ ts, cell = .List ts → ∀ t ∈ ts.val, IsThunk heap.cells.val t := by
        intro ts hts t ht
        subst hts
        cases hxpV with
        | list hc hth =>
          rw [hcell] at hc
          cases hc
          obtain ⟨th, -, hrep⟩ := scan_forall₂_mem_left hth (List.mem_map.mpr ⟨t, ht, rfl⟩)
          cases hrep with
          | ready hc' _ => exact Or.inr ⟨_, hc'⟩
          | pending hc' _ _ => exact Or.inl ⟨_, _, hc'⟩
        | _ => simp_all
      have hpo := parts_of_value_spec heap xp false cell hcell hth
      step with hpo as ⟨parts, hparts⟩
      have hpl : parts.places.val = [] := by
        have := congrArg (·.1) hparts
        simp only at this
        rw [this, scan_partsOf_places_false]
      have hvals : parts.values.val = readyKidsOf heap.cells.val xp := by
        have := congrArg (·.2.1) hparts
        simp only [readyKidsOf, hcell] at this ⊢
        exact this
      have hinsts : parts.instances.val = heldInstsOf heap.cells.val xp := by
        have := congrArg (·.2.2) hparts
        simp only [heldInstsOf, hcell] at this ⊢
        exact this
      have hpI : ∀ y ∈ parts.instances.val, y.val < heap.cells.val.length := by
        intro j hj
        rw [hinsts] at hj
        obtain ⟨I', hI', -⟩ := insts_rep hxpV hj
        exact instance_lt hI'
      have hpv : ∀ y ∈ parts.values.val, y.val < heap.cells.val.length := by
        intro k hk
        rw [hvals] at hk
        exact kids_lt hxpV hk
      have habs := absorb_spec hn hw heap.cells.val.length hN
        ({ places := scan.places, instances := I, seen := S, work := W' } : eval.machine.Scan) parts
        (ps := ps) (pl := []) hPr hpnd (by rw [hpl]; exact List.Forall₂.nil)
        (by rw [hpl]; simp) hI hIlt hpI hS hSlt hpv hokW'
        (by
          have := scan_idsOf_length W _ hok
          have h2 := scan_idsOf_length W' _ hokW'
          simp only at h2 ⊢
          omega)
      step with habs as ⟨scan1, ps1, hps1, hnd1, hmem1, hpn, hind, himem, new, hseen, hsnd, hnew, hall, hokw, hwork⟩
      have hnewK : ∀ y ∈ new, y ∈ readyKidsOf heap.cells.val xp ∧ y ∉ S.val := by
        intro y hy
        exact ⟨hvals ▸ (hnew y hy).1, (hnew y hy).2⟩
      have hlt1 : ∀ y ∈ S.val ++ new, y.val < heap.cells.val.length := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hSlt y hy
        · exact kids_lt hxpV (hnewK y hy).1
      have hlen1 := scan_nodup_length_le _ _ hsnd (fun y hy => by rw [hseen] at hy; exact hlt1 y hy)
      have hlenN : new.length + S.val.length ≤ heap.cells.val.length := by
        rw [hseen] at hlen1
        simp only [List.length_append] at hlen1
        omega
      have hw1 := scan_idsOf_length _ _ hokw
      have hw2 := scan_idsOf_length W' _ hokW'
      have hw3 := scan_idsOf_length W _ hok
      have hidsW : idsOf W = idsOf W' ++ [xp] := hids
      have hseenlen : scan1.seen.val.length = S.val.length + new.length := by rw [hseen]; simp
      have hS1 : ∀ y, y ∈ S.val → y ∈ scan1.seen.val := fun y hy => by
        rw [hseen]; exact List.mem_append_left _ hy
      have hI1 : ∀ y, y ∈ I.val → y ∈ scan1.instances.val := fun y hy => (himem y).mpr (Or.inl hy)
      have hxpS1 : xp ∈ scan1.seen.val := hS1 _ hxpS
      have hlenW : (idsOf scan1.work).length = (idsOf W').length + new.length := by
        rw [hwork]; simp
      refine ⟨?_, hsnd, ?_, ?_, hS1 _ hxS, hokw, ?_, ?_, hind, ?_, ?_, ?_, ?_⟩
      · exact alloc.vec.Vec.ext _ _ (hpn hpl)
      · intro y hy
        rw [hseen] at hy
        exact hlt1 y hy
      · intro y hy
        rw [hseen] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hSr y hy
        · obtain ⟨hk, -⟩ := hnewK y hy
          obtain ⟨_, w1, _, _, hv⟩ := kids_rep hxpV hk
          exact ⟨.step hxpR hk, w1, hv⟩
      · omega
      · intro y hy
        rw [hwork] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hS1 _ (hWS y (by rw [hidsW]; exact List.mem_append_left _ hy))
        · rw [hseen]; exact List.mem_append_right _ hy
      · intro y hy
        rcases (himem y).mp hy with hy | hy
        · exact hIlt y hy
        · exact hpI y hy
      · intro j hj
        rcases (himem j).mp hj with hj | hj
        · obtain ⟨y, hy, hjy⟩ := hIs j hj
          exact ⟨y, hS1 _ hy, hjy⟩
        · exact ⟨xp, hxpS1, by rw [← hinsts]; exact hj⟩
      · intro y hy hyw
        have hyS : y ∈ S.val := by
          rw [hseen] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hy
          · exact absurd (by rw [hwork]; exact List.mem_append_right _ hy) hyw
        by_cases hyx : y = xp
        · subst hyx
          refine ⟨fun k hk => hall k (by rw [hvals]; exact hk), fun j hj => ?_⟩
          exact (himem j).mpr (Or.inr (by rw [hinsts]; exact hj))
        · have hyW : y ∉ idsOf W := by
            rw [hidsW]
            intro hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hyw (by rw [hwork]; exact List.mem_append_left _ hm)
            · exact hyx (by simpa using hm)
          obtain ⟨hk, hj⟩ := hcl y hyS hyW
          exact ⟨fun k hk' => hS1 _ (hk k hk'), fun j hj' => hI1 _ (hj j hj')⟩
      · omega
  · exact ⟨rfl, hS, hSlt, hSr, hxS, hok, hW, hWS, hI, hIlt, hIs, hcl⟩

/-- The places that the first cell gives, for the value of a swept place. -/
theorem parts_places_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {x : Usize}
    {w : Value} (hx : ValueRep nodes cells x.val w) {cell : eval.heap.Cell}
    (hc : cells[x.val]? = some cell) :
    ∃ pl, List.Forall₂ (PlaceRep nodes cells) (partsOf cells true cell).1 pl ∧
      ∀ π, π ∈ pl ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
        w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩ := by
  cases hx with
  | list hc' hth =>
    rw [hc] at hc'
    cases hc'
    refine ⟨_, pending_places_rep _ _ hth, fun π => ?_⟩
    rw [pendingPlace_mem]
    constructor
    · rintro ⟨t, e, Φ, ht, h1, h2⟩
      exact ⟨_, t, e, Φ, rfl, ht, h1, h2⟩
    · rintro ⟨ts', t, e, Φ, h0, ht, h1, h2⟩
      cases h0
      exact ⟨t, e, Φ, ht, h1, h2⟩
  | bool h => rw [hc] at h; cases h; exact ⟨[], by simp [partsOf], fun π => by simp⟩
  | num h => rw [hc] at h; cases h; exact ⟨[], by simp [partsOf], fun π => by simp⟩
  | amt h => rw [hc] at h; cases h; exact ⟨[], by simp [partsOf], fun π => by simp⟩
  | text h => rw [hc] at h; cases h; exact ⟨[], by simp [partsOf], fun π => by simp⟩
  | range h => rw [hc] at h; cases h; exact ⟨[], by simp [partsOf], fun π => by simp⟩
  | inst h => rw [hc] at h; cases h; exact ⟨[], by simp [partsOf], fun π => by simp⟩
  | keyed h => rw [hc] at h; cases h; exact ⟨[], by simp [partsOf], fun π => by simp⟩

theorem scan_partsOf_rest (cells : List eval.heap.Cell) (c : eval.heap.Cell) :
    (partsOf cells true c).2 = (partsOf cells false c).2 := by
  cases c <;> simp [partsOf]

/-- The cell of a value is made of thunks when it is a list. -/
theorem scan_valueRep_cell {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {x : Usize}
    {w : Value} (hx : ValueRep nodes cells x.val w) :
    ∃ cell, cells[x.val]? = some cell ∧
      ∀ ts, cell = .List ts → ∀ t ∈ ts.val, IsThunk cells t := by
  obtain ⟨cell, hcell⟩ : ∃ cell, cells[x.val]? = some cell :=
    ⟨_, List.getElem?_eq_getElem (value_lt hx)⟩
  refine ⟨cell, hcell, ?_⟩
  intro ts hts t ht
  subst hts
  cases hx with
  | list hc hth =>
    rw [hcell] at hc
    cases hc
    obtain ⟨th, -, hrep⟩ := scan_forall₂_mem_left hth (List.mem_map.mpr ⟨t, ht, rfl⟩)
    cases hrep with
    | ready hc' _ => exact Or.inr ⟨_, hc'⟩
    | pending hc' _ _ => exact Or.inl ⟨_, _, hc'⟩
  | bool h => rw [hcell] at h; cases h
  | num h => rw [hcell] at h; cases h
  | amt h => rw [hcell] at h; cases h
  | text h => rw [hcell] at h; cases h
  | range h => rw [hcell] at h; cases h
  | inst h => rw [hcell] at h; cases h
  | keyed h => rw [hcell] at h; cases h

theorem scan_value_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap.cells.val)
    (hN : heap.cells.val.length < Usize.max) {x : Usize} {w : Value}
    (hx : ValueRep nodes heap.cells.val x.val w) :
    eval.machine.scan_value heap x ⦃ r =>
      (∃ ps, List.Forall₂ (PlaceRep nodes heap.cells.val) r.places.val ps ∧ ps.Nodup ∧
        ∀ π, π ∈ ps ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
          w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) ∧
      r.instances.val.Nodup ∧
      ∀ j, j ∈ r.instances.val ↔ ∃ y, ReadyReach heap.cells.val x y ∧ j ∈ heldInstsOf heap.cells.val y ⦄ := by
  unfold eval.machine.scan_value
  step with idstack_new as ⟨is, his, htop, hitems⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) x
    (by simp [alloc.vec.Vec.new]; scalar_tac) as ⟨v, hv⟩
  obtain ⟨cell, hcell, hth⟩ := scan_valueRep_cell hx
  step with parts_of_value_spec heap x true cell hcell hth as ⟨parts, hparts⟩
  obtain ⟨pl, hpl, hplmem⟩ := parts_places_rep hx hcell
  have hpl' : List.Forall₂ (PlaceRep nodes heap.cells.val) parts.places.val pl := by
    have := congrArg (·.1) hparts
    simp only at this
    rw [this]
    exact hpl
  have hrest := congrArg (·.2) hparts
  rw [scan_partsOf_rest] at hrest
  have hvals : parts.values.val = readyKidsOf heap.cells.val x := by
    have := congrArg (·.1) hrest
    simp only [readyKidsOf, hcell] at this ⊢
    exact this
  have hinsts : parts.instances.val = heldInstsOf heap.cells.val x := by
    have := congrArg (·.2) hrest
    simp only [heldInstsOf, hcell] at this ⊢
    exact this
  have hxN : x.val < heap.cells.val.length := value_lt hx
  have hpI : ∀ y ∈ parts.instances.val, y.val < heap.cells.val.length := by
    intro j hj
    rw [hinsts] at hj
    obtain ⟨I', hI', -⟩ := insts_rep hx hj
    exact instance_lt hI'
  have hpv : ∀ y ∈ parts.values.val, y.val < heap.cells.val.length := by
    intro k hk
    rw [hvals] at hk
    exact kids_lt hx hk
  have hokis : IdStackOk is heap.cells.val.length := by
    refine ⟨by simp [htop, hitems], by simp [hitems]⟩
  have hisnil : idsOf is = [] := his
  have habs := absorb_spec hn hw heap.cells.val.length hN
    ({ places := alloc.vec.Vec.new eval.outcome.Place, instances := alloc.vec.Vec.new Usize,
       seen := v, work := is } : eval.machine.Scan) parts (ps := []) (pl := pl)
    (by simp [alloc.vec.Vec.new]) (by simp) hpl' (by simp) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new]) hpI (by simp [hv, alloc.vec.Vec.new])
    (by intro y hy; simp [hv, alloc.vec.Vec.new] at hy; subst hy; exact hxN) hpv hokis
    (by simp [hisnil])
  step with habs as ⟨scan0, ps0, hps0, hnd0, hmem0, hpn, hind, himem, new, hseen, hsnd, hnew, hall, hokw, hwork⟩
  have hnewK : ∀ y ∈ new, y ∈ readyKidsOf heap.cells.val x := by
    intro y hy
    exact hvals ▸ (hnew y hy).1
  have hseen' : scan0.seen.val = x :: new := by
    rw [hseen]; simp [hv, alloc.vec.Vec.new]
  have hxS : x ∈ scan0.seen.val := by rw [hseen']; simp
  have hinstmem : ∀ y, y ∈ scan0.instances.val ↔ y ∈ parts.instances.val := by
    intro y
    rw [himem y]
    simp [alloc.vec.Vec.new]
  have hloop := scan_value_loop_spec heap hn hw hN scan0 hps0 hnd0 hsnd
    (by
      intro y hy
      rw [hseen'] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxN
      · exact kids_lt hx (hnewK y hy))
    (by
      intro y hy
      rw [hseen'] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨w1, hw1⟩ : ∃ w1, ValueRep nodes heap.cells.val y.val w1 := ⟨w, hx⟩
        exact ⟨.refl, w1, hw1⟩
      · obtain ⟨_, w1, _, _, hv1⟩ := kids_rep hx (hnewK y hy)
        exact ⟨.step .refl (hnewK y hy), w1, hv1⟩)
    hxS hokw
    (by
      rw [hwork, hisnil, hseen']
      simp)
    (by
      intro y hy
      rw [hwork, hisnil] at hy
      rw [hseen']
      exact List.mem_cons_of_mem _ (by simpa using hy))
    hind
    (by
      intro y hy
      rw [hinstmem] at hy
      exact hpI y hy)
    (by
      intro j hj
      rw [hinstmem, hinsts] at hj
      exact ⟨x, hxS, hj⟩)
    (by
      intro y hy hyw
      rw [hwork, hisnil] at hyw
      rw [hseen'] at hy
      have hyx : y = x := by
        rcases List.mem_cons.mp hy with h | h
        · exact h
        · exact absurd (by simpa using h) hyw
      subst hyx
      refine ⟨fun k hk => hall k (by rw [hvals]; exact hk), fun j hj => ?_⟩
      rw [hinstmem, hinsts]
      exact hj)
  step with hloop as ⟨v1, v2, v3, is1, hpl1, hnd1, hmem1⟩
  refine ⟨⟨ps0, ?_, hnd0, fun π => ?_⟩, hnd1, fun j => ?_⟩
  · rw [hpl1]; exact hps0
  · rw [hmem0 π]
    simp only [List.not_mem_nil, false_or]
    exact hplmem π
  · rw [hmem1 j]

end Lemma.Machine
