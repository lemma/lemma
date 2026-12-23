module
public import Proofs.Machine.ScanSem

/-! `scan_value`, the places of the pending elements of a list and the
instances that the value reaches, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem scan_partsOf_places_false (heap : eval.heap.Heap) (c : eval.heap.Cell) :
    (partsOf heap false c).1 = [] := by
  cases c <;> simp [partsOf]

/-- The place of a pending thunk. -/
def pendingPlace : Thunk → Option Place
  | .pending e Φ => some ⟨Φ, e⟩
  | .ready _ => none

theorem pending_places_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ (l : List Usize) (ts : List Thunk),
      List.Forall₂ (ThunkRep nodes heap) (l.map (·.val)) ts →
      List.Forall₂ (PlaceRep nodes heap) (l.filterMap (pendingOf heap)) (ts.filterMap pendingPlace)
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

/-- The places that the first cell gives, for the value of a swept place. -/
theorem parts_places_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {w : Value} (hx : ValueRep nodes heap x.val w) {cell : eval.heap.Cell}
    (hc : heap.cells.val[x.val]? = some cell) :
    ∃ pl, List.Forall₂ (PlaceRep nodes heap) (partsOf heap true cell).1 pl ∧
      ∀ π, π ∈ pl ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
        w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩ := by
  cases hx with
  | list hc' _ hth =>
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

theorem scan_partsOf_rest (heap : eval.heap.Heap) (c : eval.heap.Cell) :
    (partsOf heap true c).2 = (partsOf heap false c).2 := by
  cases c <;> simp [partsOf]

/-- The cell of a value is made of thunks when it is a list. -/
theorem scan_valueRep_cell {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {w : Value} (hx : ValueRep nodes heap x.val w) :
    ∃ cell, heap.cells.val[x.val]? = some cell ∧
      ∀ s, cell = .List s → ∀ t ∈ spanOf heap.ids.val s, IsThunk heap t := by
  obtain ⟨cell, hcell⟩ : ∃ cell, heap.cells.val[x.val]? = some cell :=
    ⟨_, List.getElem?_eq_getElem (Lemma.Link.ValueRep.lt hx)⟩
  refine ⟨cell, hcell, ?_⟩
  intro s hs t ht
  subst hs
  cases hx with
  | list hc _ hth =>
    rw [hcell] at hc
    cases hc
    obtain ⟨th, -, hrep⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hth
      (show t.val ∈ spanIds heap _ from List.mem_map.mpr ⟨t, ht, rfl⟩)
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


/-- The ids that the walk has reached: the first parts of the keys of its table. -/
def seenOf (s : eval.machine.Scan) : List Usize := s.seen.entries.val.map (·.key.1)

/-- A table that holds ids holds them as the first parts of its keys. -/
theorem idsRep_keys {t : eval.table.KeyTable} {l : List Usize} (h : IdsRep t l) :
    t.entries.val.map (·.key.1) = l := by
  have h2 := congrArg (List.map Prod.fst) h.2
  simpa [List.map_map, idKey, Function.comp_def] using h2

theorem seenOf_eq {s : eval.machine.Scan} {N : Nat} {S : List Usize} (h : SeenOk s N S) :
    seenOf s = S := idsRep_keys h.1

theorem scan_value_loop_spec {M : Type} {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (writer : ScanWriter M heap.cells.val.length) (state : M) (live : writer.live state)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (hN : heap.cells.val.length < Usize.max) {x : Usize} (scan : eval.machine.Scan)
    {ps : List Place} (hPr : PlaceSetRep nodes heap scan.places ps) (hpnd : ps.Nodup)
    (hProom : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps) → l.length ≤ heap.cells.val.length)
    (hS : SeenOk scan heap.cells.val.length (seenOf scan))
    (hSr : ∀ y ∈ seenOf scan, ReadyReach heap x y ∧ ∃ w', ValueRep nodes heap y.val w')
    (hxS : x ∈ seenOf scan)
    (hWS : ∀ y ∈ idsOf scan.work, y ∈ seenOf scan)
    (hI : InstsOk scan heap.cells.val.length)
    (hIs : ∀ j ∈ scan.instances.val, ∃ y ∈ seenOf scan, j ∈ heldInstsOf heap y)
    (hcl : ∀ y ∈ seenOf scan, y ∉ idsOf scan.work →
      (∀ k ∈ readyKidsOf heap y, k ∈ seenOf scan) ∧
      ∀ j ∈ heldInstsOf heap y, j ∈ scan.instances.val) :
    eval.machine.try_scan_value_loop writer.table writer.slot writer.search heap state scan ⦃ z => writer.Finishes z fun r =>
      r.places = scan.places ∧ r.instances.val.Nodup ∧
      ∀ j, j ∈ r.instances.val ↔ ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y ⦄ := by
  unfold eval.machine.try_scan_value_loop
  apply loop.spec_decr_nat
    (measure := fun (q : M × eval.machine.Scan) =>
      (heap.cells.val.length - (seenOf q.2).length) + q.2.work.top.val)
    (inv := fun q => writer.live q.1 ∧ let s := q.2; s.places = scan.places ∧ SeenOk s heap.cells.val.length (seenOf s) ∧
      (∀ y ∈ seenOf s, ReadyReach heap x y ∧ ∃ w', ValueRep nodes heap y.val w') ∧
      x ∈ seenOf s ∧ (∀ y ∈ idsOf s.work, y ∈ seenOf s) ∧
      InstsOk s heap.cells.val.length ∧
      (∀ j ∈ s.instances.val, ∃ y ∈ seenOf s, j ∈ heldInstsOf heap y) ∧
      (∀ y ∈ seenOf s, y ∉ idsOf s.work →
        (∀ k ∈ readyKidsOf heap y, k ∈ seenOf s) ∧
        ∀ j ∈ heldInstsOf heap y, j ∈ s.instances.val))
  · rintro ⟨host,s⟩ ⟨alive,hP, hS, hSr, hxS, hWS, hI, hIs, hcl⟩
    dsimp only at hP hS hSr hxS hWS hI hIs hcl ⊢
    obtain ⟨hSrep, hSnd, hSlt, hok, hW⟩ := hS
    unfold eval.machine.try_scan_value_loop.body
    obtain ⟨b, hbe, hb⟩ := spec_imp_exists (idstack_is_empty s.work)
    rw [hbe, bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      rw [spec_ok]
      dsimp only
      have hnil : idsOf s.work = [] := by
        have := scan_idsOf_length s.work _ hok
        have hb' : s.work.top.val = 0 := by
          have h1 := hb
          rw [hbt] at h1
          simpa using h1.symm
        rw [hb'] at this
        exact List.length_eq_zero_iff.mp this
      refine ⟨alive,hP, hI.2.1, fun j => ⟨fun hj => ?_, fun ⟨y, hy, hj⟩ => ?_⟩⟩
      · obtain ⟨y, hy, hjy⟩ := hIs j hj
        exact ⟨y, (hSr y hy).1, hjy⟩
      · have hreach : ∀ y, ReadyReach heap x y → y ∈ seenOf s := by
          intro y hy
          induction hy with
          | refl => exact hxS
          | step _ hk ih => exact (hcl _ ih (by simp [hnil])).1 _ hk
        exact (hcl y (hreach y hy) (by simp [hnil])).2 j hj
    · have hbf : b = false := by simpa using hbt
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte]
      have htop : s.work.top.val ≠ 0 := by
        intro h0
        have h1 : decide (s.work.top.val = 0) = true := by simp [h0]
        rw [← hb] at h1
        exact absurd h1 (by simp)
      step with idstack_pop s.work heap.cells.val.length hok htop as
        ⟨xp, W', hokW', hitems, htop', hids⟩
      have hxpW : xp ∈ idsOf s.work := by rw [hids]; simp
      have hxpS : xp ∈ seenOf s := hWS xp hxpW
      obtain ⟨hxpR, w', hxpV⟩ := hSr xp hxpS
      obtain ⟨cell, hcell, hth⟩ := scan_valueRep_cell hxpV
      have hvals : (partsOf heap false cell).2.1 = readyKidsOf heap xp := by
        simp only [readyKidsOf, hcell]
      have hinsts : (partsOf heap false cell).2.2 = heldInstsOf heap xp := by
        simp only [heldInstsOf, hcell]
      have hpI : ∀ y ∈ (partsOf heap false cell).2.2, y.val < heap.cells.val.length := by
        intro j hj
        rw [hinsts] at hj
        obtain ⟨I', hI', -⟩ := insts_rep hxpV hj
        exact Lemma.Link.InstanceRep.lt hI'
      have hpv : ∀ y ∈ (partsOf heap false cell).2.1, y.val < heap.cells.val.length := by
        intro k hk
        rw [hvals] at hk
        exact kids_lt hxpV hk
      have hw2 := scan_idsOf_length W' _ hokW'
      have hw3 := scan_idsOf_length s.work _ hok
      have habs := absorb_spec hn hw heap.cells.val.length hN writer host alive
        { s with work := W' } xp false cell hcell (spansIn_of_wf hw _ _ hcell) hth
        (ps := ps) (pl := []) (by rw [hP]; exact hPr) hpnd
        (by rw [scan_partsOf_places_false]; exact List.Forall₂.nil)
        (fun l hl hsub => hProom l hl (fun π hπ => by simpa using hsub π hπ)) hI hpI
        (S := seenOf s) ⟨hSrep, hSnd, hSlt, hokW', by dsimp only; omega⟩ hpv
      refine spec_bind (habs) ?_
      rintro ⟨result,scan1,next⟩ post
      cases result
      case Err reason =>
        simp [ScanWriter.Finishes, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        exact post
      obtain ⟨active,-,hpn,hI1,himem,new,hsS1,hnew,hall,hwork⟩ := post
      dsimp only at hsS1 hwork hpn hI1 himem active
      simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

      rw [spec_ok]
      dsimp only
      have hseen1 : seenOf scan1 = seenOf s ++ new := seenOf_eq hsS1
      have hsS1c := hsS1
      obtain ⟨-, hsnd, hlt1, hokw, -⟩ := hsS1
      have hnewK : ∀ y ∈ new, y ∈ readyKidsOf heap xp ∧ y ∉ seenOf s := by
        intro y hy
        exact ⟨hvals ▸ (hnew y hy).1, (hnew y hy).2⟩
      have hlen1 := scan_nodup_length_le _ _ hsnd hlt1
      simp only [List.length_append] at hlen1
      have hw1 := scan_idsOf_length _ _ hokw
      have hS1 : ∀ y, y ∈ seenOf s → y ∈ seenOf scan1 := fun y hy => by
        rw [hseen1]; exact List.mem_append_left _ hy
      have hI1' : ∀ y, y ∈ s.instances.val → y ∈ scan1.instances.val :=
        fun y hy => (himem y).mpr (Or.inl hy)
      have hlenW : (idsOf scan1.work).length = (idsOf W').length + new.length := by
        rw [hwork]; simp
      refine ⟨active, by rw [hpn rfl, hP], by rw [hseen1]; exact hsS1c, ?_, hS1 _ hxS, ?_, hI1, ?_, ?_, ?_⟩
      · intro y hy
        rw [hseen1] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hSr y hy
        · obtain ⟨hk, -⟩ := hnewK y hy
          obtain ⟨_, w1, _, _, hv⟩ := kids_rep hxpV hk
          exact ⟨.step hxpR hk, w1, hv⟩
      · intro y hy
        rw [hwork] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hS1 _ (hWS y (by rw [hids]; exact List.mem_append_left _ hy))
        · rw [hseen1]; exact List.mem_append_right _ hy
      · intro j hj
        rcases (himem j).mp hj with hj | hj
        · obtain ⟨y, hy, hjy⟩ := hIs j hj
          exact ⟨y, hS1 _ hy, hjy⟩
        · exact ⟨xp, hS1 _ hxpS, by rw [← hinsts]; exact hj⟩
      · intro y hy hyw
        have hyS : y ∈ seenOf s := by
          rw [hseen1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hy
          · exact absurd (by rw [hwork]; exact List.mem_append_right _ hy) hyw
        by_cases hyx : y = xp
        · subst hyx
          refine ⟨fun k hk => ?_, fun j hj => ?_⟩
          · rw [hseen1]; exact hall k (by rw [hvals]; exact hk)
          · exact (himem j).mpr (Or.inr (by rw [hinsts]; exact hj))
        · have hyW : y ∉ idsOf s.work := by
            rw [hids]
            intro hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hyw (by rw [hwork]; exact List.mem_append_left _ hm)
            · exact hyx (by simpa using hm)
          obtain ⟨hk, hj⟩ := hcl y hyS hyW
          exact ⟨fun k hk' => hS1 _ (hk k hk'), fun j hj' => hI1' _ (hj j hj')⟩
      · have hidsl : (idsOf s.work).length = (idsOf W').length + 1 := by rw [hids]; simp
        rw [hseen1, List.length_append]
        omega
  · exact ⟨live,rfl, hS, hSr, hxS, hWS, hI, hIs, hcl⟩

open Classical in
/-- Distinct items, each with a number below `N` that no other item has, are at most `N`. -/
theorem scan_nodup_length_le_of_inj {α : Type} (l : List α) (N : Nat) (P : α → Nat → Prop)
    (hnd : l.Nodup) (hex : ∀ a ∈ l, ∃ n < N, P a n)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ n, P a n → P b n → a = b) : l.length ≤ N := by
  let f : α → Nat := fun a => if h : ∃ n < N, P a n then Classical.choose h else 0
  have hf : ∀ a ∈ l, f a < N ∧ P a (f a) := by
    intro a ha
    have h := hex a ha
    simp only [f, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have h1 : (l.map f).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro a ha b hb hab
    exact hinj a ha b hb (f a) (hf a ha).2 (hab ▸ (hf b hb).2)
  have h2 : (l.map f).toFinset ⊆ Finset.range N := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simpa using (hf a ha).1
  have h3 := Finset.card_le_card h2
  rw [List.toFinset_card_of_nodup h1] at h3
  simpa using h3

/-- Distinct places of pending elements of a list of the heap are fewer than its cells. -/
theorem pending_places_length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {cell : eval.heap.Cell} {pl : List Place}
    (hpl : List.Forall₂ (PlaceRep nodes heap) (partsOf heap true cell).1 pl)
    (l : List Place) (hnd : l.Nodup) (hsub : ∀ π ∈ l, π ∈ pl) :
    l.length ≤ heap.cells.val.length := by
  refine scan_nodup_length_le_of_inj l heap.cells.val.length
    (fun π n => ∃ q : eval.outcome.Place, heap.cells.val[n]? = some (.Pending q.expr q.frame) ∧
      PlaceRep nodes heap q π) hnd ?_ ?_
  · intro π hπ
    obtain ⟨q, hq, hqπ⟩ := Lemma.Ir.FFold.forall₂_right_mem hpl (hsub π hπ)
    cases cell with
    | List s =>
      simp only [partsOf, ↓reduceIte] at hq
      obtain ⟨t, -, htq⟩ := List.mem_filterMap.mp hq
      cases hc : heap.cells.val[t.val]? with
      | none => simp [pendingOf, hc] at htq
      | some c =>
        cases c with
        | Pending e f =>
          simp only [pendingOf, hc, Option.some.injEq] at htq
          subst htq
          exact ⟨t.val, (List.getElem?_eq_some_iff.mp hc).1, ⟨f, e⟩, hc, hqπ⟩
        | _ => simp [pendingOf, hc] at htq
    | _ => simp [partsOf] at hq
  · rintro a - b - n ⟨q, hq, hqa⟩ ⟨q', hq', hqb⟩
    rw [hq] at hq'
    have hqq : q = q' := by
      obtain ⟨qf, qe⟩ := q
      obtain ⟨qf', qe'⟩ := q'
      simp only [Option.some.injEq, eval.heap.Cell.Pending.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rfl
    subst hqq
    exact placeFun hqa hqb

/-- The scan relation records the original heap, so the caller may use
the same instances after extending that heap with member frames. -/
def ScanResult (nodes : List ir.program.Node) (heap : eval.heap.Heap) (x : Usize)
    (w : Value) (r : eval.machine.Scan) : Prop :=
  (∃ ps, PlaceSetRep nodes heap r.places ps ∧ ps.Nodup ∧
    ∀ π, π ∈ ps ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
      w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) ∧
  r.instances.val.Nodup ∧
  ∀ j, j ∈ r.instances.val ↔ ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y

theorem try_scan_value_spec {M : Type} {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (writer : ScanWriter M heap.cells.val.length) (state : M) (live : writer.live state)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (hN : heap.cells.val.length < Usize.max) {x : Usize} {w : Value}
    (hx : ValueRep nodes heap x.val w) :
    eval.machine.try_scan_value writer.table writer.slot writer.search heap x state ⦃ z => writer.Finishes z (ScanResult nodes heap x w) ⦄ := by
  unfold eval.machine.try_scan_value
  obtain ⟨t,first,hps0⟩ := spec_imp_exists (placeSet_new_spec nodes heap)
  let ps0 : eval.machine.PlaceSet := ⟨alloc.vec.Vec.new eval.outcome.Place,t⟩
  refine spec_bind (writer.start live first) ?_
  rintro ⟨result,a⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Finishes, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  obtain ⟨ha,rfl⟩ := post
  simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨kt,init,hkt,hkts⟩ := spec_imp_exists idsRep_new
  refine spec_bind (writer.index ha init) ?_
  rintro ⟨result,b⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Finishes,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  rename_i index1
  obtain ⟨hb,eq⟩ := post
  subst index1
  simp only [uncurry, bind_ok]
  refine spec_bind (writer.index hb init) ?_
  rintro ⟨result,c⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Finishes,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  rename_i index2
  obtain ⟨hc,eq⟩ := post
  subst index2
  simp only [uncurry, bind_ok]
  step with idstack_new as ⟨is, his, htop, hitems⟩
  have hxN : x.val < heap.cells.val.length := Lemma.Link.ValueRep.lt hx
  obtain ⟨⟨added,kt1⟩,call,hins⟩ := spec_imp_exists (idsRep_insert kt [] x hkt (fun _ => by simp; omega))
  have few : kt.entries.val.length ≤ heap.cells.val.length := by
    rw [tableHolds_length hkt,List.length_map]; simp
  refine spec_bind (writer.remember hc few call) ?_
  rintro ⟨result,d,tab⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Finishes,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  obtain ⟨hd,rfl,eq⟩ := post
  dsimp only at eq
  subst tab
  simp only [uncurry, bind_ok]
  rcases hins with ⟨-, -, hkt1, hsa1⟩ | ⟨-, hin, -⟩
  swap
  · simp at hin
  obtain ⟨cell, hcell, hth⟩ := scan_valueRep_cell hx
  obtain ⟨pl, hpl, hplmem⟩ := parts_places_rep hx hcell
  have hrest := scan_partsOf_rest heap cell
  have hvals : (partsOf heap true cell).2.1 = readyKidsOf heap x := by
    rw [congrArg (·.1) hrest]
    simp only [readyKidsOf, hcell]
  have hinsts : (partsOf heap true cell).2.2 = heldInstsOf heap x := by
    rw [congrArg (·.2) hrest]
    simp only [heldInstsOf, hcell]
  have hpI : ∀ y ∈ (partsOf heap true cell).2.2, y.val < heap.cells.val.length := by
    intro j hj
    rw [hinsts] at hj
    obtain ⟨I', hI', -⟩ := insts_rep hx hj
    exact Lemma.Link.InstanceRep.lt hI'
  have hpv : ∀ y ∈ (partsOf heap true cell).2.1, y.val < heap.cells.val.length := by
    intro k hk
    rw [hvals] at hk
    exact kids_lt hx hk
  have hokis : IdStackOk is heap.cells.val.length := ⟨by simp [htop, hitems], by simp [hitems]⟩
  have hProom : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ([] : List Place) ∨ π ∈ pl) →
      l.length ≤ heap.cells.val.length := by
    intro l hl hsub
    have := pending_places_length_le hpl l hl (fun π hπ => by simpa using hsub π hπ)
    omega
  have habs := absorb_spec hn hw heap.cells.val.length hN writer d hd
    ({ places := ps0, instances := alloc.vec.Vec.new Usize, instance_index := kt,
       seen := kt1, work := is } : eval.machine.Scan) x true cell hcell
    (spansIn_of_wf hw _ _ hcell) hth (ps := []) (pl := pl) hps0 List.nodup_nil hpl hProom
    ⟨by simpa [alloc.vec.Vec.new] using hkt, by simp [alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new], by dsimp only; rw [hkts]; omega⟩ hpI (S := [x])
    ⟨by simpa using hkt1, List.nodup_singleton x, by simpa using hxN, hokis, by simp [his],
      by
        have hup : kt1.slots.val.length ≤ max kt.slots.val.length (4 * (kt.entries.val.length + 1)) :=
          hsa1.le_max
        have h0 : kt.entries.val.length = 0 := by rw [tableHolds_length hkt]; rfl
        dsimp only
        omega⟩ hpv
  refine spec_bind (habs) ?_
  rintro ⟨result,scan0,next⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Finishes,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  obtain ⟨active,⟨ps1,hps1,hnd1,hmem1⟩,-,hI0,himem,new,hsS0,hnew,hall,hwork⟩ := post
  simp only [uncurry, bind_ok]


  have hseen0 : seenOf scan0 = x :: new := seenOf_eq hsS0
  have hnewK : ∀ y ∈ new, y ∈ readyKidsOf heap x := fun y hy => hvals ▸ (hnew y hy).1
  have hxS : x ∈ seenOf scan0 := by rw [hseen0]; simp
  have hinstmem : ∀ y, y ∈ scan0.instances.val ↔ y ∈ heldInstsOf heap x := by
    intro y
    rw [himem y, ← hinsts]
    simp [alloc.vec.Vec.new]
  have hwork0 : idsOf scan0.work = new := by rw [hwork, his]; simp
  have hloop := scan_value_loop_spec heap writer next active hn hw hN scan0 hps1 hnd1
    (fun l hl hsub => hProom l hl (fun π hπ => (hmem1 π).mp (hsub π hπ)))
    (by rw [hseen0]; exact hsS0)
    (by
      intro y hy
      rw [hseen0] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.refl, w, hx⟩
      · obtain ⟨_, w1, _, _, hv1⟩ := kids_rep hx (hnewK y hy)
        exact ⟨.step .refl (hnewK y hy), w1, hv1⟩)
    hxS
    (by
      intro y hy
      rw [hwork0] at hy
      rw [hseen0]
      exact List.mem_cons_of_mem _ hy)
    hI0
    (by
      intro j hj
      exact ⟨x, hxS, (hinstmem j).mp hj⟩)
    (by
      intro y hy hyw
      rw [hwork0] at hyw
      rw [hseen0] at hy
      have hyx : y = x := by
        rcases List.mem_cons.mp hy with h | h
        · exact h
        · exact absurd h hyw
      subst hyx
      refine ⟨fun k hk => ?_, fun j hj => (hinstmem j).mpr hj⟩
      rw [hseen0]
      exact hall k (by rw [hvals]; exact hk))
  refine spec_mono hloop ?_
  rintro ⟨result,final⟩ done
  cases result
  case Err => exact done
  obtain ⟨alive,hpl1,hnd2,hmem2⟩ := done
  refine ⟨alive,⟨ps1, by rw [hpl1]; exact hps1, hnd1, fun π => ?_⟩, hnd2, fun j => hmem2 j⟩
  rw [hmem1 π]
  simp only [List.not_mem_nil, false_or]
  exact hplmem π

end Lemma.Machine
