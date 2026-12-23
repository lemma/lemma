module
public import Proofs.Machine.ScanWriter
public import Proofs.Machine.IdStacks
public import Proofs.Machine.Parts
public import Proofs.Heap.Slots
public import Proofs.Common
public import Proofs.CommonRust

/-! `absorb`, what a value is made of, read in place and added to the
walk: `add_instance`, `add_element`, and the loops over the elements of a list and the rows of a
table. -/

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

/-- A new id below `N` after distinct ids below `N`: they are fewer than `N`. -/
theorem scan_snoc_length {l : List Usize} {y : Usize} {N : Nat} (hnd : l.Nodup)
    (hlt : ∀ z ∈ l, z.val < N) (hy : y.val < N) (hout : y ∉ l) : l.length + 1 ≤ N := by
  have h1 := scan_nodup_length_le _ N (scan_nodup_snoc hnd hout) (by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hlt z hz
    · simp only [List.mem_singleton] at hz; subst hz; exact hy)
  simpa using h1

/-- The instances of the walk: each once, below `N`, and their table holds them, in at most 16
slots or four times its entries. -/
def InstsOk (scan : eval.machine.Scan) (N : Nat) : Prop :=
  IdsRep scan.instance_index scan.instances.val ∧ scan.instances.val.Nodup ∧
    (∀ y ∈ scan.instances.val, y.val < N) ∧
    scan.instance_index.slots.val.length ≤ max 16 (4 * scan.instance_index.entries.val.length)

/-- The values that the walk has reached, `S`: each once, below `N`, and their table holds them,
in at most 16 slots or four times its entries; the stack holds no more values than them. -/
def SeenOk (scan : eval.machine.Scan) (N : Nat) (S : List Usize) : Prop :=
  IdsRep scan.seen S ∧ S.Nodup ∧ (∀ y ∈ S, y.val < N) ∧ IdStackOk scan.work N ∧
    (idsOf scan.work).length ≤ S.length ∧
    scan.seen.slots.val.length ≤ max 16 (4 * scan.seen.entries.val.length)

variable {M : Type}

theorem add_instance_spec (N : Nat) (hN : N < Usize.max)
    (w : ScanWriter M N) (state : M) (live : w.live state) (scan : eval.machine.Scan) (j : Usize)
    (hj : j.val < N) (hI : InstsOk scan N) :
    eval.machine.add_instance w.table scan j state ⦃ z => w.Returns z fun r =>
      r.places = scan.places ∧ r.seen = scan.seen ∧ r.work = scan.work ∧ InstsOk r N ∧
      ∀ y, y ∈ r.instances.val ↔ y ∈ scan.instances.val ∨ y = j ⦄ := by
  obtain ⟨hIr, hnd, hlt, hsl⟩ := hI
  unfold eval.machine.add_instance
  have hroom : j ∉ scan.instances.val → scan.instances.val.length + 2 ≤ Usize.max := by
    intro hout
    have := scan_snoc_length hnd hlt hj hout
    omega
  obtain ⟨⟨b,kt⟩,call,hins⟩ := spec_imp_exists (idsRep_insert scan.instance_index scan.instances.val j hIr hroom)
  have size := scan_nodup_length_le _ N hnd hlt
  have few : scan.instance_index.entries.val.length ≤ N := by
    rw [tableHolds_length hIr, List.length_map]
    exact size
  refine spec_bind (w.remember live few call) ?_
  rintro ⟨result,next,table⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Returns, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  obtain ⟨active,rfl,eq⟩ := post
  dsimp only at eq active
  subst table
  simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rcases hins with ⟨rfl, hout, hkt, hsa⟩ | ⟨rfl, hin, rfl⟩
  · simp only [↓reduceIte]
    have := hroom hout
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec scan.instances j (by omega))
    refine spec_bind (w.store active (by have := scan_snoc_length hnd hlt hj hout; omega) hv) ?_
    rintro ⟨result,last,out⟩ post
    cases result
    case Err reason =>
      simp [ScanWriter.Returns,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      exact post
    obtain ⟨alive,same⟩ := post
    dsimp only at same alive
    subst out
    simp only [uncurry, bind_ok]
    rw [spec_ok]
    refine ⟨alive, ?_⟩
    have hup : kt.slots.val.length ≤ max scan.instance_index.slots.val.length
        (4 * (scan.instance_index.entries.val.length + 1)) := hsa.le_max
    have hke : kt.entries.val.length = scan.instance_index.entries.val.length + 1 := by
      rw [tableHolds_length hkt, tableHolds_length hIr]; simp
    refine ⟨rfl, rfl, rfl, ⟨by rw [hvv]; exact hkt, by rw [hvv]; exact scan_nodup_snoc hnd hout, ?_,
      by dsimp only; rw [hke]; omega⟩, fun y => ?_⟩
    · intro y hy
      rw [hvv] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hlt y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hj
    · rw [hvv]
      simp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    refine ⟨active, ?_⟩
    refine ⟨rfl, rfl, rfl, ⟨hIr, hnd, hlt, hsl⟩, fun y => ⟨Or.inl, ?_⟩⟩
    rintro (h | rfl)
    · exact h
    · exact hin

theorem add_element_ready_spec (N : Nat) (hN : N < Usize.max)
    (w : ScanWriter M N) (state : M) (live : w.live state) (scan : eval.machine.Scan)
    (v : Usize) (of_place : Bool) (hv : v.val < N) {S : List Usize} (hS : SeenOk scan N S) :
    eval.machine.add_element w.table w.slot w.search scan (.Ready v) of_place state ⦃ z => w.Returns z fun r =>
      r.places = scan.places ∧ r.instances = scan.instances ∧
      r.instance_index = scan.instance_index ∧
      ∃ new, ((new = [] ∧ v ∈ S) ∨ (new = [v] ∧ v ∉ S)) ∧ SeenOk r N (S ++ new) ∧
        idsOf r.work = idsOf scan.work ++ new ⦄ := by
  obtain ⟨hSr, hnd, hlt, hok, hW, hsl⟩ := hS
  unfold eval.machine.add_element
  have hroom : v ∉ S → S.length + 2 ≤ Usize.max := by
    intro hout
    have := scan_snoc_length hnd hlt hv hout
    omega
  obtain ⟨⟨b,kt⟩,call,hins⟩ := spec_imp_exists (idsRep_insert scan.seen S v hSr hroom)
  have size := scan_nodup_length_le _ N hnd hlt
  have few : scan.seen.entries.val.length ≤ N := by
    rw [tableHolds_length hSr, List.length_map]
    exact size
  refine spec_bind (w.remember live few call) ?_
  rintro ⟨result,next,table⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Returns, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  obtain ⟨active,rfl,eq⟩ := post
  dsimp only at eq active
  subst table
  simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rcases hins with ⟨rfl, hout, hkt, hsa⟩ | ⟨rfl, hin, rfl⟩
  · simp only [↓reduceIte]
    have hup : kt.slots.val.length ≤ max scan.seen.slots.val.length
        (4 * (scan.seen.entries.val.length + 1)) := hsa.le_max
    have hke : kt.entries.val.length = scan.seen.entries.val.length + 1 := by
      rw [tableHolds_length hkt, tableHolds_length hSr]; simp
    have hl := scan_snoc_length hnd hlt hv hout
    have hw := scan_idsOf_length scan.work N hok
    obtain ⟨w1, hw1, hok1, htop1, hids1⟩ := spec_imp_exists (idstack_push scan.work N v hok (by omega) hN)
    refine spec_bind (w.push active hok (by omega) hw1) ?_
    rintro ⟨result,last,out⟩ post
    cases result
    case Err reason =>
      simp [ScanWriter.Returns,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      exact post
    obtain ⟨alive,same⟩ := post
    dsimp only at same alive
    subst out
    simp only [uncurry, bind_ok]
    rw [spec_ok]
    refine ⟨alive, ?_⟩
    refine ⟨rfl, rfl, rfl, [v], Or.inr ⟨rfl, hout⟩,
      ⟨hkt, scan_nodup_snoc hnd hout, ?_, hok1, ?_, by dsimp only; rw [hke]; omega⟩, hids1⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hlt y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hv
    · rw [hids1]
      simp only [List.length_append, List.length_singleton]
      omega
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    refine ⟨active, ?_⟩
    refine ⟨rfl, rfl, rfl, [], Or.inl ⟨rfl, hin⟩, ⟨by simpa using hSr, by simpa using hnd,
      by simpa using hlt, hok, by simpa using hW, hsl⟩, by simp⟩

theorem add_element_pending_spec {N : Nat} (w : ScanWriter M N)
    (state : M) (live : w.live state) {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (scan : eval.machine.Scan) (e f : Usize)
    {ps : List Place} (hP : PlaceSetRep nodes heap scan.places ps) {π : Place}
    (few : ps.length ≤ N) (hp : PlaceRep nodes heap ⟨f, e⟩ π) (hroom : π ∉ ps → ps.length + 2 ≤ Usize.max) :
    eval.machine.add_element w.table w.slot w.search scan (.Pending e f) true state ⦃ z => w.Returns z fun r =>
      r.instances = scan.instances ∧ r.instance_index = scan.instance_index ∧
      r.seen = scan.seen ∧ r.work = scan.work ∧
      ((r.places = scan.places ∧ π ∈ ps) ∨
       (π ∉ ps ∧ PlaceSetRep nodes heap r.places (ps ++ [π]))) ⦄ := by
  unfold eval.machine.add_element
  simp only [↓reduceIte]
  obtain ⟨⟨added, ps2⟩, h, hadd⟩ := spec_imp_exists (placeSet_add_spec hn hw hP hp hroom)
  have size : scan.places.places.val.length ≤ N := by
    rw [List.Forall₂.length_eq hP.1]
    exact few
  refine spec_bind (w.add live size (by rw [tableHolds_length hP.2.1,List.length_map]) h) ?_
  rintro ⟨result,out,last⟩ post
  cases result
  case Err reason =>
    simp [ScanWriter.Returns, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    exact post
  obtain ⟨active,rfl,eq⟩ := post
  dsimp only at eq active
  subst out
  simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine (spec_ok _).mpr ⟨active,rfl, rfl, rfl, rfl, ?_⟩
  rcases hadd with ⟨h1, h2⟩ | ⟨-, h2, h3⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h3⟩

/-- The places of the pending elements among the first `j` elements of a list, for the value of a
swept place only. -/
def pendIn (heap : eval.heap.Heap) (of_place : Bool) (ts : List Usize) (j : Nat) :
    List eval.outcome.Place :=
  if of_place then (ts.take j).filterMap (pendingOf heap) else []

theorem scan_take_succ_filterMap {α β : Type} (f : α → Option β) (l : List α) (j : Nat)
    (hj : j < l.length) :
    (l.take (j + 1)).filterMap f = (l.take j).filterMap f ++ (f l[j]).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.filterMap_append]
  cases h : f l[j] <;> simp [h]

theorem scan_items_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (N : Nat) (hN : N < Usize.max)
    (w : ScanWriter M N) (state : M) (live : w.live state)
    (scan : eval.machine.Scan) (of_place : Bool) (ts : Slice Usize)
    (hts : ∀ t ∈ ts.val, IsThunk heap t)
    (hpv : ∀ y ∈ ts.val.filterMap (readyOf heap), y.val < N)
    {ps pl : List Place} (hP : PlaceSetRep nodes heap scan.places ps) (hpnd : ps.Nodup)
    (hpl : List.Forall₂ (PlaceRep nodes heap) (pendIn heap of_place ts.val ts.val.length) pl)
    (hProom : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps ∨ π ∈ pl) → l.length ≤ N)
    {S : List Usize} (hS : SeenOk scan N S) :
    eval.machine.scan_items_loop w.table w.slot w.search heap scan ts of_place state 0#usize

      ⦃ z => w.Returns z fun r =>
      r.instances = scan.instances ∧ r.instance_index = scan.instance_index ∧
      (of_place = false → r.places = scan.places) ∧
      (∃ ps', PlaceSetRep nodes heap r.places ps' ∧ ps'.Nodup ∧ ∀ π, π ∈ ps' ↔ π ∈ ps ∨ π ∈ pl) ∧
      ∃ new, SeenOk r N (S ++ new) ∧
        (∀ y ∈ new, y ∈ ts.val.filterMap (readyOf heap) ∧ y ∉ S) ∧
        (∀ y ∈ ts.val.filterMap (readyOf heap), y ∈ S ++ new) ∧
        idsOf r.work = idsOf scan.work ++ new ⦄ := by
  -- a place of a pending element is a place of `pl`
  have hplmem : ∀ (j : Nat) (q : eval.outcome.Place), q ∈ pendIn heap of_place ts.val j →
      ∃ π ∈ pl, PlaceRep nodes heap q π := by
    intro j q hq
    apply Lemma.Link.QuerySearch.forall₂_mem_left hpl
    unfold pendIn at hq ⊢
    by_cases hop : of_place = true
    · simp only [hop, ↓reduceIte] at hq ⊢
      rw [List.take_length]
      exact List.mem_filterMap.mpr (by
        obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp hq
        exact ⟨t, List.mem_of_mem_take ht, h⟩)
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hq
      simp at hq
  unfold eval.machine.scan_items_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.machine.Scan × M × Usize) => ts.val.length - q.2.2.val)
    (inv := fun q => w.live q.2.1 ∧ q.2.2.val ≤ ts.val.length ∧ q.1.instances = scan.instances ∧
      q.1.instance_index = scan.instance_index ∧ (of_place = false → q.1.places = scan.places) ∧
      (∃ psk, PlaceSetRep nodes heap q.1.places psk ∧ psk.Nodup ∧
        ∀ π, π ∈ psk ↔ π ∈ ps ∨ ∃ p ∈ pendIn heap of_place ts.val q.2.2.val, PlaceRep nodes heap p π) ∧
      ∃ new, SeenOk q.1 N (S ++ new) ∧
        (∀ y ∈ new, y ∈ (ts.val.take q.2.2.val).filterMap (readyOf heap) ∧ y ∉ S) ∧
        (∀ y ∈ (ts.val.take q.2.2.val).filterMap (readyOf heap), y ∈ S ++ new) ∧
        idsOf q.1.work = idsOf scan.work ++ new)
  · rintro ⟨s, host, j⟩ ⟨active, hj, hsi, hsx, hsp, ⟨psk, hpsk, hndk, hmemk⟩, new, hsS, hnew, hall, hwork⟩
    simp only at hj hsi hsx hsp hpsk hndk hmemk hsS hnew hall hwork ⊢
    unfold eval.machine.scan_items_loop.body
    by_cases hlt : j < Slice.len ts
    · have hj' : j.val < ts.val.length := by simpa using hlt
      simp only [not_le.mpr hlt, ite_false]
      step as ⟨t, ht⟩
      have htm : t ∈ ts.val := by rw [ht]; exact List.getElem_mem hj'
      have hpend : ∀ {β : Type} (f : Usize → Option β), (ts.val.take (j.val + 1)).filterMap f =
          (ts.val.take j.val).filterMap f ++ (f t).toList := by
        intro β f
        rw [scan_take_succ_filterMap f ts.val j.val hj', ← ht]
      rcases hts t htm with ⟨e, f, hc⟩ | ⟨v, hc⟩
      · rw [element_pending heap t e f hc, bind_ok]
        have hrd : readyOf heap t = none := by simp [readyOf, hc]
        have hpo : pendingOf heap t = some ⟨f, e⟩ := by simp [pendingOf, hc]
        by_cases hop : of_place = true
        · subst hop
          obtain ⟨π, hπpl, hπ⟩ := hplmem (j.val + 1) ⟨f, e⟩ (by
            simp only [pendIn, ite_true, hpend, hpo, Option.toList_some]
            exact List.mem_append_right _ (List.mem_singleton_self _))
          have hroom : π ∉ psk → psk.length + 2 ≤ Usize.max := by
            intro hout
            have := hProom (psk ++ [π]) (scan_nodup_snoc hndk hout) (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · rcases (hmemk x).mp hx with h | ⟨p, hp, hpx⟩
                · exact Or.inl h
                · obtain ⟨π', hπ', hpπ'⟩ := hplmem j.val p hp
                  exact Or.inr (placeFun hpπ' hpx ▸ hπ')
              · simp only [List.mem_singleton] at hx; subst hx; exact Or.inr hπpl)
            simp only [List.length_append, List.length_singleton] at this
            omega
          have few := hProom psk hndk (by
            intro x hx
            rcases (hmemk x).mp hx with h | ⟨p,hp,hpx⟩
            · exact Or.inl h
            obtain ⟨π',hπ',hpπ'⟩ := hplmem j.val p hp
            exact Or.inr (placeFun hpπ' hpx ▸ hπ'))
          refine spec_bind (add_element_pending_spec w host active hn hw s e f hpsk few hπ hroom) ?_
          rintro ⟨result,s2,next⟩ post
          cases result
          case Err reason =>
            simp [ScanWriter.Returns, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
            exact post
          obtain ⟨alive,hi2,hx2,hs2,hw2,hadd⟩ := post
          simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

          obtain ⟨j1, hj1e, hj1v⟩ := HeapSpec.usize_add_ok (x := j) (y := 1#usize) (by have := ts.property; simp; omega)
          have hj1 : j1.val = j.val + 1 := by rw [hj1v]; simp
          rw [hj1e, bind_ok, spec_ok]
          dsimp only
          have hmemj : ∀ x, (∃ p ∈ pendIn heap true ts.val j1.val, PlaceRep nodes heap p x) ↔
              (∃ p ∈ pendIn heap true ts.val j.val, PlaceRep nodes heap p x) ∨ x = π := by
            intro x
            simp only [pendIn, ite_true, hj1, hpend, hpo, Option.toList_some, List.mem_append,
              List.mem_singleton]
            constructor
            · rintro ⟨p, hp | rfl, hpx⟩
              · exact Or.inl ⟨p, hp, hpx⟩
              · exact Or.inr (placeFun hpx hπ)
            · rintro (⟨p, hp, hpx⟩ | rfl)
              · exact ⟨p, Or.inl hp, hpx⟩
              · exact ⟨_, Or.inr rfl, hπ⟩
          have hreadyj : (ts.val.take j1.val).filterMap (readyOf heap) =
              (ts.val.take j.val).filterMap (readyOf heap) := by
            rw [hj1, hpend, hrd]; simp
          refine ⟨alive, by omega, by rw [hi2, hsi], by rw [hx2, hsx], fun h => absurd h (by simp), ?_,
            ⟨new, by unfold SeenOk; rw [hs2, hw2]; exact hsS, by rw [hreadyj]; exact hnew,
              by rw [hreadyj]; exact hall, by rw [hw2]; exact hwork⟩, by omega⟩
          rcases hadd with ⟨hp2, hin⟩ | ⟨hout, hps2⟩
          · refine ⟨psk, by rw [hp2]; exact hpsk, hndk, fun x => ?_⟩
            rw [hmemk x, hmemj x]
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · rintro (h | h | rfl)
              · exact Or.inl h
              · exact Or.inr h
              · exact hmemk _ |>.mp hin
          · refine ⟨psk ++ [π], hps2, scan_nodup_snoc hndk hout, fun x => ?_⟩
            rw [List.mem_append, hmemk x, hmemj x, List.mem_singleton]
            exact or_assoc
        · have hop' : of_place = false := by simpa using hop
          subst hop'
          unfold eval.machine.add_element
          simp only [Bool.false_eq_true, ite_false, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
          obtain ⟨j1, hj1e, hj1v⟩ := HeapSpec.usize_add_ok (x := j) (y := 1#usize) (by have := ts.property; simp; omega)
          have hj1 : j1.val = j.val + 1 := by rw [hj1v]; simp
          rw [hj1e, bind_ok, spec_ok]
          dsimp only
          have hreadyj : (ts.val.take j1.val).filterMap (readyOf heap) =
              (ts.val.take j.val).filterMap (readyOf heap) := by
            rw [hj1, hpend, hrd]; simp
          refine ⟨active, by omega, hsi, hsx, fun _ => hsp rfl, ⟨psk, hpsk, hndk, fun x => ?_⟩, ⟨new, hsS,
            by rw [hreadyj]; exact hnew, by rw [hreadyj]; exact hall, hwork⟩, by omega⟩
          rw [hmemk x]
          simp [pendIn]
      · rw [element_ready heap t v hc, bind_ok]
        have hrd : readyOf heap t = some v := by simp [readyOf, hc]
        have hpo : pendingOf heap t = none := by simp [pendingOf, hc]
        have hvN : v.val < N := hpv v (List.mem_filterMap.mpr ⟨t, htm, hrd⟩)
        refine spec_bind (add_element_ready_spec N hN w host active s v of_place hvN hsS) ?_
        rintro ⟨result,s2,next⟩ post
        cases result
        case Err reason =>
          simp [ScanWriter.Returns, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
          exact post
        obtain ⟨alive,hp2,hi2,hx2,new2,hnew2,hsS2,hwork2⟩ := post
        simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

        obtain ⟨j1, hj1e, hj1v⟩ := HeapSpec.usize_add_ok (x := j) (y := 1#usize) (by have := ts.property; simp; omega)
        have hj1 : j1.val = j.val + 1 := by rw [hj1v]; simp
        rw [hj1e, bind_ok, spec_ok]
        dsimp only
        have hreadyj : (ts.val.take j1.val).filterMap (readyOf heap) =
            (ts.val.take j.val).filterMap (readyOf heap) ++ [v] := by
          rw [hj1, hpend, hrd]; simp
        have hpendj : pendIn heap of_place ts.val j1.val = pendIn heap of_place ts.val j.val := by
          unfold pendIn
          split
          · rw [hj1, hpend, hpo]; simp
          · rfl
        refine ⟨alive, by omega, by rw [hi2, hsi], by rw [hx2, hsx], fun h => by rw [hp2, hsp h],
          ⟨psk, by rw [hp2]; exact hpsk, hndk, fun x => by rw [hpendj]; exact hmemk x⟩,
          ⟨new ++ new2, by rw [← List.append_assoc]; exact hsS2, ?_, ?_, by rw [hwork2, hwork]; simp⟩,
          by omega⟩
        · intro y hy
          rw [hreadyj]
          rcases List.mem_append.mp hy with hy | hy
          · exact ⟨List.mem_append_left _ (hnew y hy).1, (hnew y hy).2⟩
          · rcases hnew2 with ⟨rfl, -⟩ | ⟨rfl, hout⟩
            · simp at hy
            · simp only [List.mem_singleton] at hy
              subst hy
              exact ⟨by simp, fun h => hout (List.mem_append_left _ h)⟩
        · intro y hy
          rw [hreadyj] at hy
          rcases List.mem_append.mp hy with hy | hy
          · rw [← List.append_assoc]; exact List.mem_append_left _ (hall y hy)
          · simp only [List.mem_singleton] at hy
            subst hy
            rcases hnew2 with ⟨rfl, hin⟩ | ⟨rfl, -⟩
            · simpa using hin
            · simp
    · have hj' : ts.val.length ≤ j.val := by simpa using hlt
      simp only [le_of_not_gt hlt, ite_true, spec_ok, ScanWriter.Returns]
      have hjn : j.val = ts.val.length := by omega
      rw [hjn, List.take_length] at hnew hall
      refine ⟨active, hsi, hsx, hsp, ⟨psk, hpsk, hndk, fun x => ?_⟩, new, hsS, hnew, hall, hwork⟩
      rw [hmemk x, hjn]
      constructor
      · rintro (h | ⟨p, hp, hpx⟩)
        · exact Or.inl h
        · obtain ⟨π', hπ', hpπ'⟩ := hplmem _ p hp
          exact Or.inr (placeFun hpπ' hpx ▸ hπ')
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Lemma.Ir.FFold.forall₂_right_mem hpl h)
  · refine ⟨live, by simp, rfl, rfl, fun _ => rfl, ⟨ps, hP, hpnd, fun x => ?_⟩, [], by simpa using hS,
      by simp, by simp, by simp⟩
    simp [pendIn]

theorem scan_rows_loop_spec (N : Nat) (hN : N < Usize.max)
    (w : ScanWriter M N) (state : M) (live : w.live state) (scan : eval.machine.Scan)
    (rows : Slice eval.heap.Row) (hrows : ∀ r ∈ rows.val, r.instance.val < N) (hI : InstsOk scan N) :
    eval.machine.scan_rows_loop w.table scan rows state 0#usize ⦃ z => w.Returns z fun r =>
      r.places = scan.places ∧ r.seen = scan.seen ∧ r.work = scan.work ∧ InstsOk r N ∧
      ∀ y, y ∈ r.instances.val ↔ y ∈ scan.instances.val ∨ y ∈ rows.val.map (·.instance) ⦄ := by
  unfold eval.machine.scan_rows_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.machine.Scan × M × Usize) => rows.val.length - q.2.2.val)
    (inv := fun q => w.live q.2.1 ∧ q.2.2.val ≤ rows.val.length ∧ q.1.places = scan.places ∧
      q.1.seen = scan.seen ∧ q.1.work = scan.work ∧ InstsOk q.1 N ∧
      ∀ y, y ∈ q.1.instances.val ↔ y ∈ scan.instances.val ∨
        y ∈ (rows.val.take q.2.2.val).map (·.instance))
  · rintro ⟨s, host, j⟩ ⟨active, hj, hp, hs, hw, hI1, hmem⟩
    simp only at hj hp hs hw hI1 hmem ⊢
    unfold eval.machine.scan_rows_loop.body
    by_cases hlt : j < Slice.len rows
    · have hj' : j.val < rows.val.length := by simpa using hlt
      simp only [not_le.mpr hlt, ite_false]
      step as ⟨r, hr⟩
      have hrm : r ∈ rows.val := by rw [hr]; exact List.getElem_mem hj'
      refine spec_bind (add_instance_spec N hN w host active s r.instance (hrows r hrm) hI1) ?_
      rintro ⟨result,s2,next⟩ post
      cases result
      case Err reason =>
        simp [ScanWriter.Returns, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        exact post
      obtain ⟨alive,hp2,hs2,hw2,hI2,hmem2⟩ := post
      simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

      obtain ⟨j1, hj1e, hj1v⟩ := HeapSpec.usize_add_ok (x := j) (y := 1#usize) (by have := rows.property; simp; omega)
      have hj1 : j1.val = j.val + 1 := by rw [hj1v]; simp
      rw [hj1e, bind_ok, spec_ok]
      dsimp only
      have htake : (rows.val.take j1.val).map (·.instance) =
          (rows.val.take j.val).map (·.instance) ++ [r.instance] := by
        rw [hj1, List.take_add_one, List.getElem?_eq_getElem hj', ← hr]; simp
      refine ⟨alive, by omega, by rw [hp2, hp], by rw [hs2, hs], by rw [hw2, hw], hI2, fun y => ?_,
        by omega⟩
      rw [hmem2 y, hmem y, htake, List.mem_append, List.mem_singleton]
      tauto
    · have hj' : rows.val.length ≤ j.val := by simpa using hlt
      simp only [le_of_not_gt hlt, ite_true, spec_ok, ScanWriter.Returns]
      have hjn : j.val = rows.val.length := by omega
      refine ⟨active, hp, hs, hw, hI1, fun y => ?_⟩
      rw [hmem y, hjn, List.take_length]
  · exact ⟨live, by simp, rfl, rfl, rfl, hI, fun y => by simp⟩

theorem absorb_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (N : Nat) (hN : N < Usize.max)
    (w : ScanWriter M N) (state : M) (live : w.live state)
    (scan : eval.machine.Scan) (x : Usize) (of_place : Bool) (cell : eval.heap.Cell)
    (hx : heap.cells.val[x.val]? = some cell) (hsp : HeapSpec.CellSpans heap cell)
    (hth : ∀ s, cell = .List s → ∀ t ∈ spanOf heap.ids.val s, IsThunk heap t)
    {ps pl : List Place} (hP : PlaceSetRep nodes heap scan.places ps) (hpnd : ps.Nodup)
    (hpl : List.Forall₂ (PlaceRep nodes heap) (partsOf heap of_place cell).1 pl)
    (hProom : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps ∨ π ∈ pl) → l.length ≤ N)
    (hI : InstsOk scan N) (hpI : ∀ y ∈ (partsOf heap of_place cell).2.2, y.val < N)
    {S : List Usize} (hS : SeenOk scan N S) (hpv : ∀ y ∈ (partsOf heap of_place cell).2.1, y.val < N) :
    eval.machine.absorb w.table w.slot w.search heap scan x of_place state ⦃ z => w.Returns z fun r =>
      (∃ ps', PlaceSetRep nodes heap r.places ps' ∧ ps'.Nodup ∧ ∀ π, π ∈ ps' ↔ π ∈ ps ∨ π ∈ pl) ∧
      (of_place = false → r.places = scan.places) ∧ InstsOk r N ∧
      (∀ y, y ∈ r.instances.val ↔ y ∈ scan.instances.val ∨ y ∈ (partsOf heap of_place cell).2.2) ∧
      ∃ new, SeenOk r N (S ++ new) ∧
        (∀ y ∈ new, y ∈ (partsOf heap of_place cell).2.1 ∧ y ∉ S) ∧
        (∀ y ∈ (partsOf heap of_place cell).2.1, y ∈ S ++ new) ∧
        idsOf r.work = idsOf scan.work ++ new ⦄ := by
  unfold eval.machine.absorb
  rw [given_index_cell heap x _ hx, bind_ok]
  -- the cells that hold nothing for the sweep keep the walk
  have hnone : (partsOf heap of_place cell) = ([], [], []) →
      (ok (.Ok (),scan,state) : Result (core.result.Result Unit eval.storage.Stop × eval.machine.Scan × M)) ⦃ z => w.Returns z fun r =>
      (∃ ps', PlaceSetRep nodes heap r.places ps' ∧ ps'.Nodup ∧ ∀ π, π ∈ ps' ↔ π ∈ ps ∨ π ∈ pl) ∧
      (of_place = false → r.places = scan.places) ∧ InstsOk r N ∧
      (∀ y, y ∈ r.instances.val ↔ y ∈ scan.instances.val ∨ y ∈ (partsOf heap of_place cell).2.2) ∧
      ∃ new, SeenOk r N (S ++ new) ∧
        (∀ y ∈ new, y ∈ (partsOf heap of_place cell).2.1 ∧ y ∉ S) ∧
        (∀ y ∈ (partsOf heap of_place cell).2.1, y ∈ S ++ new) ∧
        idsOf r.work = idsOf scan.work ++ new ⦄ := by
    intro h0
    rw [h0] at hpl ⊢
    cases hpl
    rw [spec_ok]
    exact ⟨live, ⟨ps, hP, hpnd, fun π => by simp⟩, fun _ => rfl, hI, fun y => by simp, [],
      by rw [List.append_nil]; exact hS, by simp, by simp, by simp⟩
  cases cell with
  | List s =>
    dsimp only
    have hids : eval.heap.Heap.ids_of heap s ⦃ r => r.val = spanOf heap.ids.val s ⦄ := by
      unfold eval.heap.Heap.ids_of
      exact range_of_deref_spec heap.ids s hsp
    step with hids as ⟨ts, hts⟩
    have hpl' : List.Forall₂ (PlaceRep nodes heap) (pendIn heap of_place ts.val ts.val.length) pl := by
      unfold pendIn
      rw [List.take_length, hts]
      exact hpl
    have h0 := scan_items_loop_spec hn hw N hN w state live scan of_place ts
      (fun t ht => hth s rfl t (hts ▸ ht)) (by rw [hts]; exact hpv) hP hpnd hpl' hProom hS
    refine spec_mono h0 ?_
    rintro ⟨result,r,next⟩ done
    cases result
    case Err => exact done
    refine ⟨done.1, ?_⟩
    obtain ⟨hri, hrx, hrp, hps', new, hsS, hnew, hall, hwork⟩ := done.2
    refine ⟨hps', hrp, by rw [InstsOk, hri, hrx]; exact hI, fun y => by rw [hri]; simp [partsOf],
      new, hsS, ?_, ?_, hwork⟩
    · intro y hy
      have := hnew y hy
      rw [hts] at this
      exact this
    · intro y hy
      apply hall y
      rw [hts]
      exact hy
  | Inst j =>
    dsimp only
    have hj : j.val < N := hpI j (by simp [partsOf])
    refine spec_mono (add_instance_spec N hN w state live scan j hj hI) ?_
    rintro ⟨result,r,next⟩ done
    cases result
    case Err => exact done
    refine ⟨done.1, ?_⟩
    obtain ⟨hrp, hrs, hrw, hI2, hmem⟩ := done.2
    cases hpl
    refine ⟨⟨ps, by rw [hrp]; exact hP, hpnd, fun π => by simp⟩, fun _ => hrp, hI2,
      fun y => by rw [hmem y]; simp [partsOf], [], by rw [List.append_nil, SeenOk, hrs, hrw]; exact hS,
      by simp, by simp [partsOf], by rw [hrw]; simp⟩
  | Keyed r vs =>
    dsimp only
    have hrs : eval.heap.Heap.rows_of heap r ⦃ q => q.val = spanOf heap.rows.val r ⦄ := by
      unfold eval.heap.Heap.rows_of
      exact range_of_deref_spec heap.rows r hsp.1
    step with hrs as ⟨rows, hrows⟩
    have hrl : ∀ q ∈ rows.val, q.instance.val < N := by
      intro q hq
      exact hpI q.instance (by simp only [partsOf]; rw [← hrows]; exact List.mem_map_of_mem hq)
    refine spec_mono (scan_rows_loop_spec N hN w state live scan rows hrl hI) ?_
    rintro ⟨result,q,next⟩ done
    cases result
    case Err => exact done
    refine ⟨done.1, ?_⟩
    obtain ⟨hqp, hqs, hqw, hI2, hmem⟩ := done.2
    cases hpl
    refine ⟨⟨ps, by rw [hqp]; exact hP, hpnd, fun π => by simp⟩, fun _ => hqp, hI2,
      fun y => by rw [hmem y, hrows]; simp [partsOf], [], by rw [List.append_nil, SeenOk, hqs, hqw]; exact hS,
      by simp, by simp [partsOf], by rw [hqw]; simp⟩
  | _ => exact hnone (by simp [partsOf])

end Lemma.Machine
