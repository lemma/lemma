module
public import Proofs.Steps.KeyedConflict
public import Proofs.CommonRust
public import Proofs.Heap.Intern

/-! `conflict_rows` of `engine/src/core/eval/keyed.rs`: the indexes of the rows whose key conflicts with
the key of another row, in order (`kd_conflict_rows_spec`); their keys are `conflictKeys`
(`kd_conflictKeys_eq`). The members of each group that conflict are marked by `group_marks`
(`kd_marks_loop_spec`), and the marked rows are then listed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.TableSpec

namespace Lemma.Proofs

open Lemma.Ir

/-! ## The marks of the groups -/

/-- The keys of the rows `a` and `b` conflict. -/
def kdC (rl : List (Instance × List Value)) (a b : Nat) : Prop :=
  Conflict (kdKeyOf rl a) (kdKeyOf rl b)

/-- The kept rows `K` in groups, as the second loop of `conflict_rows` leaves them. -/
structure KdGroupsOk (rl : List (Instance × List Value)) (marks : eval.table.KeyTable)
    (K : List Nat) (gs : List (List Nat)) : Prop where
  nodup : K.Nodup
  kept : ∀ m ∈ K, KdKept rl m
  marksOk : KdMarksOk rl marks rl.length
  ne : ∀ l ∈ gs, l ≠ []
  perm : gs.flatten.Perm K
  same : ∀ g < gs.length, ∀ m ∈ gs.getD g [], kdSame rl marks (kdFirst gs g) m
  apart : ∀ g g', g < gs.length → g' < gs.length → g ≠ g' →
    ¬ kdSame rl marks (kdFirst gs g) (kdFirst gs g')

/-- The members of the groups before `g`. -/
def kdBefore (gs : List (List Nat)) (g : Nat) (x : Nat) : Prop := ∃ g' < g, x ∈ gs.getD g' []

theorem kd_mem_flatten_getD {gs : List (List Nat)} {g : Nat} {x : Nat} (hx : x ∈ gs.getD g []) :
    x ∈ gs.flatten := by
  by_cases hg : g < gs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some] at hx
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hg, hx⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hx
    simp at hx

theorem kd_groupsOk_mem {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {K : List Nat} {gs : List (List Nat)} (H : KdGroupsOk rl marks K gs) {g x : Nat}
    (hx : x ∈ gs.getD g []) : KdKept rl x :=
  H.kept x (H.perm.subset (kd_mem_flatten_getD hx))

/-- Two groups have no member in common, and no group has a member twice. -/
theorem kd_groupsOk_disjoint {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {K : List Nat} {gs : List (List Nat)} (H : KdGroupsOk rl marks K gs) :
    (∀ l ∈ gs, l.Nodup) ∧ ∀ g g', g < gs.length → g' < gs.length → g ≠ g' →
      ∀ x, x ∈ gs.getD g [] → x ∉ gs.getD g' [] := by
  have hnd := List.nodup_flatten.mp (H.perm.nodup_iff.mpr H.nodup)
  refine ⟨hnd.1, fun g g' hg hg' hne x hx hx' => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some] at hx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg', Option.getD_some] at hx'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (List.pairwise_iff_getElem.mp hnd.2 g g' hg hg' h) hx hx'
  · exact (List.pairwise_iff_getElem.mp hnd.2 g' g hg' hg h) hx' hx

theorem kd_marked_mem {marks : eval.table.KeyTable} {len k : Nat} (hk : k < len)
    (hm : kdMarked marks len k = true) : k ∈ (List.range len).filter (kdMarked marks len) := by
  rw [List.mem_filter, List.mem_range]
  exact ⟨hk, decide_eq_true hm⟩

/-- `group_marks` on the group `g`: its members whose key conflicts with the key of another
member are marked. -/
theorem kd_group_step_checked {M : Type} {c : Merge.SortHost M}
    {prior : List Ir.Execution.Event} {state : M} {limit : Nat} (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    {marks : eval.table.KeyTable} {K : List Nat} (groups : alloc.vec.Vec (alloc.vec.Vec Usize))
    (H : KdGroupsOk rl marks K (kdGs groups.val)) (g : Nat) (hg : g < groups.val.length)
    (ranges : alloc.vec.Vec Usize) (len : Nat)
    (hlen : len = (kdKeyOf rl (kdFirst (kdGs groups.val) g)).length)
    (hr : ranges.val.map (·.val) = (List.range len).filter (kdMarked marks len))
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length)
    (small : rows.val.length ≤ limit) (live : c.Live limit prior state) :
    eval.keyed.try_group_marks c.limbs c.slots heap rows vs (alloc.vec.Vec.deref groups.val[g])
      (alloc.vec.Vec.deref ranges) marked state ⦃ result =>
      c.Marked limit prior (fun r =>
        KdSet marked.val r.val (fun x => x ∈ (kdGs groups.val).getD g [] ∧
          ∃ j ∈ (kdGs groups.val).getD g [], j ≠ x ∧ kdC rl x j)) result ⦄ := by
  have hn := kd_rowsRep_length hrows
  set gs := kdGs groups.val with hgs
  have hgl : g < gs.length := by simp [gs, kdGs, hg]
  have hms : (alloc.vec.Vec.deref groups.val[g]).val.map (·.val) = gs.getD g [] := by
    simp [gs, kdGs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
  have hmem : ∀ m ∈ gs.getD g [], KdKept rl m ∧ kdSame rl marks (kdFirst gs g) m ∧
      (kdKeyOf rl m).length = len := by
    intro m hm
    have hs := H.same g hgl m hm
    exact ⟨kd_groupsOk_mem H hm, hs, by rw [hlen]; exact hs.1.symm⟩
  have hpair : ∀ m ∈ gs.getD g [], ∀ m' ∈ gs.getD g [], kdSame rl marks m m' := by
    intro m hm m' hm'
    exact kd_same_trans (kd_same_symm (hmem m hm).2.1) (hmem m' hm').2.1
  obtain ⟨hndl, -⟩ := kd_groupsOk_disjoint H
  have hrl : (alloc.vec.Vec.deref ranges).val.map (·.val) =
      (List.range len).filter (kdMarked marks len) := by simpa using hr
  have hnd : ((alloc.vec.Vec.deref groups.val[g]).val.map (·.val)).Nodup := by
    rw [hms, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl, Option.getD_some]
    exact hndl _ (List.getElem_mem hgl)
  have bounded : ∀ m ∈ (alloc.vec.Vec.deref groups.val[g]).val.map (·.val), m < rows.val.length := by
    intro m hm
    rw [hms] at hm
    rw [hn]; exact (kd_groupsOk_mem H hm).1
  have within := (HeapSpec.nodup_length_le_of_lt hnd bounded).trans small
  rw [List.length_map] at within
  apply spec_mono (kd_group_marks_checked heap rows vs rl hrows (alloc.vec.Vec.deref groups.val[g])
    (alloc.vec.Vec.deref ranges) (kdC rl) ?_ ?_ ?_ hnd bounded marked hml within live)
  · intro r hr'
    rw [hms] at hr'
    exact hr'
  · intro p hp m hm
    have hpm := List.mem_map_of_mem (f := fun u : Usize => u.val) hp
    rw [hrl,List.mem_filter,List.mem_range] at hpm
    have hm' : m.val ∈ gs.getD g [] := by
      rw [← hms]; exact List.mem_map_of_mem hm
    obtain ⟨hk, -, hl⟩ := hmem m.val hm'
    refine ⟨by rw [hn]; exact hk.1, by rw [hl]; exact hpm.1, ?_⟩
    unfold kdPart
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hpm.1),
      Option.getD_some]
    exact hk.2 _ (List.getElem_mem _)
  · intro h0 m hm m' hm' _
    rw [hms] at hm hm'
    apply kd_conflict_of_same (hpair m hm m' hm')
    intro k hka hkb hmk
    have hk : k < len := by rw [← (hmem m' hm').2.2]; exact hkb
    rw [(hmem m' hm').2.2] at hmk
    have := kd_marked_mem hk hmk
    rw [← hrl, h0] at this
    simp at this
  · intro m hm m' hm' _
    rw [hms] at hm hm'
    have hl := (hmem m hm).2.2
    have hl' := (hmem m' hm').2.2
    unfold kdC
    rw [kd_conflict_iff_same (hpair m hm m' hm')]
    constructor
    · intro hc p hp
      have hpm := List.mem_map_of_mem (f := fun u : Usize => u.val) hp
      rw [hrl,List.mem_filter,List.mem_range] at hpm
      have := hc p.val (by omega) (by omega) (by rw [hl']; simpa using hpm.2)
      unfold kdPart
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact this
    · intro hc k hka hkb hmk
      rw [hl'] at hmk
      have hkm := kd_marked_mem (by omega : k < len) hmk
      rw [← hrl] at hkm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hkm
      have hit := hc p hp
      unfold kdPart at hit
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hit
      exact hit

theorem kd_before_all {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {K : List Nat} {gs : List (List Nat)} (H : KdGroupsOk rl marks K gs) (x : Nat) :
    kdBefore gs gs.length x ↔ x ∈ K := by
  constructor
  · rintro ⟨g, -, hx⟩
    exact H.perm.subset (kd_mem_flatten_getD hx)
  · intro hx
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp (H.perm.symm.subset hx)
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hl
    exact ⟨g, hg, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]; exact hxl⟩

/-- The members of the groups before `g` whose key conflicts with the key of another member of
their group. -/
def kdMarkedBefore (rl : List (Instance × List Value)) (gs : List (List Nat)) (g : Nat)
    (x : Nat) : Prop :=
  ∃ g' < g, x ∈ gs.getD g' [] ∧ ∃ j ∈ gs.getD g' [], j ≠ x ∧ kdC rl x j

open Merge Lemma.Ir.Execution

variable {M : Type} {c : GroupHost M} {prior : List Event} {state : M}

/-- The fourth loop of `conflict_rows`: the members of each group whose key conflicts with the
key of another member are marked. -/
theorem kd_marks_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    {marks : eval.table.KeyTable} (hwm : WfKeyTable marks) {K : List Nat}
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize)) (H : KdGroupsOk rl marks K (kdGs groups.val))
    (marked : alloc.vec.Vec Bool) (hml : marked.val.length = rows.val.length)
    (here : Active c.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.mark_groups_loop1 c.buffer c.sort.limbs c.sort.slots heap rows vs marks groups state
      marked 0#usize ⦃ result => c.Post (max rows.val.length vs.val.length) prior (fun r =>
      KdSet marked.val r.val (kdMarkedBefore rl (kdGs groups.val) groups.val.length)) result ⦄ := by
  have hGl : (kdGs groups.val).length = groups.val.length := by simp [kdGs]
  unfold eval.keyed.mark_groups_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : M × alloc.vec.Vec Bool × Usize) => groups.val.length - s.2.2.val)
    (inv := fun s => Active c.sort (max rows.val.length vs.val.length) prior s.1 ∧ s.2.2.val ≤ groups.val.length ∧
      KdSet marked.val s.2.1.val (kdMarkedBefore rl (kdGs groups.val) s.2.2.val))
  · rintro ⟨current, mk, g⟩ ⟨active, hg, hset⟩
    simp only at active hg hset ⊢
    unfold eval.keyed.mark_groups_loop1.body
    by_cases hlt : ¬ g ≥ alloc.vec.Vec.len groups
    · have hlt' : g.val < groups.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hgs : g.val < (kdGs groups.val).length := by omega
      have hne : groups.val[g.val].val ≠ [] := by
        have := H.ne _ (List.getElem_mem hgs)
        simpa [kdGs] using this
      have hv0 : 0 < groups.val[g.val].val.length := List.length_pos_iff.mpr hne
      have hfirst : groups.val[g.val].val[0].val = kdFirst (kdGs groups.val) g.val := by
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
        simp [kdFirst, kdGs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', hal]
      have hfk : KdKept rl (kdFirst (kdGs groups.val) g.val) := by
        apply kd_groupsOk_mem H (g := g.val)
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
        simp [kdFirst, kdGs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', hal]
      have hfn : groups.val[g.val].val[0].val < rows.val.length := by
        rw [hfirst, kd_rowsRep_length hrows]; exact hfk.1
      step as ⟨v, hv⟩
      subst hv
      step as ⟨i1, hi1⟩
      subst hi1
      step as ⟨r, hr⟩
      rw [hr]
      step with kd_key_of_rep rows vs rl hrows _ hfn as ⟨s, hs⟩
      have hsl : s.val.length = (kdKeyOf rl (kdFirst (kdGs groups.val) g.val)).length := by
        rw [← hfirst]; simpa using hs.length_eq
      have bound := kd_key_width hrows _ hfn
      rw [List.length_map,hfirst] at bound
      obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
        (kd_range_places_checked (host := c.toKeyHost) marks hwm (Slice.len s)
        (max_le rows.property vs.property) (kd_mark_limit (by change s.val.length ≤ _; omega)) active)
      rw [call]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,KeyHost.Post] using post
      | Ok ranges =>
      obtain ⟨there,hranges⟩ := post
      simp only [bind_ok]
      have hdm : lift (alloc.vec.Vec.deref_mut mk) =
          ok (mk.slice, fun s => ({ slice := s } : alloc.vec.Vec Bool)) := rfl
      rw [hdm, bind_ok]
      have hmk : mk.slice.val.length = rows.val.length := by
        rw [← hml]; exact hset.1
      obtain ⟨u,⟨s4,call,ready,hs4⟩ | ⟨reason,dst,call,stop⟩⟩ :=
        c.sweep there (fun live => kd_group_step_checked (c := c.sort) heap rows vs rl hrows
          groups H g.val hlt' ranges (Slice.len s).val (by simp [hsl]) hranges mk.slice hmk
          (le_max_left _ _) live)
      case inr =>
        simp [call,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,KeyHost.Post]
        exact stop
      simp only [call,uncurry,bind_ok]
      step as ⟨g1, hg1⟩
      refine ⟨ready,by omega, ?_, by omega⟩
      have hv : (({ slice := s4 } : alloc.vec.Vec Bool)).val = s4.val := rfl
      rw [hv, hg1]
      refine kd_set_congr (kd_set_trans hset hs4) (fun x => ?_)
      unfold kdMarkedBefore
      constructor
      · rintro (⟨g', hg', h⟩ | h)
        · exact ⟨g', by omega, h⟩
        · exact ⟨g.val, by omega, h⟩
      · rintro ⟨g', hg', h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hg' | rfl
        · exact Or.inl ⟨g', hg', h⟩
        · exact Or.inr h
    · have hge : ¬ g.val < groups.val.length := by scalar_tac
      simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have hge' : g.val = groups.val.length := by omega
      rw [hge'] at hset
      exact ⟨active,hset⟩
  · exact ⟨here,by simp, kd_set_refl _ (fun x ⟨g', hg', _⟩ => by simp at hg')⟩

/-- The third loop of `conflict_rows`: no row marked. -/
theorem kd_unmarked_spec (rows : Slice eval.heap.Row) :
    eval.keyed.mark_groups_loop0 rows (alloc.vec.Vec.new Bool) 0#usize ⦃ r =>
      r.val = List.replicate rows.val.length false ⦄ := by
  unfold eval.keyed.mark_groups_loop0
  have hmax := rows.property
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Bool × Usize) => rows.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ rows.val.length ∧ s.1.val = List.replicate s.2.val false)
  · rintro ⟨mk, i⟩ ⟨hi, hmk⟩
    unfold eval.keyed.mark_groups_loop0.body
    simp only at hi hmk ⊢
    by_cases hlt : i < Slice.len rows
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < rows.val.length := by scalar_tac
      have hl : mk.val.length < Usize.max := by rw [hmk]; simp; omega
      step as ⟨mk1, hmk1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hmk1, hmk, hi2, List.replicate_succ']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = rows.val.length := by scalar_tac
      rw [hmk, this]
  · simp [alloc.vec.Vec.new]

theorem kd_mark_groups_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    {marks : eval.table.KeyTable} (hwm : WfKeyTable marks) {K : List Nat}
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize)) (H : KdGroupsOk rl marks K (kdGs groups.val))
    (here : Active c.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.mark_groups c.buffer c.sort.limbs c.sort.slots c.flags heap rows vs marks groups state
      ⦃ r => c.Post (max rows.val.length vs.val.length) prior (fun dst => KdSet (List.replicate rows.val.length false)
        dst.val (kdMarkedBefore rl (kdGs groups.val) groups.val.length)) r ⦄ := by
  unfold eval.keyed.mark_groups
  obtain ⟨⟨res,u⟩,call,post⟩ := spec_imp_exists
    (c.unmarked here (Slice.len rows) (by simp))
  dsimp only
  rw [call]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KeyHost.Post] using post
  | Ok empty =>
  obtain ⟨reserved,eq⟩ := post
  simp only [bind_ok]
  subst empty
  step with kd_unmarked_spec rows as ⟨marked, hmarked⟩
  rw [← hmarked]
  exact kd_marks_loop_spec (c := c) heap rows vs rl hrows hwm groups H marked
    (by rw [hmarked, List.length_replicate]) reserved

/-- The last loop of `conflict_rows`: the indexes of the marked rows, in order. -/
theorem kd_collect_spec (marked : alloc.vec.Vec Bool)
    {limit : Nat} (small : marked.val.length ≤ limit) (room : limit ≤ Usize.max)
    (here : Active c.sort limit prior state) :
    eval.keyed.try_conflict_rows_loop c.buffer state marked
      (alloc.vec.Vec.new Usize) 0#usize ⦃ result => c.Post limit prior (fun r =>
      r.val.map (·.val) = (List.range marked.val.length).filter
        (fun i => marked.val[i]? == some true)) result ⦄ := by
  unfold eval.keyed.try_conflict_rows_loop
  have hmax := marked.property
  apply loop.spec_decr_nat
    (measure := fun (s : M × alloc.vec.Vec Usize × Usize) => marked.val.length - s.2.2.val)
    (inv := fun s => Active c.sort limit prior s.1 ∧ s.2.2.val ≤ marked.val.length ∧
      s.2.1.val.map (·.val) = (List.range s.2.2.val).filter (fun i => marked.val[i]? == some true))
  · rintro ⟨current, out, i⟩ ⟨active, hi, hout⟩
    unfold eval.keyed.try_conflict_rows_loop.body
    simp only at active hi hout ⊢
    by_cases hlt : ¬ i ≥ alloc.vec.Vec.len marked
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < marked.val.length := by scalar_tac
      rw [Lemma.Link.Meas.vindex_eq marked i hlt', bind_ok]
      have hol : out.val.length ≤ i.val := by
        have := congrArg List.length hout
        rw [List.length_map] at this
        rw [this]
        exact (List.length_filter_le _ _).trans (by simp)
      by_cases hb : marked.val[i.val] = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨out1,push,hout1⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec out i (by omega))
        obtain ⟨next,⟨write,ready⟩ | ⟨reason,write,stop⟩⟩ := c.store active (by omega) (by omega) push
        case inr =>
          simp [write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,KeyHost.Post]
          exact stop
        simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨i2, hi2⟩
        refine ⟨ready,by omega, ?_, by omega⟩
        rw [hout1, hi2, List.range_succ, List.filter_append, List.map_append, hout]
        simp [List.getElem?_eq_getElem hlt', hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i2, hi2⟩
        refine ⟨active,by omega, ?_, by omega⟩
        rw [hi2, List.range_succ, List.filter_append, hout]
        simp [List.getElem?_eq_getElem hlt', hb]
    · have hge : ¬ i.val < marked.val.length := by scalar_tac
      simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have : i.val = marked.val.length := by omega
      refine ⟨active,?_⟩
      rw [← this]; exact hout
  · exact ⟨here,by simp [alloc.vec.Vec.new]⟩

/-- Rows whose keys conflict are kept. -/
theorem kd_kept_of_conflict {rl : List (Instance × List Value)} {a b : Nat}
    (ha : a < rl.length) (hb : b < rl.length) (h : kdC rl a b) : KdKept rl a ∧ KdKept rl b := by
  obtain ⟨vs, h1, h2⟩ := h
  have hk : ∀ {m : Nat} {xs : List Value}, List.Forall₂ Ir.partMatches xs vs →
      ∀ v ∈ xs, kdShapeOf v ≠ .never := by
    intro m xs hx v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨hj2, hm⟩ := kd_forall₂_getElem hx hj
    exact (kd_matchesSome_shape _).mp ⟨_, hm⟩
  exact ⟨⟨ha, hk (m := a) h1⟩, ⟨hb, hk (m := b) h2⟩⟩

open Classical in
/-- The indexes of the rows whose key conflicts with the key of a row at another index. -/
noncomputable def kdConflicting (rl : List (Instance × List Value)) : List Nat :=
  (List.range rl.length).filter fun i => decide (∃ j < rl.length, j ≠ i ∧ kdC rl i j)

/-- A `filterMap` over the indexed elements of a list is one over their indexes. -/
theorem kd_zipIdx_filterMap {α β : Type} (f : α → Nat → Option β) :
    ∀ l : List α, l.zipIdx.filterMap (fun r => f r.1 r.2) =
      (List.range l.length).filterMap (fun i => l[i]?.bind (f · i)) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.filterMap_append, ih, List.length_append, List.length_singleton,
      List.range_succ, List.filterMap_append]
    congr 1
    · apply List.filterMap_congr
      intro i hi
      rw [List.getElem?_append_left (List.mem_range.mp hi)]
    · simp only [List.filterMap_cons, List.filterMap_nil]
      rw [List.getElem?_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      show List.filterMap _ [(a, 0 + l.length)] = _
      rw [Nat.zero_add]
      simp only [List.filterMap_cons, List.filterMap_nil]

/-- The keys of `conflictKeys` are those of the rows of `kdConflicting`. -/
theorem kd_conflictKeys_eq (rl : List (Instance × List Value)) :
    conflictKeys rl = (kdConflicting rl).map (kdKeyOf rl) := by
  classical
  unfold conflictKeys kdConflicting
  refine (kd_zipIdx_filterMap (fun (r : Instance × List Value) (i : Nat) =>
    @ite _ (∃ s ∈ rl.eraseIdx i, Conflict r.2 s.2) (Classical.propDecidable _) (some r.2) none)
    rl).trans ?_
  rw [← List.filterMap_eq_map', List.filterMap_filter]
  apply List.filterMap_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem hi', Option.bind_some]
  have hk : kdKeyOf rl i = rl[i].2 := by simp [kdKeyOf, List.getElem?_eq_getElem hi']
  have he : (∃ s ∈ rl.eraseIdx i, Conflict rl[i].2 s.2) ↔
      ∃ j < rl.length, j ≠ i ∧ kdC rl i j := by
    rw [hk.symm]
    constructor
    · rintro ⟨s, hs, hc⟩
      obtain ⟨j, hj, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hs
      exact ⟨j, hj, hne, by
        unfold kdC; simpa [kdKeyOf, List.getElem?_eq_getElem hj] using hc⟩
    · rintro ⟨j, hj, hne, hc⟩
      refine ⟨rl[j], List.mem_eraseIdx_iff_getElem.mpr ⟨j, hj, hne, rfl⟩, ?_⟩
      unfold kdC at hc
      simpa [kdKeyOf, List.getElem?_eq_getElem hj] using hc
  by_cases hc : ∃ j < rl.length, j ≠ i ∧ kdC rl i j
  · simp [hc, he.mpr hc, hk]
  · simp [hc, mt he.mp hc]

theorem kd_distinct_iff (rl : List (Instance × List Value)) :
    Distinct rl ↔ conflictKeys rl = [] := by
  classical
  rw [kd_conflictKeys_eq, List.map_eq_nil_iff, kdConflicting, List.filter_eq_nil_iff]
  unfold Distinct
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i hi hc
    obtain ⟨j, hj, hne, hcij⟩ := of_decide_eq_true hc
    have hi' := List.mem_range.mp hi
    unfold kdC at hcij
    simp only [kdKeyOf, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some] at hcij
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h j i hj hi' hlt (kd_conflict_symm hcij)
    · exact h i j hi' hj hlt hcij
  · intro h i j hi hj hij hc
    apply h i (List.mem_range.mpr hi)
    refine decide_eq_true ⟨j, hj, by omega, ?_⟩
    unfold kdC
    simpa [kdKeyOf, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hc

/-- `conflict_rows`: the indexes of the rows whose key conflicts with the key of another row, in
order. -/
theorem kd_conflict_checked (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (hroom : rows.val.length + 1 ≤ Usize.max)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length)
    (here : Active c.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.try_conflict_rows c.buffer c.sort.limbs c.sort.slots c.flags c.groups c.links
      heap rows vs state ⦃ result =>
      c.Post (max rows.val.length vs.val.length) prior (fun r => r.val.map (·.val) = kdConflicting rl) result ⦄ := by
  have hn := kd_rowsRep_length hrows
  unfold eval.keyed.try_conflict_rows
  obtain ⟨⟨res,s⟩,call,post⟩ := spec_imp_exists
    (kd_keep_spec (host := c.toKeyHost) heap rows vs rl hrows fit hroom here)
  rw [call]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KeyHost.Post] using post
  | Ok pair =>
  obtain ⟨kept,marks1⟩ := pair
  obtain ⟨there,hK,hwm,hok,-⟩ := post
  simp only [bind_ok]
  obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
    (kd_groups_spec (c := c) heap rows vs rl hrows hroom kept marks1 hK hwm hok there)
  rw [call]
  simp only [uncurry,bind_ok]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KeyHost.Post] using post
  | Ok groups =>
  obtain ⟨grouped,hne,hperm,hsame,hapart⟩ := post
  simp only [bind_ok]
  have hok' : KdMarksOk rl marks1 rl.length := by rw [← hn]; exact hok
  have hKnd : (kept.val.map (·.val)).Nodup := by rw [hK]; exact List.nodup_range.filter _
  have hKk : ∀ m ∈ kept.val.map (·.val), KdKept rl m := by
    intro m hm
    rw [hK, List.mem_filter] at hm
    simpa [kdKeptB] using hm.2
  have H : KdGroupsOk rl marks1 (kept.val.map (·.val)) (kdGs groups.val) :=
    ⟨hKnd, hKk, hok', hne, hperm, hsame, hapart⟩
  have hGl : (kdGs groups.val).length = groups.val.length := by simp [kdGs]
  obtain ⟨⟨res,v⟩,call,post⟩ := spec_imp_exists
    (kd_mark_groups_spec (c := c) heap rows vs rl hrows hwm groups H grouped)
  rw [call]
  simp only [uncurry,bind_ok]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KeyHost.Post] using post
  | Ok marked1 =>
  obtain ⟨ready,hset⟩ := post
  simp only [bind_ok]
  have len : marked1.val.length = rows.val.length := by
    rw [hset.1,List.length_replicate]
  obtain ⟨⟨res,w⟩,call,post⟩ := spec_imp_exists (kd_collect_spec (c := c) marked1
    (by rw [len]; exact le_max_left _ _) (max_le rows.property vs.property) ready)
  rw [call,spec_ok]
  rw [len] at post
  cases res with
  | Err reason => exact post
  | Ok r =>
  obtain ⟨paid,hr⟩ := post
  refine ⟨paid,?_⟩
  dsimp only
  rw [hr, hn]
  unfold kdConflicting
  apply List.filter_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  have hS := hset.2 i
  rw [List.getElem?_replicate] at hS
  simp only [hi', ↓reduceIte, hn, Option.some.injEq, Bool.false_eq_true, false_or] at hS
  have hiff : kdMarkedBefore rl (kdGs groups.val) groups.val.length i ↔
      ∃ j < rl.length, j ≠ i ∧ kdC rl i j := by
    rw [← hGl]
    constructor
    · rintro ⟨g, hg, hx, j, hj, hne, hc⟩
      exact ⟨j, (kd_groupsOk_mem H hj).1, hne, hc⟩
    · rintro ⟨j, hj, hne, hc⟩
      obtain ⟨hki, hkj⟩ := kd_kept_of_conflict hi' hj hc
      have hiK : i ∈ kept.val.map (·.val) := by
        rw [hK, List.mem_filter, List.mem_range]
        exact ⟨by omega, by simp [kdKeptB, hki]⟩
      have hjK : j ∈ kept.val.map (·.val) := by
        rw [hK, List.mem_filter, List.mem_range]
        exact ⟨by omega, by simp [kdKeptB, hkj]⟩
      obtain ⟨g1, hg1, hi1⟩ := (kd_before_all H i).mpr hiK
      obtain ⟨g2, hg2, hj2⟩ := (kd_before_all H j).mpr hjK
      have hg12 : g1 = g2 := by
        by_contra hne'
        have hsd := kd_same_of_conflict H.marksOk (kd_groupsOk_mem H hi1)
          (kd_groupsOk_mem H hj2) hc
        have h1 := kd_same_trans (H.same g1 hg1 i hi1) hsd
        have h2 := kd_same_trans h1 (kd_same_symm (H.same g2 hg2 j hj2))
        exact H.apart g1 g2 hg1 hg2 hne' h2
      subst hg12
      exact ⟨g1, hg1, hi1, j, hj2, hne, hc⟩
  by_cases hc : ∃ j < rl.length, j ≠ i ∧ kdC rl i j
  · have : marked1.val[i]? = some true := hS.mpr (hiff.mpr hc)
    simp [this, hc]
  · have : marked1.val[i]? ≠ some true := fun h => hc (hiff.mp (hS.mp h))
    simp only [hc, decide_false]
    cases h : marked1.val[i]? with
    | none => rfl
    | some b => cases b <;> simp_all

theorem kd_conflict_rows_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (hroom : rows.val.length + 1 ≤ Usize.max)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length) :
    ∃ r, eval.keyed.try_conflict_rows GroupHost.direct.buffer GroupHost.direct.sort.limbs
      GroupHost.direct.sort.slots GroupHost.direct.flags GroupHost.direct.groups GroupHost.direct.links
      heap rows vs () = ok (.Ok r,()) ∧ r.val.map (·.val) = kdConflicting rl := by
  exact KeyHost.result
    (kd_conflict_checked (c := GroupHost.direct) heap rows vs rl hrows hroom fit
      (KeyHost.begin_call (c := KeyHost.direct) (prior := []) (s := ()) trivial))

end Lemma.Proofs
