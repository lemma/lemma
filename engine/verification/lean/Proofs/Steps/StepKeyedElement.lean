module
public import Proofs.Steps.StepKeyedKeyRead

/-! `key_read` and `element_read` of `engine/src/core/eval/steps_lists.rs` against `keyScanI`
and `elemScan`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Proofs

/-- The members of the key of an instance, read in the memo. -/
def keyScanI (c : Ctx) (M : Memo) (j : Instance) : KScan :=
  match c.prog.definitions[j.definition]? with
  | none => .stuck
  | some D => keyScan M (KdKeyPlace D j) D.key

def KScan.afterKey (rt : List Place) (j : Instance) : KScan → KScan
  | .need q => .need q
  | .stuck => .stuck
  | .done ps oks => .done (rt ++ ps) (.val (.inst j) :: oks)

theorem afterForce_inst (c : Ctx) (M : Memo) (rt : List Place) (j : Instance) :
    afterForce c M rt (.val (.inst j)) = (keyScanI c M j).afterKey rt j := by
  simp only [afterForce, keyScanI]
  cases c.prog.definitions[j.definition]? with
  | none => rfl
  | some D => cases keyScan M (KdKeyPlace D j) D.key <;> rfl

theorem elemScan_of_forces {c : Ctx} {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) : elemScan c M t = afterForce c M rt o := by
  cases h with
  | ready => rfl
  | pending hm => simp [elemScan, hm]

theorem KScan.prepend_nil (S : KScan) : S.prepend [] [] = S := by
  cases S <;> simp [KScan.prepend]

/-- The key of a definition of a program that the Rust holds has fewer than `nameLimit` parts
(`Program.Counted`). -/
theorem key_len_lt_nameLimit {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D) :
    D.key.length < nameLimit :=
  (hE.2.2.1.1.2.1.2.2.2.1 D (List.mem_of_getElem? hD)).2.1

/-- The members of the key of an instance. -/
theorem key_read_char {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (inst : Usize) (I : Instance)
    (hI : InstanceRep ctx.program.exprs.nodes.val heap inst.val I) :
    (keyScanI c (Memo.ofEntries es) I = .stuck ∧
      ∃ e, eval.steps_lists.key_read ctx heap memo inst = .fail e) ∨
    eval.steps_lists.key_read ctx heap memo inst ⦃ r =>
      KeyReadPost ctx.program.exprs.nodes.val heap (keyScanI c (Memo.ofEntries es) I) r ⦄ := by
  have hpr : ProgramRep ctx.program c.prog := hE.1.1
  unfold eval.steps_lists.key_read
  rcases key_len_char ctx heap c.prog hpr inst I hI with ⟨hnone, e, he⟩ | ⟨D, hD, hlen⟩
  · left
    refine ⟨by simp [keyScanI, hnone], e, ?_⟩
    simp [he]
  · obtain ⟨n, hn, hnv⟩ := spec_imp_exists hlen
    rw [hn]
    simp only [Std.bind_ok]
    rcases key_read_loop_char hE inst n I D hI hD hnv (n.val - 0#usize.val) 0#usize
      (alloc.vec.Vec.new eval.outcome.Place) (alloc.vec.Vec.new eval.outcome.Outcome) [] []
      rfl (by simp) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) (by simp)
      (by simp) with ⟨hs, e, he⟩ | hpost
    · left
      refine ⟨?_, e, he⟩
      simpa [keyScanI, hD, KScan.prepend_nil] using hs
    · right
      refine spec_mono hpost ?_
      intro r hr
      simpa [keyScanI, hD, KScan.prepend_nil] using hr

/-- The source of an element of a list or a table. -/
theorem element_source_char {nodes : List ir.program.Node} (heap : eval.heap.Heap) (v k : Usize)
    (x : Value) (ts : List Ir.Thunk) (hx : ValueRep nodes heap v.val x)
    (hts : x.asList? = some ts) (hk : k.val < ts.length) :
    eval.steps_lists.element_source heap v k ⦃ r =>
      (∃ t, r = .Thunk t ∧ ThunkRep nodes heap t.val ts[k.val]) ∨
      (∃ i I, r = .Instance i ∧ InstanceRep nodes heap i.val I ∧
        ts[k.val] = .ready (.inst I) ∧ ∃ rs w, heap.cells.val[v.val]? = some (eval.heap.Cell.Keyed rs w) ∧
          ∃ r ∈ spanOf heap.rows.val rs, r.instance = i) ⦄ := by
  cases hx
  case radical | pair => simp [Value.asList?] at hts
  case bool h => simp [Value.asList?] at hts
  case num hq hv h => simp [Value.asList?] at hts
  case amt hv hq hm h => simp [Value.asList?] at hts
  case text hs hp h => simp [Value.asList?] at hts
  case range hx hy h => simp [Value.asList?] at hts
  case inst hj h => simp [Value.asList?] at hts
  case list sp ts' hsp ht h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.steps_lists.element_source
    rw [given_index_cell heap v _ h]
    simp only [Std.bind_ok]
    have hl := ht.length_eq
    rw [HeapSpec.spanIds_length hsp] at hl
    obtain ⟨s1, hs1, hs1v⟩ := spec_imp_exists (ids_of_spec heap sp hsp)
    rw [hs1]
    simp only [Std.bind_ok]
    have hlen : (spanOf heap.ids.val sp).length = sp.len.val := HeapSpec.spanOf_length hsp
    have hlt : k.val < s1.val.length := by rw [hs1v]; omega
    rw [slice_index_ok s1 k _ (List.getElem?_eq_getElem hlt)]
    simp only [Std.bind_ok, spec_ok]
    refine Or.inl ⟨_, rfl, ?_⟩
    have := (List.forall₂_iff_get.mp ht).2 k.val (by simp only [spanIds, List.length_map]; omega)
      (by omega)
    simpa [spanIds, hs1v] using this
  case keyed sp sv rl hsp hsv hr h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.steps_lists.element_source
    rw [given_index_cell heap v _ h]
    simp only [Std.bind_ok]
    obtain ⟨rows, hrows, hrowsv⟩ := spec_imp_exists (rows_of_spec heap sp hsp)
    rw [hrows]
    simp only [Std.bind_ok]
    have hl := rowsRep_length _ rl hr
    have hk' : k.val < rl.length := by simpa using hk
    have hlt : k.val < rows.val.length := by rw [hrowsv]; omega
    rw [slice_index_ok rows k _ (List.getElem?_eq_getElem hlt)]
    simp only [Std.bind_ok, spec_ok]
    obtain ⟨I, ks, hrl, hI⟩ := rowsRep_get _ rl hr k.val rows.val[k.val]
      (by rw [← List.getElem?_eq_getElem hlt, hrowsv])
    refine Or.inr ⟨_, I, rfl, hI, ?_, sp, sv, h, rows.val[k.val],
      by rw [← hrowsv]; exact List.getElem_mem hlt, rfl⟩
    have := List.getElem?_eq_getElem hk'
    rw [hrl] at this
    have h2 := Option.some.inj this
    simp only [List.getElem_map]
    rw [← h2]

theorem forces_len_le' {M : Memo} {T : Ir.Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M T rt o) : rt.length ≤ 1 := by
  cases h <;> simp

theorem kd_forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons hh _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hh⟩
    · obtain ⟨x, hx, hxr⟩ := ih ha'
      exact ⟨x, List.mem_cons_of_mem _ hx, hxr⟩

theorem kd_frameRep_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat} {Φ : Frame}
    (h : FrameRep nodes heap i Φ) : i < heap.cells.val.length := by
  cases h with
  | root hc _ _ => exact (List.getElem?_eq_some_iff.mp hc).1
  | cons hc _ _ _ _ _ _ => exact (List.getElem?_eq_some_iff.mp hc).1

/-- The places of the key of an instance that are in a heap are at most its cells: the frames of the
members of a key are distinct (`Program.KeyOk`), and a cell is one frame (`frameFun`). -/
theorem keyScanI_done_len {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    {M : Memo} {j : Instance} {ps : List Place} {oks : List Outcome}
    (h : keyScanI c M j = .done ps oks) {nodes : List ir.program.Node} {h' : eval.heap.Heap}
    {pl : List eval.outcome.Place} (hpl : List.Forall₂ (PlaceRep nodes h') pl ps) :
    ps.length ≤ h'.cells.val.length := by
  unfold keyScanI at h
  cases hD : c.prog.definitions[j.definition]? with
  | none => rw [hD] at h; cases h
  | some D =>
    rw [hD] at h
    have h1 := ((keyScan_done_iff M _ _ ps oks).mp h).1
    have hset := hE.2.2.2.2.1
    have hnd : D.key.Nodup := ((hset.planned.htyped.2.2 j.definition D hD).1).2.2.2.1
    have hfr : ∀ (ls : List Nat) (qs : List Place), ls.mapM (KdKeyPlace D j) = some qs →
        qs.map (·.frame) = ls.map j.frame := by
      intro ls
      induction ls with
      | nil => intro qs hq; simp at hq; subst hq; rfl
      | cons l ls ih =>
        intro qs hq
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hq
        obtain ⟨q, hq1, qs', hq2, rfl⟩ := hq
        simp only [KdKeyPlace, Option.map_eq_some_iff] at hq1
        obtain ⟨m, -, rfl⟩ := hq1
        simp [ih qs' hq2]
    have hpf : (ps.map (·.frame)).Nodup := by
      rw [hfr _ _ h1]
      refine hnd.map (fun a b hab => ?_)
      simpa [Instance.frame] using hab
    have hrel : List.Forall₂ (fun (p : eval.outcome.Place) (π : Place) =>
        FrameRep nodes h' p.frame.val π.frame) pl ps := hpl.imp fun _ _ hp => hp.1
    have hcells : (pl.map (·.frame.val)).Nodup ∧ ∀ i ∈ pl.map (·.frame.val), i < h'.cells.val.length := by
      clear h h1 hfr hpl
      induction hrel with
      | nil => simp
      | @cons p π pl ps hp _ ih =>
        simp only [List.map_cons, List.nodup_cons] at hpf
        obtain ⟨ihn, ihl⟩ := ih hpf.2
        refine ⟨List.nodup_cons.mpr ⟨fun hm => hpf.1 ?_, ihn⟩, fun i hi => ?_⟩
        · obtain ⟨p', hp', he⟩ := List.mem_map.mp hm
          rename_i hrest
          obtain ⟨π', hπ', hr'⟩ := kd_forall₂_mem_left hrest hp'
          rw [he] at hr'
          rw [frameFun hp _ hr']
          exact List.mem_map_of_mem hπ'
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact kd_frameRep_lt hp
          · exact ihl i hi'
    have hsub := (hcells.1.subperm (l₂ := List.range h'.cells.val.length)
      (fun i hi => List.mem_range.mpr (hcells.2 i hi))).length_le
    have hl := hpl.length_eq
    simp only [List.length_map, List.length_range] at hsub
    omega

/-- What an item that `unique` and `index` read of an element is: its outcomes. -/
def ItemRep (nodes : List ir.program.Node) (cells : eval.heap.Heap) :
    eval.steps_lists.Item → List Outcome → Prop
  | .Listed x outs, os => ∃ j oks, ValueRep nodes cells x.val (.inst j) ∧
      List.Forall₂ (OutcomeRep nodes cells) outs.val oks ∧ os = .val (.inst j) :: oks
  | .Row i outs, os => ∃ j oks, InstanceRep nodes cells i.val j ∧
      List.Forall₂ (OutcomeRep nodes cells) outs.val oks ∧ os = .val (.inst j) :: oks
  | .NoValue o, os => ∃ o', OutcomeRep nodes cells o o' ∧ os = [o']

/-- A row of a table of the heap: the instance of an item of a table is the instance of a row. -/
def ItemFrom (heap : eval.heap.Heap) (v : Usize) : eval.steps_lists.Item → Prop
  | .Row i _ => ∃ rs w, heap.cells.val[v.val]? = some (eval.heap.Cell.Keyed rs w) ∧
      ∃ r ∈ spanOf heap.rows.val rs, r.instance = i
  | _ => True

/-- What `element_read` gives against the scan of the element. -/
def ElemReadPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (v : Usize) (S : KScan) :
    eval.steps_lists.ElementRead × eval.heap.Heap → Prop
  | (er, heap1) => Grew nodes heap heap1 1 ∧
    match S, er with
    | .need q', .Need q => PlaceRep nodes heap1 q q' ∧
        (heap1.cells.val.length = heap.cells.val.length ∨ q.frame.val = heap.cells.val.length)
    | .done rs os, .Got pl item => heap1 = heap ∧
        List.Forall₂ (PlaceRep nodes heap) pl.val rs ∧
        ItemRep nodes heap item os ∧ ItemFrom heap v item
    | _, _ => False

theorem element_read_loop_spec (reads places : alloc.vec.Vec eval.outcome.Place)
    (hcap : reads.val.length + places.val.length ≤ Usize.max) :
    eval.steps_lists.element_read_loop reads places 0#usize ⦃ r =>
      r.val = reads.val ++ places.val ⦄ := by
  unfold eval.steps_lists.element_read_loop
  exact pushBody_loop_spec places reads.val reads 0#usize (by simp) hcap (by simp)

/-- One element of `unique` and `index`. -/
theorem element_read_char {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (v k : Usize) (x : Value) (ts : List Ir.Thunk)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hk : k.val < ts.length) :
    (elemScan c (Memo.ofEntries es) ts[k.val] = .stuck ∧
      ∃ e, eval.steps_lists.element_read ctx heap memo v k = .fail e) ∨
    eval.steps_lists.element_read ctx heap memo v k ⦃ r =>
      ElemReadPost ctx.program.exprs.nodes.val heap v (elemScan c (Memo.ofEntries es) ts[k.val]) r ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hroom := listRoom_of_env hE
  unfold eval.steps_lists.element_read
  obtain ⟨s, hs, hspost⟩ := spec_imp_exists (element_source_char heap v k x ts hx hts hk)
  rw [hs]
  simp only [Std.bind_ok]
  have hg0 : Grew ctx.program.exprs.nodes.val heap heap 1 := (Grew.refl hwf).mono (by omega)
  rcases hspost with ⟨t, rfl, hT⟩ | ⟨i, I, rfl, hI, hready, hfrom⟩
  · -- the thunk of the element
    simp only
    obtain ⟨hgot, hcomp, hneed, ⟨g, hgr⟩, hgn⟩ :=
      helper_force ctx heap c memo es t _ hE.core hT
    rw [hgr]
    cases g with
    | Need q =>
      simp only [Std.bind_ok]
      right
      obtain ⟨πq, hπq⟩ := hgn q hgr
      obtain ⟨e, Φ, hTe, rfl, hM⟩ := hneed q hgr πq hπq
      refine (spec_ok _).mpr ⟨hg0, ?_⟩
      simp only [hTe, elemScan, hM]
      exact ⟨hπq, Or.inl trivial⟩
    | Got rs o =>
      simp only [Std.bind_ok]
      obtain ⟨rs', o', hdr, hfor⟩ := hgot rs o hgr
      have hel : elemScan c (Memo.ofEntries es) ts[k.val] = afterForce c (Memo.ofEntries es) rs' o' :=
        elemScan_of_forces hfor
      rw [hel]
      cases o with
      | Violation w =>
        right
        cases o' with
        | val xv => cases hdr.2
        | violation ss hs' =>
          have hor := hdr.2
          simp only [afterForce]
          refine (spec_ok _).mpr ⟨hg0, rfl, hdr.1, ⟨_, hor, rfl⟩, trivial⟩
      | Val xo =>
        cases o' with
        | violation ss hs' => cases hdr.2
        | val xv =>
          have hxv : ValueRep ctx.program.exprs.nodes.val heap xo.val xv := by
            cases hdr.2 with
            | val hv => exact hv
          have hrs1 : rs.val.length ≤ 1 := by
            have h1 := hdr.1.length_eq
            have h2 := forces_len_le' hfor
            omega
          by_cases hinst : ∃ j, xv = .inst j
          · obtain ⟨j, rfl⟩ := hinst
            obtain ⟨oi, hoi, hp⟩ := spec_imp_exists (kd_instance_of_value_inst heap xo j hxv)
            obtain ⟨ki, rfl, hki⟩ := hp
            dsimp only
            rw [hoi]
            simp only [Std.bind_ok]
            rw [afterForce_inst]
            rcases key_read_char hE ki j hki with ⟨hs, e, he⟩ | hkr
            · left
              refine ⟨by rw [hs]; rfl, e, ?_⟩
              simp [he]
            · right
              obtain ⟨⟨kr, heap1⟩, hkrr, hkpost⟩ := spec_imp_exists hkr
              rw [hkrr]
              simp only [Std.bind_ok, uncurry]
              cases kr with
              | Need q =>
                obtain ⟨hg1, hm1⟩ := hkpost
                cases hks : keyScanI c (Memo.ofEntries es) j with
                | need q' =>
                  rw [hks] at hm1
                  refine (spec_ok _).mpr ⟨hg1, ?_⟩
                  exact hm1
                | stuck => rw [hks] at hm1; exact hm1.elim
                | done ps oks => rw [hks] at hm1; exact hm1.elim
              | Got places outcomes =>
                obtain ⟨hg1, hm1⟩ := hkpost
                cases hks : keyScanI c (Memo.ofEntries es) j with
                | need q' => rw [hks] at hm1; exact hm1.elim
                | stuck => rw [hks] at hm1; exact hm1.elim
                | done ps oks =>
                  rw [hks] at hm1
                  obtain ⟨rfl, hpl, hou⟩ := hm1
                  have hpsl := keyScanI_done_len hE hks hpl
                  have hpl1 := hpl.length_eq
                  have hcap : rs.val.length + places.val.length ≤ Usize.max := by
                    have := hroom.slack
                    omega
                  obtain ⟨reads1, hr1, hr1v⟩ := spec_imp_exists (element_read_loop_spec rs places hcap)
                  simp only [hr1, Std.bind_ok]
                  refine (spec_ok _).mpr ⟨hg1, rfl, ?_, ?_⟩
                  · rw [hr1v]; exact List.rel_append hdr.1 hpl
                  · exact ⟨⟨j, oks, hxv, hou, rfl⟩, trivial⟩
          · obtain ⟨oi, hoi, hnone⟩ := spec_imp_exists
              (kd_instance_of_value_other heap xo xv hxv (fun I h => hinst ⟨I, h⟩))
            dsimp only
            rw [hoi, hnone]
            left
            refine ⟨by rw [afterForce_nonInst c _ rs' xv (fun j h => hinst ⟨j, h⟩)], .panic, by simp⟩
  · -- the instance of a row of a table
    simp only
    have hel : elemScan c (Memo.ofEntries es) ts[k.val] = (keyScanI c (Memo.ofEntries es) I).afterKey [] I := by
      rw [hready]
      simp only [elemScan]
      exact afterForce_inst c _ [] I
    rw [hel]
    rcases key_read_char hE i I hI with ⟨hs, e, he⟩ | hkr
    · left
      refine ⟨by rw [hs]; rfl, e, ?_⟩
      simp [he]
    · right
      obtain ⟨⟨kr, heap1⟩, hkrr, hkpost⟩ := spec_imp_exists hkr
      rw [hkrr]
      simp only [Std.bind_ok, uncurry]
      cases kr with
      | Need q =>
        obtain ⟨hg1, hm1⟩ := hkpost
        cases hks : keyScanI c (Memo.ofEntries es) I with
        | need q' =>
          rw [hks] at hm1
          refine (spec_ok _).mpr ⟨hg1, ?_⟩
          exact hm1
        | stuck => rw [hks] at hm1; exact hm1.elim
        | done ps oks => rw [hks] at hm1; exact hm1.elim
      | Got places outcomes =>
        obtain ⟨hg1, hm1⟩ := hkpost
        cases hks : keyScanI c (Memo.ofEntries es) I with
        | need q' => rw [hks] at hm1; exact hm1.elim
        | stuck => rw [hks] at hm1; exact hm1.elim
        | done ps oks =>
          rw [hks] at hm1
          obtain ⟨rfl, hpl, hou⟩ := hm1
          refine (spec_ok _).mpr ⟨hg1, rfl, ?_, ?_⟩
          · simpa [KScan.afterKey] using hpl
          · exact ⟨⟨I, oks, hI, hou, rfl⟩, hfrom⟩

end Lemma.Link.Lists
