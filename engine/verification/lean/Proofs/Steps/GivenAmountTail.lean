module
public import Proofs.Steps.GivenAmountEnd

/-! Package F2-C2: `amount_sizes`, after the paths: the places of the sizes, their outcomes and the
strict operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem ga_ks_length (A : AmIn) : A.ks.length = A.fl.length := by simp [AmIn.ks]

theorem ga_ks_take (A : AmIn) : A.ks.take A.fl.length = A.ks := by
  apply List.take_of_length_le
  simp [AmIn.ks]

theorem ga_ks_drop (A : AmIn) : A.ks.drop A.fl.length = [] := by
  apply List.drop_of_length_le
  simp [AmIn.ks]

/-- The room that a state of the loop leaves: all the numbers that the rule counts are below the
largest `usize`. -/
theorem ga_room_facts (A : AmIn) (hOk : AmOk A) : A.fsum + 24 < Usize.max ∧
    A.heap0.cells.val.length + A.fsum + 24 < Usize.max := by
  have := hOk.room
  have h2 := A.cost_eq
  omega

theorem ga_sizePlaces_fl (A : AmIn) (os : List Outcome) :
    (sizePlaces A.names os).length ≤ A.fl.length := by
  have := ga_sizePlaces_length A.names os
  have h2 : A.names.length = A.fl.length := by simp [AmIn.names]
  omega

/-- The instances among the outcomes of the paths of an amount, at sites the request makes, are
`instPath` of one of the paths. -/
theorem pathsReadW_inst {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {es : List Entry}
    (hA : MemoOk c es) {w : Outcome} (hw : ∀ j, w ≠ .val (.inst j)) {ks : List Key}
    {os : List Outcome} {rj : List Place}
    (h : PathsReadW c (Memo.ofEntries es) w ks os rj) :
    (∀ k ∈ ks, ∃ d, c.evidence.site k = some d) →
      ∀ j, Outcome.val (.inst j) ∈ os → ∃ k ∈ ks, RoomCount.instPath c k = some j := by
  induction h with
  | nil => intro _ j hj; simp at hj
  | @read q rest o os r rr hok hp hr ih =>
    intro hks j hj
    rcases List.mem_cons.mp hj with hj | hj
    · cases hp with
      | inst hi hm =>
        obtain ⟨d, hd⟩ := hks q List.mem_cons_self
        have hio := iOk_of_site hS hA ((Ctx.sitesRight c q d).mp hd) hm
        cases hj
        exact ⟨q, List.mem_cons_self, hio q [] _ _ (by simp) hi⟩
      | missing => simp [Ctx.raise] at hj
    · obtain ⟨k, hk, hk'⟩ := ih (fun k hk => hks k (List.mem_cons_of_mem _ hk)) j hj
      exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩
  | @wrong q rest os rr hw' hr ih =>
    intro hks j hj
    rcases List.mem_cons.mp hj with hj | hj
    · exact absurd hj.symm (hw j)
    · obtain ⟨k, hk, hk'⟩ := ih (fun k hk => hks k (List.mem_cons_of_mem _ hk)) j hj
      exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩

/-- What the tail of the rule gives, from the state after all the factors. -/
theorem am_tail (H : AmHyps) (A : AmIn) (hOk : AmOk A) {h1 : eval.heap.Heap}
    {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome}
    {rjP : List Place} {osP : List Outcome}
    (hst : AmState A h1 reads os A.fl.length rjP osP) :
    AmRun A A.fl.length rjP osP
      (eval.given.amount_sizes A.ctx h1 A.memo A.s A.n A.fs { reads := reads, outcomes := os }) := by
  have hE1 : StepEnvCore A.ctx h1 A.c A.L A.memo A.es := ga_stepEnv_ext hOk.hE hst.ext hst.wf
  have hpure1 := ga_pure hE1 hst.small
  have hpre : PathsReadW A.c A.M A.w A.ks osP rjP := by
    have := hst.paths
    rwa [ga_ks_take] at this
  have hosLen : osP.length = A.fl.length := by
    rw [hpre.length_eq, ga_ks_length]
  have hrjIn : ∀ r ∈ rjP, A.M r ≠ none := hpre.in_memo
  have hrjLen : rjP.length ≤ A.fsum := by
    have h1 := hpre.reads_le
    have h2 : (A.ks.map List.length).sum = (A.fl.map fun f => f.1.length).sum := by
      simp [AmIn.ks, List.map_map, Function.comp_def]
    have h3 := A.keys_le_fsum
    omega
  have hrjLen2 : rjP.length + 2 * A.fl.length ≤ A.fsum := by
    have h1 := hpre.reads_le
    have h2 : (A.ks.map List.length).sum = (A.fl.map fun f => f.1.length).sum := by
      simp [AmIn.ks, List.map_map, Function.comp_def]
    have h3 := A.keys_le_fsum
    omega
  obtain ⟨hf1, hf2⟩ := ga_room_facts A hOk
  have hh1len : h1.cells.val.length ≤ A.heap0.cells.val.length + A.fsum := by
    have := hst.len
    have := A.growth_le A.fl.length
    omega
  have hnfs : A.fl.length ≤ A.fsum := A.length_le_fsum
  unfold eval.given.amount_sizes
  obtain ⟨⟨names, exps⟩, hnex, hn1, hn2⟩ := gv_spec_ok (ga_names A.fs)
  rw [hnex]
  simp only [bind_ok]
  simp
  have hnamesLen : (alloc.vec.Vec.deref names).val.length = A.fl.length := by
    rw [s1_deref_val, hn1]
    simp [hOk.len_eq]
  have hosr : List.Forall₂ (OutcomeRep A.nodes h1) (alloc.vec.Vec.deref os).val osP := by
    rw [s1_deref_val]; exact hst.os
  have hnl : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
      NatRep p.1 q.1 ∧ NatRep p.2 q.2) (alloc.vec.Vec.deref names).val A.names := by
    rw [s1_deref_val, hn1]
    exact ga_names_rep hOk.hF
  have hnodes : ∀ q ∈ A.names, ∃ (i : Nat) (mU uU : Usize),
      A.nodes[i]? = some (ir.program.Node.SizeOf mU uU) ∧ NatRep mU q.1 ∧ NatRep uU q.2 := by
    intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    obtain ⟨dim, -, -, hu, -⟩ := ga_shape_amount_inv hOk.hShape
    obtain ⟨dd, e, -, he, -⟩ := hu f hf
    obtain ⟨D, hD, hDs⟩ : ∃ D, A.c.prog.definitions[dd]? = some D ∧ D.size f.2.1 f.2.2.1 = some e := by
      cases hd : A.c.prog.definitions[dd]? with
      | none => simp [hd] at he
      | some D => exact ⟨D, rfl, by simpa [hd] using he⟩
    exact hOk.hsz dd D f.2.1 f.2.2.1 e hD hDs
  have hgl := A.growth_len_le
  have hroomS : h1.cells.val.length + (alloc.vec.Vec.deref names).val.length < Usize.max := by
    have := hst.len
    omega
  obtain ⟨sizes, heap2, hsp, hext2, hlen2, hwf2, hplaces⟩ := H.sizePlaces A.ctx h1 A.c
    (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os) osP hpure1 hosr A.names hnl hnodes hroomS
  have hframes : ∀ j, Outcome.val (.inst j) ∈ osP → RoomLedger.SObj.frame j.sizeFrame ∈ A.objs := by
    obtain ⟨-, -, -, -, hSet, -, hAns⟩ := hOk.hE
    obtain ⟨dim, -, -, hu, -⟩ := ga_shape_amount_inv hOk.hShape
    intro j hj
    obtain ⟨k, hk, hkj⟩ := pathsReadW_inst hSet hAns (by intro j; simp [AmIn.w, Ctx.raise]) hpre
      (by
        intro k hk
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
        obtain ⟨dd, -, hd, -⟩ := hu f hf
        exact ⟨dd, hd⟩) j hj
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, sizeFrame_mem_factorObjs hkj⟩)
  have hspg : ∀ S : List RoomLedger.SObj, (∀ x ∈ A.objs, x ∈ S) → Grow A.nodes S 0 A.heap0 heap2 := by
    intro S hS
    have hex' : ∀ q ∈ A.names, ∃ i, ExprRep A.nodes i (.sizeOf q.1 q.2) := by
      intro q hq
      obtain ⟨i, mU, uU, h, hm, hu⟩ := hnodes q hq
      exact ⟨i, .sizeOf h hm hu⟩
    have hspG := size_places_grow (ctx := A.ctx) (heap := h1) hst.wf hE1.2.1.2.2.2.2
      (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os) A.names osP hnl hosr (fun _ q _ hq _ _ => hex' q (List.mem_of_getElem? hq)) (by omega) S
      (fun I hI => hS _ (hframes I hI))
    have hg2 : Grow A.nodes S 0 h1 heap2 :=
      spec_at (P := fun r => Grow A.nodes S 0 h1 r.2) hspG hsp
    exact grow_trans (hst.grow S hS) hg2
  have hcs2 : CellsSmall heap2 := H.sizeSmall A.ctx h1 A.c (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os) osP hpure1 hosr A.names hnl
    hnodes hroomS sizes heap2 hsp
  have hE2 : StepEnvCore A.ctx heap2 A.c A.L A.memo A.es := ga_stepEnv_ext hE1 hext2 hwf2
  have hext02 : HeapExtends A.heap0 heap2 := HeapSpec.heapExtends_trans hst.ext hext2
  rw [hsp]
  simp
  have hplaces' : List.Forall₂ (PlaceRep A.nodes heap2) (alloc.vec.Vec.deref sizes).val
      (sizePlaces A.names osP) := by
    rw [s1_deref_val]; exact hplaces
  obtain ⟨hg1, hg2, hg3, ⟨g, hg⟩, hg5⟩ := helper_gather A.ctx heap2 A.c A.L A.memo A.es
    (alloc.vec.Vec.deref sizes) (sizePlaces A.names osP) hE2 hplaces'
  rw [hg]
  cases g with
  | Need p =>
    simp
    refine ⟨?_, ?_⟩
    · intro y hy
      have hy' := Result.ok_injective hy
      subst hy'
      intro _
      refine ⟨hext02, hwf2, hcs2, ?_, fun S hS _ => hspg S fun x hx => hS x (List.mem_append_left _ hx),
        hg5 p hg⟩
      have := hst.len
      have := A.cost_eq
      show heap2.cells.val.length ≤ A.heap0.cells.val.length + A.cost
      omega
    · intro M' osT rjT osS o' hM hD hGets hstrict
      rw [ga_ks_drop] at hD
      cases hD
      simp only [List.append_nil] at hGets ⊢
      unfold AmReads
      simp only [List.append_nil]
      refine ⟨?_, ?_⟩
      · intro hall
        exfalso
        have hp : ∀ r ∈ sizePlaces A.names osP, A.M r ≠ none := fun r hr =>
          hall r (List.mem_append.mpr (Or.inr hr))
        obtain ⟨os', hos', -⟩ := hg2 osS (Gets.of_present hM hGets hp)
        rw [hg] at hos'
        have := Result.ok_injective hos'
        cases this
      · intro hnot
        obtain ⟨πq, hπq⟩ := hg5 p hg
        obtain ⟨pre, post, hps, hnone, hpre⟩ := hg3 p hg πq hπq
        refine ⟨p, 0#usize, heap2, πq, rfl, hπq, rjP ++ pre, post, ?_, hnone, ?_⟩
        · rw [hps]; simp
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hrjIn r hr
          · exact hpre r hr
  | Got x =>
    simp
    obtain ⟨osS', hxrep, hGetsM⟩ := hg1 x hg
    have hsizesLen : sizes.val.length ≤ A.fl.length := by
      have h1' := hplaces.length_eq
      have h2' := ga_sizePlaces_fl A osP
      omega
    have hreadsLen : reads.val.length = rjP.length := hst.reads.length_eq
    have hroomR : reads.val.length + sizes.val.length ≤ Usize.max := by omega
    obtain ⟨reads1, hr1, hr1val⟩ := gv_spec_ok (ga_places_loop3 reads sizes hroomR)
    rw [hr1]
    simp only [bind_ok]
    have hxlen : x.val.length ≤ A.fl.length := by
      have h1' := hxrep.length_eq
      have h2' := hGetsM.length_eq
      have h3' := ga_sizePlaces_fl A osP
      omega
    have hosLen' : os.val.length = A.fl.length := by
      rw [hst.os.length_eq, hosLen]
    have hroomA : os.val.length + x.val.length ≤ Usize.max := by omega
    obtain ⟨all, hall, hallval⟩ := gv_spec_ok (ga_all x os hroomA)
    rw [hall]
    simp only [bind_ok]
    show AmRun A A.fl.length rjP osP (amEnd A.ctx heap2 A.s A.n A.fs exps reads1 all)
    have hallrep : List.Forall₂ (OutcomeRep A.nodes heap2) all.val (osP ++ osS') := by
      rw [hallval]
      exact List.rel_append (ga_outcomesRep_ext hext2 hst.os) hxrep
    have hr1rep : List.Forall₂ (PlaceRep A.nodes heap2) reads1.val
        (rjP ++ sizePlaces A.names osP) := by
      rw [hr1val]
      exact List.rel_append (gv_placesRep_ext hext2 hst.reads) hplaces
    have hexps : exps.val.map (fun z => z.val) = A.exps := by
      have : exps.val = A.fs.val.map (fun f => f.exponent) := hn2
      rw [this]
      exact ga_exps_rep hOk.hF
    have hroomE : heap2.cells.val.length + 8 < Usize.max := by
      have := hst.len
      omega
    obtain ⟨hEnd1, hEnd2⟩ := ga_end H A hOk hext02 hE2 hcs2 hroomE hexps (reads := reads1)
      hallrep (by simp only [List.length_append]; omega)
    have hpreM : ∀ r ∈ sizePlaces A.names osP, A.M r ≠ none := hGetsM.in_memo
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨o, heap3, o_l, hyeq, hext3, hwf3, hcs3, hlen3, hrep3, hstrict, hgr3⟩ := hEnd1 y hy
      subst hyeq
      intro _
      have hr1rep3 := gv_placesRep_ext hext3 hr1rep
      refine ⟨(HeapSpec.heapExtends_trans hext02 hext3), hwf3, hcs3, ?_, ?_, ⟨_, _, hr1rep3, hrep3⟩, ?_⟩
      · have := hst.len
        have := A.cost_eq
        show heap3.cells.val.length ≤ A.heap0.cells.val.length + A.cost
        omega
      · intro S hS hvo
        have hvo' : ∀ x ∈ voObjs o_l, x ∈ S := hvo o_l hrep3
        exact grow_trans (hspg S fun x hx => hS x (List.mem_append_left _ hx))
          (hgr3 S (fun x hx => hS x (List.mem_append_right _ hx)) hvo')
      · intro rs' o'' ⟨hrs, hro⟩
        have e1 := Lists.placesFun hrs hr1rep3
        have e2 := Lists.outcomeFun hro hrep3
        subst e1
        subst e2
        exact ReadsSup.amount hOk.hShape hpre hGetsM hstrict
    · intro M' osT rjT osS o' hM hD hGets hstr
      rw [ga_ks_drop] at hD
      cases hD
      simp only [List.append_nil] at hGets hstr ⊢
      unfold AmReads
      simp only [List.append_nil]
      refine ⟨?_, ?_⟩
      · intro hallp
        have hp : ∀ r ∈ sizePlaces A.names osP, A.M r ≠ none := fun r hr =>
          hallp r (List.mem_append.mpr (Or.inr hr))
        obtain ⟨os'', hgat, hosrep⟩ := hg2 osS (Gets.of_present hM hGets hp)
        rw [hg] at hgat
        have hxx := Result.ok_injective hgat
        cases hxx
        have hsS : osS = osS' := Lists.forall₂_fun
          (R := OutcomeRep A.nodes heap2)
          (fun _ _ _ hx hy => Lists.outcomeFun hx hy) hosrep hxrep
        subst hsS
        obtain ⟨o, heap3, hrun, hext3, hwf3, hcs3, hlen3, hrep3⟩ := hEnd2 o' hstr
        exact ⟨reads1, o, heap3, hrun, gv_placesRep_ext hext3 hr1rep, hrep3⟩
      · intro hnot
        exfalso
        apply hnot
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hrjIn r hr
        · exact hpreM r hr

end Lemma.Link
