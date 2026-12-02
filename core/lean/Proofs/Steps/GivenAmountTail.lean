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
  have hosr : List.Forall₂ (OutcomeRep A.nodes h1.cells.val) (alloc.vec.Vec.deref os).val osP := by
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
  have hcs2 : CellsSmall heap2 := H.sizeSmall A.ctx h1 A.c (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os) osP hpure1 hosr A.names hnl
    hnodes hroomS sizes heap2 hsp
  have hE2 : StepEnvCore A.ctx heap2 A.c A.L A.memo A.es := ga_stepEnv_ext hE1 hext2 hwf2
  have hext02 : HeapExtends A.heap0 heap2 := hst.ext.trans hext2
  rw [hsp]
  simp
  have hplaces' : List.Forall₂ (PlaceRep A.nodes heap2.cells.val) (alloc.vec.Vec.deref sizes).val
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
      refine ⟨hext02, hwf2, hcs2, ?_, hg5 p hg⟩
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
        refine ⟨p, heap2, πq, rfl, hπq, rjP ++ pre, post, ?_, hnone, ?_⟩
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
    have hallrep : List.Forall₂ (OutcomeRep A.nodes heap2.cells.val) all.val (osP ++ osS') := by
      rw [hallval]
      exact List.rel_append (ga_outcomesRep_ext hext2 hst.os) hxrep
    have hr1rep : List.Forall₂ (PlaceRep A.nodes heap2.cells.val) reads1.val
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
      obtain ⟨o, heap3, o_l, hyeq, hext3, hwf3, hcs3, hlen3, hrep3, hstrict⟩ := hEnd1 y hy
      subst hyeq
      intro _
      have hr1rep3 := gv_placesRep_ext (List.IsPrefix.trans (hext3) (List.prefix_refl _)) hr1rep
      refine ⟨hext02.trans hext3, hwf3, hcs3, ?_, ⟨_, _, hr1rep3, hrep3⟩, ?_⟩
      · have := hst.len
        have := A.cost_eq
        show heap3.cells.val.length ≤ A.heap0.cells.val.length + A.cost
        omega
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
          (R := OutcomeRep A.nodes heap2.cells.val)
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
