module
public import Proofs.Plan.MeasuresOk5

/-! `made_of_itself` is `Relation.TransGen P.MadeOf i i`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- The state of the search: `queue` is `i` and what was `seen`, each once, below `nameLimit`, and
reached from `i` through `MadeOf`. -/
structure MadeInv (P : Program) (i : Usize) (seen queue : List Usize) : Prop where
  queue_eq : queue = i :: seen
  nodup : (queue.map (·.val)).Nodup
  lt : ∀ y ∈ queue, y.val < P.measures.length
  reach : ∀ y ∈ queue, Relation.ReflTransGen P.MadeOf i.val y.val

theorem mo_made_inner {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : P.measures.length < Usize.max) (i : Usize) (q : Usize) (seen queue : alloc.vec.Vec Usize)
    (hinv : MadeInv P i seen.val queue.val) (x : Usize) (hx : queue.val[q.val]? = some x)
    (found : Bool) (j : Usize) (hj : j.val ≤ fcount P x.val)
    (hfound : found = true → Relation.TransGen P.MadeOf i.val i.val)
    (hdone : found = false → ∀ j' < j.val, ∀ fs z, P.measures[x.val]? = some (.derived fs) →
      fs[j']? = some z → z.1 < P.measures.length → z.1 ∈ seen.val.map (·.val)) :
    plan.measures.made_of_itself_loop0_loop0 rp i seen queue q found j ⦃ r =>
      r.1 = rp ∧ MadeInv P i r.2.1.val r.2.2.1.val ∧ seen.val ⊆ r.2.1.val ∧ queue.val <+: r.2.2.1.val ∧
        (r.2.2.2 = true → Relation.TransGen P.MadeOf i.val i.val) ∧
        (r.2.2.2 = false → found = false ∧ ∀ j' < fcount P x.val, ∀ fs z,
          P.measures[x.val]? = some (.derived fs) → fs[j']? = some z → z.1 < P.measures.length → z.1 ∈ r.2.1.val.map (·.val)) ∧
        (found = true → r.2.2.2 = true) ⦄ := by
  unfold plan.measures.made_of_itself_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (qq : ir.program.Program × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Bool × Usize) =>
      fcount P x.val - qq.2.2.2.2.val)
    (inv := fun qq => qq.1 = rp ∧ qq.2.2.2.2.val ≤ fcount P x.val ∧ MadeInv P i qq.2.1.val qq.2.2.1.val ∧
      seen.val ⊆ qq.2.1.val ∧ queue.val <+: qq.2.2.1.val ∧
      (qq.2.2.2.1 = true → Relation.TransGen P.MadeOf i.val i.val) ∧
      (qq.2.2.2.1 = false → found = false ∧ ∀ j' < qq.2.2.2.2.val, ∀ fs z,
        P.measures[x.val]? = some (.derived fs) → fs[j']? = some z → z.1 < P.measures.length → z.1 ∈ qq.2.1.val.map (·.val)) ∧
      (found = true → qq.2.2.2.1 = true))
  · rintro ⟨rp1, s1, q1, f1, j1⟩ ⟨rfl, hj1, hinv1, hsub1, hpre1, hf1, hd1, hfo1⟩
    simp only at hj1 hinv1 hsub1 hpre1 hf1 hd1 hfo1
    dsimp only
    unfold plan.measures.made_of_itself_loop0_loop0.body
    cases f1 with
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨trivial, hinv1, hsub1, hpre1, fun _ => hf1 rfl, fun hh => by simp at hh, fun _ => trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxq : q1.val[q.val]? = some x := by
        obtain ⟨t, ht⟩ := hpre1
        have := (List.getElem?_eq_some_iff.mp hx).1
        rw [← ht, List.getElem?_append_left this]; exact hx
      have hiu : q1.index_usize q = ok x := by simp [alloc.vec.Vec.index_usize, hxq]
      rw [Lemma.Link.vec_at q hxq]
      simp only [bind_ok]
      step with factor_count_spec h x as ⟨c, hc⟩
      by_cases hjc : j1 < c
      · simp only [hjc, ↓reduceIte]
        have hjl : j1.val < fcount P x.val := by scalar_tac
        step with factor_measure_spec h x j1 hjl as ⟨f, fs, y, hfs, hfy, hf⟩
        have hxm : x ∈ q1.val := List.mem_of_getElem? hxq
        have hmade : P.MadeOf x.val f.val := ⟨fs, hfs, y, List.mem_of_getElem? hfy, hf.1.symm⟩
        have hrx := hinv1.reach x hxm
        by_cases hfi : f = i
        · simp only [hfi, ↓reduceIte, bind_ok]
          step as ⟨j', hj'⟩
          refine ⟨by omega, hinv1, hsub1, hpre1, ?_, fun hh => by simp at hh, ?_, by omega⟩
          · intro _
            exact Relation.TransGen.tail' hrx (by rw [← hfi]; exact hmade)
          · intro _; trivial
        · simp only [hfi, ↓reduceIte]
          have len := h.2.1.length_eq
          by_cases valid : f < alloc.vec.Vec.len rp1.measures
          · simp only [valid, ↓reduceIte]
            have hfbound : f.val < P.measures.length := by
              rw [← len]; exact valid
            step with Lemma.Link.Tt_contains_slice (alloc.vec.Vec.deref s1) f as ⟨b, hb⟩
            have hb' : b = true ↔ f ∈ s1.val := by simpa [alloc.vec.Vec.deref] using hb
            by_cases hbt : b = true
            · simp only [hbt, ↓reduceIte, bind_ok]
              have hfs1 : f ∈ s1.val := hb'.mp hbt
              step as ⟨j', hj'⟩
              refine ⟨by omega, hinv1, hsub1, hpre1, fun hh => by simp at hh, ?_, hfo1, by omega⟩
              intro _
              refine ⟨(hd1 rfl).1, ?_⟩
              · intro j'' hj'' fs' z hfs' hz
                rcases Nat.lt_or_ge j'' j1.val with hl | hl
                · exact (hd1 rfl).2 j'' hl fs' z hfs' hz
                · have : j'' = j1.val := by omega
                  subst this
                  have e1 := derived_inj hfs hfs'
                  subst e1
                  rw [hfy] at hz
                  have := Option.some.inj hz
                  subst this
                  exact fun _ => List.mem_map.mpr ⟨f, hfs1, hf.1⟩
            · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
              have hfn : f ∉ s1.val := fun hh => hbt (hb'.mpr hh)
              have hfq : f ∉ q1.val := by
                rw [hinv1.queue_eq]
                intro hh
                rcases List.mem_cons.mp hh with hh | hh
                · exact hfi hh
                · exact hfn hh
              have hlenq : q1.val.length ≤ P.measures.length := nd_len hinv1.nodup hinv1.lt
              have hl1 : s1.val.length < Usize.max := by
                rw [hinv1.queue_eq] at hlenq
                simp at hlenq
                omega
              have hl2 : q1.val.length < Usize.max := by
                omega
              step as ⟨s2, hs2⟩
              step as ⟨q2, hq2⟩
              step as ⟨j', hj'⟩
              have hinv2 : MadeInv P i s2.val q2.val := by
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hs2, hq2, hinv1.queue_eq]; simp
                · rw [hq2]; simp only [List.map_append, List.map_cons, List.map_nil]
                  refine List.Nodup.append hinv1.nodup (List.nodup_singleton _) ?_
                  intro a ha hb2
                  simp only [List.mem_singleton] at hb2
                  obtain ⟨z, hz, hza⟩ := List.mem_map.mp ha
                  apply hfq
                  have : z = f := UScalar.eq_of_val_eq (hza.trans hb2)
                  exact this ▸ hz
                · rw [hq2]; intro a ha
                  rcases List.mem_append.mp ha with ha | ha
                  · exact hinv1.lt a ha
                  · simp at ha; subst ha; exact hfbound
                · rw [hq2]; intro a ha
                  rcases List.mem_append.mp ha with ha | ha
                  · exact hinv1.reach a ha
                  · simp at ha; subst ha
                    exact hrx.tail hmade
              refine ⟨by omega, hinv2, ?_, ?_, fun hh => by simp at hh, ?_, hfo1, by omega⟩
              · intro a ha; rw [hs2]; exact List.mem_append_left _ (hsub1 ha)
              · rw [hq2]; exact hpre1.trans (List.prefix_append _ _)
              · intro _
                refine ⟨(hd1 rfl).1, ?_⟩
                intro j'' hj'' fs' z hfs' hz hzlt
                rcases Nat.lt_or_ge j'' j1.val with hl | hl
                · have := (hd1 rfl).2 j'' hl fs' z hfs' hz hzlt
                  rw [hs2]; exact List.mem_map.mpr (by
                    obtain ⟨w, hw, hwz⟩ := List.mem_map.mp this
                    exact ⟨w, List.mem_append_left _ hw, hwz⟩)
                · have : j'' = j1.val := by omega
                  subst this
                  have e1 := derived_inj hfs hfs'
                  subst e1
                  rw [hfy] at hz
                  have := Option.some.inj hz
                  subst this
                  rw [hs2]
                  exact List.mem_map.mpr ⟨f, by simp, hf.1⟩
          · simp only [valid, ↓reduceIte, bind_ok]
            step as ⟨j', hj'⟩
            refine ⟨by omega, hinv1, hsub1, hpre1, fun hh => by simp at hh, ?_, hfo1, by omega⟩
            intro _
            refine ⟨(hd1 rfl).1, ?_⟩
            intro k hk fs' z hfs' hz hzlt
            rcases Nat.lt_or_ge k j1.val with hl | hl
            · exact (hd1 rfl).2 k hl fs' z hfs' hz hzlt
            have heq : k = j1.val := by omega
            subst k
            have heq := derived_inj hfs hfs'
            subst heq
            rw [hfy] at hz
            cases hz
            exact (valid (by rw [← len, ← hf.1] at hzlt; exact hzlt)).elim
      · simp only [hjc, ↓reduceIte, spec_ok]
        have hjeq : j1.val = fcount P x.val := by scalar_tac
        refine ⟨trivial, hinv1, hsub1, hpre1, hf1, ?_, hfo1⟩
        intro _
        refine ⟨(hd1 rfl).1, ?_⟩
        intro j'' hj'' fs' z hfs' hz
        exact (hd1 rfl).2 j'' (by omega) fs' z hfs' hz
  · refine ⟨rfl, hj, hinv, fun a ha => ha, List.prefix_refl _, hfound, ?_, fun hh => hh⟩
    intro hf
    exact ⟨hf, fun j' hj' fs z hfs hz => hdone hf j' hj' fs z hfs hz⟩

theorem mo_tg_last {r : Nat → Nat → Prop} {a c : Nat} (h : Relation.TransGen r a c) :
    ∃ b, Relation.ReflTransGen r a b ∧ r b c := by
  induction h with
  | single hr => exact ⟨a, Relation.ReflTransGen.refl, hr⟩
  | tail hab hbc _ => exact ⟨_, hab.to_reflTransGen, hbc⟩

theorem mo_made_outer {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : P.measures.length < Usize.max) (i : Usize) (seen queue : alloc.vec.Vec Usize) (q : Usize) (found : Bool)
    (hinv : MadeInv P i seen.val queue.val) (hq : q.val ≤ queue.val.length)
    (hfound : found = true → Relation.TransGen P.MadeOf i.val i.val)
    (hdone : found = false → ∀ q' < q.val, ∀ x, queue.val[q']? = some x → ∀ (j : Nat)
      (fs : List (Nat × Int)) (z : Nat × Int),
      P.measures[x.val]? = some (.derived fs) → fs[j]? = some z → z.1 < P.measures.length → z.1 ∈ seen.val.map (·.val)) :
    plan.measures.made_of_itself_loop0 rp i seen queue q found ⦃ b =>
      (b = true → Relation.TransGen P.MadeOf i.val i.val) ∧
        (b = false → ¬ Relation.TransGen P.MadeOf i.val i.val) ⦄ := by
  unfold plan.measures.made_of_itself_loop0
  apply loop.spec_decr_nat
    (measure := fun (qq : ir.program.Program × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize × Bool) =>
      P.measures.length + 1 - qq.2.2.2.1.val)
    (inv := fun qq => qq.1 = rp ∧ qq.2.2.2.1.val ≤ qq.2.2.1.val.length ∧ MadeInv P i qq.2.1.val qq.2.2.1.val ∧
      (qq.2.2.2.2 = true → Relation.TransGen P.MadeOf i.val i.val) ∧
      (qq.2.2.2.2 = false → ∀ q' < qq.2.2.2.1.val, ∀ x, qq.2.2.1.val[q']? = some x → ∀ (j : Nat)
        (fs : List (Nat × Int)) (z : Nat × Int),
        P.measures[x.val]? = some (.derived fs) → fs[j]? = some z → z.1 < P.measures.length → z.1 ∈ qq.2.1.val.map (·.val)))
  · rintro ⟨rp1, s1, q1, k, f1⟩ ⟨rfl, hk, hinv1, hf1, hd1⟩
    simp only at hk hinv1 hf1 hd1
    dsimp only
    unfold plan.measures.made_of_itself_loop0.body
    cases f1 with
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨fun _ => hf1 rfl, fun hh => by simp at hh⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k.val < q1.val.length
      · have hl2 : k < alloc.vec.Vec.len q1 := by scalar_tac
        simp only [hl2, ↓reduceIte]
        obtain ⟨x, hx⟩ : ∃ x, q1.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        have hin := mo_made_inner h hp i k s1 q1 hinv1 x hx false 0#usize (by simp)
          (fun hh => by simp at hh) (fun _ j' hj' => by simp at hj')
        step with hin as ⟨rp2, s2, q2, f2, hrp, hi2, hsub2, hpre2, hf2, hd2, hfo2⟩
        subst rp2
        step as ⟨k', hk'⟩
        have hlenq : q2.val.length ≤ P.measures.length := nd_len hi2.nodup hi2.lt
        have hl3 : k.val + 1 ≤ q2.val.length := by
          have := hpre2.length_le; omega
        refine ⟨by omega, hi2, hf2, ?_, by omega⟩
        intro hf2f q' hq' x' hx' j fs z hfs hz hzlt
        rcases Nat.lt_or_ge q' k.val with hl | hl
        · have : q1.val[q']? = some x' := by
            obtain ⟨t, ht⟩ := hpre2
            rw [← ht, List.getElem?_append_left (by omega)] at hx'; exact hx'
          have hz1 := hd1 rfl q' hl x' this j fs z hfs hz hzlt
          exact List.mem_map.mpr (by
            obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hz1
            exact ⟨w, hsub2 hw, hwz⟩)
        · have hq'k : q' = k.val := by omega
          subst hq'k
          have : x' = x := by
            have h2 : q2.val[k.val]? = some x := by
              obtain ⟨t, ht⟩ := hpre2
              rw [← ht, List.getElem?_append_left hlt]; exact hx
            rw [h2] at hx'; exact (Option.some.inj hx').symm
          subst this
          have hcov := hd2 hf2f
          have hjl : j < fcount P x'.val := by
            have := (List.getElem?_eq_some_iff.mp hz).1
            simp [fcount, hfs, this]
          exact hcov j hjl fs z hfs hz hzlt
      · have hl2 : ¬ k < alloc.vec.Vec.len q1 := by scalar_tac
        simp only [hl2, ↓reduceIte, spec_ok]
        refine ⟨fun hh => by simp at hh, fun _ hT => ?_⟩
        have hall := hd1 rfl
        have hkl : k.val = q1.val.length := by omega
        have hclosed : ∀ b, Relation.ReflTransGen P.MadeOf i.val b → b < P.measures.length → b ∈ q1.val.map (·.val) := by
          intro b hb
          induction hb with
          | refl => rw [hinv1.queue_eq]; simp
          | @tail b c _ hbc ih =>
            intro hc
            obtain ⟨fs, hfs, z, hz, hzc⟩ := hbc
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (ih (List.getElem?_eq_some_iff.mp hfs).1)
            obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
            obtain ⟨q', hq', hq'a⟩ := List.getElem_of_mem ha
            have := hall q' (by omega) a (by rw [List.getElem?_eq_getElem hq', hq'a]) j fs z hfs
              (by rw [List.getElem?_eq_getElem hj, hjz]) (by rw [hzc]; exact hc)
            rw [hinv1.queue_eq]
            simp only [List.map_cons, List.mem_cons]
            right; rw [← hzc]; exact this
        obtain ⟨a, ha, hai⟩ := mo_tg_last hT
        obtain ⟨fs, hfs, z, hz, hzi⟩ := hai
        have haq := hclosed _ ha (List.getElem?_eq_some_iff.mp hfs).1
        obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hz
        obtain ⟨a', ha', haeq⟩ := List.mem_map.mp haq
        obtain ⟨q', hq', hq'a⟩ := List.getElem_of_mem ha'
        have hin := hall q' (by omega) a' (by rw [List.getElem?_eq_getElem hq', hq'a]) j fs z
          (by rw [haeq]; exact hfs) (by rw [List.getElem?_eq_getElem hj, hjz])
        rw [hzi] at hin
        have hnd := hinv1.nodup
        rw [hinv1.queue_eq, List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (hin (hinv1.lt i (by rw [hinv1.queue_eq]; simp)))
  · refine ⟨rfl, hq, hinv, hfound, ?_⟩
    intro hf q' hq' x hx j fs z hfs hz
    exact hdone hf q' hq' x hx j fs z hfs hz

theorem made_of_itself_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : P.measures.length < Usize.max) (i : Usize) (hi : i.val < P.measures.length) :
    plan.measures.made_of_itself rp i ⦃ b => b = true ↔ Relation.TransGen P.MadeOf i.val i.val ⦄ := by
  unfold plan.measures.made_of_itself
  step with single_spec i as ⟨queue, hqu⟩
  have hinv : MadeInv P i (alloc.vec.Vec.new Usize).val queue.val := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hqu]; simp [alloc.vec.Vec.new]
    · rw [hqu]; simp
    · rw [hqu]; intro y hy; simp at hy; subst hy; exact hi
    · rw [hqu]; intro y hy; simp at hy; subst hy; exact Relation.ReflTransGen.refl
  have hout := mo_made_outer h hp i (alloc.vec.Vec.new Usize) queue 0#usize false hinv
    (by simp [hqu]) (fun hh => by simp at hh) (by
      intro _ q' hq'; simp at hq')
  refine spec_mono hout ?_
  intro b ⟨h1, h2⟩
  constructor
  · exact h1
  · intro hT
    cases b with
    | true => rfl
    | false => exact absurd hT (h2 rfl)

end Lemma.Link.Meas
