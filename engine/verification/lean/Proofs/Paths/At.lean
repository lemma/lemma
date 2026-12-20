module
public import Proofs.Paths.Below

/-! The facts of any path (`Paths::at`): it finds the nearest path above whose facts are held, and
holds the facts of every path from there down to the path. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.PathsSpec

open Lemma.Ir Lemma.Link Lemma.Link.Encode Lemma.Link.HeapSpec

/-- Distinct numbers below a bound are no more than the bound. -/
theorem held_length_le {L : Nat} {ps : List Usize} (hn : ps.Nodup)
    (hlt : ∀ p ∈ ps, p.val < L) : ps.length ≤ L := by
  have hn' : (ps.map (·.val)).Nodup :=
    hn.map (fun a b h => UScalar.eq_of_val_eq h)
  have hsub : ps.map (·.val) ⊆ List.range L := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hlt p hp)
  have := (List.subperm_of_subset hn' hsub).length_le
  simpa using this

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {c : Ctx} {ps : List Usize}

/-- The loop of `Paths::at`: from the nearest path above that is held, it holds the facts of every
path of the way down. -/
theorem at_loop_spec (E : PEnv nodes ctx heap c) (root : Usize) (key : Key)
    (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)) (hway : WayRep heap key steps.val)
    (pi : eval.paths.PathIndex) (v : alloc.vec.Vec eval.paths.PathFacts) (k : Usize)
    (I : PathsInv ctx heap c { root := root, index := pi, facts := v } ps)
    (hnot : ∀ st ∈ steps.val, st.1 ∉ ps) (p0 : Usize) (hk : ps[k.val]? = some p0)
    (hp0 : PathRep heap p0.val (key.take (key.length - steps.val.length)))
    (hlast : ∀ st, steps.val.getLast? = some st → st.2.1 = p0) :
    eval.paths.Paths.at_loop root pi v ctx.program ctx.annotations ctx.tables ctx.request heap k
      steps (alloc.vec.Vec.len steps) ⦃ r =>
        ∃ ps' p, PathsInv ctx heap c { root := root, index := r.1, facts := r.2.1 } ps' ∧
          ps ⊆ ps' ∧ ps'[r.2.2.val]? = some p ∧ PathRep heap p.val key ⦄ := by
  unfold eval.paths.Paths.at_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.paths.PathIndex × alloc.vec.Vec eval.paths.PathFacts × Usize ×
      Usize) => q.2.2.2.val)
    (inv := fun q => ∃ ps' p,
      PathsInv ctx heap c { root := root, index := q.1, facts := q.2.1 } ps' ∧ ps ⊆ ps' ∧
      q.2.2.2.val ≤ steps.val.length ∧ ps'[q.2.2.1.val]? = some p ∧
      PathRep heap p.val (key.take (key.length - q.2.2.2.val)) ∧
      (∀ st, steps.val[q.2.2.2.val - 1]? = some st → 0 < q.2.2.2.val → st.2.1 = p) ∧
      ∀ i st, i < q.2.2.2.val → steps.val[i]? = some st → st.1 ∉ ps')
  · rintro ⟨pi1, v1, k1, i1⟩ ⟨ps', p, I', hsub, hle, hk1, hp, hlink, hnot'⟩
    simp only at hle hk1 hp hlink hnot' ⊢
    have I' : PathsInv ctx heap c { root := root, index := pi1, facts := v1 } ps' := I'
    have hlen : v1.val.length = ps'.length := I'.len
    unfold eval.paths.Paths.at_loop.body
    by_cases hpos : i1 > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < i1.val := by scalar_tac
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = i1.val - 1 := by scalar_tac
      have hi2lt : i2.val < steps.val.length := by omega
      step as ⟨p1, before, s, hste⟩
      have hst : steps.val[i2.val]? = some (p1, before, s) := by
        rw [List.getElem?_eq_getElem hi2lt, hste]
      obtain ⟨a1, a2, a3, ⟨g, hg, hsg⟩, a5, a6⟩ := hway.2 i2.val (p1, before, s) hst
      simp only at a1 a2 a3 hg hsg a5 a6 ⊢
      have hbp : before = p := hlink (p1, before, s) (by rw [← hi2']; exact hst) hpos'
      subst hbp
      have hkl := hway.1
      have e1 : key.length - (i2.val + 1) = key.length - i1.val := by omega
      have e2 : key.length - i2.val = (key.length - i1.val) + 1 := by omega
      rw [e1] at hg
      have hkt : key.take (key.length - i2.val) = key.take (key.length - i1.val) ++ [g] := by
        rw [e2, List.take_add_one, hg]; rfl
      refine spec_bind (below_spec E I' k1 before s _ g hk1 hp hsg) ?_
      intro f hf
      have hp1not : p1 ∉ ps' := hnot' i2.val _ (by omega) hst
      have hroom : ps'.length + 1 ≤ Usize.max := by
        have hnd : (p1 :: ps').Nodup := List.nodup_cons.mpr ⟨hp1not, I'.ix.nodup⟩
        have := held_length_le (L := heap.cells.val.length) hnd (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Lemma.Link.PathRep.lt a1
          · obtain ⟨kx, hkx⟩ := I'.rep x hx
            exact Lemma.Link.PathRep.lt hkx)
        have hc := heap.cells.property
        simp only [List.length_cons] at this
        scalar_tac
      have hv : (alloc.vec.Vec.len v1).val = ps'.length := by
        rw [alloc.vec.Vec.len_val]; exact hlen
      refine spec_bind (ix_insert I'.ix p1 (alloc.vec.Vec.len v1) hp1not hroom hv) ?_
      rintro ⟨added, pi2⟩ ⟨-, hix⟩
      obtain ⟨v2, hv2e, hv2⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec v1 f (by scalar_tac))
      show (Aeneas.Std.bind _ _) ⦃ _ ⦄
      rw [hv2e, bind_ok]
      simp only [spec_ok]
      refine ⟨⟨ps' ++ [p1], p1, ?_, fun x hx => List.mem_append_left _ (hsub hx), by omega,
        by rw [hv]; simp, a1, ?_, ?_⟩, by omega⟩
      · refine ⟨I'.root, hix, by rw [hv2]; simp [hlen],
          fun _ => List.mem_append_left _ (I'.zero (by rintro rfl; simp at hk1)), ?_, ?_, ?_⟩
        · intro i x f' hi hf' k' hk'
          by_cases hil : i < ps'.length
          · rw [List.getElem?_append_left hil] at hi
            have hf'' : v1.val[i]? = some f' := by
              have : v2.val[i]? = some f' := hf'
              rw [hv2, List.getElem?_append_left (by rw [hlen]; exact hil)] at this
              exact this
            exact I'.facts i x f' hi hf'' k' hk'
          · have hie : i = ps'.length := by
              have := (List.getElem?_eq_some_iff.mp hi).1
              simp at this; omega
            subst hie
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hi
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            have hf'' : v2.val[v1.val.length]? = some f' := by rw [hlen]; exact hf'
            rw [hv2, List.getElem?_append_right (le_refl _), Nat.sub_self] at hf''
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hf''
            subst hf''
            obtain rfl := given_pathRep_functional hk' a1
            rw [hkt]
            exact hf
        · intro x hx before' s' hc
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (I'.closed x hx before' s' hc)
          · simp only [List.mem_singleton] at hx
            subst hx
            rw [a3] at hc
            simp only [Option.some.injEq, eval.heap.Cell.PathPush.injEq] at hc
            rw [← hc.1]
            exact List.mem_append_left _ (List.mem_of_getElem? hk1)
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact I'.rep x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            exact ⟨_, a1⟩
      · intro st' hst' hpos2
        obtain ⟨-, -, -, -, -, b6⟩ := hway.2 (i2.val - 1) st' hst'
        have := b6 (p1, before, s) (by rw [← hst]; congr 1; omega)
        exact this.symm
      · intro i st hi hsti hmem
        rcases List.mem_append.mp hmem with h | h
        · exact hnot' i st (by omega) hsti h
        · simp only [List.mem_singleton] at h
          exact hway.ne hi hsti hst h.symm
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hz : i1.val = 0 := by scalar_tac
      rw [hz, Nat.sub_zero, List.take_length] at hp
      exact ⟨ps', p, I', hsub, hk1, hp⟩
  · refine ⟨ps, p0, I, fun x hx => hx, by simp, hk, by simpa using hp0, ?_, ?_⟩
    · intro st hst _
      refine hlast st ?_
      rw [List.getLast?_eq_getElem?]
      simpa using hst
    · intro i st _ hst
      exact hnot st (List.mem_of_getElem? hst)

/-- `Paths::at`: the facts of a path, and the facts held after it, which keep those held before and
hold those of the path. -/
theorem at_spec (E : PEnv nodes ctx heap c) {paths : eval.paths.Paths}
    (I : PathsInv ctx heap c paths ps) (path : Usize) (key : Key)
    (hp : PathRep heap path.val key) :
    eval.paths.Paths.at paths ctx heap path ⦃ r => FactsRep c heap r.1 key ∧
      ∃ ps', PathsInv ctx heap c r.2 ps' ∧ ps ⊆ ps' ∧ (path ∈ ps' ∨ path = 0#usize) ⦄ := by
  unfold eval.paths.Paths.at
  by_cases h0 : path = 0#usize
  · simp only [h0, ↓reduceIte]
    subst h0
    have hk0 : key = [] := pathRep_zero E.hw.1 (by simpa using hp)
    subst hk0
    refine spec_bind (empty_spec E I.root) ?_
    intro pf hpf
    simp only [spec_ok]
    exact ⟨hpf, ps, I, fun x hx => hx, by simp⟩
  · simp only [h0, ↓reduceIte]
    have hemp : alloc.vec.Vec.is_empty paths.facts = ok (decide (paths.facts.length = 0)) := rfl
    rw [hemp, bind_ok]
    refine spec_bind (Pₘ := fun r => ∃ ps1,
      PathsInv ctx heap c { root := paths.root, index := r.1, facts := r.2 } ps1 ∧ ps ⊆ ps1 ∧
        0#usize ∈ ps1) ?_ ?_
    · by_cases he : paths.facts.length = 0
      · simp only [he, decide_true, ↓reduceIte]
        have hl0 : paths.facts.val.length = 0 := he
        have hps : ps = [] := List.length_eq_zero_iff.mp (by rw [← I.len]; exact hl0)
        subst hps
        refine spec_bind (empty_spec E I.root) ?_
        intro none1 hn1
        refine spec_bind (ix_insert I.ix 0#usize 0#usize (by simp) (by simp; scalar_tac) rfl) ?_
        rintro ⟨added, pi1⟩ ⟨-, hix⟩
        obtain ⟨v1, hv1e, hv1⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec paths.facts none1 (by scalar_tac))
        show (Aeneas.Std.bind _ _) ⦃ _ ⦄
        rw [hv1e, bind_ok]
        simp only [spec_ok]
        have hfe : paths.facts.val = [] := List.length_eq_zero_iff.mp hl0
        rw [hfe] at hv1
        refine ⟨[0#usize], ⟨I.root, hix, by rw [hv1]; rfl, fun _ => by simp, ?_, ?_, ?_⟩,
          by simp, by simp⟩
        · intro i p f hi hf k hk
          cases i with
          | succ n => simp at hi
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            have hf' : v1.val[0]? = some f := hf
            rw [hv1] at hf'
            simp only [List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hf'
            subst hf'
            have hk0 : k = [] := pathRep_zero E.hw.1 (by simpa using hk)
            subst hk0
            exact hn1
        · intro p hp' before s hc
          simp only [List.mem_singleton] at hp'
          subst hp'
          have := E.hw.1
          rw [show (0#usize : Usize).val = 0 from rfl] at hc
          rw [this] at hc
          cases hc
        · intro p hp'
          simp only [List.mem_singleton] at hp'
          subst hp'
          exact ⟨[], PathRep.nil E.hw.1⟩
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨ps, I, fun x hx => hx, I.zero (by
          rintro rfl
          exact he (by have := I.len; simpa using this))⟩
    rintro ⟨pi, v⟩ ⟨ps1, I1, hsub1, hz1⟩
    refine spec_bind (known_above_spec E.hw I1.ix hz1 path key hp) ?_
    rintro ⟨k, steps⟩ ⟨hway, hnot, p0, hk, hp0, hlast⟩
    simp only at hway hnot hk hp0 hlast
    refine spec_bind (at_loop_spec E paths.root key steps hway pi v k I1 hnot p0 hk hp0
      (fun st h => by rw [h] at hlast; exact hlast)) ?_
    rintro ⟨pi1, v1, k1⟩ ⟨ps', p, I', hsub', hk1, hpp⟩
    simp only at hk1
    have hi : k1.val < v1.val.length := by
      rw [show v1.val.length = ps'.length from I'.len]
      exact (List.getElem?_eq_some_iff.mp hk1).1
    show (Aeneas.Std.bind _ _) ⦃ _ ⦄
    rw [vec_index_ok (List.getElem?_eq_getElem hi), bind_ok]
    simp only [spec_ok]
    have hpe : p = path := UScalar.eq_of_val_eq (E.hw.2.2.1 _ _ key hpp hp)
    exact ⟨I'.facts k1.val p _ hk1 (List.getElem?_eq_getElem hi) key hpp, ps', I',
      fun x hx => hsub' (hsub1 hx), .inl (hpe ▸ List.mem_of_getElem? hk1)⟩

end Lemma.Link.PathsSpec
