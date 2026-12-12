module
public import Proofs.Query.RustWorldGlobalLeads

/-! Part C9d of goal 5: the `wanted` closure of `World::global_reads_of` over the instances of a
global walk: the own places of every instance go into the global reads and mark it wanted when not
empty (`global_reads_of_loop0`); the marks spread back along the steps to a least fixed point
(`Wanted`, `global_reads_of_loop1`); the places a step reads go into the global reads when its
target is wanted (`global_reads_of_loop2`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable

/-- The instances marked wanted: those from which the steps lead to an instance whose own places
are not empty (its mark `w0` is true). -/
inductive Wanted (w0 : List Bool) (steps : List (Usize × Usize × eval.query.table.IdSet)) :
    Nat → Prop where
  | own {j : Nat} (h : w0[j]? = some true) : Wanted w0 steps j
  | step {st : Usize × Usize × eval.query.table.IdSet} (hs : st ∈ steps)
      (h : Wanted w0 steps st.2.1.val) : Wanted w0 steps st.1.val

/-- The marks are closed back along the steps: a step to a marked instance is from a marked one. -/
def WClosed (steps : List (Usize × Usize × eval.query.table.IdSet)) (L : List Bool) : Prop :=
  ∀ st ∈ steps, L[st.2.1.val]? = some true → L[st.1.val]? = some true

/-- The state of one pass over the steps from the marks `L0`, after `s` steps: the marks grow, each
is wanted, a change lowers the count of marks not set, and with no change the marks are `L0` and
closed at the first `s` steps. -/
def WantedPassInv (w0 : List Bool) (steps : List (Usize × Usize × eval.query.table.IdSet))
    (L0 : List Bool) (s : Nat) (L : List Bool) (c : Bool) : Prop :=
  L.length = L0.length ∧ (∀ j : Nat, L0[j]? = some true → L[j]? = some true) ∧
    (∀ j : Nat, L[j]? = some true → Wanted w0 steps j) ∧
    (c = true → L.count false < L0.count false) ∧
    (c = false → L = L0 ∧ ∀ st ∈ steps.take s, L[st.2.1.val]? = some true →
      L[st.1.val]? = some true)

theorem set_true_mono {L : List Bool} {d j : Nat} (h : L[j]? = some true) :
    (L.set d true)[j]? = some true := by
  rw [List.getElem?_set]
  split
  · subst_vars
    have := (List.getElem?_eq_some_iff.mp h).1
    simp [this]
  · exact h

/-- **One pass over the steps** (`global_reads_of_loop1_loop0`). -/
theorem wanted_pass_spec (w0 : List Bool) (steps : alloc.vec.Vec (Usize × Usize × eval.query.table.IdSet))
    (L0 : List Bool) (hst : ∀ st ∈ steps.val, st.1.val < L0.length ∧ st.2.1.val < L0.length)
    (wanted : alloc.vec.Vec Bool) (c : Bool) (s : Usize) (hs : s.val ≤ steps.val.length)
    (hI : WantedPassInv w0 steps.val L0 s.val wanted.val c) :
    eval.query.world.World.global_reads_of_loop1_loop0 steps wanted c s ⦃ r =>
      WantedPassInv w0 steps.val L0 steps.val.length r.1.val r.2 ⦄ := by
  unfold eval.query.world.World.global_reads_of_loop1_loop0
    eval.query.world.World.global_reads_of_loop1_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Bool × Usize) => steps.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ steps.val.length ∧ WantedPassInv w0 steps.val L0 q.2.2.val q.1.val q.2.1)
  · rintro ⟨L, ch, j⟩ ⟨hj, hP⟩
    dsimp only at hj hP ⊢
    obtain ⟨hlen, hmono, hsound, hch, hnc⟩ := hP
    by_cases hjn : j.val < steps.val.length
    · have hjn' : j < alloc.vec.Vec.len steps := by
        have := alloc.vec.Vec.len_val steps; scalar_tac
      simp only [hjn', ↓reduceIte]
      step with alloc.vec.Vec.index_usize_spec steps j hjn as ⟨i1, i2, ids, hxe⟩
      have hxv : steps.val[j.val]? = some (i1, i2, ids) := by
        rw [List.getElem?_eq_getElem hjn, hxe]
      have hmx := List.mem_of_getElem? hxv
      obtain ⟨h1, h2⟩ := hst _ hmx
      have h1' : i1.val < L.val.length := by rw [hlen]; exact h1
      have h2' : i2.val < L.val.length := by rw [hlen]; exact h2
      rw [vec_index_usize_ok' L i2 (List.getElem?_eq_getElem h2'), bind_ok]
      have htake : steps.val.take (j.val + 1) = steps.val.take j.val ++ [(i1, i2, ids)] := by
        rw [List.take_add_one, hxv]; rfl
      by_cases hb : L.val[i2.val] = true
      · simp only [hb, ↓reduceIte]
        rw [vec_index_usize_ok' L i1 (List.getElem?_eq_getElem h1'), bind_ok]
        by_cases hb1 : L.val[i1.val] = true
        · simp only [hb1, ↓reduceIte, bind_ok]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, ⟨hlen, hmono, hsound, hch, fun hc => ?_⟩, by omega⟩
          obtain ⟨hL, hcl⟩ := hnc hc
          refine ⟨hL, fun st hst' hst2 => ?_⟩
          rw [hj1, htake] at hst'
          rcases List.mem_append.mp hst' with hst' | hst'
          · exact hcl st hst' hst2
          · simp only [List.mem_singleton] at hst'
            subst hst'
            rw [List.getElem?_eq_getElem h1', hb1]
        · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          have hL1 : L.val[i1.val]? = some false := by
            rw [List.getElem?_eq_getElem h1']; simpa using hb1
          rw [vec_index_mut_usize_ok L i1 hL1, bind_ok]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, hlen],
            fun x hx => by rw [alloc.vec.Vec.set_val_eq]; exact set_true_mono (hmono x hx),
            fun x hx => ?_, fun _ => ?_, fun h => by cases h⟩, by omega⟩
          · rw [alloc.vec.Vec.set_val_eq] at hx
            rcases getElem?_set_true hx with ⟨rfl, -⟩ | ⟨-, hx'⟩
            · exact .step (st := (i1, i2, ids)) hmx
                (hsound _ (by rw [List.getElem?_eq_getElem h2', hb]))
            · exact hsound x hx'
          · rw [alloc.vec.Vec.set_val_eq]
            have := count_set_true L.val i1.val hL1
            cases ch
            · rw [(hnc rfl).1] at this ⊢; omega
            · have := hch rfl; omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ⟨hlen, hmono, hsound, hch, fun hc => ?_⟩, by omega⟩
        obtain ⟨hL, hcl⟩ := hnc hc
        refine ⟨hL, fun st hst' hst2 => ?_⟩
        rw [hj1, htake] at hst'
        rcases List.mem_append.mp hst' with hst' | hst'
        · exact hcl st hst' hst2
        · simp only [List.mem_singleton] at hst'
          subst hst'
          rw [List.getElem?_eq_getElem h2'] at hst2
          exact absurd (Option.some.inj hst2) hb
    · have hjn' : ¬ j < alloc.vec.Vec.len steps := by
        have := alloc.vec.Vec.len_val steps; scalar_tac
      simp only [hjn', ↓reduceIte, spec_ok]
      have hje : j.val = steps.val.length := by omega
      rw [hje] at hnc
      exact ⟨hlen, hmono, hsound, hch, hnc⟩
  · exact ⟨hs, hI⟩

/-- **The closure of the marks** (`global_reads_of_loop1`): from marks that hold the marks `w0`, each
wanted, and closed when not changed, the marks of exactly the instances wanted. -/
theorem wanted_closure_spec (w0 : List Bool)
    (steps : alloc.vec.Vec (Usize × Usize × eval.query.table.IdSet))
    (hst : ∀ st ∈ steps.val, st.1.val < w0.length ∧ st.2.1.val < w0.length)
    (wanted : alloc.vec.Vec Bool) (c : Bool) (hl : wanted.val.length = w0.length)
    (hbase : ∀ j : Nat, w0[j]? = some true → wanted.val[j]? = some true)
    (hsound : ∀ j : Nat, wanted.val[j]? = some true → Wanted w0 steps.val j)
    (hcl : c = false → WClosed steps.val wanted.val) :
    eval.query.world.World.global_reads_of_loop1 steps wanted c ⦃ r =>
      r.val.length = w0.length ∧ ∀ (j : Nat) b, r.val[j]? = some b → (b = true ↔ Wanted w0 steps.val j) ⦄ := by
  unfold eval.query.world.World.global_reads_of_loop1
    eval.query.world.World.global_reads_of_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × Bool) =>
      q.1.val.count false + (if q.2 then 1 else 0))
    (inv := fun q => q.1.val.length = w0.length ∧ (∀ j : Nat, w0[j]? = some true → q.1.val[j]? = some true) ∧
      (∀ j : Nat, q.1.val[j]? = some true → Wanted w0 steps.val j) ∧
      (q.2 = false → WClosed steps.val q.1.val))
  · rintro ⟨L, ch⟩ ⟨hlen, hb, hs, hc⟩
    dsimp only at hlen hb hs hc ⊢
    cases ch with
    | true =>
      simp only [↓reduceIte]
      step with wanted_pass_spec w0 steps L.val (by rw [hlen]; exact hst) L false 0#usize
        (by simp) (by unfold WantedPassInv; exact ⟨rfl, fun _ h => h, hs, fun h => absurd h (by simp),
          fun _ => ⟨rfl, by simp⟩⟩) as
        ⟨L1, ch1, hP⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP
      refine ⟨by omega, fun j hj => h2 j (hb j hj), h3, fun h => ?_, ?_⟩
      · obtain ⟨he, hcl'⟩ := h5 h
        rw [List.take_length] at hcl'
        exact hcl'
      · cases ch1 with
        | true => have := h4 rfl; simp; omega
        | false => rw [(h5 rfl).1]; simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨hlen, fun j b hj => ⟨fun hbt => hs j (hbt ▸ hj), fun hW => ?_⟩⟩
      have key : ∀ j', Wanted w0 steps.val j' → L.val[j']? = some true := by
        intro j' h
        induction h with
        | own h => exact hb _ h
        | step hm _ ih => exact hc rfl _ hm ih
      rw [key j hW] at hj
      exact (Option.some.inj hj).symm
  · exact ⟨hl, hbase, hsound, hcl⟩

/-! ## The own places and the places of the steps wanted -/

/-- The end state of `global_reads_of_loop0`: the parts of the world, the global reads and the
marks. -/
def wdone (W : eval.query.world.World) (out : eval.query.world.Globals) (wanted : alloc.vec.Vec Bool) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, out, wanted)

theorem idSetRep_same {s : eval.query.table.IdSet} {xs ys : List Nat} (h1 : IdSetRep s xs)
    (h2 : IdSetRep s ys) : xs = ys :=
  h1.1.symm.trans h2.1

theorem length_le_of_rep {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs) {M : Nat}
    (hM : ∀ x ∈ xs, x < M) : xs.length ≤ M :=
  nodup_length_le_of_lt h.2.1 hM

/-- **The own places of the instances** (`global_reads_of_loop0`): every own set into the global
reads, and the mark of each instance whether its own set is not empty. -/
theorem wanted_own_spec (W : eval.query.world.World) (own : alloc.vec.Vec eval.query.table.IdSet)
    {M : Nat} (hM : 2 * M + 2 ≤ Usize.max)
    (hown : ∀ s ∈ own.val, ∃ ys, IdSetRep s ys ∧ ∀ y ∈ ys, y < M)
    (out : eval.query.world.Globals) (wanted : alloc.vec.Vec Bool) (k : Usize)
    (hk : k.val ≤ own.val.length) {P : List Nat} (hP : IdSetRep out.places P)
    (hPM : ∀ x ∈ P, x < M) (hwl : wanted.val.length = k.val)
    (hw : ∀ (j : Nat) s ys, j < k.val → own.val[j]? = some s → IdSetRep s ys →
      wanted.val[j]? = some !ys.isEmpty) :
    eval.query.world.World.global_reads_of_loop0 W out own wanted k ⦃ r =>
      ∃ out' wanted', r = wdone W out' wanted' ∧ out'.edges = out.edges ∧
        wanted'.val.length = own.val.length ∧
        (∀ (j : Nat) s ys, own.val[j]? = some s → IdSetRep s ys → wanted'.val[j]? = some !ys.isEmpty) ∧
        ∃ P', IdSetRep out'.places P' ∧ (∀ x ∈ P', x < M) ∧
          ∀ x, x ∈ P' ↔ x ∈ P ∨ ∃ (i : Nat) (s : eval.query.table.IdSet) (ys : List Nat), k.val ≤ i ∧ own.val[i]? = some s ∧
            IdSetRep s ys ∧ x ∈ ys ⦄ := by
  unfold eval.query.world.World.global_reads_of_loop0
    eval.query.world.World.global_reads_of_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.Globals × alloc.vec.Vec Bool × Usize) =>
      own.val.length - q.2.2.val)
    (inv := fun q => k.val ≤ q.2.2.val ∧ q.2.2.val ≤ own.val.length ∧ q.1.edges = out.edges ∧
      q.2.1.val.length = q.2.2.val ∧
      (∀ (j : Nat) s ys, j < q.2.2.val → own.val[j]? = some s → IdSetRep s ys →
        q.2.1.val[j]? = some !ys.isEmpty) ∧
      ∃ P1, IdSetRep q.1.places P1 ∧ (∀ x ∈ P1, x < M) ∧
        ∀ x, x ∈ P1 ↔ x ∈ P ∨ ∃ (i : Nat) (s : eval.query.table.IdSet) (ys : List Nat), k.val ≤ i ∧ i < q.2.2.val ∧ own.val[i]? = some s ∧
          IdSetRep s ys ∧ x ∈ ys)
  · rintro ⟨o1, w1, j⟩ ⟨hkj, hjl, he, hwl1, hw1, P1, hP1, hP1M, hP1i⟩
    dsimp only at hkj hjl he hwl1 hw1 hP1 hP1M hP1i ⊢
    by_cases hjn : j.val < own.val.length
    · have hjn' : j < alloc.vec.Vec.len own := by
        have := alloc.vec.Vec.len_val own; scalar_tac
      simp only [hjn', ↓reduceIte]
      step with alloc.vec.Vec.index_usize_spec own j hjn as ⟨is, his⟩
      have hisv : own.val[j.val]? = some is := by rw [List.getElem?_eq_getElem hjn, his]
      obtain ⟨ys, hys, hysM⟩ := hown is (List.mem_of_getElem? hisv)
      step with idSet_is_empty_spec hys as ⟨b, hb⟩
      obtain ⟨w2, hw2, hw2v⟩ := vpush_ok w1 (¬ b) (by have := own.property; omega)
      rw [hw2, bind_ok]
      step with idSet_insert_all_spec hP1 hys (by
        have := length_le_of_rep hP1 hP1M
        have := length_le_of_rep hys hysM
        omega) as ⟨ch, is1, hch1, hU⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, he, by rw [hw2v]; simp [hwl1, hj1], ?_, ⟨idUnion P1 ys, hU,
        fun x hx => ?_, fun x => ?_⟩, by omega⟩
      · intro j' s ys' hj' hs hys'
        rw [hw2v]
        by_cases hlt : j' < j.val
        · rw [List.getElem?_append_left (by omega)]
          exact hw1 j' s ys' hlt hs hys'
        · have : j' = j.val := by omega
          subst this
          rw [hisv] at hs
          cases hs
          have := (idSetRep_same hys hys')
          subst this
          rw [List.getElem?_append_right (by omega), hwl1, Nat.sub_self]
          cases ys <;> simp [hb]
      · rcases mem_idUnion.mp hx with hx | hx
        · exact hP1M x hx
        · exact hysM x hx
      · rw [mem_idUnion, hP1i]
        constructor
        · rintro ((h | ⟨i, s, ys', h1, h2, h3, h4, h5⟩) | h)
          · exact .inl h
          · exact .inr ⟨i, s, ys', h1, by omega, h3, h4, h5⟩
          · exact .inr ⟨j.val, is, ys, hkj, by omega, hisv, hys, h⟩
        · rintro (h | ⟨i, s, ys', h1, h2, h3, h4, h5⟩)
          · exact .inl (.inl h)
          · by_cases hi : i < j.val
            · exact .inl (.inr ⟨i, s, ys', h1, hi, h3, h4, h5⟩)
            · have : i = j.val := by omega
              subst this
              rw [hisv] at h3
              cases h3
              have := idSetRep_same hys h4
              subst this
              exact .inr h5
    · have hjn' : ¬ j < alloc.vec.Vec.len own := by
        have := alloc.vec.Vec.len_val own; scalar_tac
      simp only [hjn', ↓reduceIte, spec_ok]
      have hje : j.val = own.val.length := by omega
      refine ⟨o1, w1, rfl, he, by omega, fun j' s ys h1 h2 => hw1 j' s ys (by
        have := (List.getElem?_eq_some_iff.mp h1).1; omega) h1 h2, P1, hP1, hP1M, fun x => ?_⟩
      rw [hP1i]
      constructor
      · rintro (h | ⟨i, s, ys', h1, -, h3, h4, h5⟩)
        · exact .inl h
        · exact .inr ⟨i, s, ys', h1, h3, h4, h5⟩
      · rintro (h | ⟨i, s, ys', h1, h3, h4, h5⟩)
        · exact .inl h
        · exact .inr ⟨i, s, ys', h1, by have := (List.getElem?_eq_some_iff.mp h3).1; omega, h3, h4, h5⟩
  · dsimp only
    exact ⟨le_rfl, hk, rfl, hwl, hw, P, hP, hPM, fun x => ⟨.inl, fun h => by
      rcases h with h | ⟨i, -, -, h1, h2, -⟩
      · exact h
      · omega⟩⟩

/-- **The places of the steps to instances wanted** (`global_reads_of_loop2`). -/
theorem wanted_steps_spec (out : eval.query.world.Globals)
    (steps : alloc.vec.Vec (Usize × Usize × eval.query.table.IdSet)) (wanted : alloc.vec.Vec Bool)
    {M : Nat} (hM : 2 * M + 2 ≤ Usize.max)
    (hst : ∀ st ∈ steps.val, st.2.1.val < wanted.val.length ∧
      ∃ ys, IdSetRep st.2.2 ys ∧ ∀ y ∈ ys, y < M)
    (s : Usize) (hs : s.val ≤ steps.val.length) {P : List Nat} (hP : IdSetRep out.places P)
    (hPM : ∀ x ∈ P, x < M) :
    eval.query.world.World.global_reads_of_loop2 out steps wanted s ⦃ r =>
      r.edges = out.edges ∧ ∃ P', IdSetRep r.places P' ∧ (∀ x ∈ P', x < M) ∧
        ∀ x, x ∈ P' ↔ x ∈ P ∨ ∃ (i : Nat) (st : Usize × Usize × eval.query.table.IdSet) (ys : List Nat), s.val ≤ i ∧ steps.val[i]? = some st ∧
          wanted.val[st.2.1.val]? = some true ∧ IdSetRep st.2.2 ys ∧ x ∈ ys ⦄ := by
  unfold eval.query.world.World.global_reads_of_loop2
    eval.query.world.World.global_reads_of_loop2.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.Globals × Usize) => steps.val.length - q.2.val)
    (inv := fun q => s.val ≤ q.2.val ∧ q.2.val ≤ steps.val.length ∧ q.1.edges = out.edges ∧
      ∃ P1, IdSetRep q.1.places P1 ∧ (∀ x ∈ P1, x < M) ∧
        ∀ x, x ∈ P1 ↔ x ∈ P ∨ ∃ (i : Nat) (st : Usize × Usize × eval.query.table.IdSet) (ys : List Nat), s.val ≤ i ∧ i < q.2.val ∧ steps.val[i]? = some st ∧
          wanted.val[st.2.1.val]? = some true ∧ IdSetRep st.2.2 ys ∧ x ∈ ys)
  · rintro ⟨o1, j⟩ ⟨hsj, hjl, he, P1, hP1, hP1M, hP1i⟩
    dsimp only at hsj hjl he hP1 hP1M hP1i ⊢
    by_cases hjn : j.val < steps.val.length
    · have hjn' : j < alloc.vec.Vec.len steps := by
        have := alloc.vec.Vec.len_val steps; scalar_tac
      simp only [hjn', ↓reduceIte]
      step with alloc.vec.Vec.index_usize_spec steps j hjn as ⟨i1, i2, is, hxe⟩
      have hxv : steps.val[j.val]? = some (i1, i2, is) := by
        rw [List.getElem?_eq_getElem hjn, hxe]
      obtain ⟨hi2, ys, hys, hysM⟩ := hst _ (List.mem_of_getElem? hxv)
      rw [vec_index_usize_ok' wanted i2 (List.getElem?_eq_getElem hi2), bind_ok]
      by_cases hb : wanted.val[i2.val] = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨⟨ch, is1⟩, hins, -, hU⟩ := spec_imp_exists (idSet_insert_all_spec hP1 hys (by
          have := length_le_of_rep hP1 hP1M
          have := length_le_of_rep hys hysM
          omega))
        rw [hins]
        simp only [bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by omega, he, ⟨idUnion P1 ys, hU, fun x hx => ?_, fun x => ?_⟩, by omega⟩
        · rcases mem_idUnion.mp hx with hx | hx
          · exact hP1M x hx
          · exact hysM x hx
        · rw [mem_idUnion, hP1i]
          constructor
          · rintro ((h | ⟨i, st, ys', h1, h2, h3, h4, h5, h6⟩) | h)
            · exact .inl h
            · exact .inr ⟨i, st, ys', h1, by omega, h3, h4, h5, h6⟩
            · exact .inr ⟨j.val, (i1, i2, is), ys, hsj, by omega, hxv,
                by rw [List.getElem?_eq_getElem hi2, hb], hys, h⟩
          · rintro (h | ⟨i, st, ys', h1, h2, h3, h4, h5, h6⟩)
            · exact .inl (.inl h)
            · by_cases hi : i < j.val
              · exact .inl (.inr ⟨i, st, ys', h1, hi, h3, h4, h5, h6⟩)
              · have : i = j.val := by omega
                subst this
                rw [hxv] at h3
                cases h3
                have := idSetRep_same hys h5
                subst this
                exact .inr h6
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by omega, he, ⟨P1, hP1, hP1M, fun x => ?_⟩, by omega⟩
        rw [hP1i]
        constructor
        · rintro (h | ⟨i, st, ys', h1, h2, h3, h4, h5, h6⟩)
          · exact .inl h
          · exact .inr ⟨i, st, ys', h1, by omega, h3, h4, h5, h6⟩
        · rintro (h | ⟨i, st, ys', h1, h2, h3, h4, h5, h6⟩)
          · exact .inl h
          · by_cases hi : i < j.val
            · exact .inr ⟨i, st, ys', h1, hi, h3, h4, h5, h6⟩
            · have : i = j.val := by omega
              subst this
              rw [hxv] at h3
              cases h3
              rw [List.getElem?_eq_getElem hi2] at h4
              exact absurd (Option.some.inj h4) hb
    · have hjn' : ¬ j < alloc.vec.Vec.len steps := by
        have := alloc.vec.Vec.len_val steps; scalar_tac
      simp only [hjn', ↓reduceIte, spec_ok]
      refine ⟨he, P1, hP1, hP1M, fun x => ?_⟩
      rw [hP1i]
      constructor
      · rintro (h | ⟨i, st, ys', h1, -, h3, h4, h5, h6⟩)
        · exact .inl h
        · exact .inr ⟨i, st, ys', h1, h3, h4, h5, h6⟩
      · rintro (h | ⟨i, st, ys', h1, h3, h4, h5, h6⟩)
        · exact .inl h
        · exact .inr ⟨i, st, ys', h1, by have := (List.getElem?_eq_some_iff.mp h3).1; omega,
            h3, h4, h5, h6⟩
  · dsimp only
    exact ⟨le_rfl, hs, rfl, P, hP, hPM, fun x => ⟨.inl, fun h => by
      rcases h with h | ⟨i, -, -, h1, h2, -⟩
      · exact h
      · omega⟩⟩

end Lemma.Link.QueryWorld
