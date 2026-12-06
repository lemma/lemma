module
public import Proofs.Room.Q2Tab

/-! `plan::room` (`query_room`), the loops by fuel: `member_counts`, `row_depths` and
`region_frames` repeat a step at most `fuel` times and stop where the step gives back what it was
given. The Lean defines the counts by fuel (`Room.mc`, `Room.rhoF`, `Room.regionF`, `Room.ownF`):
`x (k + 1) = step (x k)`. Where the Rust step gives back its input, it gives it back at every later
round, so the value of the loop is that of the step repeated `fuel` times (`fix_loop_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

/-- The body of a loop by fuel that stops at a fixpoint: a round makes a fresh value with `mk`, the
next value with `run`, compares it with the value with `same`, and counts. -/
def FixBody {α β : Type} (body : α × U128 × Bool → Result (ControlFlow (α × U128 × Bool) α))
    (fuel : U128) (mk : Result β) (run : β → α → Result α) (same : α → α → Result Bool) : Prop :=
  ∀ v k s, body (v, k, s) =
    if s then ok (done v)
    else if k < fuel then
      Bind.bind (Bind.bind mk fun x => run x v) fun nx => do
        let s1 ← same nx v
        let k1 ← k + 1#u128
        ok (cont (nx, k1, s1))
    else ok (done v)

/-- A loop by fuel that stops at a fixpoint gives the value of the step repeated `fuel` times: `R k`
is what the value of round `k` stands for, and the step takes a value of round `k` to one of round
`k + 1`. -/
theorem fix_loop_spec {α β : Type}
    (body : α × U128 × Bool → Result (ControlFlow (α × U128 × Bool) α))
    (fuel : U128) (mk : Result β) (run : β → α → Result α) (same : α → α → Result Bool)
    (hbody : FixBody body fuel mk run same)
    (hsame : ∀ a b, same a b ⦃ r => r = true → a = b ⦄)
    (R : Nat → α → Prop)
    (hstep : ∀ k v, R k v → (do let x ← mk; run x v) ⦃ nx => R (k + 1) nx ⦄)
    (v0 : α) (h0 : R 0 v0) :
    loop body (v0, 0#u128, false) ⦃ r => R fuel.val r ⦄ := by
  -- a value that the step gives back stands for every later round
  have hfix : ∀ v k, R k v → (do let x ← mk; run x v) = ok v → ∀ j, k ≤ j → R j v := by
    intro v k hR hok j hj
    induction j with
    | zero => have : k = 0 := by omega
              exact this ▸ hR
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hj with h | h
      · exact h ▸ hR
      · have hRj := ih (by omega)
        have := hstep j v hRj
        rw [hok] at this
        simpa using this
  apply loop.spec_decr_nat
    (measure := fun (q : α × U128 × Bool) => fuel.val - q.2.1.val + (if q.2.2 then 0 else 1))
    (inv := fun q => q.2.1.val ≤ fuel.val ∧ R q.2.1.val q.1 ∧
      (q.2.2 = true → (do let x ← mk; run x q.1) = ok q.1))
  · rintro ⟨v, k, s⟩ ⟨hk, hR, hs⟩
    dsimp only at hk hR hs ⊢
    rw [hbody v k s]
    cases s with
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact hfix v k.val hR (hs rfl) fuel.val hk
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hkf : k < fuel
      · have hkf' : k.val < fuel.val := by scalar_tac
        simp only [hkf, ↓reduceIte]
        have hst := hstep k.val v hR
        obtain ⟨nx, hnx, hRn⟩ := Lemma.Proofs.spec_imp_exists hst
        have e2 : Bind.bind mk (fun x => run x v) = ok nx := hnx
        rw [e2]
        simp only [bind_tc_ok]
        step with hsame nx v as ⟨s1, hs1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, by rw [hk1]; exact hRn, ?_, ?_⟩
        · intro h
          have := hs1 h
          subst this
          exact hnx
        · rw [hk1]; split <;> omega
      · have hkf' : ¬ k.val < fuel.val := by scalar_tac
        simp only [hkf, ↓reduceIte, spec_ok]
        have : k.val = fuel.val := by omega
        rw [← this]; exact hR
  · exact ⟨by simp, by simpa using h0, fun h => absurd h Bool.false_ne_true⟩


theorem VRep_congr {xs : List U128} {n : Nat} {f f' : Nat → Nat} (h : VRep xs n f)
    (he : ∀ i, i < n → f i = f' i) : VRep xs n f' :=
  ⟨h.1, fun i hi => by rw [h.2 i hi, he i (h.1 ▸ hi)]⟩

theorem foldr_max_concat (L : List Nat) (x : Nat) :
    (L ++ [x]).foldr max 0 = max (L.foldr max 0) x := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

theorem deref_mut_eq (v : alloc.vec.Vec U128) :
    lift (alloc.vec.Vec.deref_mut v) =
      ok (v.slice, fun s => ({ slice := s } : alloc.vec.Vec U128)) := rfl

/-! ## `row_depths` -/

/-- The ids of the `Vec` at `p`, empty when there is none. -/
def idsAt (xs : List (alloc.vec.Vec Usize)) (p : Nat) : List Nat :=
  ((xs[p]?).map ids).getD []

/-- What the definition `p` gives `g` in a round of `row_depths` (`Room.rhoStep`): the rows of `p`
when it applies `g`, one more (at most `N + 1`) when it has a row member of `g`. -/
def rhoC (ap rw : List (alloc.vec.Vec Usize)) (N : Nat) (f : Nat → Nat) (p g : Nat) : Nat :=
  max (if g ∈ idsAt ap p then f p else 0) (if g ∈ idsAt rw p then min (f p + 1) (N + 1) else 0)

/-- A round of `row_depths` over the first `P` definitions. -/
def rhoAcc (ap rw : List (alloc.vec.Vec Usize)) (N : Nat) (f : Nat → Nat) (P g : Nat) : Nat :=
  ((List.range P).map fun p => rhoC ap rw N f p g).foldr max 0

/-- A round of `row_depths`. -/
def rhoR (ap rw : List (alloc.vec.Vec Usize)) (N : Nat) (f : Nat → Nat) : Nat → Nat :=
  rhoAcc ap rw N f ap.length

/-- `rhoR` repeated. -/
def rhoIt (ap rw : List (alloc.vec.Vec Usize)) (N : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => rhoR ap rw N (rhoIt ap rw N k)

theorem idsAt_take_mem (v : alloc.vec.Vec Usize) (i : Nat) (h : i < v.val.length) (g : Nat) :
    g ∈ ((ids v).take (i + 1)) ↔ g ∈ (ids v).take i ∨ g = (v.val[i]).val := by
  have hi : (ids v)[i]? = some (v.val[i]).val := by simp [ids, h]
  rw [List.take_add_one, hi]
  simp [or_comm]

/-- The loop over the applications of `p`. -/
theorem rho_apps_spec (ap : Slice (alloc.vec.Vec Usize)) (val : alloc.vec.Vec U128) (n : Nat)
    (f acc : Nat → Nat) (hv : VRep val.val n f) (p : Usize) (hp : p.val < ap.val.length)
    (hpn : p.val < n) (next : alloc.vec.Vec U128) (hn : VRep next.val n acc) :
    plan.room.row_depths_loop0_loop0_loop0 ap val next p 0#usize ⦃ r =>
      VRep r.val n (fun g => max (acc g) (if g ∈ idsAt ap.val p.val then f p.val else 0)) ⦄ := by
  have hpv : ap.val[p.val]? = some ap.val[p.val] := List.getElem?_eq_getElem hp
  have hid : idsAt ap.val p.val = ids ap.val[p.val] := by simp [idsAt, hpv]
  have hvp : p.val < val.val.length := by rw [hv.1]; exact hpn
  unfold plan.room.row_depths_loop0_loop0_loop0 plan.room.row_depths_loop0_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => (ap.val[p.val]).val.length - q.2.val)
    (inv := fun q => q.2.val ≤ (ap.val[p.val]).val.length ∧
      VRep q.1.val n (fun g => max (acc g)
        (if g ∈ (ids ap.val[p.val]).take q.2.val then f p.val else 0)))
  · rintro ⟨nx, i⟩ ⟨hi, hnx⟩
    dsimp only at hi hnx ⊢
    rw [slice_at p hpv]
    simp only [bind_ok]
    by_cases hil : i < alloc.vec.Vec.len ap.val[p.val]
    · have hil' : i.val < (ap.val[p.val]).val.length := (vec_len_lt _ i).mp hil
      simp only [hil, ↓reduceIte, deref_mut_eq, bind_ok, alloc.vec.Vec.index_slice_index]
      rw [vec_idx i (List.getElem?_eq_getElem hil'), vec_idx p (List.getElem?_eq_getElem hvp)]
      simp only [bind_ok]
      step with put_max_spec nx.slice n _ hnx _ val.val[p.val] (f p.val) (hv.2 _ hvp) as ⟨s1, hs1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      refine VRep_congr hs1 fun g _ => ?_
      simp only [hi1, idsAt_take_mem _ _ hil']
      by_cases hg : g = ((ap.val[p.val]).val[i.val]).val
      · simp only [hg, ↓reduceIte, or_true]
        by_cases hm : ((ap.val[p.val]).val[i.val]).val ∈ (ids ap.val[p.val]).take i.val <;>
          simp only [hm, ↓reduceIte] <;> omega
      · simp [hg]
    · have hil' : ¬ i.val < (ap.val[p.val]).val.length := fun h => hil ((vec_len_lt _ i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = (ids ap.val[p.val]).length := by simp [ids]; omega
      rw [hie, List.take_length, ← hid] at hnx
      exact hnx
  · refine ⟨by simp, VRep_congr hn fun g _ => by simp⟩

/-- The loop over the row members of `p`. -/
theorem rho_rows_spec (rw : Slice (alloc.vec.Vec Usize)) (rows : U128) (N : Nat)
    (hN : rows.val = cl N) (val : alloc.vec.Vec U128) (n : Nat)
    (f acc : Nat → Nat) (hv : VRep val.val n f) (p : Usize) (hp : p.val < rw.val.length)
    (hpn : p.val < n) (next : alloc.vec.Vec U128) (hn : VRep next.val n acc) :
    plan.room.row_depths_loop0_loop0_loop1 rw rows val next p 0#usize ⦃ r =>
      VRep r.val n (fun g => max (acc g)
        (if g ∈ idsAt rw.val p.val then min (f p.val + 1) (N + 1) else 0)) ⦄ := by
  have hpv : rw.val[p.val]? = some rw.val[p.val] := List.getElem?_eq_getElem hp
  have hid : idsAt rw.val p.val = ids rw.val[p.val] := by simp [idsAt, hpv]
  have hvp : p.val < val.val.length := by rw [hv.1]; exact hpn
  have h1 : (1#u128 : U128).val = cl 1 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
  unfold plan.room.row_depths_loop0_loop0_loop1 plan.room.row_depths_loop0_loop0_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => (rw.val[p.val]).val.length - q.2.val)
    (inv := fun q => q.2.val ≤ (rw.val[p.val]).val.length ∧
      VRep q.1.val n (fun g => max (acc g)
        (if g ∈ (ids rw.val[p.val]).take q.2.val then min (f p.val + 1) (N + 1) else 0)))
  · rintro ⟨nx, i⟩ ⟨hi, hnx⟩
    dsimp only at hi hnx ⊢
    rw [slice_at p hpv]
    simp only [bind_ok]
    by_cases hil : i < alloc.vec.Vec.len rw.val[p.val]
    · have hil' : i.val < (rw.val[p.val]).val.length := (vec_len_lt _ i).mp hil
      simp only [hil, ↓reduceIte, deref_mut_eq, bind_ok, alloc.vec.Vec.index_slice_index]
      rw [vec_idx i (List.getElem?_eq_getElem hil'), vec_idx p (List.getElem?_eq_getElem hvp)]
      simp only [bind_ok]
      step with sat_add_cl val.val[p.val] 1#u128 (f p.val) 1 (hv.2 _ hvp) h1 as ⟨a, ha⟩
      step with sat_add_cl rows 1#u128 N 1 hN h1 as ⟨b, hb⟩
      step with min_cl a b (f p.val + 1) (N + 1) ha hb as ⟨c, hc⟩
      step with put_max_spec nx.slice n _ hnx _ c (min (f p.val + 1) (N + 1)) hc as ⟨s1, hs1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      refine VRep_congr hs1 fun g _ => ?_
      simp only [hi1, idsAt_take_mem _ _ hil']
      by_cases hg : g = ((rw.val[p.val]).val[i.val]).val
      · simp only [hg, ↓reduceIte, or_true]
        by_cases hm : ((rw.val[p.val]).val[i.val]).val ∈ (ids rw.val[p.val]).take i.val <;>
          simp only [hm, ↓reduceIte] <;> omega
      · simp [hg]
    · have hil' : ¬ i.val < (rw.val[p.val]).val.length := fun h => hil ((vec_len_lt _ i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = (ids rw.val[p.val]).length := by simp [ids]; omega
      rw [hie, List.take_length, ← hid] at hnx
      exact hnx
  · refine ⟨by simp, VRep_congr hn fun g _ => by simp⟩

/-- A round of `row_depths` over the definitions from `p`. -/
theorem rho_round_spec (ap rw : Slice (alloc.vec.Vec Usize)) (rows : U128) (N : Nat)
    (hN : rows.val = cl N) (n : Usize) (hna : ap.val.length = n.val) (hnr : rw.val.length = n.val)
    (val : alloc.vec.Vec U128) (f : Nat → Nat) (hv : VRep val.val n.val f)
    (next : alloc.vec.Vec U128) (p : Usize) (hp : p.val ≤ n.val)
    (hn : VRep next.val n.val (rhoAcc ap.val rw.val N f p.val)) :
    plan.room.row_depths_loop0_loop0 ap rw rows n val next p ⦃ r =>
      VRep r.val n.val (rhoR ap.val rw.val N f) ⦄ := by
  unfold plan.room.row_depths_loop0_loop0 plan.room.row_depths_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ VRep q.1.val n.val (rhoAcc ap.val rw.val N f q.2.val))
  · rintro ⟨nx, q⟩ ⟨hq, hnx⟩
    dsimp only at hq hnx ⊢
    by_cases hqn : q < n
    · have hqn' : q.val < n.val := by scalar_tac
      simp only [hqn, ↓reduceIte]
      step with rho_apps_spec ap val n.val f _ hv q (by omega) hqn' nx hnx as ⟨n1, hn1⟩
      step with rho_rows_spec rw rows N hN val n.val f _ hv q (by omega) hqn' n1 hn1 as ⟨n2, hn2⟩
      step as ⟨q1, hq1⟩
      refine ⟨by omega, ?_, by omega⟩
      refine VRep_congr hn2 fun g _ => ?_
      rw [hq1]
      unfold rhoAcc
      rw [List.range_succ, List.map_append, List.map_singleton, foldr_max_concat]
      unfold rhoC
      omega
    · have hqn' : ¬ q.val < n.val := by scalar_tac
      simp only [hqn, ↓reduceIte, spec_ok]
      have : q.val = n.val := by omega
      unfold rhoR
      rw [hna]
      rw [this] at hnx
      exact hnx
  · exact ⟨hp, hn⟩


theorem rhoAcc_zero (ap rw : List (alloc.vec.Vec Usize)) (N : Nat) (f : Nat → Nat) (g : Nat) :
    rhoAcc ap rw N f 0 g = 0 := by simp [rhoAcc]

/-- The final loop of `row_depths`: each at most `N`. -/
theorem rho_out_spec (rows : U128) (N : Nat) (hN : rows.val = cl N) (n : Usize)
    (val : alloc.vec.Vec U128) (g : Nat → Nat) (hv : VRep val.val n.val g) :
    plan.room.row_depths_loop1 rows n val (alloc.vec.Vec.new U128) 0#usize ⦃ r =>
      VRep r.val n.val (fun d => min N (g d)) ⦄ := by
  unfold plan.room.row_depths_loop1 plan.room.row_depths_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧
      ∀ i (h : i < q.1.val.length), (q.1.val[i]).val = cl (min N (g i)))
  · rintro ⟨out, d⟩ ⟨hd, hl, ho⟩
    dsimp only at hd hl ho ⊢
    by_cases hdn : d < n
    · have hdn' : d.val < n.val := by scalar_tac
      have hdv : d.val < val.val.length := by rw [hv.1]; exact hdn'
      simp only [hdn, ↓reduceIte, alloc.vec.Vec.index_slice_index]
      rw [vec_idx d (List.getElem?_eq_getElem hdv)]
      simp only [bind_ok]
      step with min_cl rows val.val[d.val] N (g d.val) hN (hv.2 _ hdv) as ⟨m, hm⟩
      have hcap : out.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec out m hcap as ⟨o1, ho1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [ho1]; simp; omega
      · intro i hi
        have hi2 : i < (out.val ++ [m]).length := by rw [← ho1]; exact hi
        rw [List.getElem_of_eq ho1 hi]
        by_cases hil : i < out.val.length
        · rw [List.getElem_append_left hil]; exact ho i hil
        · have : i = out.val.length := by simp at hi2; omega
          subst this
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          rw [hm, hl]
    · have hdn' : ¬ d.val < n.val := by scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      exact ⟨by omega, ho⟩
  · exact ⟨by simp, by simp, fun i h => by simp at h⟩

/-- `row_depths`: the rows on the key of each definition, at most `N`, by `depthFuel` rounds. -/
theorem row_depths_spec (hp : Platform64) (ap rw : Slice (alloc.vec.Vec Usize)) (rows : U128)
    (N : Nat) (hN : rows.val = N) (hNc : N ≤ planCap) (hlen : rw.val.length = ap.val.length)
    (hfuel : (N + 1) * (ap.val.length + 1) ≤ planCap) :
    plan.room.row_depths ap rw rows ⦃ r =>
      VRep r.val ap.val.length (fun d =>
        min N (rhoIt ap.val rw.val N ((N + 1) * (ap.val.length + 1)) d)) ⦄ := by
  unfold plan.room.row_depths
  have hN' : rows.val = cl N := by rw [hN, cl_of_le hNc]
  have h1 : (1#u128 : U128).val = cl 1 := by rw [cl_of_le (by unfold planCap; omega)]; rfl
  have hnl : (Slice.len ap).val = ap.val.length := rfl
  step with sat_add_cl rows 1#u128 N 1 hN' h1 as ⟨a, ha⟩
  step as ⟨c, hc⟩
  have hc' : c.val = cl ap.val.length := by
    have hpl := ap.property
    have hum : Usize.max < 2 ^ 100 := by rw [pl2_usize_max_64 hp]; omega
    rw [cl_of_le (by unfold planCap; omega), hc, UScalar.cast_val_eq]
    rw [hnl]
    apply Nat.mod_eq_of_lt
    have : (2 : Nat) ^ UScalarTy.U128.numBits = 2 ^ 128 := by simp [UScalarTy.numBits]
    rw [this]
    omega
  step with sat_add_cl c 1#u128 ap.val.length 1 hc' h1 as ⟨b, hb⟩
  step with sat_mul_cl a b (N + 1) (ap.val.length + 1) ha hb as ⟨fuel, hfu⟩
  have hfv : fuel.val = (N + 1) * (ap.val.length + 1) := by rw [hfu, cl_of_le hfuel]
  step with zeros_rep (Slice.len ap) as ⟨v0, hv0⟩
  have hfix := fix_loop_spec
    (fun x => plan.room.row_depths_loop0.body ap rw rows (Slice.len ap) fuel x.1 x.2.1 x.2.2) fuel
    (plan.room.zeros (Slice.len ap))
    (fun nx v => plan.room.row_depths_loop0_loop0 ap rw rows (Slice.len ap) v nx 0#usize)
    (fun a b => plan.room.same_counts (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b))
    (by
      intro v k s
      simp only [plan.room.row_depths_loop0.body]
      split_ifs
      · rfl
      · rw [bind_assoc_eq]; rfl
      · rfl)
    (by
      intro x y
      refine spec_mono (same_counts_spec _ _) fun r hr h => ?_
      have := hr.mp h
      exact alloc.vec.Vec.ext x y (by simpa [alloc.vec.Vec.deref, Slice.from_val] using this))
    (fun k v => VRep v.val ap.val.length (rhoIt ap.val rw.val N k))
    (by
      intro k v hv
      step with zeros_rep (Slice.len ap) as ⟨nx, hnx⟩
      rw [hnl] at hnx
      have := rho_round_spec ap rw rows N hN' (Slice.len ap) hnl.symm (by rw [hlen, hnl]) v
        (rhoIt ap.val rw.val N k) (hnl ▸ hv) nx 0#usize (by simp)
        (VRep_congr hnx fun g _ => by simp [rhoAcc_zero])
      refine spec_mono this fun r hr => ?_
      rw [hnl] at hr
      exact hr)
    v0 (by rw [hnl] at hv0; exact VRep_congr hv0 fun g _ => rfl)
  unfold plan.room.row_depths_loop0
  step with hfix as ⟨v1, hv1⟩
  rw [hfv] at hv1
  have := rho_out_spec rows N hN' (Slice.len ap) v1 _ (hnl ▸ hv1)
  rw [hnl] at this
  exact this


/-- The applications and the row members of the Rust are those of the program: `ap[p]` holds `g`
exactly when an occurrence of `p` applies `g`, `rw[p]` exactly when `p` has a row member of `g`. -/
def RhoLists (P : Program) (A : Annotations) (ap rw : List (alloc.vec.Vec Usize)) : Prop :=
  ap.length = P.definitions.length ∧
    ∀ p g, p < P.definitions.length →
      (g ∈ idsAt ap p ↔ ((P.definitions[p]?).map fun D => (D.occs A p 0).any fun o =>
          match o.1 with
          | .apply f _ _ => decide (f = g)
          | _ => false).getD false = true) ∧
      (g ∈ idsAt rw p ↔ 0 < Room.rowMembers P p g)

theorem zipIdx_map_range' {α β : Type} (defs : List α) (H : α × Nat → β) (z : β) :
    (defs.zipIdx).map H = (List.range defs.length).map (fun q => (defs[q]?).elim z (fun D => H (D, q))) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < defs.length <;> simp [h]

/-- A round of the Rust is `Room.rhoStep`. -/
theorem rhoR_eq (P : Program) (A : Annotations) (ap rw : List (alloc.vec.Vec Usize)) (N : Nat)
    (h : RhoLists P A ap rw) (f : Nat → Nat) (g : Nat) :
    rhoR ap rw N f g = Room.rhoStep P A N f g := by
  unfold rhoR rhoAcc Room.rhoStep
  rw [zipIdx_map_range' P.definitions _ 0, h.1]
  congr 1
  apply List.map_congr_left
  intro q hq
  have hq' : q < P.definitions.length := List.mem_range.mp hq
  obtain ⟨ha, hr⟩ := h.2 q g hq'
  rw [List.getElem?_eq_getElem hq'] at ha ⊢
  simp only [Option.map_some, Option.getD_some] at ha
  simp only [Option.elim_some]
  unfold rhoC
  split_ifs with c1 c2 c3 c4 c5 c6 c7 <;>
    first
    | rfl
    | (exfalso; exact ‹¬ _› (ha.mp ‹_›))
    | (exfalso; exact ‹¬ _› (ha.mpr ‹_›))
    | (exfalso; exact ‹¬ _› (hr.mp ‹_›))
    | (exfalso; exact ‹¬ _› (hr.mpr ‹_›))

/-- The rounds of the Rust are `Room.rhoF`. -/
theorem rhoIt_eq (P : Program) (A : Annotations) (ap rw : List (alloc.vec.Vec Usize)) (N : Nat)
    (h : RhoLists P A ap rw) : ∀ k, rhoIt ap rw N k = Room.rhoF P A N k
  | 0 => rfl
  | k + 1 => by
    funext g
    show rhoR ap rw N (rhoIt ap rw N k) g = Room.rhoStep P A N (Room.rhoF P A N k) g
    rw [rhoIt_eq P A ap rw N h k, rhoR_eq P A ap rw N h]


/-! ## `region_frames` -/

/-- The applications of the shape of `p`, with their weights. -/
def appsAt (sh : List plan.room.Shape) (p : Nat) : List (Usize × U128) :=
  ((sh[p]?).map (·.apps.val)).getD []

/-- What the applications of `p` give `g` in a round of `region_frames`, the weight of the
application `i` of `p` being `wt p i` (the Rust holds it saturated). -/
def regA (sh : List plan.room.Shape) (wt : Nat → Nat → Nat) (f : Nat → Nat) (p g : Nat) : Nat :=
  ((List.range (appsAt sh p).length).map fun i =>
    if ((appsAt sh p)[i]?.map (·.1.val)) = some g then f p * wt p i else 0).sum

/-- What `p` gives `g` in a round of `region_frames`. -/
def regP (sh : List plan.room.Shape) (rw : List (alloc.vec.Vec Usize)) (wr : Bool)
    (wt : Nat → Nat → Nat) (f : Nat → Nat) (p g : Nat) : Nat :=
  regA sh wt f p g + if wr then ((idsAt rw p).filter (· = g)).length * f p else 0

/-- A round of `region_frames` over the first `P` definitions. -/
def regAcc (sh : List plan.room.Shape) (rw : List (alloc.vec.Vec Usize)) (wr : Bool)
    (wt : Nat → Nat → Nat) (dd : Nat) (f : Nat → Nat) (P g : Nat) : Nat :=
  (if g = dd then 1 else 0) + ((List.range P).map fun p => regP sh rw wr wt f p g).sum

/-- `region_frames` repeated. -/
def regIt (sh : List plan.room.Shape) (rw : List (alloc.vec.Vec Usize)) (wr : Bool)
    (wt : Nat → Nat → Nat) (dd : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => regAcc sh rw wr wt dd (regIt sh rw wr wt dd k) sh.length

/-- The weights of the Rust are those of `wt`, saturated. -/
def WtRep (sh : List plan.room.Shape) (wt : Nat → Nat → Nat) : Prop :=
  ∀ p i (x : Usize × U128), (appsAt sh p)[i]? = some x → x.2.val = cl (wt p i)

theorem regA_take_succ (sh : List plan.room.Shape) (wt : Nat → Nat → Nat) (f : Nat → Nat)
    (p g i : Nat) (x : Usize × U128) (hx : (appsAt sh p)[i]? = some x) :
    ((List.range (i + 1)).map fun j =>
      if ((appsAt sh p)[j]?.map (·.1.val)) = some g then f p * wt p j else 0).sum =
    ((List.range i).map fun j =>
      if ((appsAt sh p)[j]?.map (·.1.val)) = some g then f p * wt p j else 0).sum +
      (if x.1.val = g then f p * wt p i else 0) := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp [hx]

/-- The loop over the applications of `p`. -/
theorem reg_apps_spec (sh : Slice plan.room.Shape) (wt : Nat → Nat → Nat) (hw : WtRep sh.val wt)
    (val : alloc.vec.Vec U128) (n : Nat) (f acc : Nat → Nat) (hv : VRep val.val n f) (p : Usize)
    (hp : p.val < sh.val.length) (hpn : p.val < n) (next : alloc.vec.Vec U128)
    (hn : VRep next.val n acc) :
    plan.room.region_frames_loop0_loop0_loop0 sh val next p 0#usize ⦃ r =>
      VRep r.val n (fun g => acc g + regA sh.val wt f p.val g) ⦄ := by
  have hpv : sh.val[p.val]? = some sh.val[p.val] := List.getElem?_eq_getElem hp
  have hid : appsAt sh.val p.val = (sh.val[p.val]).apps.val := by simp [appsAt, hpv]
  have hvp : p.val < val.val.length := by rw [hv.1]; exact hpn
  unfold plan.room.region_frames_loop0_loop0_loop0 plan.room.region_frames_loop0_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => (sh.val[p.val]).apps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ (sh.val[p.val]).apps.val.length ∧
      VRep q.1.val n (fun g => acc g + ((List.range q.2.val).map fun j =>
        if ((appsAt sh.val p.val)[j]?.map (·.1.val)) = some g then f p.val * wt p.val j
        else 0).sum))
  · rintro ⟨nx, i⟩ ⟨hi, hnx⟩
    dsimp only at hi hnx ⊢
    rw [slice_at p hpv]
    simp only [bind_ok]
    by_cases hil : i < alloc.vec.Vec.len (sh.val[p.val]).apps
    · have hil' : i.val < (sh.val[p.val]).apps.val.length := (vec_len_lt _ i).mp hil
      simp only [hil, ↓reduceIte, alloc.vec.Vec.index_slice_index]
      step as ⟨g0, w0, hgw⟩
      have hx : (appsAt sh.val p.val)[i.val]? = some (g0, w0) := by
        rw [hid, List.getElem?_eq_getElem hil', hgw]
      have hw0 : w0.val = cl (wt p.val i.val) := hw p.val i.val _ hx
      simp only [deref_mut_eq, bind_ok]
      rw [vec_idx p (List.getElem?_eq_getElem hvp)]
      simp only [bind_ok]
      step with sat_mul_cl val.val[p.val] w0 (f p.val) (wt p.val i.val) (hv.2 _ hvp) hw0
        as ⟨m, hm⟩
      step with put_add_spec nx.slice n _ hnx g0 m (f p.val * wt p.val i.val) hm as ⟨s1, hs1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      refine VRep_congr hs1 fun g _ => ?_
      simp only [hi1]
      rw [regA_take_succ sh.val wt f p.val g i.val (g0, w0) hx]
      by_cases hg : g = g0.val
      · subst hg; simp; omega
      · have : ¬ g0.val = g := fun h => hg h.symm
        simp [hg, this]
    · have hil' : ¬ i.val < (sh.val[p.val]).apps.val.length := fun h => hil ((vec_len_lt _ i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = (appsAt sh.val p.val).length := by rw [hid]; omega
      rw [hie] at hnx
      exact hnx
  · refine ⟨by simp, VRep_congr hn fun g _ => by simp⟩


theorem filter_ids_length (v : alloc.vec.Vec Usize) (g : Nat) :
    (v.val.filter fun x => decide (x.val = g)).length = ((ids v).filter (· = g)).length := by
  unfold ids
  rw [List.filter_map, List.length_map]
  rfl

/-- A round of `region_frames` over the definitions from `p`. -/
theorem reg_round_spec (sh : Slice plan.room.Shape) (rw : Slice (alloc.vec.Vec Usize)) (wr : Bool)
    (wt : Nat → Nat → Nat) (hw : WtRep sh.val wt) (dd : Nat) (n : Usize)
    (hns : sh.val.length = n.val) (hnr : rw.val.length = n.val)
    (val : alloc.vec.Vec U128) (f : Nat → Nat) (hv : VRep val.val n.val f)
    (next : alloc.vec.Vec U128) (p : Usize) (hp : p.val ≤ n.val)
    (hn : VRep next.val n.val (regAcc sh.val rw.val wr wt dd f p.val)) :
    plan.room.region_frames_loop0_loop0 sh rw wr n val next p ⦃ r =>
      VRep r.val n.val (regAcc sh.val rw.val wr wt dd f n.val) ⦄ := by
  unfold plan.room.region_frames_loop0_loop0 plan.room.region_frames_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ VRep q.1.val n.val (regAcc sh.val rw.val wr wt dd f q.2.val))
  · rintro ⟨nx, q⟩ ⟨hq, hnx⟩
    dsimp only at hq hnx ⊢
    by_cases hqn : q < n
    · have hqn' : q.val < n.val := by scalar_tac
      simp only [hqn, ↓reduceIte]
      step with reg_apps_spec sh wt hw val n.val f _ hv q (by omega) hqn' nx hnx as ⟨n1, hn1⟩
      have hvq : q.val < val.val.length := by rw [hv.1]; exact hqn'
      have hrq : rw.val[q.val]? = some rw.val[q.val] := List.getElem?_eq_getElem (by omega)
      have hstep : ∀ n2 : alloc.vec.Vec U128,
          VRep n2.val n.val (fun g => regAcc sh.val rw.val wr wt dd f q.val g +
            regA sh.val wt f q.val g + (if wr then ((idsAt rw.val q.val).filter (· = g)).length *
              f q.val else 0)) →
          VRep n2.val n.val (regAcc sh.val rw.val wr wt dd f (q.val + 1)) := by
        intro n2 h2
        refine VRep_congr h2 fun g _ => ?_
        unfold regAcc
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        unfold regP
        omega
      cases wr with
      | true =>
        simp only [↓reduceIte, deref_mut_eq, bind_ok]
        rw [slice_at q hrq, vec_idx q (List.getElem?_eq_getElem hvq)]
        simp only [bind_ok]
        step with put_add_all_spec (alloc.vec.Vec.deref rw.val[q.val]) n1.slice n.val _ hn1
          val.val[q.val] (f q.val) (hv.2 _ hvq) as ⟨s2, hs2⟩
        step as ⟨q1, hq1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hq1]
        apply hstep
        refine VRep_congr hs2 fun g _ => ?_
        have hidq : idsAt rw.val q.val = ids rw.val[q.val] := by simp [idsAt, hrq]
        rw [hidq, ← filter_ids_length]
        simp [alloc.vec.Vec.deref, Slice.from_val]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨q1, hq1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hq1]
        apply hstep
        refine VRep_congr hn1 fun g _ => ?_
        simp
    · have hqn' : ¬ q.val < n.val := by scalar_tac
      simp only [hqn, ↓reduceIte, spec_ok]
      have : q.val = n.val := by omega
      rw [this] at hnx
      exact hnx
  · exact ⟨hp, hn⟩

/-- `region_frames`: the frames of each definition in the region of one root of `dd`, by `fuel`
rounds (`Room.regionF` with the rows, `Room.ownF` without, once the weights and the lists are those
of the program). -/
theorem region_frames_spec (sh : Slice plan.room.Shape) (rw : Slice (alloc.vec.Vec Usize))
    (dd : Usize) (fuel : U128) (wr : Bool) (wt : Nat → Nat → Nat) (hw : WtRep sh.val wt)
    (hlen : rw.val.length = sh.val.length) (hdd : dd.val < sh.val.length) :
    plan.room.region_frames sh rw dd fuel wr ⦃ r =>
      VRep r.val sh.val.length (regIt sh.val rw.val wr wt dd.val fuel.val) ⦄ := by
  unfold plan.room.region_frames
  have hnl : (Slice.len sh).val = sh.val.length := rfl
  obtain ⟨z, hz, hzv⟩ := Lemma.Proofs.spec_imp_exists (zeros_spec (Slice.len sh))
  have hzd : z.val[dd.val]? = some 0#u128 := by
    rw [hzv]; simp [hnl, hdd]
  let init : alloc.vec.Vec U128 := z.set dd 1#u128
  have hinit : VRep init.val sh.val.length (regAcc sh.val rw.val wr wt dd.val (fun _ => 0) 0) := by
    refine ⟨by simp [init, hzv, hnl], fun i hi => ?_⟩
    simp only [init, alloc.vec.Vec.set_val_eq, List.getElem_set] at hi ⊢
    unfold regAcc
    by_cases hid : dd.val = i
    · subst hid; simp [cl_one]
    · have : ¬ i = dd.val := fun h => hid h.symm
      simp [hid, this, hzv, cl_zero]
  have hfix := fix_loop_spec
    (fun x => plan.room.region_frames_loop0.body sh rw dd fuel wr (Slice.len sh) x.1 x.2.1 x.2.2)
    fuel (ok init)
    (fun nx v => plan.room.region_frames_loop0_loop0 sh rw wr (Slice.len sh) v nx 0#usize)
    (fun a b => plan.room.same_counts (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b))
    (by
      intro v k s
      simp only [plan.room.region_frames_loop0.body]
      split_ifs
      · rfl
      · rw [hz]
        simp only [bind_tc_ok, bind_ok, alloc.vec.Vec.index_mut_slice_index]
        rw [vec_idx_mut dd hzd]
        simp only [bind_ok]
        rfl
      · rfl)
    (by
      intro x y
      refine spec_mono (same_counts_spec _ _) fun r hr h => ?_
      have := hr.mp h
      exact alloc.vec.Vec.ext x y (by simpa [alloc.vec.Vec.deref, Slice.from_val] using this))
    (fun k v => VRep v.val sh.val.length (regIt sh.val rw.val wr wt dd.val k))
    (by
      intro k v hv
      simp only [bind_ok]
      have := reg_round_spec sh rw wr wt hw dd.val (Slice.len sh) hnl.symm (by rw [hlen, hnl]) v
        (regIt sh.val rw.val wr wt dd.val k) (hnl ▸ hv) init 0#usize (by simp)
        (by
          rw [hnl]
          refine VRep_congr hinit fun g _ => ?_
          simp [regAcc])
      refine spec_mono this fun r hr => ?_
      rw [hnl] at hr
      exact hr)
  dsimp only
  rw [hz]
  simp only [bind_ok]
  unfold plan.room.region_frames_loop0
  have h0 : VRep z.val sh.val.length (regIt sh.val rw.val wr wt dd.val 0) :=
    ⟨by simp [hzv, hnl], fun i hi => by simp [hzv, regIt, cl_zero]⟩
  exact hfix z h0

end Lemma.Link.RoomQ
