module

public import Proofs.Query.SizeMustRule
import all Aeneas.Data.List.List

/-! The sizes of the rounds of `must` (`machine.rs`). A round has at most `roundSteps` steps, since each
step makes a place further, of the at most `P` places that are made, or takes one from the stack. There
are at most `2 * P + 2` rounds, since each changes the set of one of these places. So `must` adds at most
`mustAdds`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.MustLoop Lemma.Ir.MustRule Lemma.Ir.Possible

variable {z : Sizes} {P b : Nat} {nodes : List ir.program.Node} {c : Ctx} {dp : Nat} {S S0 : Place → Set Key}
  {ms ms' : eval.query.machine.Musts} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps' : List Place} {π₀ : Place}

theorem cut_add (E : CutEnv nodes c dp z P b) (N : Place → Prop) : CutEnv nodes c dp (z.add N) P b :=
  ⟨E.places, E.one, E.ensure⟩

/-- The places of a round that are made are at most `P`. -/
theorem round_places (E : CutEnv nodes c dp z P b) (T : St (some z) nodes c dp S ms W heap ps)
    {gs : List Place} (hn : gs.Nodup) (h : ∀ ρ ∈ gs, z.G ρ) : gs.length ≤ P := by
  obtain ⟨w, hS, hc, -, hC, hz⟩ := T.world.ex
  obtain ⟨R, hG⟩ := hz z rfl
  exact E.places hS hc hC R.table hn fun ρ hρ => hG ρ (h ρ hρ)

theorem fst_zip_sublist {α β : Type} : ∀ (xs : List α) (ys : List β), ((xs.zip ys).map (·.1)).Sublist xs
  | [], _ => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by simpa using (fst_zip_sublist xs ys)

/-- The places with a flag are at most `P`, when they are made. -/
theorem round_flags (E : CutEnv nodes c dp z P b) (T : St (some z) nodes c dp S ms W heap ps)
    {v : alloc.vec.Vec Bool} (hv : v.val.length ≤ ps.length) (h : ∀ σ, Flag v ps σ → z.G σ) :
    v.val.count true ≤ P := by
  rw [← flags_filter ps v.val hv]
  refine round_places E T ?_ fun ρ hρ => ?_
  · refine T.world.table.2.1.sublist ((List.Sublist.map _ List.filter_sublist).trans ?_)
    exact fst_zip_sublist ..
  · obtain ⟨⟨σ, x⟩, hx, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    dsimp only at hb h1 h2 ⊢
    subst hb
    exact h σ ⟨i, h1, h2⟩

theorem round_prog (E : CutEnv nodes c dp z P b) {stack : alloc.vec.Vec Usize} {st act : List Place}
    (I : RInv (some z) nodes c dp π₀ S0 S ms W heap ps stack st act) : prog ms ≤ 3 * P := by
  have M := I.rnd.st.musts
  have h1 := round_flags E I.rnd.st (v := ms.finished) (by rw [M.finishedLen]; exact M.le)
    fun σ h => I.made σ (.inl (.inl h)) z rfl
  have h2 := round_flags E I.rnd.st (v := ms.waiting) (by rw [M.waitingLen]; exact M.le)
    fun σ h => I.made σ (.inl (.inr h)) z rfl
  unfold prog
  omega

/-- The places whose set is not every key are at most `P`. -/
theorem round_known (E : CutEnv nodes c dp z P b) (I : REnd (some z) nodes c dp π₀ S0 S ms W heap ps) :
    {σ | S σ ≠ Set.univ}.ncard ≤ P := by
  obtain ⟨hfin, -⟩ := known_le I.rnd.st.musts
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Finset.length_toList]
  exact round_places E I.rnd.st (Finset.nodup_toList _) fun σ h => I.made σ (by simpa using h) z rfl

/-! ## A round -/

/-- What is left of a round: it falls with each step. -/
noncomputable def left (P i : Nat) (ms : eval.query.machine.Musts) (ps st : List Place) : Nat :=
  (3 * P - prog ms) * (2 * i + 4) + (if rk ms ps st = 0 then 0 else i + 2) + st.length

/-- The most steps of a round. -/
def roundSteps (P i : Nat) : Nat := 3 * P * (2 * i + 4) + (i + 2) + 1

/-- What a round adds at most. -/
def mustRoundAdds (P e i : Nat) : Nat := (roundSteps P i + 1) * (mustStepAdds e i + 1)

theorem left_falls {i : Nat} {st st' : List Place} (hp : prog ms' ≤ 3 * P)
    (h : prog ms < prog ms' ∨ (prog ms ≤ prog ms' ∧ rk ms' ps' st' < rk ms ps st))
    (hl : st'.length ≤ st.length + (i + 1)) : left P i ms' ps' st' + 1 ≤ left P i ms ps st := by
  have hk : rk ms' ps' st' = 0 ∨ rk ms' ps' st' = 1 + st'.length := by unfold rk; split <;> simp
  have hk' : rk ms ps st = 0 ∨ rk ms ps st = 1 + st.length := by unfold rk; split <;> simp
  have hup : prog ms < prog ms' → (3 * P - prog ms') * (2 * i + 4) + (2 * i + 4) ≤ (3 * P - prog ms) * (2 * i + 4) :=
    fun h => by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  unfold left
  rcases h with h | ⟨h1, h2⟩
  · have := hup h
    split <;> split <;> omega
  · have : (3 * P - prog ms') * (2 * i + 4) ≤ (3 * P - prog ms) * (2 * i + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    rcases hk with hk | hk <;> rcases hk' with hk' | hk' <;> rw [hk] at h2 ⊢ <;> rw [hk'] at h2 ⊢ <;>
      first | omega | (split <;> split <;> omega)

/-- **`must_round`** -/
theorem must_round_size (E : CutEnv nodes c dp z P b) (hrep : (bare c).Representable)
    (hδ : (bare c).δ = δRust) (I : Rnd (some z) nodes c dp S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.must_round ms W heap id0) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + mustRoundAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → owedCut P b r.2.2.1 r.2.2.2 ≤ owedCut P b W heap + mustRoundAdds P e z.C.insts := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  have hadds : ∀ {j : Nat}, j ≤ roundSteps P z.C.insts →
      j * mustStepAdds e z.C.insts + roundSteps P z.C.insts + mustStepAdds e z.C.insts ≤ mustRoundAdds P e z.C.insts := by
    intro j hj
    have := Nat.mul_le_mul_right (mustStepAdds e z.C.insts) hj
    unfold mustRoundAdds
    generalize roundSteps P z.C.insts = a at *
    generalize mustStepAdds e z.C.insts = b at *
    nlinarith
  unfold eval.query.machine.must_round
  refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun stack hstack => ?_
  have hstack : stack.val = [id0] := by simpa using hstack
  unfold eval.query.machine.must_round_loop
  refine post_loop (fun x => ∃ N S ps st act j,
    RInv (more (some z) N) nodes c dp π₀ S0 S x.1 x.2.1 x.2.2.1 ps x.2.2.2 st act ∧
      j + left P z.C.insts x.1 ps st ≤ roundSteps P z.C.insts ∧
      owedCut P b x.2.1 x.2.2.1 ≤ owedCut P b W heap + j * mustStepAdds e z.C.insts) ?_ ?_
  · refine ⟨fun _ => False, S, ps, [π₀], [], 0, by
      rw [more_none]
      exact ⟨I, by unfold Ids; rw [hstack]; exact .cons hi .nil, fun σ h => by
        rw [List.mem_singleton.mp h]; exact ⟨hg, hs, fun _ h => by cases h; exact hm⟩, .skip .nil (by simp) (by simp),
        fun σ => ⟨fun h => absurd h (hw σ), by simp⟩, by simp, Or.inl (by simp), fun σ h => h.elim
          (fun h => h.elim (fun h => absurd h (hf σ)) fun h => absurd h (hw σ))
          fun h => by intro _ h'; cases h'; exact hSm σ h⟩, ?_, by simp⟩
    have : (3 * P - prog ms) * (2 * z.C.insts + 4) ≤ 3 * P * (2 * z.C.insts + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold left roundSteps
    simp only [List.length_singleton]
    split <;> omega
  rintro ⟨ms1, W1, heap1, stack1⟩ ⟨N1, S1, ps1, st1, act1, j, I1, hj, ho⟩
  dsimp only at I1 hj ho ⊢
  unfold eval.query.machine.must_round_loop.body
  have hl := I1.ids.length_eq
  rw [List.length_reverse] at hl
  rw [show alloc.vec.Vec.is_empty stack1 = ok (decide (stack1.length = 0)) from rfl, bind_ok]
  split
  · refine post_ok.mpr ⟨trivial, fun _ _ => ?_⟩
    have := hadds (j := j) (by omega)
    dsimp only
    omega
  rename_i hne
  have hne : st1 ≠ [] := by
    rintro rfl
    simp only [alloc.vec.Vec.length, hl, List.length_nil, decide_true, not_true] at hne
  have E1 : CutEnv nodes c dp (z.add N1) P b := cut_add E N1
  refine post_bind (post_and (post_spec (must_step_spec hrep hδ (hZ.more N1) I1 hne))
    (must_step_size E1 hrep hδ I1 hne he)) ?_
  rintro ⟨r, ms2, W2, heap2, stack2⟩ ⟨hr, h1, h2⟩
  dsimp only at hr h1 h2
  have hC : (z.add N1).C.insts = z.C.insts := rfl
  rw [hC] at h1 h2
  have hst : st1.length ≤ left P z.C.insts ms1 ps1 st1 := by unfold left; omega
  refine post_branch (fun u hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  · obtain ⟨N2, S2, ps2, st2, act2, I2, -, hpr⟩ := hr
    obtain ⟨g1, g2⟩ := h2 u rfl
    have hp := round_prog (cut_add E1 N2) I2
    have hl2 := I2.ids.length_eq
    rw [List.length_reverse] at hl2
    have hfall := left_falls (i := z.C.insts) hp hpr (by omega)
    rw [more_more] at I2
    refine post_ok.mpr ⟨_, S2, ps2, st2, act2, j + 1, I2, by dsimp only; omega, ?_⟩
    rw [Nat.succ_mul]
    dsimp only
    omega
  · refine post_residual (post_ok.mpr ⟨Full.mono h1 ?_, fun _ h => by cases h⟩)
    have := hadds (j := j) (by omega)
    omega

/-! ## The rounds -/

/-- What `must` adds at most, for at most `P` places, that each read at most `e` sets and at most `i`
instances of an operand. -/
def mustAdds (P e i : Nat) : Nat := 1 + (2 * P + 2) * mustRoundAdds P e i

/-- **`must_loop`** -/
theorem must_loop_size (E : CutEnv nodes c dp z P b) (hrep : (bare c).Representable)
    (hδ : (bare c).δ = δRust) (I : REnd (some z) nodes c dp π₀ S0 S ms W heap ps)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.must_loop W heap id0 ms) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + (2 * P + 1) * mustRoundAdds P e z.C.insts)) := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  let known : (Place → Set Key) → Nat := fun S => {σ | S σ ≠ Set.univ}.ncard
  unfold eval.query.machine.must_loop
  refine post_loop (fun x => ∃ N S0 S ps j, REnd (more (some z) N) nodes c dp π₀ S0 S x.2.2 x.1 x.2.1 ps ∧
    ps[id0.val]? = some π₀ ∧ j + (2 * (P - known S) + if x.2.2.changed = true then 1 else 0) ≤ 2 * P + 1 ∧
    owedCut P b x.1 x.2.1 ≤ owedCut P b W heap + j * mustRoundAdds P e z.C.insts)
    ⟨fun _ => False, S0, S, ps, 0, by rw [more_none]; exact I, hi, by dsimp only; split <;> omega, by simp⟩ ?_
  rintro ⟨W1, heap1, ms1⟩ ⟨N1, S1, S2, ps1, j, I1, hi1, hj, ho⟩
  dsimp only at I1 hi1 hj ho ⊢
  unfold eval.query.machine.must_loop.body
  split
  · rename_i hc
    simp only [hc, ↓reduceIte] at hj
    refine post_bind (post_spec I1.open) ?_
    rintro ms2 ⟨I2, hw2, hf2⟩
    have E1 : CutEnv nodes c dp (z.add N1) P b := cut_add E N1
    have hm1 : InG (more (some z) N1) π₀ := InG.more (fun _ h => by cases h; exact hm) N1
    refine post_bind (post_and
      (post_spec (must_round_spec hrep hδ (hZ.more N1) I2 hw2 hf2 hi1 hg hs hm1 I1.made))
      (must_round_size E1 hrep hδ I2 hw2 hf2 hi1 hg hs (hm1 _ rfl) (fun σ h => I1.made σ h _ rfl) he)) ?_
    rintro ⟨r, ms3, W3, heap3⟩ ⟨hr, h1, h2⟩
    dsimp only at hr h1 h2
    rw [show (z.add N1).C.insts = z.C.insts from rfl] at h1 h2
    refine post_branch (fun u hr' => ?_) (fun s hr' => ?_) <;> subst hr'
    · obtain ⟨N3, S3, ps3, I3, hi3⟩ := hr
      have g1 := h2 u rfl
      have hB : known S3 ≤ P := round_known (cut_add E1 N3) I3
      rw [more_more] at I3
      refine post_ok.mpr ⟨_, S2, S3, ps3, j + 1, I3, hi3, ?_, ?_⟩
      · obtain ⟨hfin, -⟩ := known_le I3.rnd.st.musts
        have hsub : {σ | S2 σ ≠ Set.univ} ⊆ {σ | S3 σ ≠ Set.univ} := fun σ h => I3.rnd.kept σ h
        have h1 : known S2 ≤ known S3 := Set.ncard_le_ncard hsub hfin
        dsimp only
        split
        · rename_i hc3
          obtain ⟨σ, h2, h3⟩ := I3.rnd.shrank hc3
          have : known S2 < known S3 := Set.ncard_lt_ncard ⟨hsub, fun h => h h3 h2⟩ hfin
          omega
        · omega
      · rw [Nat.succ_mul]
        dsimp only
        omega
    · refine post_residual (post_ok.mpr (Full.mono h1 ?_))
      have : (j + 1) * mustRoundAdds P e z.C.insts ≤ (2 * P + 1) * mustRoundAdds P e z.C.insts :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
  · refine post_bind (post_true _) fun ks _ => ?_
    cases ks with
    | All => exact post_ok.mpr trivial
    | Keys s => exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial

/-- **`must`** from a world whose table is settled, at a good place: the heap fills only beyond what the
places owe and `mustAdds`. -/
theorem must_size (E : CutEnv nodes c dp z P b) (hrep : (bare c).Representable) (hδ : (bare c).δ = δRust)
    (hW : WState (some z) nodes c dp W heap ps) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) (hm : z.G π₀)
    {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.must W heap place) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + mustAdds P e z.C.insts)) := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  have hInG : InG (some z) π₀ := fun _ h => by cases h; exact hm
  have hheld : Held z.C z.ctx W heap := by
    obtain ⟨w, -, -, -, -, hz⟩ := hW.ex
    exact (hz z rfl).1.held
  have hle : held W heap ≤ owedCut P b W heap := held_le_owedCut _ _
  unfold mustAdds
  unfold eval.query.machine.must
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_and (post_spec (id_spec hW hp)) (post_and (eval_query_world_World_id hheld place)
    (id_count W place))) ?_
  rintro ⟨r, W1⟩ ⟨⟨ps1, hW1, -, hr⟩, ⟨h1, h2⟩, h3⟩
  dsimp only at hW1 hr h1 h2 h3
  have s1 : owedCut P b W1 heap ≤ owedCut P b W heap + 1 := owedCut_le h2.size h3.ge
  refine post_branch (fun id hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr (Full.mono h1 (by omega)))
  simp only [bind_ok, eval.query.machine.Musts.new]
  have none : ∀ v : alloc.vec.Vec Bool, v.val = [] → ∀ σ, ¬ Flag v ps1 σ := fun v hv σ ⟨i, _, h⟩ => by
    simp [hv] at h
  have I : Rnd (some z) nodes c dp (fun _ => Set.univ) (fun _ => Set.univ)
      { sets := alloc.vec.Vec.new eval.query.machine.KeySet, finished := alloc.vec.Vec.new Bool
        waiting := alloc.vec.Vec.new Bool, possible := alloc.vec.Vec.new Bool
        relied := alloc.vec.Vec.new Bool, changed := false, made := alloc.vec.Vec.new Usize }
      W1 heap ps1 := by
    refine ⟨⟨hW1, ⟨rfl, rfl, rfl, rfl, by simp, fun i σ ks _ h => by simp at h, fun _ _ _ _ => rfl,
      fun _ _ => rfl, fun i σ _ h => by simp at h⟩⟩, ?_, ⟨rfl, fun i h => by simp at h,
      fun x h => by simp at h⟩, fun _ h => h, fun h => by cases h⟩
    exact (Round.start c (Rc c) _ _ _ _).mono (fun σ => iff_of_false (none _ rfl σ) fun h => h)
      (fun _ h => h) fun _ h => h
  refine post_bind (post_and (post_spec (must_round_spec hrep hδ hZ I (none _ rfl) (none _ rfl) hr hg hs hInG
    fun _ h => absurd rfl h)) (must_round_size E hrep hδ I (none _ rfl) (none _ rfl) hr hg hs hm
    (fun _ h => absurd rfl h) he)) ?_
  rintro ⟨r2, ms2, W2, heap2⟩ ⟨hr2, g1, g2⟩
  dsimp only at hr2 g1 g2
  have hmul : (2 * P + 2) * mustRoundAdds P e z.C.insts =
    (2 * P + 1) * mustRoundAdds P e z.C.insts + mustRoundAdds P e z.C.insts := Nat.succ_mul _ _
  refine post_branch (fun u hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  · obtain ⟨N3, S3, ps3, I3, hi3⟩ := hr2
    have g3 := g2 u rfl
    refine post_mono (must_loop_size (cut_add E N3) hrep hδ I3 hi3 hg hs (Or.inl hm) he) fun r hr => ?_
    refine OnErr.mono hr fun f => Full.mono f ?_
    rw [show (z.add N3).C.insts = z.C.insts from rfl]
    omega
  · exact post_residual (post_ok.mpr (Full.mono g1 (by omega)))

end Lemma.Size
