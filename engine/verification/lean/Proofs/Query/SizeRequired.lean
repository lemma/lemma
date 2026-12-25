module

public import Proofs.Query.SizeRequiredRule
import all Aeneas.Data.List.List

/-! The sizes of the rounds of `required` (`machine.rs`). A round has at most `roundSteps` steps, since each
step makes a place further, of the at most `P` places that are made, or takes one from the stack. There
are at most `P + 1` rounds, since each changed round settles a new place. So `required` adds at most
`requiredAdds`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size
open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.RequiredLoop Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {origin : SolveStart} {collect : Bool} {z : Sizes} {P b : Nat} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S S0 : Place → Set Key}
  {ms ms' : eval.query.machine.Requireds} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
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
    (I : RInv origin collect (some z) nodes c dp π₀ S0 S ms W heap ps stack st act) : prog ms ≤ 3 * P := by
  have M := I.rnd.st.requireds
  have h1 := round_flags E I.rnd.st (v := ms.finished) (by rw [M.finishedLen]; exact M.le)
    fun σ h => I.made σ (.inl (.inl h)) z rfl
  have h2 := round_flags E I.rnd.st (v := ms.waiting) (by rw [M.waitingLen]; exact M.le)
    fun σ h => I.made σ (.inl (.inr h)) z rfl
  unfold prog
  omega

/-- The places whose set is not every key are at most `P`. -/
theorem round_known (E : CutEnv nodes c dp z P b) (I : REnd origin collect (some z) nodes c dp π₀ S0 S ms W heap ps) :
    {σ | S σ ≠ Set.univ}.ncard ≤ P := by
  obtain ⟨hfin, -⟩ := known_le I.rnd.st.requireds
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Finset.length_toList]
  exact round_places E I.rnd.st (Finset.nodup_toList _) fun σ h => I.made σ (by simpa using h) z rfl

/-! ## A round -/

/-- What is left of a round: it falls with each step. -/
noncomputable def left (P i : Nat) (ms : eval.query.machine.Requireds) (ps st : List Place) : Nat :=
  (3 * P - prog ms) * (2 * i + 4) + (if rk ms ps st = 0 then 0 else i + 2) + st.length

/-- The most steps of a round. -/
def roundSteps (P i : Nat) : Nat := 3 * P * (2 * i + 4) + (i + 2) + 1

/-- At every step the stack depth is bounded by the remaining steps.
Only the top entry needs space in addition to the step allowances. -/
def requiredRoundAdds (P e i : Nat) : Nat := roundSteps P i * requiredStepAdds e i + 1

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

/-- Finished slots have made frames, even if the answer at a slot
still requires every key. Inspections can run in any such frame. -/
def FinishedMade (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (start : Start)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ms : eval.query.machine.Requireds) : Prop :=
  ∃ (w : Late.World) (ps : List Place), (w.cut ↔ dp.isSome = true) ∧ WorldRep nodes (requestContext c dp) w W heap ps ∧
    Calm (requestContext c dp) (dp.getD 0) w (Done W ps) ∧ Late.MadeTable w c.ann start ∧
    ∀ σ, Fin ms ps σ → Late.MadeP w c.ann start σ

/-- **`required_round`** -/
theorem required_round_size_made (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (I : Rnd origin collect (some z) nodes c dp S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_required_round Lemma_irEvalQueryMachineRequiredBuffer ms W heap id0 ()) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + requiredRoundAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → owedCut P b r.2.2.1 r.2.2.2.1 ≤ owedCut P b W heap + requiredRoundAdds P e z.C.insts ∧
        FinishedMade nodes c dp z.S r.2.2.1 r.2.2.2.1 r.2.1 := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  unfold eval.query.machine.try_required_round
  simp only [Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun stack hstack => ?_
  have hstack : stack.val = [id0] := by simpa using hstack
  unfold eval.query.machine.try_required_round_loop
  refine post_loop (fun x => ∃ N S ps st act j,
    RInv origin collect (more (some z) N) nodes c dp π₀ S0 S x.1 x.2.1 x.2.2.1 ps x.2.2.2.2 st act ∧
      j + left P z.C.insts x.1 ps st ≤ roundSteps P z.C.insts ∧
      owedCut P b x.2.1 x.2.2.1 ≤ owedCut P b W heap + j * requiredStepAdds e z.C.insts) ?_ ?_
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
  rintro ⟨ms1, W1, heap1, ⟨⟩, stack1⟩ ⟨N1, S1, ps1, st1, act1, j, I1, hj, ho⟩
  dsimp only at I1 hj ho ⊢
  unfold eval.query.machine.try_required_round_loop.body
  have hl := I1.ids.length_eq
  rw [List.length_reverse] at hl
  rw [show alloc.vec.Vec.is_empty stack1 = ok (decide (stack1.length = 0)) from rfl, bind_ok]
  split
  · refine post_ok.mpr ⟨trivial, fun _ _ => ?_⟩
    refine ⟨?_,?_⟩
    case refine_2 =>
      obtain ⟨w,_,cut,rep,calm,sz⟩ := I1.rnd.st.world.ex
      obtain ⟨rest,made⟩ := sz (z.add N1) rfl
      exact ⟨w,ps1,cut,rep,calm,rest.table,
        fun σ fin => made σ (I1.made σ (.inl (.inl fin)) _ rfl)⟩
    have := Nat.mul_le_mul_right (requiredStepAdds e z.C.insts)
      (show j ≤ roundSteps P z.C.insts by omega)
    dsimp only
    unfold requiredRoundAdds
    omega
  rename_i hne
  have hne : st1 ≠ [] := by
    rintro rfl
    simp only [alloc.vec.Vec.length, hl, List.length_nil, decide_true, not_true] at hne
  have E1 : CutEnv nodes c dp (z.add N1) P b := cut_add E N1
  refine post_bind (post_and (post_spec (required_step_spec hrep hδ (hZ.more N1) I1 hne))
    (required_step_size E1 hrep hδ I1 hne he)) ?_
  rintro ⟨r, ms2, W2, heap2, stack2, ⟨⟩⟩ ⟨hr, h1, h2⟩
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
    have pos := List.length_pos_iff.mpr hne
    obtain ⟨depth,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have steps := Nat.mul_le_mul_right (requiredStepAdds e z.C.insts)
      (show j + depth.succ ≤ roundSteps P z.C.insts by omega)
    rw [Nat.add_mul,Nat.succ_mul] at steps
    have stack := Nat.le_mul_of_pos_right depth
      (show 0 < requiredStepAdds e z.C.insts by unfold requiredStepAdds; omega)
    unfold requiredRoundAdds
    omega

theorem required_round_size (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (I : Rnd origin collect (some z) nodes c dp S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_required_round Lemma_irEvalQueryMachineRequiredBuffer ms W heap id0 ()) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + requiredRoundAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → owedCut P b r.2.2.1 r.2.2.2.1 ≤ owedCut P b W heap + requiredRoundAdds P e z.C.insts := by
  refine post_mono (required_round_size_made E hrep hδ I hw hf hi hg hs hm hSm he) ?_
  exact fun _ h => ⟨h.1,fun u hu => (h.2 u hu).1⟩

/-! ## The rounds -/

/-- What `required` adds at most, for at most `P` places, that each read at most `e` sets and at most `i`
instances of an operand. -/
def requiredAdds (P e i : Nat) : Nat := 1 + (P + 1) * requiredRoundAdds P e i

/-- The earlier allowance for two rounds per place and a separate stack
still suffices at both word widths. -/
theorem requiredAdds_le (P e i : Nat) :
    requiredAdds P e i ≤ 1 + (2 * P + 2) * ((roundSteps P i + 1) * (requiredStepAdds e i + 1)) := by
  unfold requiredAdds requiredRoundAdds
  refine Nat.add_le_add_left (Nat.mul_le_mul (by omega) ?_) _
  rw [Nat.add_mul, Nat.mul_add]
  omega

/-- Finished places occupy table slots. The remaining places have at
least one unit reserved each. The initial way also stays in the world. -/
theorem heap_places_le_cut {w : Late.World}
    (world : WorldCore nodes c w W heap ps) (one : 1 ≤ b) :
    heap.cells.val.length + (P + 1) ≤ owedCut P b W heap := by
  have ways := world.wayZero.1
  have length := world.table.1.length_eq
  have count := List.count_le_length (a := true) (l := W.finished.val)
  rw [world.finishedLen] at count
  have reserved := Nat.mul_le_mul_left (P - W.finished.val.count true) one
  rw [Nat.mul_one] at reserved
  unfold owedCut held
  omega

/-- Every changed round makes a previously universal set proper. The
first round already made one proper if the loop runs at all. The one
remaining unchanged round detects convergence. -/
theorem solve_loop_retained_table_made (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (I : REnd origin collect (some z) nodes c dp π₀ S0 S ms W heap ps)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve_loop Lemma_irEvalQueryMachineRequiredBuffer W heap () id0 ms) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + P * requiredRoundAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length + (max P r.2.1.table.places.val.length + 1) ≤ owedCut P b W heap + P * requiredRoundAdds P e z.C.insts ∧
        (FinishedMade nodes c dp z.S W heap ms →
        FinishedMade nodes c dp z.S r.2.1 r.2.2.1 u.1) := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  let known : (Place → Set Key) → Nat := fun S => {σ | S σ ≠ Set.univ}.ncard
  have bounded : known S ≤ P := round_known E I
  have started : ms.changed = true → 0 < known S := by
    intro changed
    obtain ⟨σ, -, -, proper⟩ := I.rnd.shrank changed
    exact (Set.ncard_pos (known_le I.rnd.st.requireds).1).mpr ⟨σ, proper⟩
  unfold eval.query.machine.try_solve_loop
  refine post_loop (fun x => ∃ N S0 S ps j, REnd origin collect (more (some z) N) nodes c dp π₀ S0 S x.2.2.2 x.1 x.2.1 ps ∧
    ps[id0.val]? = some π₀ ∧
    (FinishedMade nodes c dp z.S W heap ms → FinishedMade nodes c dp z.S x.1 x.2.1 x.2.2.2) ∧
    j + (P - known S + if x.2.2.2.changed = true then 1 else 0) ≤ P ∧
    owedCut P b x.1 x.2.1 ≤ owedCut P b W heap + j * requiredRoundAdds P e z.C.insts)
    ⟨fun _ => False, S0, S, ps, 0, by rw [more_none]; exact I, hi, fun h => h, ?_, by simp⟩ ?_
  · dsimp only
    split
    · rename_i changed
      have := started changed
      omega
    · omega
  rintro ⟨W1, heap1, ⟨⟩, ms1⟩ ⟨N1, S1, S2, ps1, j, I1, hi1, covered, hj, ho⟩
  dsimp only at I1 hi1 hj ho ⊢
  unfold eval.query.machine.try_solve_loop.body
  split
  · rename_i hc
    simp only [hc, ↓reduceIte] at hj
    refine post_bind (post_spec I1.open) ?_
    rintro ms2 ⟨I2, hw2, hf2⟩
    have E1 : CutEnv nodes c dp (z.add N1) P b := cut_add E N1
    have hm1 : InG (more (some z) N1) π₀ := InG.more (fun _ h => by cases h; exact hm) N1
    refine post_bind (post_and
      (post_spec (required_round_spec hrep hδ (hZ.more N1) I2 hw2 hf2 hi1 hg hs hm1 I1.made))
      (required_round_size_made E1 hrep hδ I2 hw2 hf2 hi1 hg hs (hm1 _ rfl) (fun σ h => I1.made σ h _ rfl) he)) ?_
    rintro ⟨r, ms3, W3, heap3, ⟨⟩⟩ ⟨hr, h1, h2⟩
    dsimp only at hr h1 h2
    rw [show (z.add N1).C.insts = z.C.insts from rfl] at h1 h2
    refine post_branch (fun u hr' => ?_) (fun s hr' => ?_) <;> subst hr'
    · obtain ⟨N3, S3, ps3, I3, hi3⟩ := hr
      obtain ⟨g1,ready⟩ := h2 u rfl
      have hB : known S3 ≤ P := round_known (cut_add E1 N3) I3
      rw [more_more] at I3
      refine post_ok.mpr ⟨_, S2, S3, ps3, j + 1, I3, hi3, fun _ => ready, ?_, ?_⟩
      · obtain ⟨hfin, -⟩ := known_le I3.rnd.st.requireds
        have hsub : {σ | S2 σ ≠ Set.univ} ⊆ {σ | S3 σ ≠ Set.univ} := fun σ h => I3.rnd.kept σ h
        have h1 : known S2 ≤ known S3 := Set.ncard_le_ncard hsub hfin
        dsimp only
        split
        · rename_i hc3
          obtain ⟨σ, -, h2, h3⟩ := I3.rnd.shrank hc3
          have : known S2 < known S3 := Set.ncard_lt_ncard ⟨hsub, fun h => h h3 h2⟩ hfin
          omega
        · omega
      · rw [Nat.succ_mul]
        dsimp only
        omega
    · refine post_residual (post_ok.mpr ⟨Full.mono h1 ?_, fun _ h => by cases h⟩)
      have : (j + 1) * requiredRoundAdds P e z.C.insts ≤ P * requiredRoundAdds P e z.C.insts :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
  · refine post_ok.mpr ⟨trivial, fun u hu => ?_⟩
    cases hu
    refine ⟨?_,covered⟩
    have mul := Nat.mul_le_mul_right (requiredRoundAdds P e z.C.insts) (show j ≤ P by omega)
    obtain ⟨w, -, -, rep, -⟩ := I1.rnd.st.world.ex
    have h := heap_places_le_cut (P := P) rep.toWorldCore E.one
    have table := held_le_owedCut (P := P) (b := b) W1 heap1
    have ways := rep.toWorldCore.wayZero.1
    unfold held at table
    dsimp only
    omega

theorem solve_loop_retained_table (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (I : REnd origin collect (some z) nodes c dp π₀ S0 S ms W heap ps)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve_loop Lemma_irEvalQueryMachineRequiredBuffer W heap () id0 ms) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + P * requiredRoundAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length + (max P r.2.1.table.places.val.length + 1) ≤ owedCut P b W heap + P * requiredRoundAdds P e z.C.insts := by
  refine post_mono (solve_loop_retained_table_made E hrep hδ I hi hg hs hm he) ?_
  exact fun _ h => ⟨h.1,fun u hu => (h.2 u hu).1⟩

theorem solve_loop_retained (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (I : REnd origin collect (some z) nodes c dp π₀ S0 S ms W heap ps)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve_loop Lemma_irEvalQueryMachineRequiredBuffer W heap () id0 ms) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + P * requiredRoundAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length + (P + 1) ≤ owedCut P b W heap + P * requiredRoundAdds P e z.C.insts := by
  refine post_mono (solve_loop_retained_table E hrep hδ I hi hg hs hm he) fun _ h => ⟨h.1,?_⟩
  intro u hu
  exact le_trans (Nat.add_le_add_left (Nat.add_le_add_right (le_max_left _ _) _) _) (h.2 u hu)

theorem solve_loop_size (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (I : REnd origin collect (some z) nodes c dp π₀ S0 S ms W heap ps)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve_loop Lemma_irEvalQueryMachineRequiredBuffer W heap () id0 ms) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + P * requiredRoundAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length ≤ owedCut P b W heap + P * requiredRoundAdds P e z.C.insts := by
  refine post_mono (solve_loop_retained E hrep hδ I hi hg hs hm he) fun _ h => ⟨h.1,?_⟩
  intro u hu
  exact (Nat.le_add_right _ _).trans (h.2 u hu)

/-- **`required`** from a world whose table is settled, at a good place: the heap fills only beyond what the
places owe and `requiredAdds`. -/
theorem solve_retained_table_made (collect : Bool) (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hW : WState (some z) nodes c dp W heap ps) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) (hm : z.G π₀)
    {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap place collect ()) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + requiredAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length + (max P r.2.1.table.places.val.length + 1) ≤ owedCut P b W heap + requiredAdds P e z.C.insts ∧
        FinishedMade nodes c dp z.S r.2.1 r.2.2.1 u.1 := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P, b, E⟩
  have hInG : InG (some z) π₀ := fun _ h => by cases h; exact hm
  have hheld : Held z.C z.ctx W heap := by
    obtain ⟨w, -, -, -, -, hz⟩ := hW.ex
    exact (hz z rfl).1.held
  have hle : held W heap ≤ owedCut P b W heap := held_le_owedCut _ _
  unfold requiredAdds
  unfold eval.query.machine.try_solve
  refine post_bind (post_true _) fun _ _ => ?_
  simp only [WorldStorage.try_id_eq,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (post_and (post_spec (id_spec hW hp)) (post_and (eval_query_world_World_id hheld place)
    (id_count W place))) ?_
  rintro ⟨r, W1⟩ ⟨⟨ps1, hW1, step, hr⟩, ⟨h1, h2⟩, h3⟩
  dsimp only at hW1 hr h1 h2 h3
  have s1 : owedCut P b W1 heap ≤ owedCut P b W heap + 1 := owedCut_le h2.size h3.ge
  refine post_branch (fun id hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h1 (by omega), fun _ h => by cases h⟩)
  simp only [bind_ok, eval.query.machine.Requireds.new]
  have none : ∀ v : alloc.vec.Vec Bool, v.val = [] → ∀ σ, ¬ Flag v ps1 σ := fun v hv σ ⟨i, _, h⟩ => by
    simp [hv] at h
  have I : Rnd ⟨W,heap,ps⟩ collect (some z) nodes c dp (fun _ => Set.univ) (fun _ => Set.univ)
      { collect_keys := collect, sets := alloc.vec.Vec.new eval.query.machine.KeySet, finished := alloc.vec.Vec.new Bool
        waiting := alloc.vec.Vec.new Bool, possible := alloc.vec.Vec.new Bool
        relied := alloc.vec.Vec.new Bool, changed := false, made := alloc.vec.Vec.new Usize }
      W1 heap ps1 := by
    refine ⟨⟨hW1, ⟨rfl, rfl, rfl, rfl, by simp, fun i σ ks _ h => by simp at h, fun _ _ _ _ => rfl,
      fun _ _ => rfl, fun i σ _ h => by simp at h,fun i σ _ h => by simp at h⟩⟩, ?_, ⟨rfl, fun i h => by simp at h,
      fun x h => by simp at h⟩, fun _ h => h, (fun h => by cases h), rfl, step⟩
    exact (Round.start c (Rc c dp) _ _ _ _).mono (fun σ => iff_of_false (none _ rfl σ) fun h => h)
      (fun _ h => h) fun _ h => h
  refine post_bind (post_and (post_spec (required_round_spec hrep hδ hZ I (none _ rfl) (none _ rfl) hr hg hs hInG
    fun _ h => absurd rfl h)) (required_round_size_made E hrep hδ I (none _ rfl) (none _ rfl) hr hg hs hm
    (fun _ h => absurd rfl h) he)) ?_
  rintro ⟨r2, ms2, W2, heap2, ⟨⟩⟩ ⟨hr2, g1, g2⟩
  dsimp only at hr2 g1 g2
  have hmul : (P + 1) * requiredRoundAdds P e z.C.insts =
    P * requiredRoundAdds P e z.C.insts + requiredRoundAdds P e z.C.insts := Nat.succ_mul _ _
  refine post_branch (fun u hr' => ?_) (fun s hr' => ?_) <;> subst hr'
  · obtain ⟨N3, S3, ps3, I3, hi3⟩ := hr2
    obtain ⟨g3,ready⟩ := g2 u rfl
    refine post_mono (solve_loop_retained_table_made (cut_add E N3) hrep hδ I3 hi3 hg hs (Or.inl hm) he) fun r hr => ?_
    rw [show (z.add N3).C.insts = z.C.insts from rfl] at hr
    refine ⟨OnErr.mono hr.1 fun f => Full.mono f ?_, fun u hu =>
      ⟨(hr.2 u hu).1.trans ?_, (hr.2 u hu).2 ready⟩⟩ <;> omega
  · exact post_residual (post_ok.mpr ⟨Full.mono g1 (by omega), fun _ h => by cases h⟩)

theorem solve_retained_table (collect : Bool) (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hW : WState (some z) nodes c dp W heap ps) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) (hm : z.G π₀)
    {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap place collect ()) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + requiredAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length + (max P r.2.1.table.places.val.length + 1) ≤ owedCut P b W heap + requiredAdds P e z.C.insts := by
  refine post_mono (solve_retained_table_made collect E hrep hδ hW hp hg hs hm he) ?_
  exact fun _ h => ⟨h.1,fun u hu => (h.2 u hu).1⟩

theorem solve_retained (collect : Bool) (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hW : WState (some z) nodes c dp W heap ps) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) (hm : z.G π₀)
    {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap place collect ()) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + requiredAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length + (P + 1) ≤ owedCut P b W heap + requiredAdds P e z.C.insts := by
  refine post_mono (solve_retained_table collect E hrep hδ hW hp hg hs hm he) fun _ h => ⟨h.1,?_⟩
  intro u hu
  exact le_trans (Nat.add_le_add_left (Nat.add_le_add_right (le_max_left _ _) _) _) (h.2 u hu)

theorem solve_size (collect : Bool) (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hW : WState (some z) nodes c dp W heap ps) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) (hm : z.G π₀)
    {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap place collect ()) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + requiredAdds P e z.C.insts)) ∧
      ∀ u, r.1 = .Ok u → r.2.2.1.cells.val.length ≤ owedCut P b W heap + requiredAdds P e z.C.insts := by
  refine post_mono (solve_retained collect E hrep hδ hW hp hg hs hm he) fun _ h => ⟨h.1,?_⟩
  intro u hu
  exact (Nat.le_add_right _ _).trans (h.2 u hu)

theorem required_size (E : CutEnv nodes c dp z P b) (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hW : WState (some z) nodes c dp W heap ps) {place : eval.outcome.Place}
    (hp : PlaceRep nodes heap place π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame) (hm : z.G π₀)
    {e : Nat} (he : NodesWithin nodes c.prog needLen e) :
    Post (eval.query.machine.required W heap place) fun r =>
      OnErr r.1 (Full (owedCut P b W heap + requiredAdds P e z.C.insts)) := by
  unfold eval.query.machine.required
  refine post_bind (P := fun r => OnErr r.1 (Full (owedCut P b W heap + requiredAdds P e z.C.insts))) ?_ ?_
  swap
  · rintro ⟨a,t,g,⟨⟩⟩ h
    exact post_ok.mpr h
  unfold eval.query.machine.try_required
  refine post_bind (solve_size true E hrep hδ hW hp hg hs hm he) ?_
  rintro ⟨r, W1, heap1, ⟨⟩⟩ ⟨hr, -⟩
  dsimp only at hr ⊢
  refine post_branch (fun v hv => ?_) (fun s hs => ?_) <;> subst r
  · obtain ⟨ms, id⟩ := v
    refine post_bind (post_true _) fun ks _ => ?_
    obtain ⟨out,call,_⟩ := output_direct ks
    simp only [call,uncurry,bind_ok]
    exact post_ok.mpr trivial
  · exact post_residual (post_ok.mpr hr)

end Lemma.Size
