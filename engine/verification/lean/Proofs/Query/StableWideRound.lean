module
public import Proofs.Query.SizeRequired
public import Proofs.Query.StableWideVisit
public import Proofs.Query.StableWideBudget

/-! No dependency of a widening visit lies below the wildcard row. The
first round thus suffices. The active calls have their own linear bound,
regardless of how many finished duplicates remain on the stack. -/
@[expose] public section
open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure
open Lemma.Link.RequiredLoop Lemma.Ir.RequiredRule Lemma.Ir.Possible Classical

variable {origin : SolveStart} {collect : Bool} {z : Sizes} {P b : Nat}
  {nodes : List ir.program.Node} {c : Ctx} {S S0 : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place} {π₀ : Place}

theorem widening_state (hW : WState (some z) nodes c none W heap ps) :
    Rested z.C z.ctx nodes c (wide c) z.w₀ z.S W heap ps ∧
    ∀ σ, z.G σ → Late.MadeP (wide c) c.ann z.S σ := by
  obtain ⟨w,stage,cut,_,_,sz⟩ := hW.ex
  obtain rfl := stage.wide (fun h => by cases cut.mp h)
  exact sz z rfl

theorem widening_unchanged (I : REnd origin collect (some z) nodes c none π₀ S0 S ms W heap ps) :
    ms.changed = false := by
  cases h : ms.changed with
  | false => rfl
  | true =>
    obtain ⟨σ,row,_,proper⟩ := I.rnd.shrank h
    have place := (widening_state I.rnd.st.world).2 σ (I.made σ proper z rfl)
    have good := Late.goodP_whole.mp place.1
    exact False.elim (WideCan.not_row good row)

theorem charged_step_le (E : CutEnv nodes c none z P b)
    {stack : alloc.vec.Vec Usize} {st act : List Place}
    (I : RInv origin collect (some z) nodes c none π₀ S0 S ms W heap ps stack st act) :
    charged ms ps st + activeCost ms ps st ≤ 3 * P + 1 := by
  have spent := round_prog E I
  have active : activeCost ms ps st ≤ 1 := by unfold activeCost; split <;> omega
  unfold charged
  split
  swap
  · omega
  rename_i h
  obtain ⟨π,top,fresh⟩ := h
  have live := (I.good π (List.mem_of_mem_head? top)).2.2 z rfl
  let done := ((ps.zip ms.finished.val).filter (·.2)).map (·.1)
  have incl : ∀ σ ∈ done, Fin ms ps σ := by
    intro σ mem
    obtain ⟨⟨ρ,bit⟩,pair,rfl⟩ := List.mem_map.mp mem
    obtain ⟨pair,bitTrue⟩ := List.mem_filter.mp pair
    obtain ⟨i,hi⟩ := List.getElem?_of_mem pair
    obtain ⟨a,b⟩ := List.getElem?_zip_eq_some.mp hi
    dsimp only at a b bitTrue ⊢
    subst bit
    exact ⟨i,a,b⟩
  have nd : done.Nodup := by
    refine I.rnd.nodup.sublist ((List.Sublist.map _ List.filter_sublist).trans ?_)
    exact fst_zip_sublist ..
  have used := round_places E I.rnd.st (gs := π :: done)
    (List.nodup_cons.mpr ⟨fun h => fresh.1 (incl π h),nd⟩) fun σ hm => by
      rcases List.mem_cons.mp hm with rfl | m
      · exact live
      · exact I.made σ (.inl (.inl (incl σ m))) z rfl
  have M := I.rnd.st.requireds
  have len : done.length = ms.finished.val.count true := flags_filter ps _
    (by rw [M.finishedLen]; exact M.le)
  rw [List.length_cons,len] at used
  have wait := round_flags E I.rnd.st (v := ms.waiting) (by rw [M.waitingLen]; exact M.le)
    fun σ h => I.made σ (.inl (.inr h)) z rfl
  unfold prog
  omega

variable {rt : Rate} {k gl : Nat}

def VisitBound (nodes : List ir.program.Node) (c : Ctx) (z : Sizes)
    (P : Nat) (rt : Rate) (b gl : Nat) : Prop :=
  ∀ {N : Place → Prop} {S0 S : Place → Set Key} {π₀ : Place}
    {origin : SolveStart} {ms : eval.query.machine.Requireds}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps st act : List Place}
    {stack : alloc.vec.Vec Usize},
    RInv origin false (more (some z) N) nodes c none π₀ S0 S ms W heap ps stack st act →
    st ≠ [] →
    Post (eval.query.machine.try_required_step Lemma_irEvalQueryMachineRequiredBuffer ms W heap stack ()) fun r =>
      let charge := activeCost ms ps st * visitAllowance z.C.insts
      OnErr r.1 (Full (max stack.val.length (owes c z.S P rt b gl W heap ps + charge))) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes z.C z.ctx nodes c z.S P rt b gl charge W heap ps
        r.2.2.1 r.2.2.2.1 ps' ∧ r.2.2.2.2.1.val.length ≤ stack.val.length + charge

theorem widening_round_made (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (E : CutEnv nodes c none z P k) (B : VisitBound nodes c z P rt b gl)
    (R : Rest z.C z.ctx nodes c z.S W heap ps)
    (I : Rnd origin false (some z) nodes c none S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c none π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ) :
    Post (eval.query.machine.try_required_round Lemma_irEvalQueryMachineRequiredBuffer ms W heap id0 ()) fun r =>
      let charge := 3 * P * visitAllowance z.C.insts
      OnErr r.1 (Full (owes c z.S P rt b gl W heap ps + charge)) ∧
      ∀ u, r.1 = .Ok u → (∃ ps', Goes z.C z.ctx nodes c z.S P rt b gl charge
        W heap ps r.2.2.1 r.2.2.2.1 ps') ∧ r.2.1.made.val.length ≤ P := by
  have hZ : SzEnv (some z) nodes c none := fun _ h => by cases h; exact ⟨P,k,E⟩
  have one : 1 ≤ owes c z.S P rt b gl W heap ps := by
    refine le_trans ?_ (held_le_owes _ _ _)
    have mem := (List.getElem?_eq_some_iff.mp hi).1
    unfold held
    rw [R.rep.table.1.length_eq]
    omega
  unfold eval.query.machine.try_required_round
  simp only [Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun stack hstack => ?_
  have hstack : stack.val = [id0] := by simpa using hstack
  unfold eval.query.machine.try_required_round_loop
  refine post_loop (fun x => ∃ N S ps' st act j,
    RInv origin false (more (some z) N) nodes c none π₀ S0 S x.1 x.2.1 x.2.2.1 ps' x.2.2.2.2 st act ∧
    j + 1 ≤ charged x.1 ps' st ∧
    Goes z.C z.ctx nodes c z.S P rt b gl (j * visitAllowance z.C.insts)
      W heap ps x.2.1 x.2.2.1 ps' ∧
    x.2.2.2.2.val.length ≤ 1 + j * visitAllowance z.C.insts) ?_ ?_
  · refine ⟨fun _ => False,S,ps,[π₀],[],0,by
      rw [more_none]
      exact ⟨I, by unfold Ids; rw [hstack]; exact .cons hi .nil, fun σ h => by
        rw [List.mem_singleton.mp h]; exact ⟨hg, hs, fun _ h => by cases h; exact hm⟩, .skip .nil (by simp) (by simp),
        fun σ => ⟨fun h => absurd h (hw σ), by simp⟩, by simp, Or.inl (by simp), fun σ h => h.elim
          (fun h => h.elim (fun h => absurd h (hf σ)) fun h => absurd h (hw σ))
          fun h => by intro _ h'; cases h'; exact hSm σ h⟩, ?_, ?_, by simp [hstack]⟩
    · have h : Fresh ms ps π₀ := ⟨hf _,hw _⟩
      simp only [charged,exists_on_top,h,↓reduceIte]
      omega
    · rw [Nat.zero_mul]
      exact Goes.refl R
  rintro ⟨ms1,W1,heap1,⟨⟩,stack1⟩ ⟨N1,S1,ps1,st1,act1,j,I1,hj,g,len⟩
  dsimp only at I1 hj g len ⊢
  have paid := charged_step_le (cut_add E N1) I1
  have enough := Nat.mul_le_mul_right (visitAllowance z.C.insts)
    (show j + activeCost ms1 ps1 st1 ≤ 3 * P by omega)
  rw [Nat.add_mul] at enough
  unfold eval.query.machine.try_required_round_loop.body
  have hl := I1.ids.length_eq
  rw [List.length_reverse] at hl
  rw [show alloc.vec.Vec.is_empty stack1 = ok (decide (stack1.length = 0)) from rfl,bind_ok]
  split
  · refine post_ok.mpr ⟨trivial,fun _ _ => ⟨⟨ps1,g.mono (by omega)⟩,?_⟩⟩
    change ms1.made.val.length ≤ P
    rw [I1.rnd.made.len]
    have state := I1.rnd.st.requireds
    exact round_flags (cut_add E N1) I1.rnd.st
      (state.finishedLen.le.trans state.le) (fun σ h => I1.made σ (.inl (.inl h)) _ rfl)
  rename_i hne
  have ne : st1 ≠ [] := by
    rintro rfl
    simp only [alloc.vec.Vec.length,hl,List.length_nil,decide_true,not_true] at hne
  refine post_bind (post_and (post_spec (required_step_work_spec V.rep V.step (hZ.more N1) I1 ne))
    (B I1 ne)) ?_
  rintro ⟨r,ms2,W2,heap2,stack2,⟨⟩⟩ ⟨hr,err,done⟩
  dsimp only at hr err done
  refine post_branch (fun u eq => ?_) (fun s eq => ?_) <;> subst eq
  · obtain ⟨N2,S2,ps2,st2,act2,I2,_,_,progress⟩ := hr
    obtain ⟨ps2',g2,len2⟩ := done u rfl
    obtain rfl := places_unique g2.rest.rep.table I2.rnd.st.world.table
    rw [more_more] at I2
    refine post_ok.mpr ⟨_,S2,_,st2,act2,j + activeCost ms1 ps1 st1,I2,?_,?_,?_⟩
    · dsimp only; omega
    · rw [Nat.add_mul]; exact g.trans g2
    · dsimp only; rw [Nat.add_mul]; omega
  · have size := g.size
    exact post_residual (post_ok.mpr ⟨Full.mono err (by omega),fun _ h => by cases h⟩)

theorem widening_round (V : WideEnv z.C z.ctx nodes c z.S P rt b)
    (E : CutEnv nodes c none z P k) (B : VisitBound nodes c z P rt b gl)
    (R : Rest z.C z.ctx nodes c z.S W heap ps)
    (I : Rnd origin false (some z) nodes c none S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c none π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ) :
    Post (eval.query.machine.try_required_round Lemma_irEvalQueryMachineRequiredBuffer ms W heap id0 ()) fun r =>
      let charge := 3 * P * visitAllowance z.C.insts
      OnErr r.1 (Full (owes c z.S P rt b gl W heap ps + charge)) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes z.C z.ctx nodes c z.S P rt b gl charge
        W heap ps r.2.2.1 r.2.2.2.1 ps' := by
  refine post_mono (widening_round_made V E B R I hw hf hi hg hs hm hSm) ?_
  rintro r ⟨error,done⟩
  exact ⟨error,fun u ok => (done u ok).1⟩

end Lemma.Size
