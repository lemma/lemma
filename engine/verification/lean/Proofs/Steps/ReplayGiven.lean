module
public import Proofs.Steps.ReplayRuns

/-! The functions of given values that `reads_elem` calls, as `Runs`, under the condition that
they found in the memo what they read there: a value that is `Done`, an instance that is found, a
path read that is `Ok`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Replay

open Lemma.Ir Lemma.Link HeapSpec

variable {nodes : List ir.program.Node}

/-- A step that is done. -/
def IsDone (s : eval.outcome.Stepped) : Prop := ∃ rs o, s = .Done rs o

/-- A result that is `Ok`. -/
def IsOk {α β : Type} (x : core.result.Result α β) : Prop := ∃ v, x = .Ok v

/-- The distance of an index below the length of a vector decreases when it steps. -/
theorem vec_step_lt {α : Type} {v : alloc.vec.Vec α} {i j c : Usize}
    (hi : i < alloc.vec.Vec.len v) (hj : i + c = ok j) (hc : 0 < c.val) :
    v.val.length + 0 - j.val < v.val.length + 0 - i.val := by
  have h1 := (usize_add_eq_ok.mp hj).2
  have : i.val < v.val.length := by
    have := alloc.vec.Vec.len_val v
    scalar_tac
  omega

section Memo

variable {memo0 memo : eval.outcome.Memo} (hp : MemoExt memo0 memo)
include hp

theorem runs_amount_sizes (ctx : eval.context.Ctx) (s : eval.given.Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor)
    (gave : eval.given.PathsGave) :
    Runs nodes (fun h => eval.given.amount_sizes ctx h memo0 s n fs gave)
      (fun h => eval.given.amount_sizes ctx h memo s n fs gave) (fun r => IsDone r.1)
      (fun _ => True) := by
  unfold eval.given.amount_sizes
  refine runs_pbind (fun ne hne => ?_)
  clear hne
  obtain ⟨names, exps⟩ := ne
  simp only [uncurry_apply_pair]
  refine runs_mbind_u (runs_size_places ctx _ _ _) (fun sizes => ?_)
  refine runs_rbind (reads_gather hp _) (fun g _ => ?_) ?_
  · cases g with
    | Need p => exact runs_pair _ _
    | Got x =>
      dsimp only
      refine runs_pbind (fun _ _ => runs_pbind (fun _ _ =>
        runs_mbind_u (runs_strict _ _) (fun s5 => ?_)))
      cases s5 with
      | Violation o => exact runs_pair _ _
      | Values vs =>
        dsimp only
        refine runs_pbind (fun _ _ => runs_pbind (fun _ _ => runs_pbind (fun _ _ =>
          runs_mbind_u (runs_supplied_out ctx _ _ _ _ _ _) (fun out => ?_))))
        cases out with
        | none => exact runs_fail _ _ _ _
        | some o => exact runs_pair _ _
  · intro g h r _ H hG
    cases g with
    | Got x => exact ⟨x, rfl⟩
    | Need p =>
      simp only [ok.injEq] at H
      subst H
      obtain ⟨_, _, e⟩ := hG
      cases e

theorem runs_path_read (ctx : eval.context.Ctx) (kp : eval.given.KnownPath) :
    Runs nodes (fun h => eval.given.path_read ctx h memo0 kp)
      (fun h => eval.given.path_read ctx h memo kp) (fun r => IsOk r.1) (fun _ => True) := by
  unfold eval.given.path_read
  cases kp.instance with
  | none => exact runs_fail _ _ _ _
  | some i =>
    dsimp only
    refine runs_pbind (fun reads _ => ?_)
    cases kp.class with
    | Made => exact runs_mbind_u (runs_value_inst _ _) (fun _ => runs_pair _ _)
    | Pending before label =>
      dsimp only
      refine runs_rbind_u (reads_instance_definition _ _) (fun d _ =>
        runs_pbind (fun o ho => ?_))
      clear ho
      cases o with
      | none => exact runs_fail _ _ _ _
      | some m =>
        dsimp only
        refine runs_rbind_u (reads_instance_argument _ _ _) (fun o1 _ => runs_pbind (fun _ _ =>
          runs_mbind_u (runs_member_place' _ _ _ _) (fun mp => ?_)))
        refine runs_rbind (reads_get hp mp) (fun o2 _ => ?_) ?_
        · cases o2 with
          | none => exact runs_pair _ _
          | some o3 =>
            exact runs_pbind (fun _ _ => runs_pair _ _)
        · intro o2 h r _ H hG
          cases o2 with
          | some _ => rfl
          | none =>
            simp only [ok.injEq] at H
            subst H
            obtain ⟨_, e⟩ := hG
            cases e
    | Wrong => exact runs_fail _ _ _ _

theorem runs_read_factor (ctx : eval.context.Ctx) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (q : Usize) :
    Runs nodes (fun h => eval.given.read_factor ctx h memo0 known s q)
      (fun h => eval.given.read_factor ctx h memo known s q) (fun r => IsOk r.1)
      (fun _ => True) := by
  unfold eval.given.read_factor
  refine runs_pbind (fun kp _ => ?_)
  cases hcl : kp.class with
  | Made => exact runs_path_read hp ctx kp
  | Pending _ _ => exact runs_path_read hp ctx kp
  | Wrong =>
    exact runs_pbind (fun _ _ => runs_mbind_u (runs_raise ctx _ _ _) (fun _ => runs_pair _ _))

theorem runs_reads_amount (ctx : eval.context.Ctx) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor) :
    Runs nodes (fun h => eval.given.reads_amount ctx h memo0 known s n fs)
      (fun h => eval.given.reads_amount ctx h memo known s n fs) (fun r => IsDone r.1)
      (fun _ => True) := by
  unfold eval.given.reads_amount eval.given.reads_amount_loop0
  refine runs_loop_h (fun x : alloc.vec.Vec eval.outcome.Place ×
    alloc.vec.Vec eval.outcome.Outcome × Usize => fs.val.length + 0 - x.2.2.val) (fun x => ?_) _
  obtain ⟨reads, os, i⟩ := x
  dsimp only
  unfold eval.given.reads_amount_loop0.body
  by_cases hi : i < Slice.len fs
  · simp only [hi, ↓reduceIte]
    refine runs_pbind (fun rf _ => runs_mbind (Pg := IsOk) (runs_read_factor hp ctx known s _)
      (fun r => ?_) ?_)
    · cases r with
      | Err p => exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
      | Ok p =>
        obtain ⟨r1, o⟩ := p
        dsimp only
        exact runs_pbind (fun _ _ => runs_pbind (fun _ _ => runs_pbind (fun i2 hi2 =>
          runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => slice_step_lt hi hi2))))
    · intro r h res H hG
      cases r with
      | Ok p => exact ⟨p, rfl⟩
      | Err p =>
        simp only [ok.injEq] at H
        subst H
        obtain ⟨_, _, e⟩ := hG
        cases e
  · simp only [hi, ↓reduceIte]
    refine runs_mbind (Pg := IsDone) (runs_amount_sizes hp ctx s n fs _)
      (fun s1 => runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)) ?_
    intro s1 h res H hG
    simp only [ok.injEq] at H
    subst H
    exact hG

theorem runs_reads_leaf (ctx : eval.context.Ctx) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (e : ir.syntax.Elem) (id : Usize) :
    Runs nodes (fun h => eval.given.reads_leaf ctx h memo0 known s e id)
      (fun h => eval.given.reads_leaf ctx h memo known s e id) (fun r => IsDone r.1)
      (fun _ => True) := by
  unfold eval.given.reads_leaf
  refine runs_pbind (fun rv _ => runs_pbind (fun b _ => ?_))
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact runs_wrong ctx s _
  · cases rv <;> dsimp only
    case Bool b1 => exact runs_mbind_u (runs_value_bool _ _) (fun _ => runs_pair _ _)
    case Num q =>
      exact runs_pbind (fun _ _ => runs_mbind_u (runs_value_num _ _) (fun _ => runs_pair _ _))
    case Text t => exact runs_mbind_u (runs_intern _ _) (fun _ => runs_pair _ _)
    case Amount => exact runs_reads_amount hp ctx known s _ _
    case Ratio => exact runs_reads_ratio ctx s _ _ _
    all_goals exact runs_fail _ _ _ _

theorem runs_reads_elem (ctx : eval.context.Ctx) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (e : ir.syntax.Elem) (id : Usize) :
    Runs nodes (fun h => eval.given.reads_elem ctx h memo0 known s e id)
      (fun h => eval.given.reads_elem ctx h memo known s e id) (fun r => IsDone r.1)
      (fun _ => True) := by
  unfold eval.given.reads_elem
  cases e <;> dsimp only
  case Range r =>
    refine runs_pbind (fun rv _ => runs_pbind (fun b _ => ?_))
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact runs_wrong ctx s _
    · cases rv <;> dsimp only
      case Range =>
        refine runs_pbind (fun en _ => runs_mbind (Pg := IsDone) (runs_reads_leaf hp ctx known s en _)
          (fun s1 => ?_) ?_)
        · refine runs_pbind (fun r1 hr1 => ?_)
          clear hr1
          cases r1 with
          | Err p => exact runs_pair _ _
          | Ok x =>
            obtain ⟨ra, oa⟩ := x
            dsimp only
            refine runs_mbind (Pg := IsDone) (runs_reads_leaf hp ctx known s en _) (fun s2 => ?_) ?_
            · refine runs_pbind (fun r2 hr2 => ?_)
              clear hr2
              cases r2 with
              | Err p => exact runs_pair _ _
              | Ok x1 =>
                obtain ⟨rb, ob⟩ := x1
                dsimp only
                refine runs_pbind (fun _ _ => runs_pbind (fun _ _ => runs_pbind (fun _ _ =>
                  runs_mbind_u (runs_strict _ _) (fun s4 => ?_))))
                cases s4 with
                | Violation o => exact runs_pair _ _
                | Values vs =>
                  dsimp only
                  refine runs_mbind_u (runs_range_out _ _) (fun out => ?_)
                  cases out with
                  | none => exact runs_fail _ _ _ _
                  | some o => exact runs_pair _ _
            · intro s2 h res H hG
              cases s2 with
              | Done rs o => exact ⟨rs, o, rfl⟩
              | Need p k =>
                simp only [eval.given.split, bind_ok, ok.injEq] at H
                subst H
                obtain ⟨_, _, e⟩ := hG
                cases e
        · intro s1 h res H hG
          cases s1 with
          | Done rs o => exact ⟨rs, o, rfl⟩
          | Need p k =>
            simp only [eval.given.split, bind_ok, ok.injEq] at H
            subst H
            obtain ⟨_, _, e⟩ := hG
            cases e
      all_goals exact runs_fail _ _ _ _
  all_goals exact runs_reads_leaf hp ctx known s _ id

end Memo

end Lemma.Link.Replay
