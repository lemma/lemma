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

/-- An instance that is found. -/
def IsFound (x : eval.given.InstanceAt) : Prop := ∃ i rs, x = .Found i rs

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

theorem runs_instance_at_loop0 (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (i : Usize) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (segs : alloc.vec.Vec eval.heap.Seg) (inst path : Usize)
    (reads : alloc.vec.Vec eval.outcome.Place) (i1 : Usize) :
    Runs nodes (fun h => eval.given.instance_at_loop0 e v v1 i a t r h memo0 segs inst path reads i1)
      (fun h => eval.given.instance_at_loop0 e v v1 i a t r h memo segs inst path reads i1)
      (fun r => IsFound r.1) (fun _ => True) := by
  unfold eval.given.instance_at_loop0
  refine runs_loop_h (fun x : Usize × Usize × alloc.vec.Vec eval.outcome.Place × Usize =>
    segs.val.length + 0 - x.2.2.2.val) (fun x => ?_) (inst, path, reads, i1)
  obtain ⟨inst, path, reads, i1⟩ := x
  dsimp only
  unfold eval.given.instance_at_loop0.body
  by_cases hi : i1 < alloc.vec.Vec.len segs
  · simp only [hi, ↓reduceIte]
    refine runs_pbind (fun sg hsg => ?_)
    clear hsg
    cases sg with
    | Label l =>
      dsimp only
      refine runs_pbind (fun i3 hi3 => runs_pbind (fun _ _ => runs_pbind (fun s1 hs1 => ?_)))
      clear hs1
      cases s1 with
      | Label _ => exact runs_fail _ _ _ _
      | Application _ => exact runs_fail _ _ _ _
      | Position j =>
        dsimp only
        refine runs_pbind (fun _ _ => runs_rbind_u (reads_instance_definition _ _) (fun d _ =>
          runs_pbind (fun o ho => ?_)))
        clear ho
        cases o with
        | none => exact runs_fail _ _ _ _
        | some m =>
          dsimp only
          refine runs_mbind_u (runs_member_place' _ _ _ _) (fun mp => ?_)
          refine runs_rbind (reads_get hp mp) (fun o1 _ => ?_) ?_
          · cases o1 with
            | none => exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
            | some o2 =>
              dsimp only
              cases o2 with
              | Violation _ => exact runs_fail _ _ _ _
              | Val v2 =>
                dsimp only
                refine runs_rbind_u (reads_cell v2 _) (fun c _ => ?_)
                cases c <;> dsimp only
                case List s2 =>
                  refine runs_pbind (fun _ _ => runs_rbind_u (reads_ids_of s2 _) (fun s3 _ =>
                    runs_pbind (fun i5 _ => runs_pbind (fun i7 _ => ?_))))
                  refine runs_rbind (reads_force hp i7) (fun f _ => ?_) ?_
                  · cases f with
                    | Need p => exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
                    | Got rt o3 =>
                      dsimp only
                      cases o3 with
                      | Violation _ => exact runs_fail _ _ _ _
                      | Val v3 =>
                        dsimp only
                        refine runs_rbind_u (reads_instance_of_value v3 _) (fun o4 _ => ?_)
                        cases o4 with
                        | none => exact runs_fail _ _ _ _
                        | some j1 =>
                          dsimp only
                          refine runs_pbind (fun _ _ => runs_pbind (fun _ _ =>
                            runs_mbind_u (runs_path_push _ _ _) (fun path1 =>
                            runs_mbind_u (runs_path_push _ _ _) (fun path2 =>
                            runs_rbind_u (reads_instance_path j1 _) (fun _ _ =>
                            runs_pbind (fun _ _ => runs_pbind (fun i9 hi9 =>
                            runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => ?_))))))))
                          exact vec_step_lt hi hi9 (by decide)
                  · intro f h r _ H hG
                    cases f with
                    | Got rt o3 => exact ⟨rt, o3, rfl⟩
                    | Need p =>
                      simp only [ok.injEq] at H
                      subst H
                      obtain ⟨_, _, e⟩ := hG
                      cases e
                all_goals exact runs_fail _ _ _ _
          · intro o1 h r _ H hG
            cases o1 with
            | some _ => rfl
            | none =>
              simp only [ok.injEq] at H
              subst H
              obtain ⟨_, _, e⟩ := hG
              cases e
    | Application n =>
      dsimp only
      refine runs_rbind_u (reads_instance_definition _ _) (fun d _ => runs_pbind (fun o ho => ?_))
      clear ho
      cases o with
      | none => exact runs_fail _ _ _ _
      | some x =>
        obtain ⟨owner, e1⟩ := x
        dsimp only
        refine runs_mbind_u (runs_make_frame _ _ _) (fun frame => ?_)
        refine runs_rbind (reads_get hp _) (fun o1 _ => ?_) ?_
        · cases o1 with
          | none => exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
          | some o2 =>
            dsimp only
            cases o2 with
            | Violation _ => exact runs_fail _ _ _ _
            | Val v2 =>
              dsimp only
              refine runs_rbind_u (reads_instance_of_value v2 _) (fun o3 _ => ?_)
              cases o3 with
              | none => exact runs_fail _ _ _ _
              | some j =>
                dsimp only
                refine runs_pbind (fun _ _ => runs_mbind_u (runs_path_push _ _ _) (fun path1 =>
                  runs_rbind_u (reads_instance_path j _) (fun _ _ => runs_pbind (fun _ _ =>
                  runs_pbind (fun i4 hi4 => runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => ?_))))))
                exact vec_step_lt hi hi4 (by decide)
        · intro o1 h r _ H hG
          cases o1 with
          | some _ => rfl
          | none =>
            simp only [ok.injEq] at H
            subst H
            obtain ⟨_, _, e⟩ := hG
            cases e
    | Position _ => exact runs_fail _ _ _ _
  · simp only [hi, ↓reduceIte]
    exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)

theorem runs_instance_at (ctx : eval.context.Ctx) (q : Usize) :
    Runs nodes (fun h => eval.given.instance_at ctx h memo0 q)
      (fun h => eval.given.instance_at ctx h memo q) (fun r => IsFound r.1) (fun _ => True) := by
  unfold eval.given.instance_at
  exact runs_rbind_u (reads_path_segments q _) (fun segs _ =>
    runs_mbind_u (runs_make_instance _ _ _ _) (fun inst => runs_instance_at_loop0 hp _ _ _ _ _ _ _ _ _ _ _ _))

theorem runs_path_read (ctx : eval.context.Ctx) (q : Usize) (cl : eval.given.PathClass) :
    Runs nodes (fun h => eval.given.path_read ctx h memo0 q cl)
      (fun h => eval.given.path_read ctx h memo q cl) (fun r => IsOk r.1) (fun _ => True) := by
  unfold eval.given.path_read
  cases cl with
  | Made =>
    dsimp only
    refine runs_mbind (Pg := IsFound) (runs_instance_at hp ctx q) (fun ia => ?_) ?_
    · cases ia with
      | Need p => exact runs_pair _ _
      | Found i reads =>
        exact runs_mbind_u (runs_value_inst _ _) (fun _ => runs_pair _ _)
    · intro ia h r H hG
      cases ia with
      | Found i reads => exact ⟨i, reads, rfl⟩
      | Need p =>
        simp only [ok.injEq] at H
        subst H
        obtain ⟨_, e⟩ := hG
        cases e
  | Pending before label =>
    dsimp only
    refine runs_mbind (Pg := IsFound) (runs_instance_at hp ctx before) (fun ia => ?_) ?_
    · cases ia with
      | Need p => exact runs_pair _ _
      | Found i reads =>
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
    · intro ia h r H hG
      cases ia with
      | Found i reads => exact ⟨i, reads, rfl⟩
      | Need p =>
        simp only [ok.injEq] at H
        subst H
        obtain ⟨_, e⟩ := hG
        cases e
  | Wrong => exact runs_fail _ _ _ _

end Memo

theorem runs_classify (ctx : eval.context.Ctx) (q : Usize)
    (G : eval.given.PathClass × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.given.classify ctx h q) (fun h => eval.given.classify ctx h q) G
      (fun _ => True) := by
  unfold eval.given.classify eval.given.classify_loop
  refine runs_rbind_u (reads_path_segments q _) (fun segs _ => ?_)
  refine runs_loop_ch (fun x : Usize × Usize => segs.val.length + 0 - x.2.val)
    (fun c x => ?_) ctx.request (0#usize, 0#usize)
  obtain ⟨cur, i⟩ := x
  dsimp only
  unfold eval.given.classify_loop.body
  by_cases hi : i < alloc.vec.Vec.len segs
  · simp only [hi, ↓reduceIte]
    refine runs_pbind (fun sg hsg => ?_)
    clear hsg
    cases sg with
    | Label l =>
      dsimp only
      refine runs_pbind (fun i2 hi2 => ?_)
      by_cases hi3 : i2 < alloc.vec.Vec.len segs
      · simp only [hi3, ↓reduceIte]
        refine runs_pbind (fun s1 hs1 => ?_)
        clear hs1
        cases s1 with
        | Label _ =>
          exact runs_mbind_u (runs_path_push _ _ _) (fun _ =>
            runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => vec_step_lt hi hi2 (by decide)))
        | Application _ =>
          exact runs_mbind_u (runs_path_push _ _ _) (fun _ =>
            runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => vec_step_lt hi hi2 (by decide)))
        | Position j =>
          dsimp only
          refine runs_mbind_u (runs_path_push _ _ _) (fun key => runs_pbind (fun given hg => ?_))
          clear hg
          cases given with
          | none =>
            simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
              core.option.Option.is_none, Option.isNone_none]
            refine runs_rbind_u (reads_may_yet_be_given _ _ _ _) (fun b1 _ => ?_)
            cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
          | some id =>
            dsimp only
            simp only [Std.bind_assoc]
            refine runs_pbind (fun rv hrv => ?_)
            clear hrv
            cases rv
            all_goals simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
              core.option.Option.is_none, Option.isNone_some]
            case Rows n =>
              simp only [Std.bind_assoc, bind_ok, uncurry_apply_pair]
              refine runs_pbind (fun b1 hb1 => ?_)
              clear hb1
              cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
              · exact runs_mbind_u (runs_path_push _ _ _) (fun _ =>
                  runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => vec_step_lt hi hi2 (by decide)))
            all_goals exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)
      · simp only [hi3, ↓reduceIte]
        exact runs_mbind_u (runs_path_push _ _ _) (fun _ =>
          runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => vec_step_lt hi hi2 (by decide)))
    | Application _ =>
      exact runs_mbind_u (runs_path_push _ _ _) (fun _ => runs_pbind (fun i2 hi2 =>
        runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => vec_step_lt hi hi2 (by decide))))
    | Position _ =>
      exact runs_mbind_u (runs_path_push _ _ _) (fun _ => runs_pbind (fun i2 hi2 =>
        runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => vec_step_lt hi hi2 (by decide))))
  · simp only [hi, ↓reduceIte]
    exact runs_ok _ (fun _ _ => ⟨rfl, rfl⟩) _ _ (fun _ => trivial)

section Memo

variable {memo0 memo : eval.outcome.Memo} (hp : MemoExt memo0 memo)
include hp

theorem runs_read_factor (ctx : eval.context.Ctx) (s : eval.given.Sup) (q : Usize) :
    Runs nodes (fun h => eval.given.read_factor ctx h memo0 s q)
      (fun h => eval.given.read_factor ctx h memo s q) (fun r => IsOk r.1) (fun _ => True) := by
  unfold eval.given.read_factor
  refine runs_mbind_u (runs_classify ctx q _) (fun cl => ?_)
  cases cl with
  | Made => exact runs_path_read hp ctx q _
  | Pending _ _ => exact runs_path_read hp ctx q _
  | Wrong =>
    exact runs_pbind (fun _ _ => runs_mbind_u (runs_raise ctx _ _ _) (fun _ => runs_pair _ _))

theorem runs_reads_amount (ctx : eval.context.Ctx) (s : eval.given.Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor) :
    Runs nodes (fun h => eval.given.reads_amount ctx h memo0 s n fs)
      (fun h => eval.given.reads_amount ctx h memo s n fs) (fun r => IsDone r.1)
      (fun _ => True) := by
  unfold eval.given.reads_amount eval.given.reads_amount_loop0
  refine runs_loop_h (fun x : alloc.vec.Vec eval.outcome.Place ×
    alloc.vec.Vec eval.outcome.Outcome × Usize => fs.val.length + 0 - x.2.2.val) (fun x => ?_) _
  obtain ⟨reads, os, i⟩ := x
  dsimp only
  unfold eval.given.reads_amount_loop0.body
  by_cases hi : i < Slice.len fs
  · simp only [hi, ↓reduceIte]
    refine runs_pbind (fun rf _ => runs_mbind (Pg := IsOk) (runs_read_factor hp ctx s _)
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

theorem runs_reads_leaf (ctx : eval.context.Ctx) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) :
    Runs nodes (fun h => eval.given.reads_leaf ctx h memo0 s e id)
      (fun h => eval.given.reads_leaf ctx h memo s e id) (fun r => IsDone r.1)
      (fun _ => True) := by
  unfold eval.given.reads_leaf
  refine runs_pbind (fun rv _ => runs_rbind_u (reads_shape_leaf ctx s e rv _) (fun b _ => ?_))
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact runs_wrong ctx s _
  · cases rv <;> dsimp only
    case Bool b1 => exact runs_mbind_u (runs_value_bool _ _) (fun _ => runs_pair _ _)
    case Num q =>
      exact runs_pbind (fun _ _ => runs_mbind_u (runs_value_num _ _) (fun _ => runs_pair _ _))
    case Text t => exact runs_mbind_u (runs_intern _ _) (fun _ => runs_pair _ _)
    case Amount => exact runs_reads_amount hp ctx s _ _
    case Ratio => exact runs_reads_ratio ctx s _ _ _
    all_goals exact runs_fail _ _ _ _

theorem runs_reads_elem (ctx : eval.context.Ctx) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) :
    Runs nodes (fun h => eval.given.reads_elem ctx h memo0 s e id)
      (fun h => eval.given.reads_elem ctx h memo s e id) (fun r => IsDone r.1)
      (fun _ => True) := by
  unfold eval.given.reads_elem
  cases e <;> dsimp only
  case Range r =>
    refine runs_pbind (fun rv _ => runs_rbind_u (reads_shape_elem ctx s _ rv _) (fun b _ => ?_))
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact runs_wrong ctx s _
    · cases rv <;> dsimp only
      case Range =>
        refine runs_pbind (fun en _ => runs_mbind (Pg := IsDone) (runs_reads_leaf hp ctx s en _)
          (fun s1 => ?_) ?_)
        · refine runs_pbind (fun r1 hr1 => ?_)
          clear hr1
          cases r1 with
          | Err p => exact runs_pair _ _
          | Ok x =>
            obtain ⟨ra, oa⟩ := x
            dsimp only
            refine runs_mbind (Pg := IsDone) (runs_reads_leaf hp ctx s en _) (fun s2 => ?_) ?_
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
  all_goals exact runs_reads_leaf hp ctx s _ id

end Memo

end Lemma.Link.Replay
