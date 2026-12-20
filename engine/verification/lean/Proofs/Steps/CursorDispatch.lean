module
public import Proofs.Steps.CursorKeyed
public import Proofs.Steps.GivenCursor
public import Proofs.Steps.StepJunction

/-! The rule of a place stepped with a cursor. Only junctions and the rules of `given` and
of the list operators that read the elements of their list one at a time are given the cursor; every
other rule is the same program for every cursor. A rule stepped with the cursor of its `Need` from
the cursor 0, in a heap and a memo that extend those of the `Need`, gives what it gives with the
cursor 0 (`need_cursor`), for the rules of `given` once `GivenCursorAt` holds. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Cursor

open Lemma.Ir Lemma.Link.Lists

/-- The expressions of the operands of the rules that are given the cursor. -/
def NodeKids (nodes : List ir.program.Node) : ir.program.Node → Prop
  | .Filter a b | .Find a b | .Any a b | .All a b | .Product a b | .Sort a b _ | .Sum a b _ =>
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y
  | .Unique a | .Index a => ∃ x, ExprRep nodes a.val x
  | .And v | .Or v => ∃ xs : List Expr, List.Forall₂
      (fun (x : Usize) e => ExprRep nodes x.val e) v.val xs
  | _ => True

theorem exprRep_node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (hop : ExprRep nodes i e) : ∃ N, nodes[i]? = some N ∧ NodeKids nodes N := by
  cases hop with
  | filter h hx hy => exact ⟨_, h, _, _, hx, hy⟩
  | sort h hx hy => exact ⟨_, h, _, _, hx, hy⟩
  | find h hx hy => exact ⟨_, h, _, _, hx, hy⟩
  | any h hx hy => exact ⟨_, h, _, _, hx, hy⟩
  | all h hx hy => exact ⟨_, h, _, _, hx, hy⟩
  | sum h hx hy => exact ⟨_, h, _, _, hx, hy⟩
  | product h hx hy => exact ⟨_, h, _, _, hx, hy⟩
  | unique h hx => exact ⟨_, h, _, hx⟩
  | index h hx => exact ⟨_, h, _, hx⟩
  | and hn he | or hn he => exact ⟨_, hn, _, by simpa [ids, s1_forall₂_map_left] using he⟩
  | _ => refine ⟨_, by assumption, ?_⟩; exact True.intro

theorem junction_cursor {ctx : eval.context.Ctx}
    {heap0 heap1 heap : eval.heap.Heap} {c : Ctx} {memo0 memo : eval.outcome.Memo}
    {es0 es : List Entry} {place : eval.outcome.Place} {Φ : Frame} {q : eval.outcome.Place}
    {k : Usize} (b : Bool) (v : alloc.vec.Vec Usize)
    (hE0 : StepEnv ctx heap0 c memo0 es0) (hE : StepEnv ctx heap c memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap0 place.frame.val Φ)
    (hkids : ∃ xs : List Expr, List.Forall₂
      (fun (x : Usize) e => ExprRep ctx.program.exprs.nodes.val x.val e) v.val xs)
    (hst : eval.steps.junction_at heap0 memo0 place b v.deref 0#usize = ok (.Need q k, heap1))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val) :
    eval.steps.junction_at heap memo place b v.deref k =
      eval.steps.junction_at heap memo place b v.deref 0#usize := by
  unfold eval.steps.junction_at at hst ⊢
  obtain ⟨opt, hopt, hres⟩ := Lemma.Link.s1_bind_ok_inv hst
  cases opt with
  | none =>
    change eval.steps.step_junction heap0 memo0 place b v.deref = _ at hres
    unfold eval.steps.step_junction at hres
    obtain ⟨ps, _, hres⟩ := Lemma.Link.s1_bind_ok_inv hres
    obtain ⟨r, _, hres⟩ := Lemma.Link.s1_bind_ok_inv hres
    cases r with
    | Err p => simp at hres; rw [← hres.2.1]
    | Ok p =>
      rcases p with ⟨rs, os⟩
      obtain ⟨⟨o,h⟩, _, hres⟩ := Lemma.Link.s1_bind_ok_inv hres
      simp at hres
  | some p =>
    rcases p with ⟨p,j⟩
    simp at hres
    obtain ⟨rfl,rfl,rfl⟩ := hres
    obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts hE0.core
    obtain ⟨hwf', _, hm'⟩ := s1_step_env_parts hE.core
    obtain ⟨xs, hexp⟩ := hkids
    have scan := junction_scan hwf hwe hm place.frame b v.deref
      (ps := xs.map fun e => (⟨Φ,e⟩ : Place))
      (by rw [Lemma.Proofs.deref_val]; exact s1_places_rep hfr hexp) 0#usize (by simp)
    unfold JunctionScan at scan
    split at scan
    · simp [hopt] at scan
    · obtain ⟨p', j', hscan, _, skip⟩ := scan
      rw [hopt] at hscan
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (s1_ok_inj hscan))
      rw [skip heap memo es hwf' hm' hext hpre]

/-- The rule of a place stepped with the cursor of its `Need` from the cursor 0, in a heap and a memo
that extend those of the `Need`, gives what it gives with the cursor 0. -/
theorem need_cursor (hG : GivenCursorAt) {ctx : eval.context.Ctx}
    {heap0 heap1 heap : eval.heap.Heap} {c : Ctx} {memo0 memo : eval.outcome.Memo}
    {es0 es : List Entry} {place : eval.outcome.Place} {π : Place} {q : eval.outcome.Place}
    {k : Usize} (hE0 : StepEnv ctx heap0 c memo0 es0)
    (hrep0 : PlaceRep ctx.program.exprs.nodes.val heap0 place π)
    (hst : eval.steps.step ctx heap0 memo0 place 0#usize = ok (.Need q k, heap1))
    (hext : HeapExtends heap1 heap) (hpre : memo0.entries.val <+: memo.entries.val)
    (hE : StepEnv ctx heap c memo es) :
    eval.steps.step ctx heap memo place k = eval.steps.step ctx heap memo place 0#usize := by
  obtain ⟨N, hN, hkids⟩ := exprRep_node hrep0.2
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
      ctx.program.exprs.nodes place.expr = ok N := Lemma.Machine.scan_vec_index_ok _ _ _ hN
  unfold eval.steps.step eval.steps.step_with_reads at hst ⊢
  rw [hidx] at hst ⊢
  simp only [bind_ok] at hst ⊢
  cases N <;> try (with_reducible rfl)
  case And v => exact junction_cursor false v hE0 hE hrep0.1 hkids hst hext hpre
  case Or v => exact junction_cursor true v hE0 hE hrep0.1 hkids hst hext hpre
  case Given l fb =>
    obtain ⟨kp, hkp, hst⟩ := Lemma.Link.s1_bind_ok_inv hst
    rw [hkp]
    simp only [bind_ok]
    exact hG place l fb kp π q k hE0 hrep0 hN hst hext hpre hE
  all_goals
    unfold eval.steps_lists.step_list_operator at hst ⊢
    rw [hidx] at hst ⊢
    simp only [bind_ok] at hst ⊢
  case Filter a b =>
    obtain ⟨x, y, hx, hy⟩ := hkids
    exact elementwise_cursor place { l := a, expr := b } .Filter π.frame π.expr x y q k hE0 hE
      hrep0.1 hrep0.2 hx hy hst hext hpre
  case «Sort» a b d =>
    obtain ⟨x, y, hx, hy⟩ := hkids
    cases d <;> simp only [bind_ok] at hst ⊢ <;>
    exact elementwise_cursor place { l := a, expr := b } _ π.frame π.expr x y q k hE0 hE
      hrep0.1 hrep0.2 hx hy hst hext hpre
  case Sum a b t =>
    obtain ⟨x, y, hx, hy⟩ := hkids
    exact elementwise_cursor place { l := a, expr := b } _ π.frame π.expr x y q k hE0 hE
      hrep0.1 hrep0.2 hx hy hst hext hpre
  case Product a b =>
    obtain ⟨x, y, hx, hy⟩ := hkids
    exact elementwise_cursor place { l := a, expr := b } _ π.frame π.expr x y q k hE0 hE
      hrep0.1 hrep0.2 hx hy hst hext hpre
  case Find a b =>
    obtain ⟨x, y, hx, hy⟩ := hkids
    exact find_cursor place a b π.frame π.expr x y q k hE0 hE hrep0.1 hrep0.2 hx hy hst hext hpre
  case Any a b =>
    obtain ⟨x, y, hx, hy⟩ := hkids
    exact quantifier_cursor place { l := a, expr := b } true π.frame π.expr x y q k hE0 hE
      hrep0.1 hrep0.2 hx hy hst hext hpre
  case All a b =>
    obtain ⟨x, y, hx, hy⟩ := hkids
    exact quantifier_cursor place { l := a, expr := b } false π.frame π.expr x y q k hE0 hE
      hrep0.1 hrep0.2 hx hy hst hext hpre
  case Unique a =>
    obtain ⟨x, hx⟩ := hkids
    exact keyed_cursor place a false π.frame x q k hE0 hE hrep0.1 hx hst hext hpre
  case Index a =>
    obtain ⟨x, hx⟩ := hkids
    exact keyed_cursor place a true π.frame x q k hE0 hE hrep0.1 hx hst hext hpre

/-- A rule stepped with a cursor of `CursorFrom` gives what it gives with the cursor 0. -/
theorem cursor_core (hG : GivenCursorAt) {ctx : eval.context.Ctx} {c : Ctx}
    {place : eval.outcome.Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {k : Usize}
    (h : CursorFrom ctx c place heap memo k) :
    ∀ es, StepEnv ctx heap c memo es →
      eval.steps.step ctx heap memo place k = eval.steps.step ctx heap memo place 0#usize := by
  induction h with
  | start => intro _ _; rfl
  | need _ henv hrep hst hext hm ih =>
    intro es hE
    rw [ih _ henv] at hst
    exact need_cursor hG henv hrep hst hext hm hE

/-- `StepCursor`, once `GivenCursorAt` holds. -/
theorem stepCursor_of_given (hG : GivenCursorAt) : StepCursor := by
  intro ctx heap c memo es place π k hE _ _ _ _ hcf
  exact cursor_core hG hcf es hE

end Lemma.Link.Cursor
