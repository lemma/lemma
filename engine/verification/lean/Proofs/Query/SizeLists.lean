module
public import Proofs.Query.DirectOperators
public import Proofs.Query.DirectKeyed

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link.QueryTable Lemma.Link.QueryLists eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {C : Caps} {cells : List eval.heap.Cell}

/-- The search of `unique` and `index`, when it runs. -/
def KeyedSearch (l : eval.query.astep.Look) (p : eval.outcome.Place) (x : Usize) (h : eval.heap.Heap)
    (more : alloc.vec.Vec eval.outcome.Place) (N : Nat) : Prop :=
  ∀ r b vs h1 x1 ds h2 es s, eval.query.astep.lists.rep_of l { p with expr := x } = .ok (.Ok r) →
    eval.query.table.Rep.is_top r = .ok b → eval.query.table.Rep.lists r = .ok vs →
    eval.query.astep.lists.keys_of_lists Lemma.Link.Lists.directRows Lemma_irEvalCellsFrameBuffer
      directIds directPlaceSlot directReps h l vs
      ⟨alloc.vec.Vec.new eval.outcome.Place, b, true⟩ () = .ok (.Ok (), h1, x1,()) →
    x1.reads.val.length ≤ stepRoom → x1.every = true → x1.any_top = false →
    Lemma.Link.QueryLists.directDistinct (alloc.vec.Vec.deref x1.reads) = .ok ds →
    eval.query.astep.lists.first_outcomes Lemma_irEvalQueryAstepWitnessBuffer
      (Lemma_irPlanTypingSlot eval.outcome.Entry) h1 l (alloc.vec.Vec.deref ds) () = .ok (.Ok es,h2,()) →
    s.val = es.val →
    Post (Lemma.Link.QueryLists.directSearch h2 l p .Pass s more)
      (SearchSize h2 es.val.length more.val.length N)

/-- The bound of `unique` and `index` over a list of at most `n` elements. -/
def keyedLen (n i c N : Nat) : Nat := 7 * (n * elementKeys i c) + 3 * N

theorem room_ok {n : Usize} (h : eval.query.table.step_room n = .ok (.Ok ())) :
    n.val ≤ stepRoom := by
  have key : Post (eval.query.table.step_room n) fun r => r = .Ok () → n.val ≤ stepRoom := by
    unfold eval.query.table.step_room eval.storage.step_room
    lists_walk
    · exact fun h => nomatch h
    · exact fun _ => by scalar_tac
  exact key.out h rfl

theorem eval_query_astep_lists_keyed {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1) (hc : ProgCap C l.ctx)
    (hl : RepsIn C h.cells.val l.reps) (hs : KeyedSearch l p x h more N) :
    Post (Lemma.Link.QueryLists.directKeyed h l p x more)
      (RuleSize h more (keyedLen C.len C.insts C.keys N) N) := by
  have none : ∀ {h2 : eval.heap.Heap} a, Grew h (C.len * elementKeys C.insts C.keys) h2 →
      RuleSize h more (keyedLen C.len C.insts C.keys N) N (.Ok a, h2, more) := fun a hg =>
    ⟨hg.mono (by unfold keyedLen; omega), trivial, Nat.le_add_right _ _⟩
  have err : ∀ {h2 : eval.heap.Heap} {e K}, Grew h (6 * (C.len * elementKeys C.insts C.keys)) h2 →
      StopOf e (Full K) →
      K ≤ h.cells.val.length + 6 * (C.len * elementKeys C.insts C.keys) →
      RuleSize h more (keyedLen C.len C.insts C.keys N) N (.Err e, h2, more) := fun hg he hK =>
    ⟨hg.mono (by unfold keyedLen; omega), StopOf.mono he fun h => h.mono (by unfold keyedLen; omega),
      Nat.le_add_right _ _⟩
  unfold Lemma.Link.QueryLists.directKeyed
  refine post_bind (P := fun r => RuleSize h more (keyedLen C.len C.insts C.keys N) N
    (r.1,r.2.1,r.2.2.1)) ?_ (fun _ post => post_ok.mpr post)
  unfold lists.try_keyed
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_rep_of hl { p with expr := x })) ?_
  rintro r ⟨e1, e2, e3⟩
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err (K := 0) ((Grew.refl _).mono (Nat.zero_le _))
      (StopOf.mono e3 False.elim) (Nat.zero_le _)))
  refine post_bind_eq fun b hb => ?_
  refine post_bind (post_and (post_eq _) (eval_query_table_Rep_lists (n := C.len) (i := C.insts) (l := C.lists) a e2)) fun vs hv => ?_
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_keys_of_lists (n := C.len) hc hl h
    vs (by omega) hv.2.2 _)) ?_
  rintro ⟨r1, h2, x1, ⟨⟩⟩ ⟨f1, f2, f3, f4⟩
  dsimp only at f2 f3 f4
  simp only [vec_new, List.length_nil, Nat.add_zero, Nat.zero_add] at f3 f4
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err (f2.mono (by omega)) f3 (by omega)))
  refine post_bind (post_and (post_eq _) (eval_query_table_step_room _)) fun r2 hr => ?_
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · refine post_residual (post_ok.mpr (err (f2.mono (by omega)) hr.2 ?_))
    have : x1.reads.len.val = x1.reads.val.length := by simp
    omega
  simp only [Lemma_irEvalQueryAstepSearchBuffer,direct_gather,direct_read_top,direct_distinct,
    Std.bind_assoc,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  split
  swap
  · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
      post_ok.mpr (none _ f2)
  split
  · exact post_bind (post_true _) fun g _ => post_ok.mpr (none _ f2)
  refine post_bind (post_and (post_eq _) (Link_QueryLists_directDistinct _)) fun ds hd => ?_
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_first_outcomes (C := C)
    (hl.mono f2.cells) h2 _)) ?_
  rintro ⟨r3, h3, ⟨⟩⟩ ⟨g1, g2, g3, g4⟩
  dsimp only at g2 g3 g4
  simp only [Lemma.Proofs.deref_val] at g2 g3 g4 hd
  refine post_branch (fun es ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · exact post_residual (post_ok.mpr (err ((f2.trans g2).mono (by omega)) g3
      (by have := f2.size; omega)))
  simp only [direct_search,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (hs _ _ _ _ _ _ _ _ _ e1 hb hv.1 f1 (room_ok hr.1) (by assumption)
    (by simpa using ‹¬ x1.any_top = true›) hd.1 g1 (Lemma.Proofs.deref_val _)) ?_
  have g5 : es.val.length = ds.val.length := g4
  rintro ⟨r4, h4, m⟩ ⟨b1, b2, b3, b4⟩
  dsimp only at b1 b2 b3 b4
  have b5 := (f2.trans g2).trans b1
  have b6 := (f2.trans g2).size
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  · exact post_bind (post_true _) fun g _ => post_ok.mpr
      ⟨b5.mono (by unfold keyedLen; omega), trivial, b4⟩
  · exact post_residual (post_ok.mpr ⟨b5.mono (by unfold keyedLen; omega),
      StopOf.mono b2 fun h => h.mono (by unfold keyedLen; omega), b4⟩)

end Lemma.Size
