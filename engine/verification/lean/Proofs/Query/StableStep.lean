module
public import Proofs.Query.StableBounds
public import Proofs.Query.SizeHnf

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Link.QueryTable Lemma.Link.QuerySearch

/-- Only records already gathered by this invocation can supply instance IDs.
An empty read set or a set of scalar records needs no candidate allowance. -/
noncomputable def gatheredInstances (w : Late.World) (gv : List Place) : Nat :=
  (gv.map fun π => {i | Late.MayOut w π (.val (.inst i))}.ncard).foldr max 0

theorem gatheredInstances_le {w : Late.World} {gv : List Place} {k : Nat} :
    gatheredInstances w gv ≤ k ↔
      ∀ π ∈ gv, {i | Late.MayOut w π (.val (.inst i))}.ncard ≤ k := by
  simp only [gatheredInstances,foldr_max_le,List.forall_mem_map]

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : eval.context.Ctx} {rr : eval.query.astep.ReadReps} {heap : eval.heap.Heap}
    {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place} {N W L K e : Nat} {C : Caps}

/-- Keep the prior list and heap guarantees and replace the instance ceiling with
the actual size of the set. This size is also bounded by the previous ceiling. -/
theorem local_rep_cap {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    {r : eval.query.table.Rep} {a : ARec} (rep : RepRep nodes heap r a.rep)
    (meaning : Late.ARec.Rep w π a) (cap : RepCap C heap.cells.val r) :
    let n := {i | Late.MayOut w π (.val (.inst i))}.ncard
    n ≤ C.insts ∧ ∀ k, n ≤ k → RepCap { C with insts := k } heap.cells.val r := by
  have exactRep := RecordJoin.rep_exact meaning
  cases r with
  | Top p =>
    obtain ⟨q,hq,hp⟩ := repRep_top rep
    rw [hq] at exactRep
    have eq := (exact_instance_storage (a := .top q) hw hp.2.1 exactRep).1
    exact ⟨eq.ge.trans cap,fun _ h => eq.le.trans h⟩
  | Plain f p =>
    obtain ⟨q,hq,hp⟩ := repRep_plain rep
    rw [hq] at exactRep
    have eq := (exact_instance_storage (a := .plain f q) hw hp.2.1 exactRep).1
    exact ⟨eq.ge.trans cap.1,fun _ h => ⟨eq.le.trans h,cap.2⟩⟩
  | Single id =>
    obtain ⟨v,hv,-⟩ := repRep_single rep
    rw [hv] at exactRep
    have empty : {i | Late.MayOut w π (.val (.inst i))} = ∅ := by
      ext i
      simpa [ARep.parts,AParts.empty] using exactRep.insts i
    exact ⟨by simp [empty],fun _ _ => trivial⟩

theorem gathered_caps (P : RepsAt w A ⟨ctx,rr⟩ heap gv R) (hl : RepsIn C heap.cells.val rr) :
    gatheredInstances w gv ≤ C.insts ∧
    RepsIn { C with insts := gatheredInstances w gv } heap.cells.val rr := by
  have hw := P.env.wf.2.2.1
  constructor
  · apply gatheredInstances_le.mpr
    intro ρ hρ
    obtain ⟨r,hr,rep⟩ := forall₂_mem_right P.reps.2 hρ
    exact (local_rep_cap hw rep (P.recs ρ hρ) (hl r hr)).1
  · intro r hr
    obtain ⟨ρ,hρ,rep⟩ := Link.forall₂_mem_left P.reps.2 hr
    exact (local_rep_cap hw rep (P.recs ρ hρ) (hl r hr)).2 _
      (gatheredInstances_le.mp le_rfl ρ hρ)

/-- The extracted dispatcher on the same inputs as the world run loop. -/
theorem StepAt.gathered_size (T : StepAt w w₀ A S ctx rr heap gv R place π N W L K)
    (h1 : C.lists ≤ 1) (hc : ProgCap C ctx) (hl : RepsIn C heap.cells.val rr)
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (he : ∀ n, ctx.program.exprs.nodes.val[place.expr.val]? = some n → junctionLen n ≤ e) :
    Post (eval.query.astep.abstract_step ctx heap rr place more)
      (RuleSize heap more (astepLen { C with insts := gatheredInstances w gv }
        e rr.followed.met.val.length N) (C.len + N + gatheredInstances w gv)) := by
  exact eval_query_astep_abstract_step h1
    ⟨hc.members,hc.keys,hc.apps,hc.tree⟩ (gathered_caps T.reps hl).2
    fun n hn => ⟨T.searches hcap hmore hn,he n hn⟩

/-- For each unused instance, the old step allowance counted one member
projection and seven operations per possible key of every list element. -/
theorem astepLen_excess (C : Caps) (e m N i : Nat) (hi : i ≤ C.insts) :
    astepLen C e m N = astepLen { C with insts := i } e m N +
      (C.insts - i) * (1 + 7 * C.len * C.keys) := by
  simp only [astepLen,keyedLen,elementKeys]
  generalize C.insts = j at *
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  ring

/-- Compatibility at a caller which still requires its uniform ceiling. -/
theorem StepAt.gathered_ceiling (T : StepAt w w₀ A S ctx rr heap gv R place π N W L K)
    (h1 : C.lists ≤ 1) (hc : ProgCap C ctx) (hl : RepsIn C heap.cells.val rr)
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    (he : ∀ n, ctx.program.exprs.nodes.val[place.expr.val]? = some n → junctionLen n ≤ e) :
    Post (eval.query.astep.abstract_step ctx heap rr place more)
      (RuleSize heap more (astepLen C e rr.followed.met.val.length N) (C.len + N + C.insts)) := by
  have le := (gathered_caps T.reps hl).1
  refine post_mono (T.gathered_size h1 hc hl hcap hmore he) fun r hr =>
    hr.mono ?_ (Nat.add_le_add_left le _)
  rw [astepLen_excess C e _ N _ le]
  exact Nat.le_add_right _ _

open Lemma.Ir.FrameHold

/-- Only records that this rule can ask for contribute to its instance ceiling.
The zero also covers rules without operands. -/
noncomputable def askedInstances (w₀ : World) (A : Annotations) (S : Start) (π : Place) : Nat :=
  sSup (insert 0 {n | ∃ ρ ∈ w₀.asked A S π,
    n = {i | MayOut w₀ ρ (.val (.inst i)) ∧ MadeI w₀ A S i}.ncard})

variable {P I : Nat}

theorem askedInstances_le (B : Bounds w₀ A S P I N W L K) (π : Place) :
    askedInstances w₀ A S π ≤ w₀.forms A S := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro n (rfl | ⟨ρ,hρ,rfl⟩)
  · exact Nat.zero_le _
  exact (B.forms hρ.1).2

theorem StepAt.gathered_le_asked (T : StepAt w w₀ A S ctx rr heap gv R place π N W L K)
    (B : Bounds w₀ A S P I N W L K) (asked : ∀ ρ ∈ gv, ρ ∈ w₀.asked A S π) :
    gatheredInstances w gv ≤ askedInstances w₀ A S π := by
  apply gatheredInstances_le.mpr
  intro ρ hρ
  have hm := T.sets ρ hρ
  have kept := Late.kept_of T.reps.env.fam.ranked T.seen.table
  have sub : {i | Late.MayOut w ρ (.val (.inst i))} ⊆
      {i | MayOut w₀ ρ (.val (.inst i)) ∧ MadeI w₀ A S i} := fun i hi =>
    ⟨T.seen.out hm.1 hi,T.seen.inst (HoldV.inst_inv (kept.out hm hi)).holds⟩
  refine (Set.ncard_le_ncard sub (B.forms (T.seen.made hm)).1).trans
    (le_csSup ⟨w₀.forms A S,?_⟩ (.inr ⟨ρ,asked ρ hρ,rfl⟩))
  rintro n (rfl | ⟨q,hq,rfl⟩)
  · exact Nat.zero_le _
  exact (B.forms hq.1).2

theorem astepLen_instances {i j : Nat} (C : Caps) (e m N : Nat) (le : i ≤ j) :
    astepLen { C with insts := i } e m N ≤ astepLen { C with insts := j } e m N := by
  rw [astepLen_excess { C with insts := j } e m N i le]
  exact Nat.le_add_right _ _

end Lemma.Size
