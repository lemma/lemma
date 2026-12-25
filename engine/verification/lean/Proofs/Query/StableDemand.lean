module
public import Proofs.Query.RequiredSpec

@[expose] public section
open Lemma.plan.occurrences.Direct.Insts

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Ir Lemma.Ir.RequiredRule Lemma.Link.HeapSpec Classical

variable {origin heap : eval.heap.Heap} {collect : Bool} {nodes : List ir.program.Node}
  {c : Ctx} {dp : Nat} {W : eval.query.world.World} {π : Place}
  {result : eval.query.machine.Requireds × Usize}

/-- Every transitive dependency of the accepting rule occupies a place
in the returned Rust table. The lookup bound applies even to dependencies
with no possible value and even when no keys are collected. -/
theorem Solution.dependencies {start : SolveStart} (h : Solution start collect nodes c (some dp) π W heap result) :
    {σ | Relation.ReflTransGen (Needs c (Rc c (some 0))) π σ}.Finite ∧
    {σ | Relation.ReflTransGen (Needs c (Rc c (some 0))) π σ}.ncard ≤ W.table.places.val.length ∧
    W.table.places.val.length ≤ heapRoom + 1 := by
  obtain ⟨Z, S0, S, ps, I, -, hc⟩ := h
  have solved := I.rnd.round.solved I.idle (by rw [hc]; simp)
  have deps : ∀ σ, Relation.ReflTransGen (Needs c (Rc c (some 0))) π σ → Fin result.1 ps σ := by
    intro σ path
    induction path with
    | refl => exact I.entry
    | tail _ edge ih => exact solved.closed ih edge
  have sub : {σ | Relation.ReflTransGen (Needs c (Rc c (some 0))) π σ} ⊆ (ps.toFinset : Set Place) := by
    intro σ path
    obtain ⟨_, mem, -⟩ := deps σ path
    simpa using List.mem_of_getElem? mem
  obtain ⟨w, -, -, rep, -⟩ := I.rnd.st.world.ex
  rw [rep.table.1.length_eq]
  refine ⟨ps.toFinset.finite_toSet.subset sub, ?_, I.rnd.st.world.room⟩
  have bound := Set.ncard_le_ncard sub ps.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at bound
  exact bound.trans ps.toFinset_card_le

private theorem accepting_viability_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hW : WorldRep nodes c (worldOf c .Accepting) W heap []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes heap) {place : eval.outcome.Place} (hp : PlaceRep nodes heap place e.place) :
    eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap place false () ⦃ r => match r.1 with
      | .Ok result => Solution ⟨W,heap,[]⟩ false nodes (bare c) (some c.rowDepth) e.place r.2.1 r.2.2.1 result
      | .Err s => s = .Index ⦄ := by
  have hg := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine solve_core false (c := bare c) (Z := none) (dp := some c.rowDepth) (ps := []) (representable_none (c := c) hrep) hδ .none .none
    ?_ (fun _ => hk) hp hg.1 hg.2
  obtain ⟨⟨w, st, cut, rep, calm, -⟩, wf⟩ := entry_state hS hW hk hwf
  exact ⟨⟨w, st, cut, rep, calm, .none⟩, wf⟩

/-- A lower bound on the rule's actual dependencies can force an index
stop independently of any upper estimate of its work or heap growth. -/
theorem solve_stop_of_excess {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hW : WorldRep nodes c (worldOf c .Accepting) W origin []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes origin) {place : eval.outcome.Place} (hp : PlaceRep nodes origin place e.place)
    (excess : heapRoom + 1 <
      {σ | Relation.ReflTransGen (Needs (bare c) (Rc (bare c) (some 0))) e.place σ}.ncard) :
    eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W origin place false () ⦃ r => r.1 = .Err .Index ⦄ := by
  refine spec_mono (accepting_viability_spec hS hT he hrep hδ hW hk hwf hp) ?_
  rintro ⟨r, A, h,⟨⟩⟩ spec
  dsimp only at spec ⊢
  cases r with
  | Err s => exact congrArg _ spec
  | Ok u =>
    obtain ⟨-, lower, upper⟩ := Solution.dependencies spec
    exact absurd (lower.trans upper) (Nat.not_le_of_lt excess)

/-- A chain of declarations. Each conjunction projects the same member
of two applications of the next declaration, at different sites. -/
inductive MemberFork (P : Program) : Expr → Nat → Prop where
  | leaf (e : Expr) : MemberFork P e 0
  | branch {f a b l n : Nat} {ty : Ty} {D : Definition} {m : MemberDecl}
      (distinct : a ≠ b) (decl : P.definitions[f]? = some D) (found : D.member l = some m)
      (next : MemberFork P m.expr n) :
      MemberFork P (.and [.project (.apply f a []) l {f} ty,
                          .project (.apply f b []) l {f} ty]) (n+1)

/-- The projection rule must visit each application path, including
both operands of a conjunction regardless of the first one's result. -/
theorem MemberFork.leaves {e : Expr} {n : Nat} (fork : MemberFork c.prog e n)
    {d owner : Nat} {paths : Finset Key}
    (reached : ∀ p ∈ paths, Relation.ReflTransGen (Needs c (Rc c (some 0))) π
      ⟨(Instance.mk d p []).frame owner,e⟩) :
    ∃ leaves : Finset Place, leaves.card = paths.card * 2^n ∧
      ∀ σ ∈ leaves, Relation.ReflTransGen (Needs c (Rc c (some 0))) π σ := by
  induction fork generalizing d owner paths with
  | leaf e =>
    let place : Key → Place := fun p => ⟨(Instance.mk d p []).frame owner,e⟩
    have inj : Function.Injective place := fun _ _ h => congrArg (fun σ => σ.frame.instance.path) h
    refine ⟨paths.image place, by rw [Finset.card_image_of_injective _ inj]; simp, ?_⟩
    intro σ h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact reached p hp
  | @branch f a b l n ty D m distinct decl found next ih =>
    let child : Nat → Key → Key := fun site path => path ++ [.application site]
    have inj : ∀ site, Function.Injective (child site) := fun _ _ _ h => List.append_cancel_right h
    have disjoint : Disjoint (paths.image (child a)) (paths.image (child b)) := by
      refine Finset.disjoint_left.mpr ?_
      intro path ha hb
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, -, eq⟩ := Finset.mem_image.mp hb
      have rev := congrArg List.reverse eq
      simp only [child,List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at rev
      exact distinct (by simpa using rev.1.symm)
    have visit : ∀ j, (j = a ∨ j = b) → ∀ p ∈ paths,
        Relation.ReflTransGen (Needs c (Rc c (some 0))) π ⟨(Instance.mk f (child j p) []).frame l,m.expr⟩ := by
      intro j hj p hp
      let Φ := (Instance.mk d p []).frame owner
      have op : Rc c (some 0) ⟨Φ,.apply f j []⟩ (.mk f (child j p) []) := by
        have h : MayOut (c.accepting c.ann) ⟨Φ,.apply f j []⟩
            (.val (.inst (.mk f (Φ.instance.path ++ [.application j] ++ Φ.positions.map .position) []))) := by
          refine MayOut.step (M := fun _ => none) (.step (Step.apply (args := [])) ?_ ?_) ?_
          · simp [Place.IsElement]
          · simp [Expr.bodyOp?]
          · simp
        simpa [Rc, Ctx.MayInst, Φ, Frame.positions, Frame.bound, Instance.frame,
          Frame.instance, Instance.path, child] using h
      have mem : Expr.project (.apply f j []) l {f} ty ∈
          [Expr.project (.apply f a []) l {f} ty, .project (.apply f b []) l {f} ty] := by
        rcases hj with rfl | rfl <;> simp
      exact ((reached p hp).tail (.and mem)).tail (.member op decl found)
    obtain ⟨leaves, count, ok⟩ := ih (d := f) (owner := l)
      (paths := paths.image (child a) ∪ paths.image (child b)) (by
        intro q hq
        rcases Finset.mem_union.mp hq with ha | hb
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
          exact visit a (.inl rfl) p hp
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
          exact visit b (.inr rfl) p hp)
    refine ⟨leaves, ?_, ok⟩
    rw [count, Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injective _ (inj a),
      Finset.card_image_of_injective _ (inj b), pow_succ, Nat.add_mul, ← Nat.mul_assoc]
    omega

/-- No member on the path of a possible row or any of its applications
is a widening place. This holds whatever the request supplies. -/
theorem row_outside_widening (c : Ctx) (S : Start) (d owner : Nat) (tail : Key) (e : Expr) :
    ¬ MadeP (c.widening c.ann) c.ann S
      ⟨(Instance.mk d (rowPath ++ tail) []).frame owner,e⟩ := by
  rintro ⟨⟨-, hframe⟩, -⟩
  cases hframe with
  | mk hi => exact CleanEntry.goodI_not_starts id hi ⟨tail, rfl⟩

/-- At depth 62 the leaf places alone outnumber the largest table the
solver can return, even on a 64-bit target. -/
theorem MemberFork.no_solution {start : SolveStart} {e : Expr} {d owner : Nat} {p : Key}
    (fork : MemberFork c.prog e 62)
    (reached : Relation.ReflTransGen (Needs c (Rc c (some 0))) π ⟨(Instance.mk d p []).frame owner,e⟩) :
    ¬ Solution start collect nodes c (some dp) π W heap result := by
  intro solution
  obtain ⟨leaves, count, ok⟩ := fork.leaves (paths := {p}) (d := d) (owner := owner) (π := π)
    (by simpa using reached)
  obtain ⟨finite, lower, upper⟩ := solution.dependencies
  have sub : (leaves : Set Place) ⊆ {σ | Relation.ReflTransGen (Needs c (Rc c (some 0))) π σ} :=
    fun σ h => ok σ h
  have lb := Set.ncard_le_ncard sub finite
  rw [Set.ncard_coe_finset, count, Finset.card_singleton] at lb
  have hbits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 :=
    System.Platform.numBits_eq
  have hmax : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases hbits with h | h <;> simp [Usize.max, Usize.numBits, h]
  omega

/-- The first row can be the pending representative in the accepting
world, even when the current request supplies an empty row list. -/
theorem first_row_receiver {Φ : Frame} {D : Definition} {m : MemberDecl} {l d : Nat}
    (free : Φ.instance.argument l = none)
    (decl : c.prog.definitions[Φ.instance.definition]? = some D)
    (found : D.member l = some m) {fb : Option Expr} (given : m.expr = .given l fb)
    (rows : m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)) :
    Rc c (some 0) ⟨Φ,.first (.name l)⟩ (.mk d rowPath []) := by
  let w := c.accepting c.ann
  let j := Instance.mk d rowPath []
  let v := Value.list [.ready (.inst j)]
  have allowed : m.ty.Suppliable := by
    rcases rows with h | h <;> rw [h]
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inr (.inr ⟨_,rfl⟩)
  have unsettled : w.Unsettled (Φ.instance.frame l) l m.ty :=
    .inl ⟨free,D,m,decl,found,by rw [given]; trivial,allowed⟩
  have supplied := Supplied.rows (w := w) (Φ := Φ.instance.frame l) (l := l) rows
  rw [World.possibleRow_eq (.inl trivial)] at supplied
  have member : MayOut w ⟨Φ.instance.frame l,m.expr⟩ (.val v) := by
    rw [given]
    exact .step (M := fun _ => none) (.supplied free decl found unsettled supplied) (by simp)
  have named : MayOut w ⟨Φ,.name l⟩ (.val v) := by
    refine .step (M := fun _ => some (.val v)) (.step (.name decl found rfl) ?_ ?_) ?_
    · simp [Place.IsElement]
    · simp [Expr.bodyOp?]
    · simpa using member
  refine MayOut.step (M := fun _ => some (.val v))
    (.step (.first (v := v) (ts := []) rfl rfl .ready) ?_ ?_) ?_
  · simp [Place.IsElement]
  · simp [Expr.bodyOp?]
  · simpa using named

/-- If a dependency projects the first row of a given list onto such
a chain, the actual empty-request solver must stop. No heap sharing
policy changes the number of entries required by the solver's table. -/
theorem first_row_fork_stop {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hW : WorldRep nodes c (worldOf c .Accepting) W origin []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes origin) {place : eval.outcome.Place} (hp : PlaceRep nodes origin place e.place)
    {Φ : Frame} {D E : Definition} {m r : MemberDecl} {l d label : Nat} {ty : Ty}
    (free : Φ.instance.argument l = none)
    (decl : c.prog.definitions[Φ.instance.definition]? = some D)
    (found : D.member l = some m) {fb : Option Expr} (given : m.expr = .given l fb)
    (rows : m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d))
    (row : c.prog.definitions[d]? = some E) (member : E.member label = some r)
    (fork : MemberFork c.prog r.expr 62)
    (reached : Relation.ReflTransGen (Needs (bare c) (Rc (bare c) (some 0))) e.place
      ⟨Φ,.project (.first (.name l)) label {d} ty⟩) :
    eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W origin place false () ⦃ out => out.1 = .Err .Index ⦄ := by
  have inst := first_row_receiver (c := bare c) (Φ := Φ) free decl found given rows
  refine spec_mono (accepting_viability_spec hS hT he hrep hδ hW hk hwf hp) ?_
  rintro ⟨out, A, h,⟨⟩⟩ spec
  dsimp only at spec ⊢
  cases out with
  | Err s => exact congrArg _ spec
  | Ok u => exact (MemberFork.no_solution (c := bare c) (d := d) (p := rowPath) (owner := label)
      (π := e.place) fork (reached.tail (.member inst row member)) spec).elim

/-- A missing scalar guard makes a single choice pending. Its default
still belongs to the dependency graph of the accepting solver. -/
theorem missing_guard_pending {Φ : Frame} {D : Definition} {m : MemberDecl} {l : Nat}
    (free : Φ.instance.argument l = none)
    (decl : c.prog.definitions[Φ.instance.definition]? = some D)
    (found : D.member l = some m) (given : m.expr = .given l none)
    (missing : c.req (Φ.instance.path ++ [.label l]) = none)
    (fallback arm : Expr) (ty : Ty) :
    let root : Place := ⟨Φ,.choose fallback [(.name l,arm)] ty⟩
    MayBePresent (c.widening c.ann) root ∧ Needs (bare c) (Rc (bare c) (some 0)) root ⟨Φ,fallback⟩ := by
  let w := c.widening c.ann
  let fail := c.raise (Φ.instance.frame l) .present
  have guard : MayOut w ⟨Φ.instance.frame l,m.expr⟩ fail := by
    rw [given]
    exact .step (M := fun _ => none)
      (.step (.givenPresent free missing) (by simp [Place.IsElement]) (by simp [Expr.bodyOp?])) (by simp)
  have named : MayOut w ⟨Φ,.name l⟩ fail := by
    refine .step (M := fun _ => some fail) (.step (.name decl found rfl) ?_ ?_) ?_
    · simp [Place.IsElement]
    · simp [Expr.bodyOp?]
    · simpa using guard
  refine ⟨⟨fail,?_,by simp [fail,Ctx.raise,Outcome.HasPresent,Outcome.sources]⟩,.choose (.inl rfl)⟩
  refine .step (M := fun _ => some fail)
    (.step (.choose (.other rfl (by simp [Outcome.NoValue,fail,Ctx.raise]))) ?_ ?_) ?_
  · simp [Place.IsElement]
  · simp [Expr.bodyOp?]
  · simpa using named

end Lemma.Link.RequiredLoop
