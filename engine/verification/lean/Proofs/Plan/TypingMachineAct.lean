module
public import Proofs.Plan.TypingMachineStep
public import Proofs.Plan.TypingMachineMeasure

/-! The active frames of the stack are for distinct expressions, none of them has an entry in the
memo, and the tables of the typer are small: no `push` of the loop fills a `Vec`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs Lemma.Ir.Typing

namespace Lemma.Link

/-- The memo has no entry for the expression and the scope of the frame. -/
def TMFresh (self : plan.typing.Typer) (f : plan.typing.Frame) : Prop :=
  ∀ row, self.memo.val[f.expr.val]? = some row → ∀ en ∈ row.val, en.1.val ≠ f.scope.val

/-- The active frames: the expressions go down towards the top, and none has an entry yet. -/
def TMAct (self : plan.typing.Typer) (rs : List plan.typing.Frame) : Prop :=
  rs.Pairwise (fun g f => g.expr.val < f.expr.val) ∧ ∀ f ∈ rs, TMFresh self f

theorem TMAct.memo_eq {self self1 : plan.typing.Typer} {rs : List plan.typing.Frame}
    (h : self1.memo = self.memo) (ha : TMAct self rs) : TMAct self1 rs := by
  refine ⟨ha.1, fun f hf row hrow en hen => ?_⟩
  rw [h] at hrow
  exact ha.2 f hf row hrow en hen

theorem TMAct.replace {self : plan.typing.Typer} {f f2 : plan.typing.Frame}
    {rest : List plan.typing.Frame} (he : f2.expr = f.expr) (hs : f2.scope = f.scope)
    (ha : TMAct self (f :: rest)) : TMAct self (f2 :: rest) := by
  obtain ⟨hp, hf⟩ := ha
  rw [List.pairwise_cons] at hp
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_cons]
    exact ⟨fun a ha' => by rw [he]; exact hp.1 a ha', hp.2⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · intro row hrow en hen
      rw [he] at hrow
      rw [hs]
      exact hf f (by simp) row hrow en hen
    · exact hf g (List.mem_cons_of_mem _ hg)

theorem TMAct.cons {self : plan.typing.Typer} {g f : plan.typing.Frame}
    {rest : List plan.typing.Frame} (hlt : g.expr.val < f.expr.val) (hg : TMFresh self g)
    (ha : TMAct self (f :: rest)) : TMAct self (g :: f :: rest) := by
  obtain ⟨hp, hf⟩ := ha
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, hp⟩
    intro a ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hlt
    · have := (List.pairwise_cons.mp hp).1 a ha'
      omega
  · intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hg
    · exact hf h hh

theorem TMAct.pop {self self2 : plan.typing.Typer} {f : plan.typing.Frame}
    {rest : List plan.typing.Frame}
    (hmemo : ∀ y, y ≠ f.expr.val → self2.memo.val[y]? = self.memo.val[y]?)
    (ha : TMAct self (f :: rest)) : TMAct self2 rest := by
  obtain ⟨hp, hf⟩ := ha
  rw [List.pairwise_cons] at hp
  refine ⟨hp.2, fun g hg row hrow en hen => ?_⟩
  have hne : g.expr.val ≠ f.expr.val := by
    have := hp.1 g hg
    omega
  rw [hmemo _ hne] at hrow
  exact hf g (List.mem_cons_of_mem _ hg) row hrow en hen

/-! ## The positions of the frames -/

theorem tmReq_stepAt {P : Program} {D : Nat} {e e' : Expr} {bs bs' ks : List Ty}
    (hpre : TMKidsPre P ⟨D, bs⟩ e ks) (hreq : TMReq P ⟨D, bs⟩ e ks e' ⟨D, bs'⟩) :
    ∃ j, stepAt P D e bs j = some (e', bs') := by
  unfold TMReq at hreq
  unfold TMKidsPre at hpre
  cases hb : e.bodyOp? with
  | none =>
    rw [hb] at hreq
    obtain ⟨hlt, hget, hΓ⟩ := hreq
    have : bs' = bs := by
      have := congrArg Scope.binders hΓ
      exact this
    subst this
    refine ⟨ks.length, ?_⟩
    unfold stepAt
    rw [hb]
    simp [hget]
  | some q =>
    obtain ⟨l, b⟩ := q
    rw [hb] at hreq hpre
    rcases hreq with ⟨rfl, rfl, hΓ⟩ | ⟨kl, E0, rfl, hE, rfl, hΓ⟩
    · have : bs' = bs := congrArg Scope.binders hΓ
      subst this
      refine ⟨0, ?_⟩
      unfold stepAt
      rw [hb]
      simp
    · rcases hpre with h | ⟨kl', h, hl⟩ | ⟨kl', kb, E0', h, _⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at h
        subst h
        have hbl := bodyList_eq hl hE
        have : bs' = .elem E0 :: bs := congrArg Scope.binders hΓ
        subst this
        refine ⟨1, ?_⟩
        unfold stepAt
        rw [hb]
        simp [hbl]
      · cases h

theorem TMStack.reach {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {e0 : Expr} {bs0 : List Ty} {rs : List plan.typing.Frame}
    {e : Expr} {bs : List Ty} (h : TMStack rp P D s e0 bs0 rs e bs) :
    ∃ p, walk P D e0 bs0 p = some (e, bs) := by
  induction h with
  | one => exact ⟨[], rfl⟩
  | @up g f rest e e' bs bs' hg hl hr ih =>
    obtain ⟨hnf, ks, hk, hreq⟩ := hl
    obtain ⟨ks', hk', hpre⟩ := hr.top.kids hnf
    have := forall₂_tyRep_fun hk hk'
    subst this
    obtain ⟨j, hj⟩ := tmReq_stepAt hpre hreq
    exact walk_step_of ih hj

theorem TMStack.lt_nodes {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {e0 : Expr} {bs0 : List Ty} {rs : List plan.typing.Frame}
    {e : Expr} {bs : List Ty} (h : TMStack rp P D s e0 bs0 rs e bs) :
    ∀ f ∈ rs, f.expr.val < rp.exprs.nodes.val.length := by
  induction h with
  | one hf => intro f hf'; simp at hf'; subst hf'; exact hf.rep.lt
  | up hg hl hr ih =>
    intro f hf'
    rcases List.mem_cons.mp hf' with rfl | hf'
    · exact hg.rep.lt
    · exact ih f hf'

/-! ## The size of the tables -/

/-- The request: its expression has fewer than `2^32` positions, so have its binders, and the
`usize` is wide. -/
structure TMCtx (e0 : Expr) (bs0 : List Ty) (a : Ann) : Prop where
  fit : Ann.Fits a e0
  size : a.size < nameLimit
  blen : bs0.length < nameLimit
  big : 2 ^ 34 ≤ Usize.max

theorem room_scopes {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {a : Ann}
    {nodes : List plan.typing.ScopeNode} (hctx : TMCtx e0 bs0 a) (hc : TMScCnt P D e0 bs0 nodes) :
    nodes.length + 2 < Usize.max := by
  have := scopes_len_le hc hctx.fit
  have h1 := hctx.size
  have h2 := hctx.blen
  have h3 := hctx.big
  unfold nameLimit at h1 h2
  omega

theorem room_row {rp : ir.program.Program} {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty}
    {a : Ann} {self : plan.typing.Typer} (hctx : TMCtx e0 bs0 a) (hT : TyperOk rp P D self)
    (hc : TMScCnt P D e0 bs0 self.scopes.val) (hd : TMMemoDist self) {x : Nat}
    {row : alloc.vec.Vec (Usize × Option ir.syntax.Ty)} (hrow : self.memo.val[x]? = some row) :
    row.val.length < Usize.max := by
  classical
  have hnd := hd x row hrow
  have hsub : (row.val.map fun en => en.1.val).toFinset ⊆ Finset.range (self.scopes.val.length + 1) := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨en, hen, rfl⟩ := hk
    obtain ⟨hle, _⟩ := hT.2.2.2 x row hrow en.1 en.2 (by simpa using hen)
    simp only [Finset.mem_range]
    omega
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at h1
  have := room_scopes hctx hc
  omega

theorem room_parts {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {a : Ann} {e' : Expr}
    {bs' : List Ty} (hctx : TMCtx e0 bs0 a) (hr : ∃ p, walk P D e0 bs0 p = some (e', bs')) :
    e'.parts.length ≤ Usize.max := by
  obtain ⟨p, hp⟩ := hr
  obtain ⟨a', ha', hf⟩ := walk_ann P D p a e0 bs0 e' bs' hctx.fit hp
  have h1 := idx_bound p a a' ha'
  have h2 := parts_length_lt a'
  have h3 : a'.parts.length = e'.parts.length := by cases hf with | node hl _ => exact hl
  have h4 := hctx.size
  have h5 := hctx.big
  unfold nameLimit at h4
  omega

theorem pairwise_len_le (L : List plan.typing.Frame) (N : Nat)
    (hp : L.Pairwise (fun g f => g.expr.val < f.expr.val)) (hl : ∀ f ∈ L, f.expr.val < N) :
    L.length ≤ N := by
  classical
  have hnd : (L.map fun f => f.expr.val).Nodup := by
    rw [List.nodup_iff_pairwise_ne.symm.symm]
    rw [List.pairwise_map]
    exact hp.imp (fun h => Nat.ne_of_lt h)
  have hsub : (L.map fun f => f.expr.val).toFinset ⊆ Finset.range N := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨f, hf, rfl⟩ := hk
    simpa using hl f hf
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at h1
  exact h1

end Lemma.Link
