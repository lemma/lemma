module
public import Proofs.Plan.RankingBasics
public import Proofs.Plan.TypesClone
public import Proofs.Reasons.TypingNoTypeKids
public import Proofs.Reasons.TypingBase
public import Proofs.Reasons.TypingDecisions

/-! `expand` of `engine/src/core/plan/typing_reasons.rs` against `TItem.kids`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- Every inference made while selecting children has a checked allocation history,
including successful operands omitted from the queue. -/
def OperandWrites (members : eval.table.KeyTable) (rp : ir.program.Program)
    (env : plan.typing.Scope) (head : Option ir.syntax.Ty) (expr : Usize) : Prop :=
  ∀ o, plan.typing.least_in (some members) rp env head expr = ok o →
    PlanRoom.InputWrites (some members) rp env head expr o

def ExpansionReady (members : eval.table.KeyTable) (rp : ir.program.Program)
    (pd : plan.typing_reasons.Pending) : Prop :=
  ∃ n, rp.exprs.nodes.val[pd.expr.val]? = some n ∧
  ∃ op, plan.occurrences.body_op n = ok op ∧
    match op with
    | none => ∀ count, plan.occurrences.part_len n = ok count →
        ∀ i, i < count → ∀ e, plan.occurrences.part n i = ok e →
          OperandWrites members rp pd.scope none e
    | some (l,b) => OperandWrites members rp pd.scope none l ∧
        ∀ operand, plan.typing.least_in (some members) rp pd.scope none l = ok (some operand) →
          ∀ base, plan.ranking.list_element (some operand) = ok (some base) →
            OperandWrites members rp pd.scope (some (.Elem base)) b

/-- `least_with` on the pending scope: whether it is none is whether the expression has no type, and a
type is the least one. -/
theorem least_operand {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (s : plan.typing.Scope) (expr : Usize)
    {Γ : Scope} {e : Expr} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (he : ExprRep rp.exprs.nodes.val expr.val e) (hfit : ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit)
    (hbl : Γ.binders.length < nodeLimit) :
    Spec' (plan.typing.least_with index rp s expr) (fun o =>
      PlanRoom.InputWrites index rp s none expr o ∧
      (core.option.Option.is_none o = true ↔ ¬ Typed.Has P Γ e) ∧
        ∀ t, o = some t → ∃ T, TyRep t T ∧ Typed.Least P Γ e T) := by
  obtain ⟨o, ho, writes, hr⟩ := tm_least_type_checked tyDec_tmNeeds hI hxidx s expr hΓ hs he hfit hbl
  refine ⟨o, ho, writes, ?_⟩
  cases o with
  | none =>
    refine ⟨?_, fun t ht => by cases ht⟩
    simp only [core.option.Option.is_none, Option.isNone_none, true_iff]
    rintro ⟨T, hT⟩
    exact hr T hT
  | some t =>
    refine ⟨?_, fun t' ht' => ?_⟩
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, false_iff,
        not_not]
      obtain ⟨T, -, hT⟩ := hr
      exact ⟨T, hT.1⟩
    · cases ht'; exact hr

theorem least_type_none {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (s : plan.typing.Scope) (expr : Usize)
    {Γ : Scope} {e : Expr} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (he : ExprRep rp.exprs.nodes.val expr.val e) (hfit : ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit)
    (hbl : Γ.binders.length < nodeLimit) :
    Spec' (plan.typing.least_with index rp s expr) (fun o =>
      (core.option.Option.is_none o = true ↔ ¬ Typed.Has P Γ e) ∧
        ∀ t, o = some t → ∃ T, TyRep t T ∧ Typed.Least P Γ e T) := by
  obtain ⟨o,call,_,sem⟩ := least_operand hI hxidx s expr hΓ hs he hfit hbl
  exact ⟨o,call,sem⟩

end Lemma.Link

namespace Lemma.Link

open Classical

/-- The pending sub-expression that `push_child` makes. -/
def mkPend (expr : Usize) (scope : plan.typing.Scope) (path : alloc.vec.Vec Usize)
    (alive : Bool) : plan.typing_reasons.Pending :=
  { expr := expr, scope := scope, path := path, alive := alive }

/-- What the walk knows of an item that is expanded. -/
structure ItF (P : Program) (dl : Nat) (it : TItem) (ns : List Nat) : Prop where
  wf : Scope.WF P it.Γ
  def_ : it.Γ.definition = dl
  bl : it.Γ.binders.length + 1 < nodeLimit
  fit : Ann.Fits it.a it.e
  sz : it.a.size < nodeLimit
  nl : ns.length + 1 < nodeLimit

theorem ItF.parts_lt {P : Program} {dl : Nat} {it : TItem} {ns : List Nat} (F : ItF P dl it ns) :
    it.e.parts.length < nodeLimit := by
  have h1 := Lemma.Ir.Typing.parts_length_lt it.a
  have h2 := F.sz
  cases F.fit with
  | node hl _ => omega

theorem itF_of_ok {P : Program} {root : TItem} {it : TItem} {ns : List Nat} {dl : Nat}
    (hok : TItemOk P root (it, ns)) (hsz : root.a.size < nodeLimit) (hdef : root.Γ.definition = dl) :
    ItF P dl it ns := by
  obtain ⟨hwf, hd, hbl, hlen, hfit, -, -⟩ := hok
  have h1 := Lemma.Ir.Typing.Ann.size_pos it.a
  simp only at hwf hd hbl hlen hfit
  exact ⟨hwf, hd.trans hdef, by omega, hfit, by omega, by omega⟩

/-- The child of a part of an item that is no list operator with a body. -/
noncomputable def plainKid (P : Program) (it : TItem) (i : Nat) : Option (Nat × TItem) :=
  match it.e.parts[i]?, it.a.parts[i]? with
  | some p, some a' => if Typed.Has P it.Γ p then none else some (i, ⟨p, a', it.Γ, it.alive⟩)
  | _, _ => none

theorem kids_eq_plain (P : Program) (it : TItem) (h : it.e.bodyOp? = none) :
    it.kids P = (List.range it.e.parts.length).filterMap (plainKid P it) :=
  kids_plain P it h

/-- The items that the first `n` parts go to. -/
noncomputable def kidItemsUpTo (P : Program) (it : TItem) (ns : List Nat) (n : Nat) :
    List (TItem × List Nat) :=
  ((List.range n).filterMap (plainKid P it)).map fun k => (k.2, ns ++ [k.1])

theorem kidItems_eq_upTo (P : Program) (it : TItem) (ns : List Nat) (h : it.e.bodyOp? = none) :
    TItem.kidItems P (it, ns) = kidItemsUpTo P it ns it.e.parts.length := by
  unfold TItem.kidItems kidItemsUpTo
  rw [kids_eq_plain P it h]

theorem kidItemsUpTo_succ (P : Program) (it : TItem) (ns : List Nat) (n : Nat) :
    kidItemsUpTo P it ns (n + 1) = kidItemsUpTo P it ns n ++
      ((plainKid P it n).toList.map fun k => (k.2, ns ++ [k.1])) := by
  unfold kidItemsUpTo
  rw [List.range_succ, List.filterMap_append, List.map_append]
  congr 2

theorem kidItemsUpTo_length_le (P : Program) (it : TItem) (ns : List Nat) {n m : Nat} (h : n ≤ m) :
    (kidItemsUpTo P it ns n).length ≤ (kidItemsUpTo P it ns m).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, kidItemsUpTo_succ]
    simp only [List.length_append]
    omega


theorem pathRep_snoc {path : alloc.vec.Vec Usize} {ns : List Nat} (h : IndexPathRep path ns)
    {path' : alloc.vec.Vec Usize} {i : Usize} (hp : path'.val = path.val ++ [i]) {n : Nat}
    (hn : NatRep i n) : IndexPathRep path' (ns ++ [n]) := by
  unfold IndexPathRep at h ⊢
  rw [hp]
  exact List.rel_append h (List.Forall₂.cons hn List.Forall₂.nil)

theorem expand_plain_loop {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A) {dl : Nat}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    (it : TItem) (ns : List Nat) (F : ItF P dl it ns) (hb : it.e.bodyOp? = none)
    (stack0 : alloc.vec.Vec plan.typing_reasons.Pending) («at» : Usize)
    (pd : plan.typing_reasons.Pending) (hpd : stack0.val[«at».val]? = some pd)
    (hrep : PendRep rp dl pd (it, ns))
    (node : ir.program.Node) (parts : alloc.vec.Vec Usize)
    (view : ids parts = nodeParts node)
    (hparts : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids parts) it.e.parts)
    (hroom : stack0.val.length + (TItem.kidItems P (it, ns)).length < Usize.max) :
    Spec' (plan.typing_reasons.enqueue_parts_loop SC.directReports () members rp stack0 «at» node parts.len 0#usize) (fun s =>
      s.1 = .Ok () ∧ ∃ news, s.2.2.val = stack0.val ++ news ∧
        List.Forall₂ (PendRep rp dl) news (TItem.kidItems P (it, ns))) := by
  have hplen : parts.val.length = it.e.parts.length := by
    have := hparts.length_eq
    simpa [ids] using this
  have hkid := kidItems_eq_upTo P it ns hb
  unfold plan.typing_reasons.enqueue_parts_loop
  apply loop_spec' (measure := fun (q : plan.occurrences.Direct × alloc.vec.Vec plan.typing_reasons.Pending × Usize) =>
      parts.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ parts.val.length ∧ ∃ news, q.2.1.val = stack0.val ++ news ∧
      List.Forall₂ (PendRep rp dl) news (kidItemsUpTo P it ns q.2.2.val))
    (post := fun s : core.result.Result Unit eval.storage.Stop × plan.occurrences.Direct ×
        alloc.vec.Vec plan.typing_reasons.Pending => s.1 = .Ok () ∧ ∃ news, s.2.2.val = stack0.val ++ news ∧
        List.Forall₂ (PendRep rp dl) news (TItem.kidItems P (it, ns)))
  · rintro ⟨⟨⟩, stack, i1⟩ ⟨hi, news, hs, hnews⟩
    simp only at hi hs hnews ⊢
    unfold plan.typing_reasons.enqueue_parts_loop.body
    by_cases hc : i1 < alloc.vec.Vec.len parts
    · simp only [hc, ↓reduceIte]
      have hc' : i1.val < parts.val.length := (vec_len_lt parts i1).mp hc
      have hi1e : i1.val < it.e.parts.length := by omega
      obtain ⟨p, hp⟩ : ∃ p, it.e.parts[i1.val]? = some p := ⟨_, List.getElem?_eq_getElem hi1e⟩
      obtain ⟨a', ha', hfa'⟩ := Lemma.Ir.Typing.fits_part F.fit hp
      obtain ⟨p', hp', hpe⟩ := Lemma.Ir.forall₂_getElem? (lefts := (ids parts)) (bs := it.e.parts) hparts
        (a := (parts.val[i1.val]).val) (by unfold ids; rw [List.getElem?_map, List.getElem?_eq_getElem hc']; rfl)
      rw [hp] at hp'
      cases hp'
      rw [operand_read view i1 (List.getElem?_eq_getElem hc')]
      simp only [bind_ok,plan.typing_reasons.enqueue_part,Std.bind_assoc]
      have hszp : a'.size < nodeLimit := by
        have := part_size_lt ha'
        have := F.sz
        omega
      have hat : stack.val[«at».val]? = some pd := by
        rw [hs,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hpd).1]
        exact hpd
      simp only [alloc.vec.Vec.index_slice_index,vec_idx «at» hat,bind_ok]
      have hlen2 : (kidItemsUpTo P it ns (i1.val + 1)).length ≤ (TItem.kidItems P (it, ns)).length := by
        rw [hkid]; exact kidItemsUpTo_length_le P it ns (by omega)
      have hnl : news.length = (kidItemsUpTo P it ns i1.val).length := hnews.length_eq
      obtain ⟨o,typed,hnone,_⟩ := least_type_none hI (index := some members) (by rintro t ht; cases ht; exact hidx) pd.scope parts.val[i1.val] F.wf hrep.2.1 hpe ⟨a', hfa', hszp⟩ (by have := F.bl; omega)
      change plan.typing.least_in (some members) rp _ none _ = ok o at typed
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,typed,
        bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      have hsucc := kidItemsUpTo_succ P it ns i1.val
      by_cases hb' : core.option.Option.is_none o = true
      · simp only [hb', ↓reduceIte]
        have hnh : ¬ Typed.Has P it.Γ p := hnone.mp hb'
        have hpk : plainKid P it i1.val = some (i1.val, ⟨p, a', it.Γ, it.alive⟩) := by
          simp [plainKid, hp, ha', hnh]
        rw [hpk] at hsucc
        simp only [Option.toList_some, List.map_cons, List.map_nil] at hsucc
        have hlsucc := congrArg List.length hsucc
        simp only [List.length_append, List.length_cons, List.length_nil] at hlsucc
        have hsl : stack.val.length < Usize.max := by
          rw [hs, List.length_append]; omega
        have hpl : pd.path.val.length < Usize.max := by
          have : pd.path.val.length = ns.length :=
            (hrep.2.2.2.1 : List.Forall₂ NatRep pd.path.val ns).length_eq
          have h2 := F.nl
          have hnr := nodeLimit_room
          have hnl := nodeLimit_large
          omega
        have copy := rkB_copy_scope pd.scope
        obtain ⟨stack1,path,push,hpath,hst1⟩ :=
          push_child_spec stack «at» i1 parts.val[i1.val] pd.scope none pd.alive pd hat hsl hpl copy
        simp only [bind_ok,push,
          uncurry]
        have hi1n : NatRep i1 i1.val := ⟨rfl, by have := F.parts_lt; have bound := nodeLimit_room.2; omega⟩
        sstep i4 hi4
        have hi4' : i4.val = i1.val + 1 := by scalar_tac
        refine Spec'.of_ok ⟨⟨?_, news ++ [mkPend parts.val[i1.val] pd.scope path pd.alive], ?_, ?_⟩, ?_⟩
        · show i4.val ≤ parts.val.length
          omega
        · show stack1.val = _
          rw [hst1, hs]; simp [mkPend]
        · show List.Forall₂ (PendRep rp dl) _ (kidItemsUpTo P it ns i4.val)
          rw [hi4', hsucc]
          refine List.rel_append hnews (List.Forall₂.cons ?_ List.Forall₂.nil)
          exact ⟨hpe, hrep.2.1, F.def_, pathRep_snoc hrep.2.2.2.1 hpath hi1n, hrep.2.2.2.2⟩
        · show parts.val.length - i4.val < parts.val.length - i1.val
          omega
      · simp only [hb', Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry]
        have hnh : Typed.Has P it.Γ p := by
          by_contra hh
          exact hb' (hnone.mpr hh)
        have hpk : plainKid P it i1.val = none := by
          simp [plainKid, hp, ha', hnh]
        rw [hpk] at hsucc
        simp only [Option.toList_none, List.map_nil, List.append_nil] at hsucc
        sstep i4 hi4
        have hi4' : i4.val = i1.val + 1 := by scalar_tac
        refine Spec'.of_ok ⟨⟨?_, news, hs, ?_⟩, ?_⟩
        · show i4.val ≤ parts.val.length
          omega
        · show List.Forall₂ (PendRep rp dl) news (kidItemsUpTo P it ns i4.val)
          rw [hi4', hsucc]
          exact hnews
        · show parts.val.length - i4.val < parts.val.length - i1.val
          omega
    · simp only [hc, ↓reduceIte]
      have hc' : ¬ i1.val < parts.val.length := fun h => hc ((vec_len_lt parts i1).mpr h)
      refine Spec'.of_ok ⟨rfl, news, hs, ?_⟩
      have : i1.val = it.e.parts.length := by omega
      rw [hkid, ← this]
      exact hnews
  · refine ⟨by simp, [], by simp, ?_⟩
    simp [kidItemsUpTo]


end Lemma.Link
