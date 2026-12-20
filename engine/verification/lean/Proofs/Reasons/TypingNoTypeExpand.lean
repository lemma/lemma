module
public import Proofs.Reasons.TypingNoTypeKids
public import Proofs.Reasons.TypingBase
public import Proofs.Reasons.TypingDecisions

/-! `expand` of `engine/src/core/plan/typing_reasons.rs` against `TItem.kids`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- `least_type` on a fresh scope: whether it is none is whether the expression has no type, and a
type is the least one. -/
theorem least_type_none {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A) (s : plan.typing.Scope) (expr : Usize)
    {Γ : Scope} {e : Expr} (hΓ : Scope.WF P Γ) (hs : ScopeRep s Γ)
    (he : ExprRep rp.exprs.nodes.val expr.val e) (hfit : ∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit)
    (hbl : Γ.binders.length < nameLimit) :
    Spec' (plan.typing.least_type rp s expr) (fun o =>
      (core.option.Option.is_none o = true ↔ ¬ Typed.Has P Γ e) ∧
        ∀ t, o = some t → ∃ T, TyRep t T ∧ Typed.Least P Γ e T) := by
  obtain ⟨o, ho, hr⟩ := tyDec_leastType rp ra P A s expr Γ e hI hΓ hs he hfit hbl
  refine ⟨o, ho, ?_⟩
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

end Lemma.Link

namespace Lemma.Link

open Classical

/-- The pending sub-expression that `push_child` makes. -/
def mkPend (expr : Usize) (binders : alloc.vec.Vec ir.syntax.Ty) (path : alloc.vec.Vec Usize)
    (alive : Bool) : plan.typing_reasons.Pending :=
  { expr := expr, binders := binders, path := path, alive := alive }

/-- What the walk knows of an item that is expanded. -/
structure ItF (P : Program) (dl : Nat) (it : TItem) (ns : List Nat) : Prop where
  wf : Scope.WF P it.Γ
  def_ : it.Γ.definition = dl
  bl : it.Γ.binders.length + 1 < nameLimit
  fit : Ann.Fits it.a it.e
  sz : it.a.size < nameLimit
  nl : ns.length + 1 < nameLimit

theorem ItF.parts_lt {P : Program} {dl : Nat} {it : TItem} {ns : List Nat} (F : ItF P dl it ns) :
    it.e.parts.length < nameLimit := by
  have h1 := Lemma.Ir.Typing.parts_length_lt it.a
  have h2 := F.sz
  cases F.fit with
  | node hl _ => omega

theorem itF_of_ok {P : Program} {root : TItem} {it : TItem} {ns : List Nat} {dl : Nat}
    (hok : TItemOk P root (it, ns)) (hsz : root.a.size < nameLimit) (hdef : root.Γ.definition = dl) :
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

theorem scopeRep_of {d : Usize} {dl : Nat} (hd : NatRep d dl) {Γ : Scope} (hdef : Γ.definition = dl)
    {v : alloc.vec.Vec ir.syntax.Ty} (hv : List.Forall₂ TyRep v.val Γ.binders) :
    ScopeRep { definition := d, binders := v } Γ :=
  ⟨by rw [hdef]; exact hd, hv⟩

/-- The loop of `expand` over the parts of an item that is no list operator with a body. -/
theorem expand_plain_loop {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A) {dl : Nat} (d : Usize) (hd : NatRep d dl)
    (it : TItem) (ns : List Nat) (F : ItF P dl it ns) (hb : it.e.bodyOp? = none)
    (stack0 : alloc.vec.Vec plan.typing_reasons.Pending) («at» : Usize)
    (pd : plan.typing_reasons.Pending) (hpd : stack0.val[«at».val]? = some pd)
    (hrep : PendRep rp dl pd (it, ns)) (v3 : alloc.vec.Vec ir.syntax.Ty)
    (hv3 : List.Forall₂ TyRep v3.val it.Γ.binders) (parts : alloc.vec.Vec Usize)
    (hparts : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids parts) it.e.parts)
    (hroom : stack0.val.length + (TItem.kidItems P (it, ns)).length < Usize.max) :
    Spec' (plan.typing_reasons.expand_loop0 rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures rp.root
        stack0 «at» pd.alive d v3 parts 0#usize) (fun s =>
      ∃ news, s.val = stack0.val ++ news ∧
        List.Forall₂ (PendRep rp dl) news (TItem.kidItems P (it, ns))) := by
  have hplen : parts.val.length = it.e.parts.length := by
    have := hparts.length_eq
    simpa [ids] using this
  have hcl := (tyDec_tmNeeds hI.2.2.2.2.1.1).types.cloneTy
  have hkid := kidItems_eq_upTo P it ns hb
  unfold plan.typing_reasons.expand_loop0
  apply loop_spec' (measure := fun (q : alloc.vec.Vec plan.typing_reasons.Pending × Usize) =>
      parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧ ∃ news, q.1.val = stack0.val ++ news ∧
      List.Forall₂ (PendRep rp dl) news (kidItemsUpTo P it ns q.2.val))
    (post := fun s : alloc.vec.Vec plan.typing_reasons.Pending => ∃ news, s.val = stack0.val ++ news ∧
        List.Forall₂ (PendRep rp dl) news (TItem.kidItems P (it, ns)))
  · rintro ⟨stack, i1⟩ ⟨hi, news, hs, hnews⟩
    simp only at hi hs hnews ⊢
    unfold plan.typing_reasons.expand_loop0.body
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
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) parts i1 =
          ok parts.val[i1.val] := Lemma.Link.Meas.vindex_eq parts i1 hc'
      rw [hidx]
      simp only [bind_ok]
      have hszp : a'.size < nameLimit := by
        have := part_size_lt ha'
        have := F.sz
        omega
      have hsc : ScopeRep { definition := d, binders := v3 } it.Γ := scopeRep_of hd F.def_ hv3
      have hlen2 : (kidItemsUpTo P it ns (i1.val + 1)).length ≤ (TItem.kidItems P (it, ns)).length := by
        rw [hkid]; exact kidItemsUpTo_length_le P it ns (by omega)
      have hnl : news.length = (kidItemsUpTo P it ns i1.val).length := hnews.length_eq
      refine Spec'.bind (least_type_none hI _ _ F.wf hsc hpe ⟨a', hfa', hszp⟩ (by have := F.bl; omega)) ?_
      rintro o ⟨hnone, -⟩
      have hsucc := kidItemsUpTo_succ P it ns i1.val
      by_cases hb' : core.option.Option.is_none o = true
      · simp only [hb', ↓reduceIte]
        have hnh : ¬ Typed.Has P it.Γ p := hnone.mp hb'
        have hpk : plainKid P it i1.val = some (i1.val, ⟨p, a', it.Γ, it.alive⟩) := by
          simp [plainKid, hp, ha', hnh]
        rw [hpk] at hsucc
        simp only [Option.toList_some, List.map_cons, List.map_nil] at hsucc
        have hat : stack.val[«at».val]? = some pd := by
          rw [hs, List.getElem?_append_left]
          · exact hpd
          · exact (List.getElem?_eq_some_iff.mp hpd).1
        have hatl : «at».val < stack.val.length := (List.getElem?_eq_some_iff.mp hat).1
        rw [Lemma.Link.Meas.vindex_eq stack «at» hatl]
        simp only [bind_ok]
        have hpd' : stack.val[«at».val] = pd := (List.getElem?_eq_some_iff.mp hat).2
        rw [hpd']
        have hlsucc := congrArg List.length hsucc
        simp only [List.length_append, List.length_cons, List.length_nil] at hlsucc
        have hsl : stack.val.length < Usize.max := by
          rw [hs, List.length_append]; omega
        have hpl : pd.path.val.length < Usize.max := by
          have : pd.path.val.length = ns.length :=
            (hrep.2.2.2.1 : List.Forall₂ NatRep pd.path.val ns).length_eq
          have h2 := F.nl
          unfold nameLimit at h2
          have h3 := hI.2.2.2.2.1.1
          have h4 : Usize.max = 2 ^ 64 - 1 := Lemma.Link.Meas.dim_usize_max h3
          omega
        refine Spec'.bind (Spec'.bind (copy_binders_spec hcl (alloc.vec.Vec.deref pd.binders)
          it.Γ.binders (by rw [Lemma.Proofs.deref_val]; exact hrep.2.1)) (fun bs' hbs' =>
            Spec'.mono (push_child_spec stack «at» i1 parts.val[i1.val] bs' pd.alive pd hat hsl hpl)
              (fun s' hs' => (⟨bs', hbs', hs'⟩ :
                ∃ bs'' : alloc.vec.Vec ir.syntax.Ty, List.Forall₂ TyRep bs''.val it.Γ.binders ∧
                  ∃ path : alloc.vec.Vec Usize, path.val = pd.path.val ++ [i1] ∧
                    s'.val = stack.val ++ [mkPend parts.val[i1.val] bs'' path pd.alive])))) ?_
        rintro stack1 ⟨bs', hbs', path, hpath, hst1⟩
        have hi1n : NatRep i1 i1.val := ⟨rfl, by have := F.parts_lt; omega⟩
        sstep i4 hi4
        have hi4' : i4.val = i1.val + 1 := by scalar_tac
        refine Spec'.of_ok ⟨⟨?_, news ++ [mkPend parts.val[i1.val] bs' path pd.alive], ?_, ?_⟩, ?_⟩
        · show i4.val ≤ parts.val.length
          omega
        · show stack1.val = _
          rw [hst1, hs]; simp
        · show List.Forall₂ (PendRep rp dl) _ (kidItemsUpTo P it ns i4.val)
          rw [hi4', hsucc]
          refine List.rel_append hnews (List.Forall₂.cons ?_ List.Forall₂.nil)
          exact ⟨hpe, hbs', F.def_, pathRep_snoc hrep.2.2.2.1 hpath hi1n, hrep.2.2.2.2⟩
        · show parts.val.length - i4.val < parts.val.length - i1.val
          omega
      · simp only [hb', Bool.false_eq_true, ↓reduceIte, bind_ok]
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
      refine Spec'.of_ok ⟨news, hs, ?_⟩
      have : i1.val = it.e.parts.length := by omega
      rw [hkid, ← this]
      exact hnews
  · refine ⟨by simp, [], by simp, ?_⟩
    simp [kidItemsUpTo]


/-- The loop of `expand` that copies the binders after the new one. -/
theorem expand_loop1_spec (N : NeedCloneTy) (stack : alloc.vec.Vec plan.typing_reasons.Pending)
    («at» : Usize) (pd : plan.typing_reasons.Pending) (hpd : stack.val[«at».val]? = some pd)
    (bs : List Ty) (hb : List.Forall₂ TyRep pd.binders.val bs) (inner : alloc.vec.Vec ir.syntax.Ty)
    (ibs : List Ty) (hin : List.Forall₂ TyRep inner.val ibs)
    (hroom : inner.val.length + bs.length < Usize.max) :
    Spec' (plan.typing_reasons.expand_loop1 stack «at» inner 0#usize)
      (fun v => List.Forall₂ TyRep v.val (ibs ++ bs)) := by
  have hlen : pd.binders.val.length = bs.length := hb.length_eq
  have hil : inner.val.length = ibs.length := hin.length_eq
  have hatl : «at».val < stack.val.length := (List.getElem?_eq_some_iff.mp hpd).1
  have hpd' : stack.val[«at».val] = pd := (List.getElem?_eq_some_iff.mp hpd).2
  unfold plan.typing_reasons.expand_loop1
  apply loop_spec' (measure := fun (q : alloc.vec.Vec ir.syntax.Ty × Usize) => bs.length - q.2.val)
    (inv := fun q => q.2.val ≤ bs.length ∧ List.Forall₂ TyRep q.1.val (ibs ++ bs.take q.2.val))
    (post := fun v : alloc.vec.Vec ir.syntax.Ty => List.Forall₂ TyRep v.val (ibs ++ bs))
  · rintro ⟨out, k⟩ ⟨hk, ho⟩
    simp only at hk ho ⊢
    unfold plan.typing_reasons.expand_loop1.body
    rw [Lemma.Link.Meas.vindex_eq stack «at» hatl, hpd']
    simp only [bind_ok]
    by_cases hc : k < alloc.vec.Vec.len pd.binders
    · simp only [hc, ↓reduceIte]
      have hc' : k.val < pd.binders.val.length := (vec_len_lt pd.binders k).mp hc
      rw [Lemma.Link.Meas.vindex_eq pd.binders k hc']
      simp only [bind_ok]
      have hrel := forall₂_getElem hb hc' (by omega)
      obtain ⟨t1, ht1, hr1⟩ := N _ _ hrel
      rw [ht1]
      simp only [bind_ok]
      have hroom' : out.val.length < Usize.max := by
        have := ho.length_eq
        simp only [List.length_append, List.length_take] at this
        omega
      refine Spec'.bind (Spec'.push out t1 hroom') ?_
      intro out1 hout1
      sstep k2 hk2
      have hk2' : k2.val = k.val + 1 := by scalar_tac
      refine Spec'.of_ok ⟨⟨?_, ?_⟩, ?_⟩
      · show k2.val ≤ bs.length
        omega
      · show List.Forall₂ TyRep out1.val (ibs ++ bs.take k2.val)
        rw [hout1, hk2', List.take_succ_eq_append_getElem (by omega), ← List.append_assoc]
        exact List.rel_append ho (List.Forall₂.cons hr1 List.Forall₂.nil)
      · show bs.length - k2.val < bs.length - k.val
        omega
    · have hc' : ¬ k.val < pd.binders.val.length := fun h => hc ((vec_len_lt pd.binders k).mpr h)
      simp only [hc, ↓reduceIte]
      refine Spec'.of_ok ?_
      have : k.val = bs.length := by omega
      rw [this, List.take_length] at ho
      exact ho
  · exact ⟨by simp, by simpa using hin⟩

end Lemma.Link
