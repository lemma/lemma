module
public import Proofs.Room.Q32Shape

/-! `plan::room` (`query_room`), the lists of each definition: the definitions it applies
(`applied_of`, `Room.appsOf`) and the definitions of the rows of its row members (`row_members`,
`Room.rowMembers`), and the loop of `query_room` that gathers them (`RhoLists`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The definition an occurrence applies. -/
def appOf (x : Expr × Nat × Bool × Ann) : Option Nat :=
  match x.1 with
  | .apply f _ _ => some f
  | _ => none

/-- `applied_of`: the definitions that the occurrences apply, in order. -/
theorem applied_of_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (occs : Slice plan.occurrences.Occurrence) (ls : List (Expr × Nat × Bool × Ann))
    (h : List.Forall₂ (OccurrenceRep rp ra) occs.val ls) :
    plan.room.applied_of rp occs ⦃ out => ids out = ls.filterMap appOf ⦄ := by
  have hl := h.length_eq
  unfold plan.room.applied_of plan.room.applied_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => occs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occs.val.length ∧ q.1.val.length ≤ q.2.val ∧
      ids q.1 = (ls.take q.2.val).filterMap appOf)
  · rintro ⟨out, i⟩ ⟨hi, hol, hout⟩
    dsimp only at hi hol hout ⊢
    unfold plan.room.applied_of_loop.body
    by_cases hil : i < Slice.len occs
    · have hil' : i.val < occs.val.length := by scalar_tac
      simp only [hil, ↓reduceIte]
      have hx : ls[i.val]? = some ls[i.val] := List.getElem?_eq_getElem (by omega)
      obtain ⟨o, ho, hro⟩ := forall₂_getElem?' h hx
      rw [slice_at i ho]
      simp only [bind_ok, alloc.vec.Vec.index_slice_index]
      obtain ⟨node, hnode⟩ := exprRep_node hro.1
      rw [vec_idx o.expr hnode]
      simp only [bind_ok]
      have hcap : out.val.length < Usize.max := by have := occs.property; scalar_tac
      have htake : (ls.take (i.val + 1)).filterMap appOf =
          (ls.take i.val).filterMap appOf ++ (appOf ls[i.val]).toList := by
        rw [List.take_add_one, hx, List.filterMap_append]
        cases hh : appOf ls[i.val] <;> simp [hh]
      rcases node_apply_cases hro.1 hnode with ⟨g, nm, args, rfl, nl, ars, hxe⟩ | ⟨hne, hne'⟩
      · simp only
        step with alloc.vec.Vec.push_spec out g hcap as ⟨out1, hout1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by rw [hout1]; simp; omega, ?_, by omega⟩
        rw [hi1, htake, ← hout]
        simp [ids, hout1, appOf, hxe]
      · have hnone : appOf ls[i.val] = none := by
          unfold appOf
          split
          · rename_i f nl ars hf; exact absurd hf (hne' f nl ars)
          · rfl
        have hrest : (do
            let i2 ← i + 1#usize
            ok (cont (out, i2) : ControlFlow (alloc.vec.Vec Usize × Usize) (alloc.vec.Vec Usize)))
            ⦃ r => match r with
              | .cont q => (q.2.val ≤ occs.val.length ∧ q.1.val.length ≤ q.2.val ∧
                  ids q.1 = (ls.take q.2.val).filterMap appOf) ∧
                  occs.val.length - q.2.val < occs.val.length - i.val
              | .done _ => False ⦄ := by
          step as ⟨i1, hi1⟩
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hi1, htake, hnone, ← hout]
          simp
        cases node <;>
          first
          | exact absurd rfl (hne _ _ _)
          | (simp only [bind_ok]
             exact spec_mono hrest (fun r hr => by cases r <;> first | exact hr | exact hr.elim))
    · have hil' : ¬ i.val < occs.val.length := fun h' => hil (by scalar_tac)
      simp only [hil, ↓reduceIte, spec_ok]
      have : i.val = ls.length := by omega
      rw [hout, this, List.take_length]
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], by simp [ids, alloc.vec.Vec.new]⟩

/-- `is_given`. -/
theorem is_given_spec {nodes : List ir.program.Node} {id : Nat} {e : Expr} (he : ExprRep nodes id e)
    {n : ir.program.Node} (hn : nodes[id]? = some n) :
    plan.room.is_given n ⦃ b => (b = true ↔ e.IsGiven) ⦄ := by
  cases he <;> (rename_i h; rw [h] at hn; cases hn) <;> simp [plan.room.is_given, Expr.IsGiven]

/-- A member makes the roots of the rows of `dd`: a given list of rows or of instances of `dd`. -/
def RowOf (m : MemberDecl) (dd : Nat) : Prop :=
  m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))

/-- How many times `g` is in a list. -/
def cntIn (l : List Nat) (g : Nat) : Nat := (l.filter (· = g)).length

open Classical in
/-- `push_row_member`: one more entry for the definition of the rows of the member, if any. -/
theorem push_row_member_spec (rp : ir.program.Program) (p i : Usize) (rd : ir.program.Definition)
    (D : Definition) (hrd : rp.definitions.val[p.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (m : MemberDecl) (hm : D.members[i.val]? = some m)
    (out : alloc.vec.Vec Usize) (hcap : out.val.length < Usize.max) :
    plan.room.push_row_member rp p i out ⦃ out' =>
      out'.val.length ≤ out.val.length + 1 ∧
      ∀ dd, cntIn (ids out') dd = cntIn (ids out) dd + if RowOf m dd then 1 else 0 ⦄ := by
  obtain ⟨rm, hrm, hmr⟩ := PremMember_of_rep hdr hm
  obtain ⟨-, hty, -, hex⟩ := hmr
  unfold plan.room.push_row_member
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx p hrd]
  simp only [bind_ok]
  rw [vec_idx i hrm]
  simp only [bind_ok]
  obtain ⟨node, hnode⟩ := exprRep_node hex
  rw [vec_idx rm.expr hnode]
  simp only [bind_ok]
  have hsame : ∀ dd, ¬ RowOf m dd → cntIn (ids out) dd = cntIn (ids out) dd + if RowOf m dd then 1 else 0 :=
    fun dd h => by simp [h]
  apply spec_bind (is_given_spec hex hnode)
  intro b hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨by omega, fun dd => hsame dd fun h => ?_⟩
    exact absurd (hb.mpr h.1) (by simp)
  · have hg : m.expr.IsGiven := hb.mp rfl
    simp only [↓reduceIte]
    have hpush : ∀ g : Usize, (∀ dd, RowOf m dd ↔ dd = g.val) →
        alloc.vec.Vec.push out g ⦃ out' => out'.val.length ≤ out.val.length + 1 ∧
          ∀ dd, cntIn (ids out') dd = cntIn (ids out) dd + if RowOf m dd then 1 else 0 ⦄ := by
      intro g hrow
      step with alloc.vec.Vec.push_spec out g hcap as ⟨o1, ho1⟩
      refine ⟨by rw [ho1]; simp, fun dd => ?_⟩
      unfold ids
      rw [ho1]
      by_cases hd : dd = g.val
      · have : RowOf m dd := (hrow dd).mpr hd
        subst hd
        simp [cntIn, List.filter_append, this]
      · have : ¬ RowOf m dd := fun h => hd ((hrow dd).mp h)
        have hd' : ¬ g.val = dd := fun h => hd h.symm
        simp [cntIn, List.filter_append, this, hd']
    have hnone : (∀ dd, ¬ RowOf m dd) → (ok out : Result (alloc.vec.Vec Usize)) ⦃ out' =>
        out'.val.length ≤ out.val.length + 1 ∧
          ∀ dd, cntIn (ids out') dd = cntIn (ids out) dd + if RowOf m dd then 1 else 0 ⦄ :=
      fun h => (spec_ok _).mpr ⟨by omega, fun dd => hsame dd (h dd)⟩
    cases hrt : rm.ty with
    | Elem e =>
      rw [hrt] at hty
      cases hmt : m.ty <;> rw [hmt] at hty <;> simp only [TyRep] at hty
      exact hnone fun dd h => by rcases h.2 with h | h <;> rw [hmt] at h <;> cases h
    | Keyed v ps =>
      rw [hrt] at hty
      cases hmt : m.ty <;> rw [hmt] at hty <;> simp only [TyRep] at hty
      exact hnone fun dd h => by rcases h.2 with h | h <;> rw [hmt] at h <;> cases h
    | List e =>
      rw [hrt] at hty
      cases hmt : m.ty <;> rw [hmt] at hty <;> simp only [TyRep] at hty
      rename_i f
      cases e <;> cases f <;> simp only [ElemRep] at hty <;>
        try exact hnone fun dd h => by rcases h.2 with h | h <;> rw [hmt] at h <;> cases h
      · -- instances
        rename_i v s
        simp only
        by_cases hv : alloc.vec.Vec.len v = 1#usize
        · simp only [hv, ↓reduceIte]
          have hvl : v.val.length = 1 := by
            have := alloc.vec.Vec.len_val v; rw [hv] at this; simpa using this.symm
          obtain ⟨g, hgv⟩ : ∃ g, v.val = [g] := List.length_eq_one_iff.mp hvl
          rw [vec_idx 0#usize (x := g) (by simp [hgv])]
          simp only [bind_ok]
          apply hpush g
          intro dd
          have hs : s = {g.val} := by rw [hty.2.2]; simp [ids, hgv]
          unfold RowOf
          rw [hmt, hs]
          simp only [hg, true_and, Ty.list.injEq, Elem.inst.injEq, reduceCtorEq, or_false]
          constructor
          · intro h; exact (Finset.singleton_injective h).symm
          · intro h; rw [h]
        · simp only [hv, ↓reduceIte]
          apply hnone
          intro dd h
          rcases h.2 with h | h <;> rw [hmt] at h
          · simp only [Ty.list.injEq, Elem.inst.injEq] at h
            have hc := setRep_card v s hty
            rw [h, Finset.card_singleton] at hc
            exact hv (by scalar_tac)
          · cases h
      · -- rows
        rename_i g dd0
        simp only
        apply hpush g
        intro dd
        unfold RowOf
        rw [hmt]
        simp only [hg, true_and, Ty.list.injEq, Elem.row.injEq, reduceCtorEq, false_or]
        rw [hty.1]
        exact ⟨fun h => h.symm, fun h => h.symm⟩

open Classical in
/-- `row_members`: the rows of the row members of `p`, each definition as often as
`Room.rowMembers` counts it. -/
theorem row_members_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    (p : Usize) (D : Definition) (hD : P.definitions[p.val]? = some D) :
    plan.room.row_members rp p ⦃ out =>
      out.val.length ≤ D.members.length ∧ ∀ dd, cntIn (ids out) dd = Room.rowMembers P p.val dd ⦄ := by
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hrep.1 hD
  have hml : rd.members.val.length = D.members.length := hdr.1.length_eq
  have hrm : Room.rowMembers P p.val = fun dd => (D.members.filter fun m =>
      decide (m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).length := by
    funext dd; unfold Room.rowMembers; rw [hD]
  simp only [hrm]
  unfold plan.room.row_members plan.room.row_members_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => D.members.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.members.length ∧ q.1.val.length ≤ q.2.val ∧
      ∀ dd, cntIn (ids q.1) dd = ((D.members.take q.2.val).filter fun m =>
        decide (m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).length)
  · rintro ⟨out, i⟩ ⟨hi, hol, hout⟩
    dsimp only at hi hol hout ⊢
    unfold plan.room.row_members_loop.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx p hrd]
    simp only [bind_ok]
    by_cases hil : i < alloc.vec.Vec.len rd.members
    · have hil' : i.val < D.members.length := by
        have := alloc.vec.Vec.len_val rd.members; scalar_tac
      simp only [hil, ↓reduceIte]
      have hm : D.members[i.val]? = some D.members[i.val] := List.getElem?_eq_getElem hil'
      have hcap : out.val.length < Usize.max := by have := rd.members.property; scalar_tac
      step with push_row_member_spec rp p i rd D hrd hdr D.members[i.val] hm out hcap as
        ⟨out1, hl1, hc1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, fun dd => ?_, by omega⟩
      have htk : D.members.take (i.val + 1) = D.members.take i.val ++ [D.members[i.val]] :=
        List.take_succ_eq_append_getElem hil'
      rw [hc1 dd, hout dd, hi1, htk, List.filter_append, List.length_append]
      unfold RowOf
      split_ifs with h <;> simp [h]
    · have hil' : ¬ i.val < D.members.length := by
        have := alloc.vec.Vec.len_val rd.members; scalar_tac
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = D.members.length := by omega
      refine ⟨by omega, fun dd => ?_⟩
      rw [hout dd, hie, List.take_length]
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], fun dd => ?_⟩
    simp [cntIn, ids, alloc.vec.Vec.new]

end Lemma.Link.RoomQ
