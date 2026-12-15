module
public import Proofs.Plan.TypingMachineKids
public import Proofs.Plan.TypingMachineParts
public import Proofs.Plan.TypingMachineRoom

/-! The functions of the tables of the typer: `push` (a scope), `recall` and `remember` (the memo). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-! ## The scope table -/

theorem TMMemoOk.grow {rp : ir.program.Program} {P : Program} {D : Nat} {self self' : plan.typing.Typer}
    (h : TMMemoOk rp P D self) (hok : TMScopesOk P D self.scopes.val)
    (hm : self'.memo = self.memo) (hg : TMGrow self.scopes.val self'.scopes.val) :
    TMMemoOk rp P D self' := by
  obtain ⟨extra, hex⟩ := hg
  obtain ⟨hl, hrows⟩ := h
  refine ⟨by rw [hm]; exact hl, ?_⟩
  intro x row hrow s r hr
  rw [hm] at hrow
  obtain ⟨hs, ht, hres⟩ := hrows x row hrow s r hr
  refine ⟨by rw [hex, List.length_append]; omega, ht, ?_⟩
  intro e he bs hbs
  rw [hex] at hbs
  exact hres e he bs (TMScopeIdRep_restrict hok extra hs hbs)

/-- No scope of the first `k` has the parent and the type. -/
def TMMiss (nodes : List plan.typing.ScopeNode) (parent : Usize) (T : Ty) (k : Nat) : Prop :=
  ∀ (j : Nat) (n : plan.typing.ScopeNode), j < k → nodes[j]? = some n →
    ¬ (n.parent = parent ∧ ∃ T', TyRep n.ty T' ∧ T' = T)

/-- The scope id that `push` finds is the one of the scope of its parent with the type, or there
is none. -/
theorem push_loop_spec (N : NeedSameTy) (self : plan.typing.Typer) (parent : Usize)
    (ty : ir.syntax.Ty) {P : Program} {D : Nat} {bs : List Ty} {T : Ty}
    (hok : TMScopesOk P D self.scopes.val) (hty : TyRep ty T)
    (hp : ScopeIdRep self.scopes.val parent.val bs) :
    plan.typing.Typer.push_loop self parent ty 0#usize 0#usize ⦃ r =>
      r.1 = self ∧ (r.2.val = 0 ∨ ScopeIdRep self.scopes.val r.2.val (T :: bs)) ∧
        (r.2.val = 0 → TMMiss self.scopes.val parent T self.scopes.val.length) ⦄ := by
  unfold plan.typing.Typer.push_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) =>
      if q.1.val = 0 then self.scopes.val.length + 1 - q.2.val else 0)
    (inv := fun q => q.2.val ≤ self.scopes.val.length ∧
      (q.1.val = 0 ∨ ScopeIdRep self.scopes.val q.1.val (T :: bs)) ∧
      (q.1.val = 0 → TMMiss self.scopes.val parent T q.2.val))
  · rintro ⟨found, i⟩ ⟨hi, hf, hmiss⟩
    simp only at hi hf hmiss ⊢
    unfold plan.typing.Typer.push_loop.body
    simp only []
    split
    · rename_i hz
      have hz' : found.val = 0 := by rw [hz]; simp
      split
      · rename_i hc
        have hc' : i.val < self.scopes.val.length := by
          simpa [alloc.vec.Vec.len, Aeneas.Std.alloc.vec.Vec.len_val] using hc
        step as ⟨sn, hsn⟩
        have hsn' : (self.scopes.val)[i.val]? = some sn := by
          rw [List.getElem?_eq_getElem hc', hsn]
        obtain ⟨hpa, ⟨T', hT'⟩, hwf⟩ := hok.at hsn'
        have hip : i.val + 1 ≤ Usize.max := by
          have := self.scopes.property
          omega
        have hm0 := hmiss hz'
        have hstep : ∀ (hn : ¬ (sn.parent = parent ∧ ∃ T'', TyRep sn.ty T'' ∧ T'' = T)),
            TMMiss self.scopes.val parent T (i.val + 1) := by
          intro hn j n hj hjn
          by_cases hji : j < i.val
          · exact hm0 j n hji hjn
          · have hji' : j = i.val := by omega
            subst hji'
            rw [hsn'] at hjn
            cases hjn
            exact hn
        have hmeas : ∀ (f1 i2 : Usize), i2.val = i.val + 1 →
            (f1.val = 0 ∨ ScopeIdRep self.scopes.val f1.val (T :: bs)) →
            (f1.val = 0 → TMMiss self.scopes.val parent T (i.val + 1)) →
            i2.val ≤ self.scopes.val.length ∧
            (f1.val = 0 ∨ ScopeIdRep self.scopes.val f1.val (T :: bs)) ∧
            (f1.val = 0 → TMMiss self.scopes.val parent T i2.val) ∧
              (if f1.val = 0 then self.scopes.val.length + 1 - i2.val else 0) <
                self.scopes.val.length + 1 - i.val := by
          intro f1 i2 hi2 hf1 hm1
          refine ⟨by omega, hf1, fun h => by rw [hi2]; exact hm1 h, ?_⟩
          split <;> omega
        by_cases hpar : sn.parent = parent
        · simp only [hpar, ↓reduceIte]
          obtain ⟨b, hb, hbi⟩ := N sn.ty ty T' T hT' hty
          rw [hb]
          simp only [Std.bind_ok]
          by_cases hbt : b = true
          · simp only [hbt, ↓reduceIte]
            step as ⟨f1, hf1⟩
            step as ⟨i2, hi2⟩
            apply hmeas f1 i2 hi2
            · right
              have hTT : T' = T := hbi.mp hbt
              subst hTT
              refine ScopeIdRep.cons (n := sn) (by omega) (by simpa [hf1] using hsn') hT' ?_
              rw [hpar]
              exact hp
            · intro h0
              omega
          · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
            step as ⟨i2, hi2⟩
            apply hmeas found i2 hi2 hf
            intro _
            apply hstep
            rintro ⟨_, T'', hT'', hTT⟩
            subst hTT
            have := TMFun.tyRep_fun hT'' hT'
            subst this
            exact hbt (hbi.mpr rfl)
        · simp only [hpar, ↓reduceIte]
          step as ⟨i2, hi2⟩
          apply hmeas found i2 hi2 hf
          intro _
          apply hstep
          rintro ⟨h, _⟩
          exact hpar h
      · rename_i hc
        have hc' : self.scopes.val.length ≤ i.val := by
          simpa [alloc.vec.Vec.len, Aeneas.Std.alloc.vec.Vec.len_val] using hc
        simp only [spec_ok, true_and]
        refine ⟨hf, fun h j n hj hjn => hmiss h j n (by omega) hjn⟩
    · rename_i hz
      have hz' : found.val ≠ 0 := by
        intro h
        apply hz
        scalar_tac
      simp only [spec_ok, true_and]
      rcases hf with h | h
      · exact absurd h hz'
      · exact ⟨Or.inr h, fun h0 => absurd h0 hz'⟩
  · exact ⟨by simp, Or.inl rfl, fun _ j n hj => by simp at hj⟩

/-- `push`: the id of the scope with one more binder, in a table that has grown. -/
theorem tm_push (N : NeedSameTy) {rp : ir.program.Program} {P : Program} {D : Nat} {e0 : Expr}
    {bs0 : List Ty} (self : plan.typing.Typer) (parent : Usize) (ty : ir.syntax.Ty)
    {bs : List Ty} {T : Ty}
    (hT : TyperOk rp P D self) (hp : ScopeIdRep self.scopes.val parent.val bs) (hty : TyRep ty T)
    (hwf : Ty.WF P D T) (hfun : ∀ T', TyRep ty T' → T' = T)
    (hroom : self.scopes.val.length < Usize.max)
    (hcnt : TMScCnt P D e0 bs0 self.scopes.val) (hmem : TMSc P D e0 bs0 (T :: bs)) :
    Spec' (plan.typing.Typer.push self parent ty) (fun r =>
      TMGrow self.scopes.val r.2.scopes.val ∧ r.2.memo = self.memo ∧
      r.2.definition = self.definition ∧ ScopeIdRep r.2.scopes.val r.1.val (T :: bs) ∧
      TyperOk rp P D r.2 ∧ TMScCnt P D e0 bs0 r.2.scopes.val ∧
      r.2.scopes.val.length ≤ self.scopes.val.length + 1) := by
  unfold plan.typing.Typer.push
  obtain ⟨⟨self1, found⟩, hr, hq⟩ := spec_ex (push_loop_spec N self parent ty hT.2.1 hty hp)
  rw [hr]
  simp only [Std.bind_ok]
  obtain ⟨rfl, hf, hmiss⟩ := hq
  dsimp only at hT hp hf hmiss hroom hcnt
  show Spec' (if found = 0#usize then do
      let v ← alloc.vec.Vec.push self1.scopes ({ parent, ty } : plan.typing.ScopeNode)
      ok (alloc.vec.Vec.len v, { self1 with scopes := v })
    else ok (found, self1)) _
  by_cases hz : found = 0#usize
  · have hz' : found.val = 0 := by rw [hz]; simp
    simp only [hz, ↓reduceIte]
    obtain ⟨v, hv, hq⟩ := Spec'.push self1.scopes ({ parent, ty } : plan.typing.ScopeNode) hroom
    rw [hv]
    simp only [Std.bind_ok]
    refine Spec'.of_ok ?_
    have hbound := TMScopeIdRep_bound hp
    have hscopes : v.val = self1.scopes.val ++ [({ parent, ty } : plan.typing.ScopeNode)] := hq
    have hgrow : TMGrow self1.scopes.val v.val := ⟨_, hscopes⟩
    have hlen : (alloc.vec.Vec.len v).val = self1.scopes.val.length + 1 := by
      rw [Aeneas.Std.alloc.vec.Vec.len_val]
      show v.val.length = _
      rw [hscopes]; simp
    have hnode : v.val[self1.scopes.val.length]? = some ({ parent, ty } : plan.typing.ScopeNode) := by
      rw [hscopes]; simp
    have hid : ScopeIdRep v.val (alloc.vec.Vec.len v).val (T :: bs) := by
      refine ScopeIdRep.cons (n := { parent, ty }) (by omega) (by simpa [hlen] using hnode) hty ?_
      rw [hscopes]
      exact TMScopeIdRep_append _ hp
    refine ⟨hgrow, rfl, rfl, hid, ?_, ?_, ?_⟩
    · refine ⟨hT.1, ?_, ?_⟩
      · intro i n hn
        rw [hscopes] at hn
        by_cases hi : i < self1.scopes.val.length
        · rw [List.getElem?_append_left hi] at hn
          exact hT.2.1.at hn
        · have hi' : i = self1.scopes.val.length := by
            have := (List.getElem?_eq_some_iff.mp hn).1
            simp at this
            omega
          subst hi'
          simp at hn
          subst hn
          refine ⟨hbound, ⟨T, hty⟩, ?_⟩
          intro T' hT'
          rw [hfun T' hT']
          exact hwf
      · exact (TMMemoOk.grow hT.2.2 hT.2.1 rfl hgrow)
    · have hmiss' := hmiss hz'
      -- the new table
      have hget : ∀ i n, v.val[i]? = some n → i < self1.scopes.val.length ∨
          (i = self1.scopes.val.length ∧ n = { parent, ty }) := by
        intro i n hn
        rw [hscopes] at hn
        by_cases hi : i < self1.scopes.val.length
        · exact Or.inl hi
        · right
          have hi' : i = self1.scopes.val.length := by
            have := (List.getElem?_eq_some_iff.mp hn).1
            simp at this
            omega
          subst hi'
          simp at hn
          exact ⟨rfl, hn.symm⟩
      have hold : ∀ i n, i < self1.scopes.val.length → v.val[i]? = some n →
          self1.scopes.val[i]? = some n := by
        intro i n hi hn
        rw [hscopes, List.getElem?_append_left hi] at hn
        exact hn
      refine ⟨?_, ?_⟩
      · intro i j n m hn hm hpar ⟨T0, h1, h2⟩
        rcases hget i n hn with hi | ⟨hi, rfl⟩ <;> rcases hget j m hm with hj | ⟨hj, rfl⟩
        · exact hcnt.dist i j n m (hold i n hi hn) (hold j m hj hm) hpar ⟨T0, h1, h2⟩
        · exfalso
          have := hmiss' i n hi (hold i n hi hn)
          apply this
          refine ⟨hpar, T0, h1, ?_⟩
          exact (hfun T0 h2)
        · exfalso
          have := hmiss' j m hj (hold j m hj hm)
          apply this
          refine ⟨hpar.symm, T0, h2, ?_⟩
          exact (hfun T0 h1)
        · omega
      · intro i n hn
        rcases hget i n hn with hi | ⟨hi, rfl⟩
        · obtain ⟨bs', hb', hs'⟩ := hcnt.mem i n (hold i n hi hn)
          exact ⟨bs', by rw [hscopes]; exact TMScopeIdRep_append _ hb', hs'⟩
        · refine ⟨T :: bs, ?_, hmem⟩
          rw [hi]
          have : self1.scopes.val.length + 1 = (alloc.vec.Vec.len v).val := hlen.symm
          rw [this]
          exact hid
    · show v.val.length ≤ _
      rw [hscopes]
      simp
  · simp only [hz, ↓reduceIte]
    refine Spec'.of_ok ⟨TMGrow.refl _, rfl, rfl, ?_, hT, hcnt, Nat.le_add_right _ _⟩
    have hz' : found.val ≠ 0 := by
      intro h
      apply hz
      scalar_tac
    rcases hf with h | h
    · exact absurd h hz'
    · exact h

/-! ## The memo -/

/-- A clone of a type of the memo stands for the same type. -/
def TMClone : Option ir.syntax.Ty → Option ir.syntax.Ty → Prop
  | none, none => True
  | some a, some b => ∀ T, TyRep a T → TyRep b T
  | _, _ => False

theorem TMRes.clone {P : Program} {Γ : Scope} {e : Expr} {r0 r1 : Option ir.syntax.Ty}
    (h : TMRes P Γ e r0) (hc : TMClone r0 r1) : TMRes P Γ e r1 := by
  cases r0 with
  | none =>
    cases r1 with
    | none => exact h
    | some _ => exact hc.elim
  | some a =>
    cases r1 with
    | none => exact hc.elim
    | some b =>
      obtain ⟨T, hT, hL⟩ := h
      exact ⟨T, hc T hT, hL⟩

/-- The entry `i` of the row of an expression is cloned by `memo_ty`. -/
theorem tm_memo_ty (N : NeedCloneTy) (self : plan.typing.Typer) (expr i : Usize)
    {row : alloc.vec.Vec (Usize × Option ir.syntax.Ty)} {s : Usize} {r0 : Option ir.syntax.Ty}
    (hrow : self.memo.val[expr.val]? = some row) (hi : row.val[i.val]? = some (s, r0))
    (hT : ∀ t, r0 = some t → ∃ T, TyRep t T) :
    ∃ o, plan.typing.Typer.memo_ty self expr i = ok o ∧ TMClone r0 o := by
  apply spec_ex
  unfold plan.typing.Typer.memo_ty
  have hx : expr.val < self.memo.val.length := (List.getElem?_eq_some_iff.mp hrow).1
  have hi' : i.val < row.val.length := (List.getElem?_eq_some_iff.mp hi).1
  have hv : self.memo.val[expr.val] = row := by
    have := List.getElem?_eq_getElem hx
    rw [hrow] at this
    exact (Option.some.inj this).symm
  have hw : row.val[i.val] = (s, r0) := by
    have := List.getElem?_eq_getElem hi'
    rw [hi] at this
    exact (Option.some.inj this).symm
  step as ⟨v, hv'⟩
  step as ⟨p, o, hpo⟩
  subst hv'
  simp only [hv, hw, Prod.mk.injEq] at hpo
  obtain ⟨-, rfl⟩ := hpo
  cases o with
  | none => simp [TMClone]
  | some t =>
    obtain ⟨T, hTt⟩ := hT t rfl
    obtain ⟨t1, ht1, hrep⟩ := N t T hTt
    simp only [ht1, Std.bind_ok, spec_ok, TMClone]
    intro T' hT'
    have := TMFun.tyRep_fun hT' hTt
    subst this
    exact hrep

/-- `recall`: a hit is the least type or no type of the expression in the scope. -/
theorem tm_recall (N : NeedCloneTy) {rp : ir.program.Program} {P : Program} {D : Nat}
    (self : plan.typing.Typer) (expr scope : Usize) (hT : TyperOk rp P D self)
    (hx : expr.val < rp.exprs.nodes.val.length) :
    ∃ o, plan.typing.Typer.recall self expr scope = ok o ∧ (∀ r, o = some r →
      ∀ e bs, ExprRep rp.exprs.nodes.val expr.val e → ScopeIdRep self.scopes.val scope.val bs →
        TMRes P ⟨D, bs⟩ e r) ∧
      (o = none → ∀ row, self.memo.val[expr.val]? = some row → ∀ en ∈ row.val,
        en.1.val ≠ scope.val) := by
  have hxr : expr.val < self.memo.val.length := by rw [hT.2.2.1]; exact hx
  obtain ⟨row, hrow⟩ : ∃ row, self.memo.val[expr.val]? = some row :=
    ⟨self.memo.val[expr.val], List.getElem?_eq_getElem hxr⟩
  have hrowv : self.memo.val[expr.val] = row := by
    have := List.getElem?_eq_getElem hxr
    rw [hrow] at this
    exact (Option.some.inj this).symm
  apply spec_ex
  unfold plan.typing.Typer.recall plan.typing.Typer.recall_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option (Option ir.syntax.Ty) × Usize) =>
      if q.1.isNone then row.val.length + 1 - q.2.val else 0)
    (inv := fun q => q.2.val ≤ row.val.length ∧ (∀ r, q.1 = some r →
      ∀ e bs, ExprRep rp.exprs.nodes.val expr.val e → ScopeIdRep self.scopes.val scope.val bs →
        TMRes P ⟨D, bs⟩ e r) ∧
      (q.1 = none → ∀ k en, k < q.2.val → row.val[k]? = some en → en.1.val ≠ scope.val))
  · rintro ⟨found, i⟩ ⟨hi, hf, hmiss⟩
    simp only at hi hf hmiss ⊢
    unfold plan.typing.Typer.recall_loop.body
    simp only [core.option.Option.is_none]
    by_cases hn : found.isNone = true
    · simp only [hn, ↓reduceIte]
      have hn' : found = none := by simpa using hn
      have hxl : expr.val < self.memo.length := hxr
      simp only [alloc.vec.Vec.index_slice_index]
      step as ⟨v, hv⟩
      have hv' : v = row := by rw [hv, hrowv]
      subst hv'
      by_cases hc : i < v.len
      · simp only [hc, ↓reduceIte]
        have hc' : i.val < v.val.length := by
          simpa [Aeneas.Std.alloc.vec.Vec.len_val] using hc
        step as ⟨p, o, hpo⟩
        have hmem : v.val[i.val]? = some (p, o) := by
          rw [List.getElem?_eq_getElem hc', ← hpo]
        have hent : (p, o) ∈ v.val := List.mem_of_getElem? hmem
        obtain ⟨hs_le, hT', hres⟩ := hT.2.2.2 expr.val v hrow p o hent
        have hip : i.val + 1 ≤ Usize.max := by
          have := v.property
          omega
        by_cases hps : p = scope
        · simp only [hps, ↓reduceIte]
          subst hps
          obtain ⟨o1, ho1, hcl⟩ := tm_memo_ty N self expr i hrow hmem hT'
          rw [ho1]
          simp only [Std.bind_ok]
          step as ⟨i3, hi3⟩
          refine ⟨by omega, ?_, fun h => by simp at h, by simp; omega⟩
          intro r hr
          have hr' : o1 = r := by simpa using hr
          subst hr'
          intro e bs he hbs
          exact (hres e he bs hbs).clone hcl
        · simp only [hps, ↓reduceIte]
          step as ⟨i3, hi3⟩
          refine ⟨by omega, hf, ?_, ?_⟩
          · intro h k en hk hken
            by_cases hki : k < i.val
            · exact hmiss h k en hki hken
            · have hk' : k = i.val := by omega
              subst hk'
              rw [hmem] at hken
              cases hken
              intro heq
              exact hps (UScalar.eq_of_val_eq heq)
          · simp only [hn, ↓reduceIte]
            omega
      · simp only [hc, ↓reduceIte, spec_ok]
        refine ⟨hf, ?_⟩
        intro h row' hrow' en hen
        have hrr : row' = v := by rw [hrow] at hrow'; exact (Option.some.inj hrow').symm
        subst hrr
        obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hen
        have hc2 : ¬ i.val < row'.val.length := by
          intro h1
          apply hc
          show i.val < (alloc.vec.Vec.len row').val
          rw [Aeneas.Std.alloc.vec.Vec.len_val]
          exact h1
        exact hmiss h k en (by omega) (by rw [List.getElem?_eq_getElem hk, hke])
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨hf, ?_⟩
      intro h
      rw [h] at hn
      simp at hn
  · exact ⟨by simp, by simp, fun _ k en hk => by simp at hk⟩

theorem TMScopeIdRep_fun {nodes : List plan.typing.ScopeNode} {id : Nat} {bs bs' : List Ty}
    (h : ScopeIdRep nodes id bs) (h' : ScopeIdRep nodes id bs') : bs = bs' := by
  induction h generalizing bs' with
  | nil => cases h'; rfl; omega
  | cons hid hn ht hr ih =>
    cases h' with
    | nil => omega
    | cons hid' hn' ht' hr' =>
      rw [hn] at hn'
      cases Option.some.inj hn'
      rw [TMFun.tyRep_fun ht ht', ih hr']

theorem ExprRep.node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> exact ⟨_, by assumption⟩

theorem ExprRep.lt {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : i < nodes.length := by
  obtain ⟨n, hn⟩ := h.node
  exact (List.getElem?_eq_some_iff.mp hn).1

/-- The entries of a row of the memo are of distinct scopes. -/
def TMMemoDist (self : plan.typing.Typer) : Prop :=
  ∀ (x : Nat) (row : alloc.vec.Vec (Usize × Option ir.syntax.Ty)), self.memo.val[x]? = some row →
    (row.val.map fun en => en.1.val).Nodup

/-- `remember`: the memo has one more entry, which is right. -/
theorem tm_remember (N : NeedCloneTy) {rp : ir.program.Program} {P : Program} {D : Nat}
    (self : plan.typing.Typer) (expr scope : Usize) (result : Option ir.syntax.Ty) {e : Expr}
    {bs : List Ty} (hT : TyperOk rp P D self) (he : ExprRep rp.exprs.nodes.val expr.val e)
    (hs : ScopeIdRep self.scopes.val scope.val bs) (hr : TMRes P ⟨D, bs⟩ e result)
    (hroom : ∀ row, self.memo.val[expr.val]? = some row → row.val.length < Usize.max)
    (hdist : TMMemoDist self)
    (hfresh : ∀ row, self.memo.val[expr.val]? = some row → ∀ en ∈ row.val,
      en.1.val ≠ scope.val) :
    Spec' (plan.typing.Typer.remember self expr scope result) (fun self2 =>
      self2.scopes = self.scopes ∧ self2.definition = self.definition ∧ TyperOk rp P D self2 ∧
      TMMemoDist self2 ∧ ∀ y, y ≠ expr.val → self2.memo.val[y]? = self.memo.val[y]?) := by
  have hx : expr.val < rp.exprs.nodes.val.length := he.lt
  have hxr : expr.val < self.memo.val.length := by rw [hT.2.2.1]; exact hx
  have hxl : expr.val < self.memo.length := hxr
  obtain ⟨row, hrow⟩ : ∃ row, self.memo.val[expr.val]? = some row :=
    ⟨self.memo.val[expr.val], List.getElem?_eq_getElem hxr⟩
  have hrowv : self.memo.val[expr.val] = row := by
    have := List.getElem?_eq_getElem hxr
    rw [hrow] at this
    exact (Option.some.inj this).symm
  suffices tail : ∀ kept : Option ir.syntax.Ty, TMClone result kept →
      (∀ t, kept = some t → ∃ T, TyRep t T) →
      Spec' (do
        let (v, back) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Usize × Option ir.syntax.Ty))) self.memo expr
        let v1 ← alloc.vec.Vec.push v (scope, kept)
        ok ({ self with memo := back v1 } : plan.typing.Typer))
      (fun self2 =>
        self2.scopes = self.scopes ∧ self2.definition = self.definition ∧ TyperOk rp P D self2 ∧
        TMMemoDist self2 ∧ ∀ y, y ≠ expr.val → self2.memo.val[y]? = self.memo.val[y]?) by
    unfold plan.typing.Typer.remember
    cases result with
    | none =>
      simp only [Std.bind_ok]
      exact tail none trivial (by simp)
    | some t =>
      obtain ⟨T, hTt, _⟩ := hr
      obtain ⟨t1, ht1, hrep⟩ := N t T hTt
      simp only [ht1, Std.bind_ok]
      refine tail (some t1) ?_ ?_
      · intro T' hT'
        have := TMFun.tyRep_fun hT' hTt
        subst this
        exact hrep
      · intro t' ht'
        cases ht'
        exact ⟨T, hrep⟩
  intro kept hcl hkT
  simp only [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨v, back⟩, hvb, hv, hback⟩ := spec_ex
    (alloc.vec.Vec.index_mut_usize_spec self.memo expr hxl)
  rw [hvb]
  simp only [Std.bind_ok]
  have hv' : v = row := by rw [hv, hrowv]
  subst hv'
  show Spec' (do
      let v1 ← alloc.vec.Vec.push v (scope, kept)
      ok ({ self with memo := back v1 } : plan.typing.Typer)) _
  obtain ⟨v1, hv1, hq⟩ := Spec'.push v (scope, kept) (hroom v hrow)
  rw [hv1]
  simp only [Std.bind_ok]
  have hmemo : (back v1).val = self.memo.val.set expr.val v1 := by
    rw [hback, Aeneas.Std.alloc.vec.Vec.set_val_eq]
  refine Spec'.of_ok ⟨rfl, rfl, ⟨hT.1, hT.2.1, ?_, ?_⟩, ?_, ?_⟩
  · show (back v1).val.length = _
    rw [hmemo, List.length_set]
    exact hT.2.2.1
  · intro x row' hrow' s' r' hr'
    have hrow'' : (self.memo.val.set expr.val v1)[x]? = some row' := by
      rw [← hmemo]; exact hrow'
    by_cases hxe : x = expr.val
    · subst hxe
      rw [List.getElem?_set_self hxr] at hrow''
      have hrv : v1 = row' := Option.some.inj hrow''
      subst hrv
      rw [hq] at hr'
      rcases List.mem_append.mp hr' with hold | hnew
      · exact hT.2.2.2 expr.val v hrow s' r' hold
      · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
        obtain ⟨rfl, rfl⟩ := hnew
        refine ⟨TMScopeIdRep_bound hs, hkT, ?_⟩
        intro e' he' bs' hbs'
        have h1 := TMFun.exprFun he e' he'
        subst h1
        have h2 := TMScopeIdRep_fun hs hbs'
        subst h2
        exact hr.clone hcl
    · rw [List.getElem?_set_ne (Ne.symm hxe)] at hrow''
      exact hT.2.2.2 x row' hrow'' s' r' hr'
  · intro x row' hrow'
    have hrow'' : (self.memo.val.set expr.val v1)[x]? = some row' := by
      rw [← hmemo]; exact hrow'
    by_cases hxe : x = expr.val
    · subst hxe
      rw [List.getElem?_set_self hxr] at hrow''
      have hrv : v1 = row' := Option.some.inj hrow''
      subst hrv
      rw [hq, List.map_append, List.nodup_append]
      refine ⟨hdist expr.val v hrow, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      simp only [List.mem_map] at ha
      obtain ⟨en, hen, rfl⟩ := ha
      exact hfresh v hrow en hen hab
    · rw [List.getElem?_set_ne (Ne.symm hxe)] at hrow''
      exact hdist x row' hrow''
  · intro y hy
    show (back v1).val[y]? = _
    rw [hmemo, List.getElem?_set_ne (Ne.symm hy)]

end Lemma.Link
