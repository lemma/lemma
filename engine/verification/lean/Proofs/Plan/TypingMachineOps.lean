module
public import Proofs.Plan.TypeCopy
public import Proofs.Plan.TypingMachineKids
public import Proofs.Plan.TypingMachineParts
public import Proofs.Plan.TypingMachineRoom
public import Proofs.CommonRust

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
    plan.typing.Typer.try_push_loop self parent ty 0#usize 0#usize ⦃ r =>
      r.1 = self ∧ (r.2.val = 0 ∨ ScopeIdRep self.scopes.val r.2.val (T :: bs)) ∧
        (r.2.val = 0 → TMMiss self.scopes.val parent T self.scopes.val.length) ⦄ := by
  unfold plan.typing.Typer.try_push_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) =>
      if q.1.val = 0 then self.scopes.val.length + 1 - q.2.val else 0)
    (inv := fun q => q.2.val ≤ self.scopes.val.length ∧
      (q.1.val = 0 ∨ ScopeIdRep self.scopes.val q.1.val (T :: bs)) ∧
      (q.1.val = 0 → TMMiss self.scopes.val parent T q.2.val))
  · rintro ⟨found, i⟩ ⟨hi, hf, hmiss⟩
    simp only at hi hf hmiss ⊢
    unfold plan.typing.Typer.try_push_loop.body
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

abbrev directPush := plan.typing.Typer.try_push
  (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot plan.typing.ScopeNode)

/-- `push`: the id of the scope with one more binder, in a table that has grown. -/
theorem tm_push (N : NeedSameTy) {rp : ir.program.Program} {P : Program} {D : Nat} {e0 : Expr}
    {bs0 : List Ty} (self : plan.typing.Typer) (parent : Usize) (ty : ir.syntax.Ty)
    {bs : List Ty} {T : Ty}
    (hT : TyperOk rp P D self) (hp : ScopeIdRep self.scopes.val parent.val bs) (hty : TyRep ty T)
    (hwf : Ty.WF P D T) (hfun : ∀ T', TyRep ty T' → T' = T)
    (hroom : self.scopes.val.length < Usize.max)
    (hcnt : TMScCnt P D e0 bs0 self.scopes.val) (hmem : TMSc P D e0 bs0 (T :: bs)) :
    ∃ (id : Usize) (out : plan.typing.Typer), directPush self parent ty () = ok (.Ok id,out,()) ∧
      TMGrow self.scopes.val out.scopes.val ∧ out.memo = self.memo ∧
      out.definition = self.definition ∧ ScopeIdRep out.scopes.val id.val (T :: bs) ∧
      TyperOk rp P D out ∧ TMScCnt P D e0 bs0 out.scopes.val ∧
      out.scopes.val.length ≤ self.scopes.val.length + 1 := by
  unfold directPush plan.typing.Typer.try_push
  obtain ⟨⟨self1, found⟩, hr, hq⟩ := Lemma.Proofs.spec_imp_exists (push_loop_spec N self parent ty hT.2.1 hty hp)
  rw [hr]
  simp only [Std.bind_ok]
  obtain ⟨rfl, hf, hmiss⟩ := hq
  dsimp only at hT hp hf hmiss hroom hcnt
  by_cases hz : found = 0#usize
  · have hz' : found.val = 0 := by rw [hz]; simp
    simp only [hz]
    obtain ⟨v, hv, hq⟩ := Spec'.push self1.scopes ({ parent, ty } : plan.typing.ScopeNode) hroom
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,hv,ite_true,
      uncurry,Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine ⟨_,_,rfl,?_⟩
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
  · simp only [uncurry,hz, ↓reduceIte]
    refine ⟨_,_,rfl,TMGrow.refl _, rfl, rfl, ?_, hT, hcnt, Nat.le_add_right _ _⟩
    have hz' : found.val ≠ 0 := by
      intro h
      apply hz
      scalar_tac
    rcases hf with h | h
    · exact absurd h hz'
    · exact h

/-! ## The memo -/

/-- `recorded`: a hit is the least type or no type of the expression in the scope. -/
theorem tm_recorded {rp : ir.program.Program} {P : Program} {D : Nat}
    (self : plan.typing.Typer) (expr scope : Usize) (hT : TyperOk rp P D self) :
    ∃ o, plan.typing.Typer.recorded self expr scope = ok o ∧ (∀ r, o = some r →
      ∀ e bs, ExprRep rp.exprs.nodes.val expr.val e → ScopeIdRep self.scopes.val scope.val bs →
        TMRes P ⟨D, bs⟩ e r) ∧
      (o = none → ∀ row, memoAt self.memo expr.val = some row → ∀ en ∈ row.val,
        en.1.val ≠ scope.val) := by
  obtain ⟨o, lookup, key⟩ := spec_imp_exists
    (TableSpec.get_spec self.memo.index (expr,0#usize,0#usize) hT.2.2.1.valid)
  change o.map (·.val) = keyGet self.memo.index expr.val 0 0 at key
  unfold plan.typing.Typer.recorded
  rw [lookup]
  rcases o with _ | slot
  · have miss : keyGet self.memo.index expr.val 0 0 = none := key.symm
    exact ⟨none,by simp only [Std.bind_ok],by simp,by simp [memoAt,miss]⟩
  have hit : keyGet self.memo.index expr.val 0 0 = some slot.val := key.symm
  have hxr := hT.2.2.1.bounded _ _ hit
  obtain ⟨row, physical⟩ : ∃ row, self.memo.rows.val[slot.val]? = some row :=
    ⟨self.memo.rows.val[slot.val],List.getElem?_eq_getElem hxr⟩
  have hrow : memoAt self.memo expr.val = some row := by simp only [memoAt,hit]; exact physical
  have hrowv : self.memo.rows.val[slot.val] = row := by
    rw [List.getElem?_eq_getElem hxr] at physical
    exact Option.some.inj physical
  apply Lemma.Proofs.spec_imp_exists
  simp only [Std.bind_ok]
  unfold plan.typing.Typer.recorded_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option (Option ir.syntax.Ty) × Usize) =>
      if q.1.isNone then row.val.length + 1 - q.2.val else 0)
    (inv := fun q => q.2.val ≤ row.val.length ∧ (∀ r, q.1 = some r →
      ∀ e bs, ExprRep rp.exprs.nodes.val expr.val e → ScopeIdRep self.scopes.val scope.val bs →
        TMRes P ⟨D, bs⟩ e r) ∧
      (q.1 = none → ∀ k en, k < q.2.val → row.val[k]? = some en → en.1.val ≠ scope.val))
  · rintro ⟨found, i⟩ ⟨hi, hf, hmiss⟩
    simp only at hi hf hmiss ⊢
    unfold plan.typing.Typer.recorded_loop.body
    simp only [core.option.Option.is_none]
    by_cases hn : found.isNone = true
    · simp only [hn, ↓reduceIte]
      have hn' : found = none := by simpa using hn
      have hxl : slot.val < self.memo.rows.length := hxr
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
        obtain ⟨-, -, hres⟩ := hT.2.2.2 expr.val v hrow p o hent
        have hip : i.val + 1 ≤ Usize.max := by
          have := v.property
          omega
        by_cases hps : p = scope
        · simp only [hps, ↓reduceIte]
          subst hps
          step as ⟨entry,sameEntry⟩
          rw [← hpo] at sameEntry
          subst entry
          step as ⟨i3, hi3⟩
          refine ⟨by omega, ?_, fun h => by simp at h, by simp; omega⟩
          intro r hr
          have hr' : o = r := by simpa using hr
          subst hr'
          intro e bs he hbs
          exact hres e he bs hbs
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

open plan.occurrences.Direct.Insts in
abbrev directRecall := plan.typing.Typer.try_recall
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

open plan.occurrences.Direct.Insts in
abbrev directRemember := plan.typing.Typer.try_remember Lemma_irPlanTypingInferenceBuffer
  (Lemma_irPlanTypingSlot (Usize × Option ir.syntax.Ty))
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

abbrev directDeliver := plan.typing.try_deliver
  (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot ir.syntax.Ty)

/-- `recall`: a hit is the least type or no type of the expression in the scope. -/
theorem tm_recall {rp : ir.program.Program} {P : Program} {D : Nat}
    (self : plan.typing.Typer) (expr scope : Usize) (hT : TyperOk rp P D self) :
    ∃ o, directRecall self expr scope () = ok (.Ok o,()) ∧ (∀ r, o = some r →
      ∀ e bs, ExprRep rp.exprs.nodes.val expr.val e → ScopeIdRep self.scopes.val scope.val bs →
        TMRes P ⟨D, bs⟩ e r) ∧
      (o = none → ∀ row, memoAt self.memo expr.val = some row → ∀ en ∈ row.val,
        en.1.val ≠ scope.val) := by
  obtain ⟨value,run,hit,miss⟩ := tm_recorded self expr scope hT
  refine ⟨value,?_,hit,miss⟩
  cases value with
  | none => simp [directRecall,plan.typing.Typer.try_recall,run]
  | some t =>
    simp [directRecall,plan.typing.Typer.try_recall,run,
      CopyTrace.cached_direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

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

/-- The entries of a row of the memo are of distinct scopes. -/
def TMMemoDist (self : plan.typing.Typer) : Prop :=
  ∀ (x : Nat) (row : alloc.vec.Vec (Usize × Option ir.syntax.Ty)), memoAt self.memo x = some row →
    (row.val.map fun en => en.1.val).Nodup

/-- `remember`: the memo has one more entry, which is right. -/
theorem tm_remember {rp : ir.program.Program} {P : Program} {D : Nat}
    (self : plan.typing.Typer) (expr scope : Usize) (result : Option ir.syntax.Ty) {e : Expr}
    {bs : List Ty} (hT : TyperOk rp P D self) (he : ExprRep rp.exprs.nodes.val expr.val e)
    (hs : ScopeIdRep self.scopes.val scope.val bs) (hr : TMRes P ⟨D, bs⟩ e result)
    (hroom : ∀ row, memoAt self.memo expr.val = some row → row.val.length < Usize.max)
    (hdist : TMMemoDist self)
    (hfresh : ∀ row, memoAt self.memo expr.val = some row → ∀ en ∈ row.val,
      en.1.val ≠ scope.val) :
    ∃ self2, directRemember self expr scope result () = ok (.Ok (),self2,()) ∧
      self2.scopes = self.scopes ∧ self2.definition = self.definition ∧ TyperOk rp P D self2 ∧
      TMMemoDist self2 ∧ ∀ y, y ≠ expr.val → memoAt self2.memo y = memoAt self.memo y := by
  have hx : expr.val < rp.exprs.nodes.val.length := he.lt
  have hkT : ∀ t, result = some t → ∃ T, TyRep t T := by
    intro t eq
    subst result
    obtain ⟨T,rep,_⟩ := hr
    exact ⟨T,rep⟩
  obtain ⟨m,v,v1,run,wf,atX,hq,prev,other⟩ :=
    memo_record self.memo expr (scope,result) hT.2.2.1 rp.exprs.nodes.property hx hroom
  refine ⟨{self with memo := m},?_,rfl,rfl,⟨hT.1,hT.2.1,wf,?_⟩,?_,other⟩
  · simp [directRemember,plan.typing.Typer.try_remember,CopyTrace.cached_direct,
      uncurry,core.result.Result.Insts.CoreOpsTry.branch,run]
  · intro x row' hrow' s' r' hr'
    change memoAt m x = some row' at hrow'
    by_cases hxe : x = expr.val
    · subst hxe
      rw [atX] at hrow'
      cases hrow'
      rw [hq] at hr'
      rcases List.mem_append.mp hr' with hold | hnew
      · rcases prev with hrow | empty
        · exact hT.2.2.2 expr.val v hrow s' r' hold
        · simp [empty] at hold
      · simp only [List.mem_singleton, Prod.mk.injEq] at hnew
        obtain ⟨rfl, rfl⟩ := hnew
        refine ⟨TMScopeIdRep_bound hs, hkT, ?_⟩
        intro e' he' bs' hbs'
        have h1 := TMFun.exprFun he e' he'
        subst h1
        have h2 := TMScopeIdRep_fun hs hbs'
        subst h2
        exact hr
    · rw [other x hxe] at hrow'
      exact hT.2.2.2 x row' hrow' s' r' hr'
  · intro x row' hrow'
    change memoAt m x = some row' at hrow'
    by_cases hxe : x = expr.val
    · subst hxe
      rw [atX] at hrow'
      cases hrow'
      rcases prev with hrow | empty
      case inr => simp [hq,empty]
      rw [hq, List.map_append, List.nodup_append]
      refine ⟨hdist expr.val v hrow, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      simp only [List.mem_map] at ha
      obtain ⟨en, hen, rfl⟩ := ha
      exact hfresh v hrow en hen hab
    · rw [other x hxe] at hrow'
      exact hdist x row' hrow'

end Lemma.Link
