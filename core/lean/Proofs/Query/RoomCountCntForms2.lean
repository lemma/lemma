module
public import Proofs.Query.RoomCountCntForms
public import Proofs.QuerySimStepStrict2

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 5: **the count of a form from the counts it
reads**, the forms that pass on instances.

- `cntOK_pick`: `first`, `last`, `find` and `lookup` are instances of elements of their list
  (`⟨1 + ei, 0, 0, 0, 0⟩`);
- `cntOK_name`: a name is its member in the instance of its frame;
- `cntOK_project`: a projection is its member in each instance its operand may be;
- `cntOK_binder`: a binder of a legit frame (`LegitBind`) is an instance of an element of the list
  of its operator, in the frame outside it (`⟨1 + ei, 0, 0, 0, 0⟩`);
- `cntOK_choose`: a `choose` is one of its branches (`Cnt.add` over them). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-- A place whose instances and elements are those of `ρ`, but for supplied ready values that are no
instance, is bounded by the count of `ρ`. -/
theorem cntB_of1 {π ρ : Place} {k : Cnt} (h : CntB w ρ k)
    (hi : ∀ j, MayOut w π (.val (.inst j)) → MayOut w ρ (.val (.inst j)))
    (he : ∀ t, ElemFrom w π t → ElemFrom w ρ t ∨ SupScalar t) : CntB w π k := by
  refine ⟨h.v.mono (fun j hj => hi j hj) le_rfl, h.ei.mono (fun j hj => ?_) le_rfl,
    h.el.mono (fun σ hσ => ?_) le_rfl, fun t ht => ?_⟩
  · obtain ⟨t, ht, hf⟩ := hj
    rcases he t ht with h1 | h1
    · exact ⟨t, h1, hf⟩
    · exact absurd hf (supScalar_tInst h1 j)
  · rcases he _ hσ with h1 | ⟨x, h1, -⟩
    · exact h1
    · cases h1
  · rcases he t ht with h1 | h1
    · exact h.ee t h1
    · exact AtMost.none (fun j hj => supScalar_tInst h1 j hj) _

/-- A place with no instance whose elements are supplied ready values that are no instance is bounded
by every count. -/
theorem cntB_supOnly {π : Place} (hi : ∀ j, ¬ MayOut w π (.val (.inst j)))
    (he : ∀ t, ElemFrom w π t → SupScalar t) (k : Cnt) : CntB w π k := by
  refine ⟨AtMost.none (fun j hj => hi j hj) _, AtMost.none (fun j hj => ?_) _,
    AtMost.none (fun σ hσ => ?_) _, fun t ht => AtMost.none (fun j hj => supScalar_tInst (he t ht) j hj) _⟩
  · obtain ⟨t, ht, hf⟩ := hj
    exact supScalar_tInst (he t ht) j hf
  · obtain ⟨x, h1, -⟩ := he _ hσ
    cases h1

/-! ## `first`, `last`, `find`, `lookup` -/

theorem finds_force {M : Memo} {op cond : Expr} {Φ : Frame} {k : Nat} {ts : List Thunk}
    {rs : List Place} {o : Outcome} (h : Finds w.ctx M op Φ cond k ts rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') {v : Value} (ho : o = .val v) :
    ∃ t ∈ ts, ForceOut w t (.val v) := by
  induction h with
  | nil => exact absurd ho (raise_not_val _ _ _ v)
  | isTrue _ hf =>
    subst ho
    exact ⟨_, List.mem_cons_self,
      (forceOutC_of_forces hf (fun x hx => List.mem_cons_of_mem _ hx) hr).1⟩
  | isFalse _ _ ih =>
    obtain ⟨t, ht, hf⟩ := ih (fun r hr' o' hM => hr r (List.mem_cons_of_mem _ hr') o' hM) ho
    exact ⟨t, List.mem_cons_of_mem _ ht, hf⟩
  | other _ hn => exact absurd ho (hn v)

/-- An instance that `first`, `last`, `find` or `lookup` may be is one an element of its list
forces to. -/
theorem pick_inst {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l) {j : Instance}
    (h : MayOut w ⟨Φ, x⟩ (.val (.inst j))) : j ∈ ElemInst w ⟨Φ, l⟩ := by
  rcases inst_step h with ⟨M, rs, hA, hr⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
      ⟨Φ', x', l', t, h', hx', ht, hf⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs =>
      cases hs with
      | first hl hv hF =>
        simp only [Expr.picksFrom?, Option.some.injEq] at hx
        subst hx
        exact ⟨_, ElemFrom.list (hr _ List.mem_cons_self _ hl) hv List.mem_cons_self,
          (forceOutC_of_forces hF (fun y hy => List.mem_cons_of_mem _ hy) hr).1⟩
      | firstNone _ hn => exact absurd rfl (hn _)
      | last hl hv hlt hF =>
        simp only [Expr.picksFrom?, Option.some.injEq] at hx
        subst hx
        exact ⟨_, ElemFrom.list (hr _ List.mem_cons_self _ hl) hv (List.mem_of_getLast? hlt),
          (forceOutC_of_forces hF (fun y hy => List.mem_cons_of_mem _ hy) hr).1⟩
      | lastNone _ hn => exact absurd rfl (hn _)
      | find hl hv hF =>
        simp only [Expr.picksFrom?, Option.some.injEq] at hx
        subst hx
        obtain ⟨t, ht, hf⟩ := finds_force hF
          (fun r hr' o' hM => hr r (List.mem_cons_of_mem _ hr') o' hM) rfl
        exact ⟨t, ElemFrom.list (hr _ List.mem_cons_self _ hl) hv ht, hf⟩
      | findNone _ hn => exact absurd rfl (hn _)
      | lookup hg ho =>
        simp only [Expr.picksFrom?, Option.some.injEq] at hx
        subst hx
        obtain ⟨vs, hvs, hf⟩ := strict_val_of ho
        obtain ⟨rows, ks, r, key, rfl, hr', hmem, -⟩ := Lemma.Ir.QuerySimStepStrict.lookupOut_inv hf
        cases hr'
        cases hg with
        | cons hM hg' =>
          rename_i o os
          cases o with
          | violation => simp [List.mapM_cons, Outcome.value?] at hvs
          | val u =>
            simp only [List.mapM_cons, Outcome.value?, Option.pure_def, Option.bind_eq_bind,
              Option.bind_some] at hvs
            cases hm : os.mapM Outcome.value? with
            | none => simp [hm] at hvs
            | some us =>
              simp only [hm, Option.bind_some, Option.some.injEq, List.cons.injEq] at hvs
              obtain ⟨rfl, -⟩ := hvs
              exact ⟨.ready (.inst _), ElemFrom.list (hr _ List.mem_cons_self _ hM) rfl
                (List.mem_map.mpr ⟨_, hmem, rfl⟩), ForceOut.ready⟩
      | _ => simp [Expr.picksFrom?] at hx
    | head hl hv hF =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hx
      subst hx
      exact ⟨_, ElemFrom.list hl hv List.mem_cons_self,
        (forceOutC_of_forces hF (fun y hy => List.mem_cons_of_mem _ hy) hr).1⟩
    | tail hl hv hlt hF =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hx
      subst hx
      exact ⟨_, ElemFrom.list hl hv (List.mem_of_getLast? hlt),
        (forceOutC_of_forces hF (fun y hy => List.mem_cons_of_mem _ hy) hr).1⟩
    | found hl hv hk _ _ hF =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hx
      subst hx
      exact ⟨_, ElemFrom.list hl hv (List.mem_of_getElem? hk),
        (forceOutC_of_forces hF (fun y hy => List.mem_append_right _ hy) hr).1⟩
    | keys hx' => rcases hx' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Expr.picksFrom?] at hx
    | supplied => simp [Expr.picksFrom?] at hx
    | member => simp [Expr.picksFrom?] at hx
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'
    rw [hx] at hx'
    cases hx'
    exact ⟨t, ht, hf⟩
  · cases h'
    simp [Expr.picksFrom?] at hx

/-- The places a pick takes its families from: pending elements of its list. -/
theorem pick_famStep {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l) {ρ : Place}
    (h : FamStep w ⟨Φ, x⟩ ρ) : ρ ∈ ElemPl w ⟨Φ, l⟩ := by
  rcases famStep_cases h with ⟨-, hf⟩ | hf | ⟨_, _, rfl, -⟩
  · cases x <;> simp [Expr.picksFrom?, Place.Flows] at hx hf
  · cases hf with
    | member => simp [Expr.picksFrom?] at hx
    | picked hx' hl =>
      rw [hx] at hx'
      cases hx'
      exact hl
    | head hl hv =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hx
      subst hx
      exact ElemFrom.list hl hv List.mem_cons_self
    | tail hl hv hlt =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hx
      subst hx
      exact ElemFrom.list hl hv (List.mem_of_getLast? hlt)
    | found hl hv hk =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hx
      subst hx
      exact ElemFrom.list hl hv (List.mem_of_getElem? hk)
  · simp [Expr.picksFrom?] at hx

/-- **`first`, `last`, `find`, `lookup`**: instances of elements of their list, no element; its own
place and the families of the places of the elements of its list. -/
theorem cntOK_pick (F : FamWorld w A L) {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l)
    (hg : GoodP w A ⟨Φ, x⟩) {k : Cnt} (h : CntOK w ⟨Φ, l⟩ k) :
    CntOK w ⟨Φ, x⟩ ⟨1 + k.ei, 0, 0, 1 + k.el * k.fe, 0, 0⟩ := by
  have hne := elemExpr_noElem F.hyp hg (elemExpr_pick hx)
  refine ⟨⟨h.ei.mono (fun j hj => pick_inst hx hj) (by simp),
    AtMost.none (fun _ hj => by obtain ⟨t, ht, _⟩ := hj; exact hne t ht) _,
    AtMost.none (fun _ h => hne _ h) _, fun t ht => absurd ht (hne t)⟩,
    pending_empty (fun _ h => hne _ h), fun _ _ _ => by simp,
    fun rec hR a ha => ?_, fun _ _ _ hρ => absurd hρ (hne _)⟩
  refine (fams_le hR ha (fun ρ hρ => pick_famStep hx hρ)
    (fun f => famU_le h.el (h.fe rec hR))).mono (fun _ h => h) (by rw [Nat.add_comm])

/-! ## A name -/

/-- What a name may read: its member in the instance of its frame. -/
theorem name_read {Φ : Frame} {l : Nat} {ρ : Place} (h : MayRead' w ⟨Φ, .name l⟩ ρ) :
    ∃ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      ρ = ⟨Φ.instance.frame l, m.expr⟩ := by
  cases h with
  | step hA _ hρ =>
    cases hA with
    | step hs =>
      cases hs with
      | «name» hD hm _ => exact ⟨_, _, hD, hm, List.mem_singleton.mp hρ⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | listOf hb => simp [Expr.bodyOp?] at hb
  | body hb => simp [Expr.bodyOp?] at hb
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with h | h <;> cases h
  | keyPlace hx => rcases hx with h | h <;> cases h

/-- **The sets of a name**: those of its member in the instance of its frame. -/
theorem cntB_name (F : FamWorld w A L) {Φ : Frame} {l : Nat} (hg : GoodP w A ⟨Φ, .name l⟩)
    {k : Cnt} (h : ∀ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D →
      D.member l = some m → CntB w ⟨Φ.instance.frame l, m.expr⟩ k) :
    CntB w ⟨Φ, .name l⟩ k := by
  by_cases hex : ∃ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m
  · obtain ⟨D, m, hD, hm⟩ := hex
    refine cntB_of1 (h D m hD hm) (fun j hj => ?_) (fun t ht => ?_)
    · rcases inst_step hj with ⟨M, rs, hA, hr⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
          ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
      · cases hA with
        | step hs =>
          cases hs with
          | «name» hD' hm' hM =>
            rw [hD] at hD'
            cases hD'
            rw [hm] at hm'
            cases hm'
            exact hr _ (List.mem_singleton_self _) _ hM
        | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
      · cases h'
      · cases h'
        simp [Expr.picksFrom?] at hx
      · cases h'
    · rcases elem_cases F hg ht with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
          ⟨_, _, _, _, h', -⟩
      · cases hs with
        | pass hr _ ht' =>
          obtain ⟨D', m', hD', hm', rfl⟩ := name_read hr
          rw [hD] at hD'
          cases hD'
          rw [hm] at hm'
          cases hm'
          exact Or.inl ht'
      · cases hG
      · cases h'
      · exact Or.inr hS
      · cases hL
      · cases h'
  · refine cntB_supOnly (fun j hj => ?_) (fun t ht => ?_) k
    · rcases inst_step hj with ⟨M, rs, hA, hr⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
          ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
      · cases hA with
        | step hs =>
          cases hs with
          | «name» hD' hm' => exact hex ⟨_, _, hD', hm'⟩
        | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
      · cases h'
      · cases h'
        simp [Expr.picksFrom?] at hx
      · cases h'
    · rcases elem_cases F hg ht with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
          ⟨_, _, _, _, h', -⟩
      · cases hs with
        | pass hr _ _ =>
          obtain ⟨D', m', hD', hm', -⟩ := name_read hr
          exact absurd ⟨_, _, hD', hm'⟩ hex
      · cases hG
      · cases h'
      · exact hS
      · cases hL
      · cases h'

/-- The places a name takes its families from: its member. -/
theorem name_famStep {Φ : Frame} {l : Nat} {ρ : Place} (h : FamStep w ⟨Φ, .name l⟩ ρ) :
    ∃ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      ρ = ⟨Φ.instance.frame l, m.expr⟩ :=
  name_read (Record.mayReadOwn_mayRead
    (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) h).1)

/-- **A name**: its member in the instance of its frame; its own place and the families of its
member. -/
theorem cntOK_name (F : FamWorld w A L) {Φ : Frame} {l : Nat} (hg : GoodP w A ⟨Φ, .name l⟩)
    {k : Cnt} (h : ∀ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D →
      D.member l = some m → CntOK w ⟨Φ.instance.frame l, m.expr⟩ k) :
    CntOK w ⟨Φ, .name l⟩ k.own := by
  have hB := cntB_name F hg fun D m hD hm => (h D m hD hm).toCntB
  refine ⟨hB.mono ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.le_succ _, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro ts out
    obtain ⟨M,rs,step,valid⟩ := list_run out rfl (by simp) (by simp)
    cases step with
    | keys _ _ _ _ h => exact (no_keyed_list h).elim
    | step hs =>
      cases hs with
      | «name» hD hm hM => exact (h _ _ hD hm).visits ts (valid _ List.mem_cons_self _ hM)
  · intro v hv hl
    rcases val_step hv (listLike_not_rigid hl) with ⟨M, rs, hA, hr⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
        ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
    · cases hA with
      | step hs =>
        cases hs with
        | «name» hD hm hM => exact (h _ _ hD hm).pos v (hr _ (List.mem_singleton_self _) _ hM) hl
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    · cases h'
    · cases h'
      simp [Expr.picksFrom?] at hx
    · cases h'
  · intro rec hR a ha
    by_cases hex : ∃ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧
        D.member l = some m
    · obtain ⟨D, m, hD, hm⟩ := hex
      refine fams_le (G := {y | y = ⟨Φ.instance.frame l, m.expr⟩}) hR ha (fun ρ hρ => ?_)
        (fun f => famU_one ((h D m hD hm).fa rec hR))
      obtain ⟨D', m', hD', hm', rfl⟩ := name_famStep hρ
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rfl
    · exact (fams_self hR ha fun ρ hρ => by
        obtain ⟨D', m', hD', hm', -⟩ := name_famStep hρ
        exact hex ⟨D', m', hD', hm'⟩).mono (fun _ h => h) (by simp [Cnt.own])
  · intro rec hR ρ hρ b hb
    rcases elem_cases F hg hρ with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | ⟨x, hS, -⟩ |
        hL | ⟨_, _, _, _, h', -⟩
    · cases hs with
      | pass hr _ ht' =>
        obtain ⟨D', m', hD', hm', rfl⟩ := name_read hr
        exact (h D' m' hD' hm').fe rec hR ρ ht' b hb
    · cases hG
    · cases h'
    · cases hS
    · cases hL
    · cases h'

end Lemma.Link.RoomCount.CntS
