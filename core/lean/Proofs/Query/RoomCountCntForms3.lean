module
public import Proofs.Query.RoomCountCntForms2

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 6: **projections, binders and `choose`**.

- `cntOK_project`: a projection is its member in each instance its operand may be
  (`(Cnt.sup (Cnt.scale k₀.v P) Cnt.one).own`);
- `cntOK_binder`: a binder of a legit frame is an instance of an element of the list of its
  operator, in the frame outside it (`⟨1 + ei, 0, 0, 1 + el * fe, 0, 0⟩`, the abstract count);
- `cntOK_choose`: a `choose` is one of its branches (`Cnt.add` over them, and its own place).

Each also bounds the families of a record of the place by the `FamStep`s of its form. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-! ## A projection -/

/-- The instances of the member `l` of an instance `j'`. -/
def MemInst (w : World) (l : Nat) (j' : Instance) : Set Instance :=
  {j | ∃ D m, w.ctx.prog.definitions[j'.definition]? = some D ∧ D.member l = some m ∧
    MayOut w ⟨j'.frame l, m.expr⟩ (.val (.inst j))}

/-- The elements of the member `l` of an instance `j'`. -/
def MemElem (w : World) (l : Nat) (j' : Instance) : Set Thunk :=
  {t | ∃ D m, w.ctx.prog.definitions[j'.definition]? = some D ∧ D.member l = some m ∧
    ElemFrom w ⟨j'.frame l, m.expr⟩ t}

/-- An instance of a projection is one of its member in an instance its operand may be. -/
theorem project_inst {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
    (h : MayOut w ⟨Φ, .project e l ds ty⟩ (.val (.inst j))) :
    ∃ j', MayOut w ⟨Φ, e⟩ (.val (.inst j')) ∧ j ∈ MemInst w l j' := by
  rcases inst_step h with ⟨M, rs, hA, hr⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
      ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs =>
      cases hs with
      | project he hD hm hM =>
        exact ⟨_, hr _ (by simp) _ he, _, _, hD, hm, hr _ (by simp) _ hM⟩
      | projectNone _ hn => exact absurd rfl (hn _)
    | member hj hD hm hM => exact ⟨_, hj, _, _, hD, hm, hr _ (by simp) _ hM⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · cases h'
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

/-- An element of a projection is one of its member in an instance its operand may be. -/
theorem project_elem (F : FamWorld w A L) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) {t : Thunk}
    (h : ElemFrom w ⟨Φ, .project e l ds ty⟩ t) :
    (∃ j', MayOut w ⟨Φ, e⟩ (.val (.inst j')) ∧ t ∈ MemElem w l j') ∨ SupScalar t := by
  rcases elem_cases F hg h with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
      ⟨_, _, _, _, h', -⟩
  · cases hs with
    | pass _ hf _ => simp [Place.Flows] at hf
    | member hj hD hm _ ht => exact Or.inl ⟨_, hj, _, _, hD, hm, ht⟩
  · cases hG
  · cases h'
  · exact Or.inr hS
  · cases hL
  · cases h'

/-- The sets of the member of one instance are bounded by a count of the member. -/
theorem memInst_le {l : Nat} {j' : Instance} {P : Cnt}
    (hP : ∀ D m, w.ctx.prog.definitions[j'.definition]? = some D → D.member l = some m →
      CntB w ⟨j'.frame l, m.expr⟩ P) :
    AtMost (MemInst w l j') P.v ∧ AtMost {j | ∃ t ∈ MemElem w l j', j ∈ TInst w t} P.ei ∧
      AtMost {σ : Place | Thunk.pending σ.expr σ.frame ∈ MemElem w l j'} P.el ∧
      ∀ t ∈ MemElem w l j', AtMost (TInst w t) P.ee := by
  by_cases hex : ∃ D m, w.ctx.prog.definitions[j'.definition]? = some D ∧ D.member l = some m
  · obtain ⟨D, m, hD, hm⟩ := hex
    have hc := hP D m hD hm
    have huniq : ∀ D' m', w.ctx.prog.definitions[j'.definition]? = some D' →
        D'.member l = some m' → m' = m := by
      intro D' m' hD' hm'
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      exact (Option.some.inj hm').symm
    refine ⟨hc.v.mono (fun j hj => ?_) le_rfl, hc.ei.mono (fun j hj => ?_) le_rfl,
      hc.el.mono (fun σ hσ => ?_) le_rfl, fun t ht => ?_⟩
    · obtain ⟨D', m', hD', hm', h⟩ := hj
      rw [huniq D' m' hD' hm'] at h
      exact h
    · obtain ⟨t, ⟨D', m', hD', hm', ht⟩, hf⟩ := hj
      rw [huniq D' m' hD' hm'] at ht
      exact ⟨t, ht, hf⟩
    · obtain ⟨D', m', hD', hm', ht⟩ := hσ
      rw [huniq D' m' hD' hm'] at ht
      exact ht
    · obtain ⟨D', m', hD', hm', ht⟩ := ht
      rw [huniq D' m' hD' hm'] at ht
      exact hc.ee t ht
  · refine ⟨AtMost.none (fun j hj => ?_) _, AtMost.none (fun j hj => ?_) _,
      AtMost.none (fun σ hσ => ?_) _, fun t ht => ?_⟩
    · obtain ⟨D, m, hD, hm, -⟩ := hj
      exact hex ⟨D, m, hD, hm⟩
    · obtain ⟨t, ⟨D, m, hD, hm, -⟩, -⟩ := hj
      exact hex ⟨D, m, hD, hm⟩
    · obtain ⟨D, m, hD, hm, -⟩ := hσ
      exact hex ⟨D, m, hD, hm⟩
    · obtain ⟨D, m, hD, hm, -⟩ := ht
      exact absurd ⟨D, m, hD, hm⟩ hex

/-- What a projection passes on: the member of an instance its operand may be. -/
theorem project_famStep {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {ρ : Place}
    (h : FamStep w ⟨Φ, .project e l ds ty⟩ ρ) :
    ∃ j ∈ InstS w ⟨Φ, e⟩, ρ ∈ {x : Place | ∃ D m, w.ctx.prog.definitions[j.definition]? = some D ∧
      D.member l = some m ∧ x = ⟨j.frame l, m.expr⟩} := by
  rcases famStep_cases h with ⟨-, hf⟩ | hf | ⟨_, _, h', -⟩
  · simp [Place.Flows] at hf
  · cases hf with
    | member hj hD hm => exact ⟨_, hj, _, _, hD, hm, rfl⟩
    | picked hx => simp [Expr.picksFrom?] at hx
  · cases h'

/-- For value instances, a projection needs only the numeric cover of its
operand and a cover of each member that those instances actually supply. -/
theorem project_instances {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {k m : Nat} (operand : AtMost (InstS w ⟨Φ, e⟩) k)
    (members : ∀ j ∈ InstS w ⟨Φ, e⟩, AtMost (MemInst w l j) m) :
    AtMost (InstS w ⟨Φ, .project e l ds ty⟩) (k * m) :=
  (AtMost.biUnion operand members).mono (fun _ hj => project_inst hj) le_rfl

/-- **A projection**: its member in each instance its operand may be; its own place and the
families of those members. -/
theorem cntOK_project (F : FamWorld w A L) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) {k₀ P : Cnt} (h₀ : CntOK w ⟨Φ, e⟩ k₀)
    (hP : ∀ j', MayOut w ⟨Φ, e⟩ (.val (.inst j')) → ∀ D m,
      w.ctx.prog.definitions[j'.definition]? = some D → D.member l = some m →
      CntOK w ⟨j'.frame l, m.expr⟩ P) :
    CntOK w ⟨Φ, .project e l ds ty⟩ (Cnt.sup (Cnt.scale k₀.v P) Cnt.one).own := by
  have hI : ∀ j' ∈ InstS w ⟨Φ, e⟩, _ := fun j' hj' => memInst_le fun D m hD hm =>
    (hP j' hj' D m hD hm).toCntB
  have hB : CntB w ⟨Φ, .project e l ds ty⟩ ⟨k₀.v * P.v, k₀.v * P.ei, k₀.v * P.el, 0, P.ee, 0⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact project_instances h₀.v fun j' hj' => (hI j' hj').1
    · refine (AtMost.biUnion h₀.v (fun j' hj' => (hI j' hj').2.1)).mono (fun j hj => ?_) le_rfl
      obtain ⟨t, ht, hf⟩ := hj
      rcases project_elem F hg ht with ⟨j', hj', ht'⟩ | hS
      · exact ⟨j', hj', t, ht', hf⟩
      · exact absurd hf (supScalar_tInst hS j)
    · refine (AtMost.biUnion h₀.v (fun j' hj' => (hI j' hj').2.2.1)).mono (fun σ hσ => ?_) le_rfl
      rcases project_elem F hg hσ with ⟨j', hj', ht'⟩ | ⟨x, h1, -⟩
      · exact ⟨j', hj', ht'⟩
      · cases h1
    · intro t ht
      rcases project_elem F hg ht with ⟨j', hj', ht'⟩ | hS
      · exact (hI j' hj').2.2.2 t ht'
      · exact AtMost.none (fun j hj => supScalar_tInst hS j hj) _
  refine ⟨hB.mono (by simp [Cnt.Le, Cnt.own, Cnt.sup, Cnt.scale, Cnt.one]),
    ?_, fun _ _ _ => by simp [Cnt.own, Cnt.sup, Cnt.one], fun rec hR a ha => ?_, ?_⟩
  · intro ts out
    obtain ⟨M,rs,step,valid⟩ := list_run out rfl (by simp) (by simp)
    have mem (j : Instance) (hj : MayOut w ⟨Φ,e⟩ (.val (.inst j))) : 0 < k₀.v := by
      obtain ⟨s,sub,bound⟩ := h₀.v
      exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨j,sub j hj⟩) bound
    cases step with
    | keys _ _ _ _ h => exact (no_keyed_list h).elim
    | member hj hD hm hM =>
      refine ((hP _ hj _ _ hD hm).visits ts (valid _ (by simp) _ hM)).trans ?_
      simpa [Cnt.own,Cnt.sup,Cnt.scale,Cnt.one] using Nat.le_mul_of_pos_left P.ei (mem _ hj)
    | step hs =>
      cases hs with
      | project he hD hm hM =>
        have hj := valid _ (by simp) _ he
        refine ((hP _ hj _ _ hD hm).visits ts (valid _ (by simp) _ hM)).trans ?_
        simpa [Cnt.own,Cnt.sup,Cnt.scale,Cnt.one] using Nat.le_mul_of_pos_left P.ei (mem _ hj)
      | projectNone _ hn => exact absurd rfl (hn _)
  · have hG : AtMost {ρ | ∃ j ∈ InstS w ⟨Φ, e⟩, ρ ∈ {x : Place | ∃ D m,
        w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
        x = ⟨j.frame l, m.expr⟩}} (k₀.v * 1) :=
      AtMost.biUnion h₀.v fun j _ => AtMost.sub_one fun x hx y hy => by
        obtain ⟨D, m, hD, hm, rfl⟩ := hx
        obtain ⟨D', m', hD', hm', rfl⟩ := hy
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rfl
    refine (fams_le hR ha (fun ρ hρ => project_famStep hρ) (fun f => famU_le (n := P.fa) hG ?_)).mono
      (fun _ h => h) (by simp [Cnt.own, Cnt.sup, Cnt.scale, Cnt.one])
    rintro ρ ⟨j, hj, D, m, hD, hm, rfl⟩ b hb
    exact (hP j hj D m hD hm).fa rec hR b hb
  · intro rec hR ρ hρ b hb
    rcases project_elem F hg hρ with ⟨j', hj', D, m, hD, hm, ht'⟩ | ⟨x, h1, -⟩
    · exact ((hP j' hj' D m hD hm).fe rec hR ρ ht' b hb).mono (fun _ h => h)
        (by simp [Cnt.own, Cnt.sup, Cnt.scale, Cnt.one])
    · cases h1

/-! ## A binder -/

/-- An instance of a binder of a legit frame is one of an element of the list of its operator, in
the frame outside it. -/
theorem binder_inst {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
    {t : Thunk} {pos : Nat} {op l b : Expr} (hk : bs[k]? = some ((t, pos), op))
    (hb : op.bodyOp? = some (l, b)) (hL : LegitBind w (outside i bs ow k) op t pos) {j : Instance}
    (h : MayOut w ⟨.mk i bs ow, .binder k⟩ (.val (.inst j))) :
    j ∈ ElemInst w ⟨outside i bs ow k, l⟩ := by
  obtain ⟨l', b', hb', hL⟩ := hL
  rw [hb] at hb'
  cases hb'
  rcases inst_step h with ⟨M, rs, hA, hr⟩ | ⟨Φ', k', l', Ψ, op', t', h', hk', ht', hf'⟩ |
      ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs he =>
      cases hs with
      | binder ht hF =>
        simp only [Frame.binders, Frame.bound, List.getElem?_map, hk, Option.map_some,
          Option.some.injEq] at ht
        subst ht
        rcases hL with ⟨rfl, -, -⟩ | ⟨j', rfl, -, v, ts, hl, hv, hj'⟩
        · refine absurd ⟨k, rfl, ?_⟩ he
          simp [Frame.positions, Frame.bound, hk]
        · exact ⟨t, ElemFrom.list hl hv (List.mem_of_getElem? hj'),
            (forceOutC_of_forces hF (fun y hy => hy) hr).1⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · simp only [Place.mk.injEq, Expr.binder.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp only [Frame.bound, hk, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rcases hL with ⟨-, h1, -⟩ | ⟨j', h1, -⟩
    · simp only [Thunk.pending.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨t', ht', hf'⟩
    · cases h1
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

/-- What a binder of a legit frame passes on: the place of a pending element of the list of its
operator; at a position other than `0`, the place of the thunk it is bound to. -/
theorem binder_famStep {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
    {t : Thunk} {pos : Nat} {op l b : Expr} (hk : bs[k]? = some ((t, pos), op))
    (hb : op.bodyOp? = some (l, b)) (hL : LegitBind w (outside i bs ow k) op t pos) {ρ : Place}
    (h : FamStep w ⟨.mk i bs ow, .binder k⟩ ρ) :
    ρ ∈ ElemPl w ⟨outside i bs ow k, l⟩ ∧ (pos ≠ 0 → t = .pending ρ.expr ρ.frame) := by
  have hr := (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) h).1
  obtain ⟨l', b', hb', hL⟩ := hL
  rw [hb] at hb'
  cases hb'
  cases hr with
  | step hA _ hρ =>
    cases hA with
    | step hs he =>
      cases hs with
      | binder ht hF =>
        simp only [Frame.binders, Frame.bound, List.getElem?_map, hk, Option.map_some,
          Option.some.injEq] at ht
        subst ht
        rcases hL with ⟨rfl, -, -⟩ | ⟨j', rfl, -, v, ts, hl, hv, hj'⟩
        · refine absurd ⟨k, rfl, ?_⟩ he
          simp [Frame.positions, Frame.bound, hk]
        · cases hF with
          | ready => simp at hρ
          | pending _ =>
            rw [List.mem_singleton] at hρ
            subst hρ
            exact ⟨ElemFrom.list hl hv (List.mem_of_getElem? hj'), fun _ => rfl⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | listOf hb => simp [Expr.bodyOp?] at hb
  | body hb => simp [Expr.bodyOp?] at hb
  | element hk' ht =>
    simp only [Frame.bound, hk, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    rcases hL with ⟨-, h1, -⟩ | ⟨j', h1, -⟩
    · simp only [Thunk.pending.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨ht, fun h => absurd rfl h⟩
    · cases h1
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with h | h <;> cases h
  | keyPlace hx => rcases hx with h | h <;> cases h

/-- **A binder** of a legit frame, counted abstractly: an instance of an element of the list of its
operator, no element; its own place and the families of the places of the elements of that
list. -/
theorem cntOK_binder (F : FamWorld w A L) {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k : Nat} (hg : GoodP w A ⟨.mk i bs ow, .binder k⟩) {t : Thunk} {pos : Nat}
    {op l b : Expr} (hk : bs[k]? = some ((t, pos), op)) (hb : op.bodyOp? = some (l, b))
    (hL : LegitBind w (outside i bs ow k) op t pos) {c : Cnt}
    (h : CntOK w ⟨outside i bs ow k, l⟩ c) :
    CntOK w ⟨.mk i bs ow, .binder k⟩ ⟨1 + c.ei, 0, 0, 1 + c.el * c.fe, 0, 0⟩ := by
  have hne := elemExpr_noElem F.hyp hg (by simp [ElemExpr])
  refine ⟨⟨h.ei.mono (fun j hj => binder_inst hk hb hL hj) (by simp),
    AtMost.none (fun _ hj => by obtain ⟨t, ht, _⟩ := hj; exact hne t ht) _,
    AtMost.none (fun _ h => hne _ h) _, fun t ht => absurd ht (hne t)⟩,
    pending_empty (fun _ h => hne _ h), fun _ _ _ => by simp,
    fun rec hR a ha => ?_, fun _ _ _ hρ => absurd hρ (hne _)⟩
  exact (fams_le hR ha (fun ρ hρ => (binder_famStep hk hb hL hρ).1)
    (fun f => famU_le h.el (h.fe rec hR))).mono (fun _ h => h) (by rw [Nat.add_comm])

/-! ## `choose` -/

theorem foldl_add (cs : List Cnt) (c₀ : Cnt) :
    cs.foldl Cnt.add c₀ = ⟨c₀.v + (cs.map Cnt.v).sum, c₀.ei + (cs.map Cnt.ei).sum,
      c₀.el + (cs.map Cnt.el).sum, c₀.fa + (cs.map Cnt.fa).sum,
      max c₀.ee ((cs.map Cnt.ee).foldr max 0), max c₀.fe ((cs.map Cnt.fe).foldr max 0)⟩ := by
  induction cs generalizing c₀ with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    simp only [Cnt.add, List.map_cons, List.sum_cons, List.foldr_cons, Cnt.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> rw [max_assoc]

/-- The places a `choose` passes on: its default and the values of its branches. -/
theorem choose_flow {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {q : Place}
    (hf : q.frame = Φ) (hx : q.expr = d ∨ q.expr ∈ bs.map (·.2)) :
    q = ⟨Φ, d⟩ ∨ ∃ i b, bs[i]? = some b ∧ i < bs.length ∧ q = ⟨Φ, b.2⟩ := by
  obtain ⟨Ψ, x⟩ := q
  simp only at hf hx
  subst hf
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact Or.inr ⟨i, _, List.getElem?_eq_getElem hi, hi, rfl⟩

theorem choose_val {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {v : Value}
    (h : MayOut w ⟨Φ, .choose d bs ty⟩ (.val v)) (hrig : ¬ v.Rigid) :
    MayOut w ⟨Φ, d⟩ (.val v) ∨
      ∃ i b, bs[i]? = some b ∧ i < bs.length ∧ MayOut w ⟨Φ, b.2⟩ (.val v) := by
  rcases val_step h hrig with ⟨M, rs, hA, hr⟩ | ⟨_, _, _, _, _, _, h', -⟩ |
      ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs =>
      cases hs with
      | choose hC =>
        rcases chooses_out hC with ⟨q, hq, hM, hf, hx⟩ | hn
        · have hm := hr q hq _ hM
          rcases choose_flow hf (by
              rcases hx with hx | hx
              · exact Or.inl hx
              · exact Or.inr (by simpa [List.map_reverse] using hx)) with rfl | ⟨i, b, hb, hi, rfl⟩
          · exact Or.inl hm
          · exact Or.inr ⟨i, b, hb, hi, hm⟩
        · exact absurd rfl (hn _)
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · cases h'
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

theorem choose_inst {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {j : Instance}
    (h : MayOut w ⟨Φ, .choose d bs ty⟩ (.val (.inst j))) :
    MayOut w ⟨Φ, d⟩ (.val (.inst j)) ∨
      ∃ i b, bs[i]? = some b ∧ i < bs.length ∧ MayOut w ⟨Φ, b.2⟩ (.val (.inst j)) :=
  choose_val h (inst_nr j)

theorem choose_elem (F : FamWorld w A L) {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty}
    (hg : GoodP w A ⟨Φ, .choose d bs ty⟩) {t : Thunk} (h : ElemFrom w ⟨Φ, .choose d bs ty⟩ t) :
    ElemFrom w ⟨Φ, d⟩ t ∨ (∃ i b, bs[i]? = some b ∧ i < bs.length ∧ ElemFrom w ⟨Φ, b.2⟩ t) ∨
      SupScalar t := by
  rcases elem_cases F hg h with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
      ⟨_, _, _, _, h', -⟩
  · cases hs with
    | pass _ hf ht =>
      obtain ⟨hf1, hf2⟩ := hf
      rcases choose_flow hf1 hf2 with rfl | ⟨i, b, hb, hi, rfl⟩
      · exact Or.inl ht
      · exact Or.inr (Or.inl ⟨i, b, hb, hi, ht⟩)
  · cases hG
  · cases h'
  · exact Or.inr (Or.inr hS)
  · cases hL
  · cases h'

/-- **`choose`**: one of its branches; the counts of the default and of the branch values added,
and its own place. -/
theorem cntOK_choose (F : FamWorld w A L) {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)}
    {ty : Ty} (hg : GoodP w A ⟨Φ, .choose d bs ty⟩) (K : Nat → Cnt) (h₀ : CntOK w ⟨Φ, d⟩ (K 0))
    (hb : ∀ i b, bs[i]? = some b → CntOK w ⟨Φ, b.2⟩ (K (2 * i + 2))) :
    CntOK w ⟨Φ, .choose d bs ty⟩
      (((List.range bs.length).map fun i => K (2 * i + 2)).foldl Cnt.add (K 0)).own := by
  rw [foldl_add]
  simp only [List.map_map]
  have hU : ∀ {β : Type} (f : Place → Set β) (c : Cnt → Nat),
      (∀ i b, bs[i]? = some b → AtMost (f ⟨Φ, b.2⟩) (c (K (2 * i + 2)))) →
      AtMost {y | ∃ i ∈ List.range bs.length, ∃ b, bs[i]? = some b ∧ y ∈ f ⟨Φ, b.2⟩}
        ((List.range bs.length).map (c ∘ fun i => K (2 * i + 2))).sum := by
    intro β f c hf
    refine AtMost.list (List.range bs.length) (fun i => {y | ∃ b, bs[i]? = some b ∧ y ∈ f ⟨Φ, b.2⟩})
      (c ∘ fun i => K (2 * i + 2)) (fun i _ => ?_)
    by_cases hi : ∃ b, bs[i]? = some b
    · obtain ⟨b, hb'⟩ := hi
      refine (hf i b hb').mono (fun y hy => ?_) le_rfl
      obtain ⟨b'', hb'', hy⟩ := hy
      rw [hb'] at hb''
      cases hb''
      exact hy
    · exact AtMost.none (fun y hy => by obtain ⟨b'', hb'', -⟩ := hy; exact hi ⟨b'', hb''⟩) _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine AtMost.of_or h₀.v (hU (InstS w) Cnt.v fun i b hb' => (hb i b hb').v) fun j hj => ?_
    rcases choose_inst hj with h | ⟨i, b, hb', hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, List.mem_range.mpr hi, b, hb', h⟩
  · refine AtMost.of_or h₀.ei (hU (ElemInst w) Cnt.ei fun i b hb' => (hb i b hb').ei)
      fun j hj => ?_
    obtain ⟨t, ht, hf⟩ := hj
    rcases choose_elem F hg ht with h | ⟨i, b, hb', hi, h⟩ | hS
    · exact Or.inl ⟨t, h, hf⟩
    · exact Or.inr ⟨i, List.mem_range.mpr hi, b, hb', t, h, hf⟩
    · exact absurd hf (supScalar_tInst hS j)
  · refine AtMost.of_or h₀.el (hU (ElemPl w) Cnt.el fun i b hb' => (hb i b hb').el)
      fun σ hσ => ?_
    rcases choose_elem F hg hσ with h | ⟨i, b, hb', hi, h⟩ | ⟨x, h1, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, List.mem_range.mpr hi, b, hb', h⟩
    · cases h1
  · intro t ht
    rcases choose_elem F hg ht with h | ⟨i, b, hb', hi, h⟩ | hS
    · exact (h₀.ee t h).mono (fun _ h => h) (le_max_left _ _)
    · refine ((hb i b hb').ee t h).mono (fun _ h => h) ((le_foldr_max ?_).trans (le_max_right _ _))
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    · exact AtMost.none (fun j hj => supScalar_tInst hS j hj) _
  · intro ts hv
    rcases choose_val hv (TS.not_rigid_of_asList rfl) with h | ⟨i, b, hb', hi, h⟩
    · exact (h₀.visits ts h).trans (Nat.le_add_right _ _)
    · refine ((hb i b hb').visits ts h).trans (le_trans ?_ (Nat.le_add_left _ _))
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro v hv hl
    rcases choose_val hv (listLike_not_rigid hl) with h | ⟨i, b, hb', hi, h⟩
    · exact (h₀.pos v h hl).trans (Nat.le_add_right _ _)
    · refine ((hb i b hb').pos v h hl).trans (le_trans ?_ (Nat.le_add_left _ _))
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro rec hR a ha
    refine fams_le hR ha (G := {ρ | ρ ∈ {x : Place | x = ⟨Φ, d⟩} ∨
        ρ ∈ {y | ∃ i ∈ List.range bs.length, ∃ b, bs[i]? = some b ∧ y ∈ {x : Place | x = ⟨Φ, b.2⟩}}})
      (fun ρ hρ => ?_) (fun f => ?_)
    · obtain ⟨-, hf⟩ := famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hρ
      rcases choose_flow hf.1 hf.2 with rfl | ⟨i, b, hb', hi, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, List.mem_range.mpr hi, b, hb', rfl⟩
    · refine AtMost.of_or (famU_one (f := f) (h₀.fa rec hR))
        (hU (fun π => FamU rec f {x | x = π}) Cnt.fa fun i b hb' => famU_one ((hb i b hb').fa rec hR))
        ?_
      rintro σ ⟨ρ, hρ | ⟨i, hi, b, hb', hρ⟩, hr, hs⟩
      · exact Or.inl ⟨ρ, hρ, hr, hs⟩
      · exact Or.inr ⟨i, hi, b, hb', ρ, hρ, hr, hs⟩
  · intro rec hR ρ hρ b' hb'
    rcases choose_elem F hg hρ with h | ⟨i, b, hb'', hi, h⟩ | ⟨x, h1, -⟩
    · exact (h₀.fe rec hR ρ h b' hb').mono (fun _ h => h) (le_max_left _ _)
    · refine ((hb i b hb'').fe rec hR ρ h b' hb').mono (fun _ h => h)
        ((le_foldr_max ?_).trans (le_max_right _ _))
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    · cases h1

end Lemma.Link.RoomCount.CntS
