module
public import Proofs.Query.RoomCountCntEnv
public import Proofs.Query.RoomCountCntProduct

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 11: **the abstract count of an expression
bounds its place** (`cnt_struct`), by induction on the fuel of `cntF`, form by form (parts 2 to
8), with the environment bounding what the count reads (`EnvOK`) and the request giving at most `N`
rows to a key (`hN`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-- The count of the part `i` (`cntF`'s `kid`). -/
noncomputable def kidC (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (k : Nat) (E : Env)
    (e : Expr) (a : Ann) (i : Nat) : Cnt :=
  match e.parts[i]? with
  | some p => cntF P A N conc k E p (a.parts.getD i default)
  | none => Cnt.zero

theorem flatPairs_get (bs : List (Expr × Expr)) (i : Nat) :
    (bs.flatMap fun b => [b.1, b.2])[2 * i + 1]? = (bs[i]?).map (·.2) := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      rw [this, List.flatMap_cons]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, ih,
        List.getElem?_cons_succ]

theorem choose_parts (d : Expr) (bs : List (Expr × Expr)) (ty : Ty) (i : Nat) :
    (Expr.choose d bs ty).parts[2 * i + 2]? = (bs[i]?).map (·.2) := by
  simp only [Expr.parts]
  have : 2 * i + 2 = (2 * i + 1) + 1 := by omega
  rw [this, List.getElem?_cons_succ, flatPairs_get]

/-- An unbound binder has no instance and no element. -/
theorem cntOK_binder_none (F : FamWorld w A L) {Φ : Frame} {k : Nat}
    (hg : GoodP w A ⟨Φ, .binder k⟩) (hk : Φ.bound[k]? = none) {c : Cnt} (hv : 1 ≤ c.v)
    (hfa : 1 ≤ c.fa) : CntOK w ⟨Φ, .binder k⟩ c := by
  rcases Φ with ⟨i, bs, ow⟩
  simp only [Frame.bound] at hk
  refine CntOK.none (fun j hj => ?_) (elemExpr_noElem F.hyp hg (by simp [ElemExpr]))
    (fun ρ hρ => ?_) hv hfa
  swap
  · have hr := (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hρ).1
    cases hr with
    | step hA _ _ =>
      cases hA with
      | step hs =>
        cases hs with
        | binder ht => simp [Frame.binders, Frame.bound, hk] at ht
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | listOf hb => simp [Expr.bodyOp?] at hb
    | body hb => simp [Expr.bodyOp?] at hb
    | element hk' => simp [Frame.bound, hk] at hk'
    | pick hx => simp [Expr.picksFrom?] at hx
    | keyElem hx => rcases hx with h | h <;> cases h
    | keyPlace hx => rcases hx with h | h <;> cases h
  rcases inst_step hj with ⟨M, rs, hA, -⟩ | ⟨Φ', k', l', Ψ, op', t', h', hk', -, -⟩ |
      ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs =>
      cases hs with
      | binder ht =>
        simp [Frame.binders, Frame.bound, hk] at ht
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · simp only [Place.mk.injEq, Expr.binder.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp [Frame.bound, hk] at hk'
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

theorem two_parts {a : Ann} (h : a.parts.length = 2) : ∃ al ab, a.parts = [al, ab] := by
  obtain ⟨p, hp⟩ : ∃ p, a.parts = p := ⟨_, rfl⟩
  rw [hp] at h ⊢
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> simp at h
  exact ⟨x, y, rfl⟩

theorem one_part {a : Ann} (h : a.parts.length = 1) : ∃ ax, a.parts = [ax] := by
  obtain ⟨p, hp⟩ : ∃ p, a.parts = p := ⟨_, rfl⟩
  rw [hp] at h ⊢
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp at h
  exact ⟨x, rfl⟩

/-- The supremum over `s` bounds each of its counts. -/
theorem le_supOver {s : Finset Nat} {f : Nat → Cnt} {x : Nat} (hx : x ∈ s) :
    Cnt.Le (f x) (Cnt.supOver s f) := by
  simp only [Cnt.Le, Cnt.supOver]
  exact ⟨Finset.le_sup (f := fun y => (f y).v) hx, Finset.le_sup (f := fun y => (f y).ei) hx,
    Finset.le_sup (f := fun y => (f y).el) hx, Finset.le_sup (f := fun y => (f y).ee) hx,
    Finset.le_sup (f := fun y => (f y).fa) hx, Finset.le_sup (f := fun y => (f y).fe) hx⟩

/-- A place whose expression is a size has no instance. -/
theorem sizeOf_noInst {Φ : Frame} {e : Expr} (hs : e.IsSizeOf) (j : Instance) :
    ¬ MayOut w ⟨Φ, e⟩ (.val (.inst j)) := by
  intro hj
  cases e <;> simp only [Expr.IsSizeOf] at hs
  obtain ⟨s0, hs0, hc⟩ := (cntB_sizeOf (w := w) (Φ := Φ) Cnt.zero).v
  have : s0 = ∅ := Finset.card_eq_zero.mp (by simpa [Cnt.zero] using hc)
  subst this
  simpa using hs0 j hj

/-- A frame whose binders are all at a position other than `0`: each is one element of the list of
its operator. -/
def Concrete (Φ : Frame) : Prop := ∀ b ∈ Φ.bound, b.1.2 ≠ 0

theorem concrete_extend {Φ : Frame} (h : Concrete Φ) {op : Expr} {t : Thunk} {pos : Nat}
    (hp : pos ≠ 0) : Concrete (Φ.extend op t pos) := by
  intro b hb
  simp only [Frame.extend, Frame.bound, List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact hp
  · exact h b hb

/-- An instance of a binder at a position other than `0` is one of the element it is bound to. -/
theorem binder_inst_pos {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
    {t : Thunk} {pos : Nat} {op l b : Expr} (hk : bs[k]? = some ((t, pos), op))
    (hb : op.bodyOp? = some (l, b)) (hL : LegitBind w (outside i bs ow k) op t pos) (hp : pos ≠ 0)
    {j : Instance} (h : MayOut w ⟨.mk i bs ow, .binder k⟩ (.val (.inst j))) : j ∈ TInst w t := by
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
        exact (forceOutC_of_forces hF (fun y hy => hy) hr).1
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · simp only [Place.mk.injEq, Expr.binder.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp only [Frame.bound, hk, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    exact absurd rfl hp
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

/-- **A binder** of a legit frame at a position other than `0`, counted concretely: an instance of
the one element it is bound to, no element; its own place and the families of the place of that
element. -/
theorem cntOK_binderC (F : FamWorld w A L) {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k : Nat} (hg : GoodP w A ⟨.mk i bs ow, .binder k⟩) {t : Thunk} {pos : Nat}
    {op l b : Expr} (hk : bs[k]? = some ((t, pos), op)) (hb : op.bodyOp? = some (l, b))
    (hL : LegitBind w (outside i bs ow k) op t pos) (hp : pos ≠ 0) {c : Cnt}
    (h : CntOK w ⟨outside i bs ow k, l⟩ c) :
    CntOK w ⟨.mk i bs ow, .binder k⟩ ⟨1 + c.ee, 0, 0, 1 + c.fe, 0, 0⟩ := by
  have hne := elemExpr_noElem F.hyp hg (by simp [ElemExpr])
  have hel : ElemFrom w ⟨outside i bs ow k, l⟩ t := by
    obtain ⟨l', b', hb', hL'⟩ := id hL
    rw [hb] at hb'
    cases hb'
    rcases hL' with ⟨h0, -, -⟩ | ⟨j', -, -, v, ts, hl, hv, hj'⟩
    · exact absurd h0 hp
    · exact ElemFrom.list hl hv (List.mem_of_getElem? hj')
  refine ⟨⟨(h.ee t hel).mono (fun j hj => binder_inst_pos hk hb hL hp hj) (by simp),
    AtMost.none (fun _ hj => by obtain ⟨t, ht, _⟩ := hj; exact hne t ht) _,
    AtMost.none (fun _ h => hne _ h) _, fun t ht => absurd ht (hne t)⟩,
    pending_empty (fun _ h => hne _ h), fun _ _ _ => by simp,
    fun rec hR a ha => ?_, fun _ _ _ hρ => absurd hρ (hne _)⟩
  have hG : AtMost {x : Place | x ∈ ElemPl w ⟨outside i bs ow k, l⟩ ∧ t = .pending x.expr x.frame}
      1 := AtMost.sub_one fun x hx y hy => by
    obtain ⟨Ψ, e⟩ := x
    obtain ⟨Ψ', e'⟩ := y
    have h2 := hx.2.symm.trans hy.2
    simp only [Thunk.pending.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rfl
  refine (fams_le hR ha (fun ρ hρ => ?_) (fun f => famU_le (n := c.fe) hG
    fun ρ hρ b' hb' => h.fe rec hR ρ hρ.1 b' hb')).mono (fun _ h => h) (show 1 * c.fe + 1 ≤ 1 + c.fe by omega)
  obtain ⟨h1, h2⟩ := binder_famStep hk hb hL hρ
  exact ⟨h1, h2 hp⟩

/-- A projected instance belongs to a definition in the evidence of this
occurrence. A member at the same rank is read on a row. These facts require
only typing of the actual operand and hold in a captured frame. -/
theorem project_member_rank (H : TS.Hyp w A L) {Φ : Frame} {x : Expr} {l : Nat}
    {s : Finset Nat} {ty : Ty} {Γ : Scope} {ns : List Nat} {os : List (Nat × Nat)}
    {a : Ann} {j' : Instance}
    (hocc : OccR w.ctx.prog A Φ.instance.definition Γ ns os Φ.operators Φ.owner (.project x l s ty) a)
    (hF : FrameTyW w.ctx.prog A Φ Γ ns) (hj' : MayOut w ⟨Φ, x⟩ (.val (.inst j'))) :
    InstTyW w.ctx.prog A j' ∧ j'.definition ∈ s ∧
      ((A.member j'.definition l).rank < a.rank ∨
        (RowOfW w.ctx.prog Φ j' ∧ (A.member j'.definition l).rank ≤ a.rank)) := by
  have hr := hocc.ranked H.setup.planned.haccepted.hranked
  obtain ⟨ax, hp⟩ := one_part hr.length_eq
  have hmem : (x, ax) ∈ (Expr.project x l s ty).parts.zip a.parts := by simp [hp, Expr.parts]
  have hoccx := OccR.part hocc hmem rfl id
  have hPx : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ Φ.instance.definition Γ ns ax := ⟨hoccx.toOcc, hF⟩
  have hP0 : PlaceTyW w.ctx.prog A ⟨Φ, .project x l s ty⟩ Φ.instance.definition Γ ns a :=
    ⟨hocc.toOcc, hF⟩
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L _ Γ ns _ a H.setup hP0.1 id
  obtain ⟨T', -, hTP⟩ := Typed.principal hT
  have hx : Typed w.ctx.prog Γ x (.elem (.inst s)) := by
    cases hTP with
    | project he => exact he
  have hd := hr.project_inv
  have hv := TS.mayOut_ok H hj' (.inst j') rfl (inst_nr j') _ Γ ns ax hPx _ hx
  obtain ⟨hIT, hds⟩ : InstTyW w.ctx.prog A j' ∧ j'.definition ∈ s := by
    cases hv with
    | scalar h => cases j'; simp [Value.OfElem] at h
    | inst hi hs => exact ⟨hi, hs⟩
  refine ⟨hIT, hds, ?_⟩
  rcases hd _ hds with lower | ⟨hrow, hle⟩
  · exact Or.inl lower
  · have hv' := TS.mayOut_ok H hj' (.inst j') rfl (inst_nr j') _ Γ ns ax hPx _ hrow
    cases hv' with
    | scalar h => cases j'; simp [Value.OfElem] at h
    | row _ _ hR => exact Or.inr ⟨hR, hle⟩

/-- The count of the actual member read from a projection's receiver, before
the projection combines the counts of all possible receivers. -/
theorem project_member_count (F : FamWorld w A L) {Φ : Frame} {x : Expr} {l : Nat}
    {s : Finset Nat} {ty : Ty} {ops : List (Nat × Nat)} {a X : Ann} {E : Env} {ga : Prop}
    (S : Site w A Φ ops (.project x l s ty) a) (hX : NotAbove a X) (hE : EnvOK w A E Φ ops X ga)
    (j' : Instance) (hj' : MayOut w ⟨Φ,x⟩ (.val (.inst j'))) (D : Definition) (m : MemberDecl)
    (hD : w.ctx.prog.definitions[j'.definition]? = some D) (hm : D.member l = some m) :
    CntOK w ⟨j'.frame l,m.expr⟩ (projCnt A E l s a) := by
  obtain ⟨Γ,ns,hocc,hF⟩ := S.occ
  have H := F.hyp
  have hgx := (F.ranked.project (S.good id)).1
  have hGI := RKR.goodI_of (mayOutR H hj' hgx _ rfl)
  have hHI : HoldI (LegitA w A) j' := by
    have h := hold_mayOut worldCheck_legitA F.ranked hj' hgx S.lg
    cases (h : HoldV (LegitA w A) (.inst j')) with
    | inst h' => exact h'
  obtain ⟨hIT, hds, memberRank⟩ := project_member_rank H hocc hF hj'
  refine CntOK.mono ?_ (le_supOver hds)
  by_cases hlt : (A.member j'.definition l).rank < a.rank
  · simp only [hlt, ↓reduceIte]
    exact hE.low j' l D m hGI hIT hHI hD hm (lt_of_lt_of_le hlt hX.rank_le)
  · simp only [hlt, ↓reduceIte]
    obtain ⟨hR, hle⟩ := memberRank.resolve_left hlt
    exact hE.row j' l D m hR hGI hIT hHI hD hm (le_trans hle hX.rank_le)

/-- **The count bounds the place** at a site, in an environment that bounds what it reads: the
abstract count (`conc = false`) at every frame, the concrete one (`conc = true`) at a frame whose
binders are all elements (`Concrete`). -/
theorem cnt_structC (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) :
    ∀ (fuel : Nat) (conc : Bool) (e : Expr) (a : Ann) (E : Env) (Φ : Frame)
      (ops : List (Nat × Nat)) (X : Ann) (ga : Prop),
      SizeOf.sizeOf e < fuel → Site w A Φ ops e a → NotAbove a X → EnvOK w A E Φ ops X ga →
      (ga ∨ Inner w.ctx.prog A Φ.instance.definition e a) → (conc = true → Concrete Φ) →
      CntOK w ⟨Φ, e⟩ (cntF w.ctx.prog A N conc fuel E e a) := by
  have H := F.hyp
  intro fuel
  induction fuel with
  | zero => intro conc e a E Φ ops X ga hs; omega
  | succ k ih =>
  intro conc e a E Φ ops X ga hs S hX hE hga hcc
  obtain ⟨Γ, ns, hocc, hF⟩ := S.occ
  have hr := hocc.ranked H.setup.planned.haccepted.hranked
  have hkid : ∀ i p, e.parts[i]? = some p → Site w A Φ ops p (a.parts.getD i default) →
      CntOK w ⟨Φ, p⟩ (kidC w.ctx.prog A N conc k E e a i) := by
    intro i p hi Sp
    simp only [kidC, hi]
    exact ih conc p _ E Φ ops X ga (by
        have := Expr.sizeOf_lt_of_mem_parts (List.mem_of_getElem? hi); omega) Sp
      (Ranked.part_notAbove hr (part_mem H S hi) hX) hE (Or.inr (S.inner (part_mem H S hi))) hcc
  have hplain : e.bodyOp? = none → ¬ e.IsGiven → ∀ i p, e.parts[i]? = some p →
      CntOK w ⟨Φ, p⟩ (kidC w.ctx.prog A N conc k E e a i) :=
    fun hn hg i p hi => hkid i p hi (site_part S hn hg (part_mem H S hi))
  have hgood : ¬ e.IsSizeOf → GoodP w A ⟨Φ, e⟩ := S.good
  cases e with
  | boolean => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | number => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | text => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | unit => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | prim => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | range lo hi =>
    exact cntOK_range H (hgood id) (hplain rfl id 0 lo rfl) (hplain rfl id 1 hi rfl)
  | lower x => exact cntOK_bound H (hgood id) (Or.inl rfl) (hplain rfl id 0 x rfl)
  | upper x => exact cntOK_bound H (hgood id) (Or.inr rfl) (hplain rfl id 0 x rfl)
  | member => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | and => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | or => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | any => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | all => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | sum => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | unique => exact cntOK_scalar H (hgood id) trivial trivial le_rfl le_rfl
  | self => exact cntOK_self H (hgood id)
  | apply => exact cntOK_apply H (hgood id)
  | violate => exact cntOK_violate le_rfl le_rfl
  | sizeOf => exact cntOK_sizeOf le_rfl le_rfl
  | list es ty =>
    exact cntOK_list F (hgood id) (kidC w.ctx.prog A N conc k E (.list es ty) a)
      (fun i e' hi => hplain rfl id i e' hi)
  | append x y =>
    exact cntOK_append F (hgood id) (hplain rfl id 0 x rfl) (hplain rfl id 1 y rfl)
  | filter l c =>
    obtain ⟨al, ab, hp⟩ := two_parts hr.length_eq
    exact cntOK_subOf F rfl (hgood id)
      (hkid 0 l rfl (by rw [hp]; exact site_operand S rfl hp))
  | sort l c dir =>
    obtain ⟨al, ab, hp⟩ := two_parts hr.length_eq
    exact cntOK_subOf F rfl (hgood id)
      (hkid 0 l rfl (by rw [hp]; exact site_operand S rfl hp))
  | top l c => exact cntOK_subOf F rfl (hgood id) (hplain rfl id 0 l rfl)
  | index l => exact cntOK_subOf F rfl (hgood id) (hplain rfl id 0 l rfl)
  | first l => exact cntOK_pick F rfl (hgood id) (hplain rfl id 0 l rfl)
  | last l => exact cntOK_pick F rfl (hgood id) (hplain rfl id 0 l rfl)
  | lookup t ks => exact cntOK_pick F rfl (hgood id) (hplain rfl id 0 t rfl)
  | find l c =>
    obtain ⟨al, ab, hp⟩ := two_parts hr.length_eq
    exact cntOK_pick F rfl (hgood id) (hkid 0 l rfl (by rw [hp]; exact site_operand S rfl hp))
  | choose d bs ty =>
    refine cntOK_choose F (hgood id) (kidC w.ctx.prog A N conc k E (.choose d bs ty) a)
      (hplain rfl id 0 d rfl) (fun i b hb => hplain rfl id (2 * i + 2) b.2 ?_)
    rw [choose_parts, hb]
    rfl
  | «name» l =>
    have hbel : (A.member Φ.instance.definition l).Below X := by
      have hb := hr.name_inv
      cases hF with
      | mk _ _ hd => rw [hd]; exact below_notAbove hb hX
    refine cntOK_name F (hgood id) (fun D m hD hm => ?_)
    show CntOK w _ (E.low E.d l)
    rw [hE.d]
    exact hE.nm l D m hD hm hbel
  | binder j =>
    obtain ⟨i, bs, ow⟩ := Φ
    cases hk : bs[j]? with
    | none => exact cntOK_binder_none F (hgood id) hk (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    | some bj =>
      obtain ⟨⟨t, pos⟩, op⟩ := bj
      have hL : LegitBind w (outside i bs ow j) op t pos := by
        cases S.lg with
        | mk _ _ hbind => exact hbind j _ hk
      obtain ⟨l, b, hb, -⟩ := id hL
      have hop := hE.ops j t pos op l b hk hb fun r hr' => by
        have h1 := Ranked.binder_inv hr hr'
        unfold NotAbove at hX
        unfold NotAboveP
        omega
      cases conc with
      | false => exact cntOK_binder F (hgood id) hk hb hL hop
      | true =>
        exact cntOK_binderC F (hgood id) hk hb hL (hcc rfl _ (List.mem_of_getElem? hk)) hop
  | given l fb =>
    have hroot := infra.occGivenRoot w.ctx A L _ Γ ns l fb a H.setup hocc.toOcc
    obtain ⟨-, -, ha, -⟩ := hroot
    have hga' : ga := hga.resolve_right fun hin => inner_not_given H.setup hin
    have hA : ∀ x Ψ, Φ.instance.argument l = some (.pending x Ψ) →
        CntOK w ⟨Ψ, x⟩ (E.arg E.d l) := by
      intro x Ψ hx
      rw [hE.d]
      exact hE.arg hga' l x Ψ hx (ha ▸ hX.rank_le)
    cases fb with
    | none =>
      have := cntOK_given F (hgood id) (K₀ := Cnt.zero) N (fun f hf => by cases hf) hA
        (fun n h => hN _ n h)
      rw [← hE.d] at this
      exact this
    | some f =>
      obtain ⟨pa, hp⟩ := one_part hr.length_eq
      have h0 := hkid 0 f rfl (by rw [hp]; exact site_fallback S hp)
      have := cntOK_given F (hgood id) N (fun f' hf => by cases hf; exact h0) hA
        (fun n h => hN _ n h)
      rw [← hE.d] at this
      exact this
  | project x l s ty =>
    exact cntOK_project F (hgood id) (hplain rfl id 0 x rfl) (project_member_count F S hX hE)
  | map l b =>
    obtain ⟨al, ab, hp⟩ := two_parts hr.length_eq
    have hk0 := hkid 0 l rfl (by rw [hp]; exact site_operand S rfl hp)
    obtain ⟨-, hbb, Eel, T₀, hT, -, -⟩ :=
      hr.body_inv (rfl : (Expr.map l b).bodyOp? = some (l, b)) hp
    have hPl : PlaceTyW w.ctx.prog A ⟨Φ, l⟩ Φ.instance.definition Γ ns al :=
      ⟨(OccR.operand hocc rfl hp).toOcc, hF⟩
    have hlen : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
        ts.length ≤ (a.parts.getD 0 default).length := by
      intro v ts hl hv
      rw [hp]
      exact (TS.valTyW_elems (TS.mayOut_ok H hl v rfl (TS.not_rigid_of_asList hv) _ Γ
        ns al hPl _ hT) hv).1
    have hB : ∀ (c' : Bool) t pos, BodyFrame w Φ l t pos →
        GoodP w A ⟨Φ.extend (.map l b) t pos, b⟩ → (c' = true → Concrete (Φ.extend (.map l b) t pos)) →
        CntOK w ⟨Φ.extend (.map l b) t pos, b⟩
          (cntF w.ctx.prog A N c' k (E.push (kidC w.ctx.prog A N conc k E (.map l b) a 0)) b
            (a.parts.getD 1 default)) := by
      intro c' t pos hbf hgb hc'
      rw [hp]
      exact (ih c' b ab _ _ _ X ga (by simp only [Expr.map.sizeOf_spec] at hs; omega)
        (site_body F S rfl hp hbf hgb) (NotAbove.of_below hbb hX)
        (envOK_push hE rfl (fun _ => hk0) t pos)
        (Or.inr (by simpa using S.inner (p := b) (pa := ab) (by simp [hp, Expr.parts]))) hc')
    exact cntOK_map2 F (hgood id) hlen
      (fun t j hbf hgb => hB conc t (j + 1) hbf hgb fun h => concrete_extend (hcc h) (by omega))
      (fun t hbf hgb => hB false t 0 hbf hgb (fun h => by cases h))
  | product l b =>
    obtain ⟨al, ab, hp⟩ := two_parts hr.length_eq
    have hk0 := hkid 0 l rfl (by rw [hp]; exact site_operand S rfl hp)
    obtain ⟨-, hbb, Eel, T₀, hT, -, -⟩ :=
      hr.body_inv (rfl : (Expr.product l b).bodyOp? = some (l, b)) hp
    have hPl : PlaceTyW w.ctx.prog A ⟨Φ, l⟩ Φ.instance.definition Γ ns al :=
      ⟨(OccR.operand hocc rfl hp).toOcc, hF⟩
    have hlen : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts →
        ts.length ≤ (a.parts.getD 0 default).length := by
      intro v ts hl hv
      rw [hp]
      exact (TS.valTyW_elems (TS.mayOut_ok H hl v rfl (TS.not_rigid_of_asList hv) _ Γ
        ns al hPl _ hT) hv).1
    have hB : ∀ (c' : Bool) t pos, BodyFrame w Φ l t pos →
        GoodP w A ⟨Φ.extend (.product l b) t pos, b⟩ →
        (c' = true → Concrete (Φ.extend (.product l b) t pos)) →
        CntOK w ⟨Φ.extend (.product l b) t pos, b⟩
          (cntF w.ctx.prog A N c' k (E.push (kidC w.ctx.prog A N conc k E (.product l b) a 0)) b
            (a.parts.getD 1 default)) := by
      intro c' t pos hbf hgb hc'
      rw [hp]
      exact (ih c' b ab _ _ _ X ga (by simp only [Expr.product.sizeOf_spec] at hs; omega)
        (site_body F S rfl hp hbf hgb) (NotAbove.of_below hbb hX)
        (envOK_push hE rfl (fun _ => hk0) t pos)
        (Or.inr (by simpa using S.inner (p := b) (pa := ab) (by simp [hp, Expr.parts]))) hc')
    exact cntOK_product F (hgood id) hk0 hlen
      (fun t j hbf hgb => hB conc t (j + 1) hbf hgb fun h => concrete_extend (hcc h) (by omega))
      (fun t hbf hgb => hB false t 0 hbf hgb (fun h => by cases h))

/-- **The abstract count bounds the place** at a site, in an environment that bounds what it
reads. -/
theorem cnt_struct (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) :
    ∀ (fuel : Nat) (e : Expr) (a : Ann) (E : Env) (Φ : Frame) (ops : List (Nat × Nat)) (X : Ann)
      (ga : Prop),
      SizeOf.sizeOf e < fuel → Site w A Φ ops e a → NotAbove a X → EnvOK w A E Φ ops X ga →
      (ga ∨ Inner w.ctx.prog A Φ.instance.definition e a) →
      CntOK w ⟨Φ, e⟩ (cntF w.ctx.prog A N false fuel E e a) :=
  fun fuel e a E Φ ops X ga hs S hX hE hga =>
    cnt_structC F N hN fuel false e a E Φ ops X ga hs S hX hE hga (fun h => by cases h)

end Lemma.Link.RoomCount.CntS
