module

public import Proofs.QueryAbsStepSim
public import Proofs.QueryTwoPin

/-! Witness sufficiency for the `given` of a key that the request supplies
(`Step.givenSupplied`), in the widening world, and with no premise on the request in the accepting
world (whose request supplies nothing).

- `rows_pinned`: a `given` whose request gives rows has, in the widening world, the rows as its one
  outcome (no `present` source, no violation, no other value).
- `row_pinned`: so has the list place that `InstanceAt.row` reads on a path the request makes.
- `witness_memo_keep`: the memo of witnesses keeps an outcome that is itself a witness.
- `instanceAt_cov`, `pathRead_cov`, `pathsReadW_cov`, `readsSup_cov`: over such a memo the reads of
  a supplied value are the same, the instances and paths the same, the outcome of the same class.
- `witness_sufficient_widening`, `witness_sufficient_accepting`: Witness sufficiency for every searched rule. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide QueryTwo QuerySimGiven

/-! ## A list of rows that the request gives is pinned -/

section Pinned

variable {c : Ctx} {A : Annotations} {L : Limits} {Ch : Place → Prop}

theorem not_supplies (hS : Setup c A L) {Φ : Frame} {l n : Nat}
    (hr : c.req (Φ.keyOf l) = some (.rows n)) : ¬ (c.wideningCh A L Ch).Supplies Φ l := by
  rintro ⟨k, hk, hok⟩
  have h0 := no_zero_of_req ⟨L.rows, hS.intake⟩ (k := Φ.keyOf l) (by rw [hr]; simp)
  rw [Key.eq_of_matches h0 hk] at hok
  have hn : c.req (Φ.keyOf l) = none := hok.1
  rw [hn] at hr
  cases hr

theorem not_unsettled (hS : Setup c A L) {Φ : Frame} {l n : Nat}
    (hr : c.req (Φ.keyOf l) = some (.rows n)) (T : Ty) :
    ¬ (c.wideningCh A L Ch).Unsettled Φ l T := by
  rintro (hs | ⟨rv, f, hr', -, hf, -⟩)
  · exact not_supplies hS hr hs
  · change c.req _ = _ at hr'
    rw [hr] at hr'
    cases hr'
    cases hf

/-- **Rows are pinned**: in the widening world, a `given` that no argument binds and whose request
gives rows has the rows as its only outcome. -/
theorem rows_pinned (hS : Setup c A L) {Φ : Frame} {l n : Nat} {D : Definition} {m : MemberDecl}
    {dd : Nat} (hb : Φ.instance.argument l = none) (hr : c.req (Φ.keyOf l) = some (.rows n))
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) {π : Place} {o : Outcome}
    (h : MayOut (c.wideningCh A L Ch) π o) :
    ∀ fb, π = ⟨Φ, .given l fb⟩ → o = .val (.list (rowsOf dd Φ.instance.path l n)) := by
  have hr' : c.req (Φ.instance.path ++ [.label l]) = some (.rows n) := hr
  match h with
  | .step hA _ =>
    intro fb hπ
    subst hπ
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | givenBound hb' _ => rw [hb] at hb'; cases hb'
      | givenSupplied _ hD' hm' hr'' hsup =>
        change c.prog.definitions[Φ.instance.definition]? = some _ at hD'
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        change c.req _ = _ at hr''
        rw [hr'] at hr''
        cases hr''
        rcases hT with hT | hT <;> rw [hT] at hsup
        · cases hsup with
          | wrong hw => exact absurd Shape.rowsInst hw
          | rowsInst hS' =>
            rw [Finset.singleton_inj.mp hS']
            rfl
        · cases hsup with
          | wrong hw => exact absurd Shape.rowsRow hw
          | rowsRow => rfl
      | givenFallback _ hr'' _ =>
        change c.req _ = _ at hr''
        rw [hr'] at hr''
        cases hr''
      | givenPresent _ hr'' =>
        change c.req _ = _ at hr''
        rw [hr'] at hr''
        cases hr''
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    | supplied _ hD' hm' hs _ =>
      change c.prog.definitions[Φ.instance.definition]? = some _ at hD'
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact absurd hs (not_unsettled hS hr _)
    | openReads _ _ _ hs _ _ _ => exact absurd hs (not_supplies hS hr)
  | .free h₁ hp _ =>
    intro fb hπ
    rw [rows_pinned hS hb hr hD hm hT h₁ fb hπ] at hp
    exact absurd hp (val_notPresent _)
  | .split h₁ h₂ hne _ =>
    intro fb hπ
    rw [rows_pinned hS hb hr hD hm hT h₁ fb hπ, rows_pinned hS hb hr hD hm hT h₂ fb hπ] at hne
    exact absurd rfl hne.1
  | .opened _ hD' hm' hs _ =>
    intro fb hπ
    simp only [Place.mk.injEq, Expr.given.injEq] at hπ
    obtain ⟨rfl, rfl, -⟩ := hπ
    change c.prog.definitions[_]? = some _ at hD'
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact absurd hs (not_unsettled hS hr _)
  | .unknown he _ =>
    intro fb hπ
    subst hπ
    obtain ⟨k, hk, -⟩ := he
    cases hk
  | .element .. =>
    intro fb hπ
    simp at hπ
  | .pick hx _ _ _ _ =>
    intro fb hπ
    simp only [Place.mk.injEq] at hπ
    obtain ⟨-, rfl⟩ := hπ
    simp [Expr.picksFrom?] at hx
  | .pickFree hx _ _ _ =>
    intro fb hπ
    simp only [Place.mk.injEq] at hπ
    obtain ⟨-, rfl⟩ := hπ
    simp [Expr.picksFrom?] at hx
  | .product .. =>
    intro fb hπ
    simp at hπ
  | .changing hb' _ _ =>
    intro fb hπ
    simp only [Place.mk.injEq] at hπ
    obtain ⟨-, rfl⟩ := hπ
    simp [Expr.bodyOp?] at hb'
termination_by structural h

/-- **The list of a row is pinned**: the list place that `InstanceAt.row` reads on a path that the
request makes has, in the widening world, its list as its only outcome. -/
theorem row_pinned (hS : Setup c A L) {M : Memo} {p : Key} {i : Instance} {rs : List Place}
    {l k : Nat} {D : Definition} {m : MemberDecl} {ts : List Thunk}
    (hi : InstanceAt c M p i rs) (hmade : c.PathMade (p ++ [.label l, .position (k + 1)]))
    (hv : ∀ r ∈ rs, ∀ x, M r = some x → MayOut (c.wideningCh A L Ch) r x)
    (hD : c.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
    (hm : MayOut (c.wideningCh A L Ch) ⟨i.frame l, m.expr⟩ (.val (.list ts))) :
    ∀ o, MayOut (c.wideningCh A L Ch) ⟨i.frame l, m.expr⟩ o → o = .val (.list ts) := by
  obtain ⟨-, -, -, hsite, hargs⟩ := instanceAt_pin_aux hS Ch hi hi (pathMade_prefix hmade rfl) hv hv
  obtain ⟨n, hn, -, -⟩ := hmade p l (k + 1) [] (by simp)
  have hpath : i.path = p := InstanceAt.path_eq hi
  obtain ⟨p', l', d', D', m', hk, hs', hD', hm', hg, -, hseal⟩ :=
    hS.intake.1 _ (by rw [hn]; simp)
  obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hpp hl
  rw [hsite] at hs'
  cases hs'
  rw [hD] at hD'
  cases hD'
  rw [hmm] at hm'
  cases hm'
  obtain ⟨fb, hfb⟩ := given_label hS.planned hD hmm hg
  have hb : i.argument l = none := hargs l hseal
  have hkey : c.req ((i.frame l).keyOf l) = some (.rows n) := by
    show c.req (i.path ++ [.label l]) = _
    rw [hpath]
    exact hn
  rw [hfb] at hm ⊢
  obtain ⟨dd, hT, hts⟩ := rows_invC hS hm rfl hb hkey hD hmm (by simp [Value.asList?])
  intro o ho
  rw [rows_pinned (Φ := i.frame l) hS hb hkey hD hmm hT ho fb rfl, ← hts]

end Pinned

/-! ## A memo of witnesses that keeps the witnesses -/

/-- `M'` keeps at each place of `rs` the outcome of `M` there when it is itself a witness. -/
def MKeep (c : Ctx) (R : Place → ARec) (m : Mode) (M M' : Memo) (rs : List Place) : Prop :=
  ∀ ρ ∈ rs, ∀ x, M ρ = some x → x ∈ witnesses c ρ (R ρ).rep m → M' ρ = some x

/-- **One witness per place, kept**: as `witness_memo`, and an outcome that is a witness is its own
witness. -/
theorem witness_memo_keep {w : World} (c : Ctx) (R : Place → ARec) (m : Mode) (hm : m ≠ .values)
    {M : Memo} {rs : List Place} (hV : Valid w M rs) (hA : ∀ ρ ∈ rs, ARec.Rep w ρ (R ρ)) :
    ∃ M', MCov m M M' rs ∧ WitMemo c R m rs M' ∧ MKeep c R m M M' rs := by
  have key : ∀ ρ, ∃ y : Option Outcome,
      (ρ ∈ rs → ∀ x, M ρ = some x → ∃ x', y = some x' ∧ WCov x x' ∧
        (m = .cond → ∀ b, x = .val (.bool b) → x' = x)) ∧
      (ρ ∈ rs → ∀ x', y = some x' → x' ∈ witnesses c ρ (R ρ).rep m) ∧
      (ρ ∈ rs → ∀ x, M ρ = some x → x ∈ witnesses c ρ (R ρ).rep m → y = some x) := by
    intro ρ
    by_cases h : ρ ∈ rs ∧ ∃ x, M ρ = some x
    · obtain ⟨hρ, x, hx⟩ := h
      by_cases hw : x ∈ witnesses c ρ (R ρ).rep m
      · refine ⟨some x, fun _ x' hx' => ?_, fun _ x' hx' => ?_, fun _ x' hx' _ => ?_⟩
        · rw [hx] at hx'
          cases hx'
          exact ⟨_, rfl, WCov.same, fun _ _ _ => rfl⟩
        · cases hx'
          exact hw
        · rw [hx] at hx'
          cases hx'
          rfl
      · obtain ⟨o, ho, hc, hb⟩ :=
          witness_cover (hA ρ hρ) (hV ρ hρ x hx) m (fun h => absurd h hm) c
        refine ⟨some o, fun _ x' hx' => ?_, fun _ x' hx' => ?_, fun _ x' hx' hw' => ?_⟩
        · rw [hx] at hx'
          cases hx'
          exact ⟨o, rfl, hc, hb⟩
        · cases hx'
          exact ho
        · rw [hx] at hx'
          cases hx'
          exact absurd hw' hw
    · refine ⟨none, fun hρ x hx => absurd ⟨hρ, x, hx⟩ h, fun _ x' hx' => ?_,
        fun hρ x hx _ => absurd ⟨hρ, x, hx⟩ h⟩
      cases hx'
  choose M' hM' using key
  exact ⟨M', fun ρ hρ x hx => (hM' ρ).1 hρ x hx, fun ρ hρ x' hx' => (hM' ρ).2.1 hρ x' hx',
    fun ρ hρ x hx hw => (hM' ρ).2.2 hρ x hx hw⟩

/-- **Strict operators** keep the class, when the outcome over the first operands is a rigid value
or a list when it is a value. -/
theorem strict_cov_of {os os' : List Outcome} (hc : List.Forall₂ WCov os os')
    {f : List Value → Option Outcome} {o : Outcome}
    (hf : ∀ v, o = .val v → v.Rigid ∨ v.IsListLike)
    (ho : strict os f = some o) : ∃ o', strict os' f = some o' ∧ WCov o o' := by
  by_cases h' : os'.all Outcome.IsVal = true
  · rw [f2_isVal hc h'] at ho
    exact ⟨o, ho, WCov.same⟩
  · obtain ⟨o', ho', hon', hp'⟩ := combined_some h'
    have hs' : strict os' f = some o' := by
      unfold strict
      rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
      exact ho'
    refine ⟨o', hs', ?_⟩
    by_cases h : os.all Outcome.IsVal = true
    · have hp : o'.HasPresent := by
        obtain ⟨x', hx', hxn'⟩ := not_all_val h'
        exact hp'.mpr ⟨x', hx', all_val_present hc h hx' hxn'⟩
      cases o with
      | val v => exact WCov.present (Or.inr ⟨v, rfl, hf v rfl⟩) hp
      | violation S hS => exact WCov.present (Or.inl (fun v h => by cases h)) hp
    · unfold strict at ho
      rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at ho
      exact combined_cov hc ho ho'

/-! ## The reads of a supplied value, in the widening world -/

section Supplied

variable {c : Ctx} {A : Annotations} {L : Limits} {Ch : Place → Prop} {R : Place → ARec}
  {M M' : Memo} {rs₀ : List Place}

/-- **Instances**: over a memo of witnesses that keeps the witnesses, an instance at a path that
the request makes is found by the same reads. -/
theorem instanceAt_cov (hS : Setup c A L)
    (hA : ∀ ρ ∈ rs₀, ARec.Rep (c.wideningCh A L Ch) ρ (R ρ))
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : MKeep c R .pass M M' rs₀) {p : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M p i rs) : (∀ ρ ∈ rs, ρ ∈ rs₀) → c.PathMade p → InstanceAt c M' p i rs := by
  induction h with
  | root hq => exact fun _ _ => InstanceAt.root hq
  | app hi he hM hp hq ih =>
    intro hs hm
    obtain ⟨x', hx', hc, -⟩ := hC _ (hs _ (by simp)) _ hM
    rw [wcov_inst hc] at hx'
    exact InstanceAt.app (ih (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
      (pathMade_prefix hm hq)) he hx' hp hq
  | @row q p i r l k D m ts t rs rt hi hD hmm hM ht hF hp hq ih =>
    intro hs hm
    have hsi : ∀ ρ ∈ rs, ρ ∈ rs₀ := fun ρ hρ => hs ρ (by simp [hρ])
    have hρ : (⟨i.frame l, m.expr⟩ : Place) ∈ rs₀ := hs _ (by simp)
    have hmade : c.PathMade (p ++ [.label l, .position (k + 1)]) := by
      rw [← hq]
      exact hm
    have hpin := row_pinned hS hi hmade (fun r hr x hx => hV r (hsi r hr) x hx) hD hmm
      (hV _ hρ _ hM)
    have hrep := hA _ hρ
    have hL := (hrep.lists _ ⟨ts, rfl⟩).mp (hV _ hρ _ hM)
    have hmem : Outcome.val (.list ts) ∈
        witnesses c ⟨i.frame l, m.expr⟩ (R ⟨i.frame l, m.expr⟩).rep .pass := by
      rcases hr : (R ⟨i.frame l, m.expr⟩).rep with q' | r' | ⟨f, q'⟩
      · obtain ⟨o, ho, hop⟩ := hrep.top.mp ⟨q', hr⟩
        rw [hpin o ho] at hop
        exact absurd hop (val_notPresent _)
      · rw [hr] at hL
        exact hL.elim
      · rw [hr] at hL
        exact parts_mem (a := .plain f q') (list_mem hL)
    have hM' := hK _ hρ _ hM hmem
    obtain ⟨o', hF', hc⟩ := forces_cov hC hF (fun ρ h => hs ρ (by simp [h]))
    rw [wcov_inst hc] at hF'
    exact InstanceAt.row (ih hsi (pathMade_prefix hm hq)) hD hmm hM' ht hF' hp hq

/-- **A path**: what a path gives is read by the same places and is the same. -/
theorem pathRead_cov (hS : Setup c A L)
    (hA : ∀ ρ ∈ rs₀, ARec.Rep (c.wideningCh A L Ch) ρ (R ρ))
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : MKeep c R .pass M M' rs₀) {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) : PathRead c M' q o rs := by
  cases h with
  | inst hi hm => exact PathRead.inst (instanceAt_cov hS hA hV hC hK hi hs hm) hm
  | missing hi hm hD hmm hg hb hr hq hM =>
    rename_i p i rest l j D m rs
    have hρ : (⟨i.frame l, m.expr⟩ : Place) ∈ rs₀ := hs _ (by simp)
    have hrep := hA _ hρ
    obtain ⟨p', hp'⟩ := hrep.top.mpr
      ⟨_, hV _ hρ _ hM, presentWitness_hasPresent c ⟨i.frame l, m.expr⟩⟩
    have hmem : c.raise (i.frame l) .present ∈
        witnesses c ⟨i.frame l, m.expr⟩ (R ⟨i.frame l, m.expr⟩).rep .pass := by
      rw [hp']
      exact present_mem (by simp)
    exact PathRead.missing
      (instanceAt_cov hS hA hV hC hK hi (fun ρ h => hs ρ (List.mem_append_left _ h)) hm)
      hm hD hmm hg hb hr hq (hK _ hρ _ hM hmem)

/-- **Paths**: the outcomes of the paths an amount names are read by the same places and are the
same. -/
theorem pathsReadW_cov (hS : Setup c A L)
    (hA : ∀ ρ ∈ rs₀, ARec.Rep (c.wideningCh A L Ch) ρ (R ρ))
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : MKeep c R .pass M M' rs₀) {wv : Outcome} {qs : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c M wv qs os rs) :
    (∀ ρ ∈ rs, ρ ∈ rs₀) → PathsReadW c M' wv qs os rs := by
  induction h with
  | nil => exact fun _ => PathsReadW.nil
  | read hok h _ ih =>
    intro hs
    exact PathsReadW.read hok
      (pathRead_cov hS hA hV hC hK h (fun ρ hρ => hs ρ (List.mem_append_left _ hρ)))
      (ih (fun ρ hρ => hs ρ (List.mem_append_right _ hρ)))
  | wrong hw _ ih => exact fun hs => PathsReadW.wrong hw (ih hs)

mutual

/-- **A supplied value**: over a memo of witnesses that keeps the witnesses, a supplied value is
read by the same places and gives an outcome of the same class. -/
theorem readsSup_cov (hS : Setup c A L)
    (hA : ∀ ρ ∈ rs₀, ARec.Rep (c.wideningCh A L Ch) ρ (R ρ))
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : MKeep c R .pass M M' rs₀) {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (hi : Φ.instance = i)
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) :
    ∃ o', ReadsSup c M' Φ i l Tm T rv rs o' ∧ WCov o o' := by
  have H : TS.Hyp (c.wideningCh A L Ch) A L := ⟨hS, rfl⟩
  match h with
  | .wrong hw => exact ⟨_, ReadsSup.wrong hw, WCov.same⟩
  | .bool => exact ⟨_, ReadsSup.bool, WCov.same⟩
  | .num hq => exact ⟨_, ReadsSup.num hq, WCov.same⟩
  | .text ht => exact ⟨_, ReadsSup.text ht, WCov.same⟩
  | .amount hsh hj hg ho =>
    have hj' := pathsReadW_cov hS hA hV hC hK hj (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨osS', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    obtain ⟨o', ho', hco⟩ := strict_cov_of
      (List.rel_append (List.forall₂_same.mpr (fun _ _ => WCov.same)) hc)
      (fun v hv => Or.inl (TS.GivenP.readsSup_elem_rigid H (ReadsSup.amount hsh hj hg ho) hi v hv)) ho
    exact ⟨o', ReadsSup.amount hsh hj' hg' ho', hco⟩
  | .ratio hsh ho => exact ⟨_, ReadsSup.ratio hsh ho, WCov.same⟩
  | .range hsh ha hb ho =>
    obtain ⟨oa', ha', hca⟩ :=
      readsSup_cov hS hA hV hC hK hi ha (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨ob', hb', hcb⟩ :=
      readsSup_cov hS hA hV hC hK hi hb (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    obtain ⟨o', ho', hco⟩ := strict_cov_of (.cons hca (.cons hcb .nil))
      (fun v hv => Or.inl (TS.GivenP.readsSup_elem_rigid H (ReadsSup.range hsh ha hb ho) hi v hv)) ho
    exact ⟨o', ReadsSup.range hsh ha' hb' ho', hco⟩
  | .list hsh hI ho =>
    obtain ⟨os', hI', hc⟩ := readsItems_cov hS hA hV hC hK hi hI hs
    obtain ⟨o', ho', hco⟩ := strict_cov hc
      (fun vs v hv => by
        cases hv
        exact Or.inr ⟨_, rfl⟩) ho
    exact ⟨o', ReadsSup.list hsh hI' ho', hco⟩
  | .rowsInst hS' => exact ⟨_, ReadsSup.rowsInst hS', WCov.same⟩
  | .rowsRow => exact ⟨_, ReadsSup.rowsRow, WCov.same⟩
termination_by structural h

/-- **The items of a supplied list**: read by the same places, each of the same class. -/
theorem readsItems_cov (hS : Setup c A L)
    (hA : ∀ ρ ∈ rs₀, ARec.Rep (c.wideningCh A L Ch) ρ (R ρ))
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : MKeep c R .pass M M' rs₀) {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {xs : List ReqVal} {rs : List Place} {os : List Outcome} (hi : Φ.instance = i)
    (h : ReadsItems c M Φ i l Tm e xs rs os) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) :
    ∃ os', ReadsItems c M' Φ i l Tm e xs rs os' ∧ List.Forall₂ WCov os os' := by
  match h with
  | .nil => exact ⟨[], ReadsItems.nil, List.Forall₂.nil⟩
  | .cons hx hr =>
    obtain ⟨o', hx', hc⟩ :=
      readsSup_cov hS hA hV hC hK hi hx (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨os', hr', hcs⟩ :=
      readsItems_cov hS hA hV hC hK hi hr (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    exact ⟨o' :: os', ReadsItems.cons hx' hr', List.Forall₂.cons hc hcs⟩
termination_by structural h

end

end Supplied

/-! ## Witness sufficiency for every searched rule -/

/-- **Witness sufficiency (`witness_sufficient`)**, widening world: for `AStep.step` at a searched place, over places
with exact records, a step over a memo of outcomes of the world has a memo of witnesses (one per
place, in the mode of the rule) over which the step reads the same places and gives an outcome of
the same class, within the depth limit. -/
theorem witness_sufficient_widening {c : Ctx} {A : Annotations} {L : Limits} {Ch : Place → Prop}
    (hS : Setup c A L) (R : Place → ARec) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) (hd : o.DepthLE (c.wideningCh A L Ch).depthLimit)
    (hV : Valid (c.wideningCh A L Ch) M rs)
    (hA : ∀ ρ ∈ rs, ARec.Rep (c.wideningCh A L Ch) ρ (R ρ)) (hk : Searched π.expr) :
    ∃ M' o', WitMemo c R (modeOf π.expr) rs M' ∧ Step c M' π rs o' ∧ WCov o o' ∧
      o'.DepthLE (c.wideningCh A L Ch).depthLimit := by
  have hm : modeOf π.expr ≠ .values := by
    obtain ⟨Φ, e⟩ := π
    cases e <;> simp [modeOf]
  obtain ⟨M', hC, hW, hK⟩ := witness_memo_keep c R _ hm hV hA
  obtain ⟨o', hs, hc⟩ := step_cov h hk (fun {Φ l fb Tm rv o} hπ _ hR => by
    rw [hπ] at hC hK
    exact readsSup_cov hS hA hV hC hK rfl hR (fun ρ hρ => hρ)) hC
  exact ⟨M', o', hW, hs, hc, wcov_depth hc _ hd⟩

/-- **Witness sufficiency (`witness_sufficient`)**, a world whose request supplies nothing (the accepting world):
as `witness_sufficient_widening`. -/
theorem witness_sufficient_accepting {w : World} (hnone : ∀ k, w.ctx.req k = none)
    (c : Ctx) (R : Place → ARec) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M π rs o) (hd : o.DepthLE w.depthLimit) (hV : Valid w M rs)
    (hA : ∀ ρ ∈ rs, ARec.Rep w ρ (R ρ)) (hk : Searched π.expr) :
    ∃ M' o', WitMemo c R (modeOf π.expr) rs M' ∧ Step w.ctx M' π rs o' ∧ WCov o o' ∧
      o'.DepthLE w.depthLimit := by
  have hm : modeOf π.expr ≠ .values := by
    obtain ⟨Φ, e⟩ := π
    cases e <;> simp [modeOf]
  obtain ⟨M', hC, hW⟩ := witness_memo c R _ hm hV hA
  obtain ⟨o', hs, hc⟩ := step_cov h hk (fun _ hr _ => by
    rw [hnone] at hr
    cases hr) hC
  exact ⟨M', o', hW, hs, hc, wcov_depth hc _ hd⟩

theorem acceptingCh_req (c : Ctx) (A : Annotations) (L : Limits) (Ch : Place → Prop) (k : Key) :
    (c.acceptingCh A L Ch).ctx.req k = none := rfl

end AbsStep

end Lemma.Ir
