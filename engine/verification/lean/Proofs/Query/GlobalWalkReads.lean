module

public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.Query.WalkChildren

/-! **What the global reads of a `given` are** (`GlobalRead`), as the global walk of `world.rs` finds
them: an instance that `AInstanceAt` reaches has own places (`Own`), the sizes of the units of
`nameable_units` at its site and the lists of rows whose definition leads to such a unit, and
children (`GChild`), the instances one part below it whose definition leads to such a unit. A place
is read exactly when it is an own place of a reached instance, or on the way to one that has an own
place (`globalRead_iff`). So the steps of a walk that reaches every child read exactly the global
reads (`walk_exact`). -/

@[expose] public section

open Classical

namespace Lemma.Link.Globals

open Lemma.Ir Lemma.Ir.Hnf Lemma.Ir.Closure Lemma.Link.QueryWorld Lemma.Link.WorldEnsure
  Lemma.Link.Walk

/-! ## The units that a value of a shape names -/

/-- **A value of a shape names what an amount of the dimension of its type names.** -/
theorem names_amount {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal} (h : Shape c d l T rv) :
    ∀ {f : Key × Nat × Nat × Int}, rv.Names f → ∃ dim n fs, amountDim T = some dim ∧
      Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs) ∧ f ∈ fs := by
  induction h with
  | @amount n fs dim hn hf hu hd =>
    intro f hnm
    cases hnm with
    | amount hm => exact ⟨dim, n, fs, rfl, .amount hn hf hu hd, hm⟩
  | @range r a b _ _ iha ihb =>
    intro f hnm
    have key : ∀ {dim : Dimension}, amountDim (.elem r.elem) = some dim →
        amountDim (.elem (.range r)) = some dim := by
      intro dim h
      rcases r with _ | ⟨_ | dm⟩ <;>
        simp_all [amountDim, amountElemDim, RangeOf.elem]
    cases hnm with
    | rangeLo h =>
      obtain ⟨dim, n, fs, h1, h2, h3⟩ := iha h
      exact ⟨dim, n, fs, key h1, h2, h3⟩
    | rangeHi h =>
      obtain ⟨dim, n, fs, h1, h2, h3⟩ := ihb h
      exact ⟨dim, n, fs, key h1, h2, h3⟩
  | @list e items _ _ ih =>
    intro f hnm
    cases hnm with
    | item hx h =>
      obtain ⟨dim, n, fs, h1, h2, h3⟩ := ih _ hx h
      exact ⟨dim, n, fs, by simpa [amountDim] using h1, h2, h3⟩
  | _ => intro f hnm; cases hnm

/-- **The dimension of an amount of the shape of a member is in the span of the dimensions of the
measures of `nameable_units`** (the forward direction of `nameable_iff`, without a row key). -/
theorem nuGate_member (c : Ctx) {d l : Nat} {dim : Dimension} {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)}
    (hsh : Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs)) :
    member (unitVectors c.prog c.ann d l dim) (unitTarget c.prog c.ann d l dim) = true := by
  have hms := mem_unitMeasures c d l
  unfold unitVectors unitTarget
  rw [member_iff_width _ _ (unitAxes c.prog c.ann d l dim).length (by simp), range_get_eq_rowSet,
    vec_axes]
  have hrow : ∀ m ∈ unitMeasures c.prog c.ann d l, dense (unitAxes c.prog c.ann d l dim)
      (c.prog.dim m) ∈ rowSet (unitAxes c.prog c.ann d l dim).length
        ((unitMeasures c.prog c.ann d l).map fun m =>
          (unitAxes c.prog c.ann d l dim).map fun i => c.prog.dim m i) := by
    intro m hm
    exact ⟨_, List.mem_map_of_mem hm, vec_axes _ _⟩
  generalize unitAxes c.prog c.ann d l dim = ax at hrow ⊢
  cases hsh with
  | amount h hf hu hd =>
    rw [← hd, Program.factorsDim]
    clear hd hf
    induction fs with
    | nil => simp
    | cons f fs ih =>
      rw [List.map_cons, List.sum_cons, map_add, map_smul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        (ih fun g hg => hu g (by simp [hg]))
      obtain ⟨dd, e, h1, h2, h3⟩ := hu f (by simp)
      exact hrow _ ((hms _).2 ⟨_, _, dd, e, h1, h2, h3⟩)

section

variable {w : World} {d l : Nat}

/-- A value of the shape of a type of amounts names what an amount of its dimension names: the
amount itself, a range of it to itself, or a list of these. -/
theorem amount_names {T : Ty} {dim : Dimension} (hT : amountDim T = some dim) {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)} {f : Key × Nat × Nat × Int}
    (hsh : Shape w.ctx d l (.elem (.measure (.dimension dim))) (.amount n fs))
    (hf : ReqVal.Names (.amount n fs) f) : ∃ rv, Shape w.ctx d l T rv ∧ rv.Names f := by
  have elem : ∀ e : Elem, amountElemDim e = some dim →
      ∃ rv, Shape w.ctx d l (.elem e) rv ∧ rv.Names f ∧ e.NoInstance := by
    intro e he
    rcases e with _ | _ | _ | ⟨_ | dm⟩ | ⟨_ | ⟨_ | dm⟩⟩ | _ | _ <;>
      simp only [amountElemDim, reduceCtorEq, Option.some.injEq] at he
    · subst he
      exact ⟨_, hsh, hf, trivial⟩
    · subst he
      exact ⟨.range _ _, .range (r := .measure (.dimension dm)) hsh hsh, .rangeLo hf, trivial⟩
  rcases T with e | e | ⟨_, _⟩
  · obtain ⟨rv, h1, h2, -⟩ := elem e hT
    exact ⟨rv, h1, h2⟩
  · obtain ⟨rv, h1, h2, h3⟩ := elem e hT
    exact ⟨.list [rv], .list h3 (by simpa using h1), .item (List.mem_singleton_self _) h2⟩
  · simp [amountDim] at hT

/-- A unit that a value of the shape of the member `l` of the definition `d` names. -/
def Named (w : World) (d l : Nat) (f : Key × Nat × Nat × Int) : Prop :=
  ∃ D m rv, w.ctx.prog.definitions[d]? = some D ∧ D.member l = some m ∧
    Shape w.ctx d l m.ty rv ∧ rv.Names f

/-- **A unit that a value of the shape names is nameable**, and there are units (`NUGate`). -/
theorem Named.units {f : Key × Nat × Nat × Int} (h : Named w d l f) :
    NUGate w.ctx.prog w.ctx.ann d l ∧ ∃ dd, w.ctx.evidence.site f.1 = some dd ∧
      (dd, f.2.1, f.2.2.1) ∈ nameableUnits w.ctx.prog w.ctx.ann d l := by
  obtain ⟨D, m, rv, hD, hm, hsh, hn⟩ := h
  obtain ⟨dim, n, fs, hdim, hsh', hf⟩ := names_amount hsh hn
  refine ⟨⟨D, m, dim, hD, hm, hdim, nuGate_member w.ctx hsh'⟩, ?_⟩
  cases hsh' with
  | amount _ _ hu _ =>
    obtain ⟨dd, e, h1, h2, h3⟩ := hu f hf
    exact ⟨dd, h1, (mem_nameableUnits w.ctx d l _).mpr ⟨f.1, ⟨dd, e, h1, h2, h3⟩, h1⟩⟩

/-- **A nameable unit is named by a value of the shape**, when an amount of the shape exists. -/
theorem named_of_nameable (hg : Gate w.ctx d l) {p : Key} {m u : Nat}
    (h : Nameable w.ctx d l p m u) : Named w d l (p, m, u, 0) := by
  obtain ⟨D, mm, dim, hD, hmm, hdim, n, fs, hsh⟩ := hg
  obtain ⟨dd, e, h1, h2, h3⟩ := h
  cases hsh with
  | amount hq hf hu hd =>
    have hsh' : Shape w.ctx d l (.elem (.measure (.dimension dim)))
        (.amount n (fs ++ [(p, m, u, 0)])) := by
      refine .amount hq (by simp) ?_ ?_
      · intro f' hf'
        rcases List.mem_append.mp hf' with hf' | hf'
        · exact hu f' hf'
        · rw [List.mem_singleton.mp hf']
          exact ⟨dd, e, h1, h2, h3⟩
      · rw [← hd]
        simp [Program.factorsDim]
    obtain ⟨rv, h4, h5⟩ := amount_names hdim hsh' (.amount (f := (p, m, u, 0)) (by simp))
    exact ⟨D, mm, rv, hD, hmm, h4, h5⟩

end

/-! ## What a reached instance reads -/

/-- From the sites of the definition `f` a site of a unit that a value of the shape of the member
`l` of the definition `d` may name is reached. -/
abbrev LeadsTo (w : World) (d l f : Nat) : Prop := Leads w.ctx (OpenUnits w.ctx d l) f

/-- The own places of an instance: the sizes of its units, and its lists of rows on a way to a
unit. -/
def Own (w : World) (d l : Nat) (I : Instance) (σ : Place) : Prop :=
  (∃ m u, (I.definition, m, u) ∈ nameableUnits w.ctx.prog w.ctx.ann d l ∧
    σ = ⟨I.sizeFrame, .sizeOf m u⟩) ∨
  ∃ lab f D m, SiteEdge w.ctx I.definition (.label lab) f ∧ LeadsTo w d l f ∧
    w.ctx.prog.definitions[I.definition]? = some D ∧ D.member lab = some m ∧
    w.RowsRead I lab m ∧ σ = ⟨I.frame lab, m.expr⟩

/-- The instance `J` one part below the instance `I` whose definition leads to a unit, and the place
that the step to it reads. -/
def GChild (w : World) (d l : Nat) (I J : Instance) (ρ : Place) : Prop :=
  (∃ n f, SiteEdge w.ctx I.definition (.application n) f ∧ LeadsTo w d l f ∧
    AppChild w I.path I n J ρ) ∨
  ∃ lab f, SiteEdge w.ctx I.definition (.label lab) f ∧ LeadsTo w d l f ∧
    RowChild w I.path I lab none J ρ

variable {w : World} {d l : Nat}

theorem siteEdge_label_ty {d l f : Nat} {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[d]? = some D) (hm : D.member l = some m)
    (h : SiteEdge w.ctx d (.label l) f) :
    m.expr.IsGiven ∧ (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) := by
  rcases h with ⟨n, la, args, h, -⟩ | ⟨l', D', m', h, hD', hm', hg, ht⟩
  · cases h
  · cases h
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact ⟨hg, ht⟩

theorem siteEdge_label_inj {d l f f' : Nat} (h : SiteEdge w.ctx d (.label l) f)
    (h' : SiteEdge w.ctx d (.label l) f') : f' = f := by
  have h0 := h
  rcases h0 with ⟨n, la, args, h0, -⟩ | ⟨l0, D, m, h0, hD, hm, -, ht⟩
  · cases h0
  · cases h0
    obtain ⟨-, ht'⟩ := siteEdge_label_ty hD hm h'
    rcases ht with h1 | h1 <;> rcases ht' with h2 | h2 <;> rw [h1] at h2 <;> simp at h2 <;> omega

theorem siteEdge_app_inj {d n f f' : Nat} (h : SiteEdge w.ctx d (.application n) f)
    (h' : SiteEdge w.ctx d (.application n) f') : f' = f := by
  rcases h with ⟨n1, la, args, h1, h2⟩ | ⟨l0, D, m, h1, -⟩
  · cases h1
    rcases h' with ⟨n2, la', args', h3, h4⟩ | ⟨l0, D, m, h3, -⟩
    · cases h3
      rw [h2] at h4
      cases h4
      rfl
    · cases h3
  · cases h1

/-- A child of a reached instance is reached by one more step. -/
theorem GChild.reach (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {κ : Key}
    {I J : Instance} {rs : List Place} {ρ : Place} (hi : AInstanceAt w κ I rs)
    (h : GChild w d l I J ρ) : AInstanceAt w J.path J (rs ++ [ρ]) := by
  have hκ := hi.path_eq
  subst hκ
  rcases h with ⟨n, f, -, -, la, e, he, hm, hp, rfl⟩ | ⟨lab, f, -, -, D, m, j, hD, hm, hr, he, hp, -, rfl⟩
  · rw [hp]
    exact ainst_app.mpr ⟨I, rs, la, e, hi, he, hm, hp, rfl⟩
  · rw [hp]
    exact (ainst_row hP hI).mpr ⟨I, rs, D, m, hi, hD, hm, hr, he, hp, rfl⟩

/-- A reached instance with an own place is of a definition that leads to a unit. -/
theorem Own.leads {I : Instance} {σ : Place} (h : Own w d l I σ) : LeadsTo w d l I.definition := by
  rcases h with ⟨m, u, h, -⟩ | ⟨lab, f, D, m, he, hl, -⟩
  · exact .here ((openUnits_iff w.ctx d l _).mpr ⟨_, h, rfl⟩)
  · exact .edge he hl

/-- **The global reads of the member**: the own places of the reached instances, and the places on
the way to one that has an own place. -/
theorem globalRead_iff (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake)
    (hg : Gate w.ctx d l) (ρ : Place) : GlobalRead w d l ρ ↔
      ∃ κ I rs σ, AInstanceAt w κ I rs ∧ Own w d l I σ ∧ (ρ ∈ rs ∨ ρ = σ) := by
  have hsr := Ctx.sitesRight w.ctx
  constructor
  · rintro ⟨D, m, rv, f, rs, hD, hm, hsh, hn, hu, hρ⟩
    obtain ⟨-, dd, hs, hmem⟩ := Named.units ⟨D, m, rv, hD, hm, hsh, hn⟩
    rcases (unitReads_iff hP hI).mp ⟨rs, hu, hρ⟩ with ⟨I, rs, hi, hρ⟩ |
      ⟨q, lab, j, rest, I, rs, D', m', hq, hi, hD', hm', hr, hρ⟩
    · have := ainst_site hP hI hi
      rw [hs] at this
      cases this
      exact ⟨f.1, I, rs, _, hi, Or.inl ⟨_, _, hmem, rfl⟩, hρ⟩
    · have hsf := (hsr _ _).mp hs
      rw [hq] at hsf
      obtain ⟨d0, f0, h1, h2, h3⟩ := site_row_prefix hsf
      have hd : d0 = I.definition := Site.unique h1 ((hsr _ _).mp (ainst_site hP hI hi))
      subst hd
      have hL : LeadsTo w d l f0 := leads_prefix hsf
        (.here ((openUnits_iff w.ctx d l dd).mpr ⟨_, hmem, rfl⟩)) _ _ h2 (List.prefix_append _ _)
      exact ⟨q, I, rs, _, hi, Or.inr ⟨lab, f0, D', m', h3, hL, hD', hm', hr, rfl⟩,
        by simpa using hρ⟩
  · rintro ⟨κ, I, rs, σ, hi, ho, hρ⟩
    have hs := ainst_site hP hI hi
    rcases ho with ⟨m, u, hmem, rfl⟩ | ⟨lab, f, D', m', he, hL, hD', hm', hr, rfl⟩
    · obtain ⟨p, ⟨dd, e, h1, h2, h3⟩, h4⟩ := (mem_nameableUnits w.ctx d l _).mp hmem
      rw [h1] at h4
      cases h4
      obtain ⟨D, mm, rv, hD, hmm, hsh, hn⟩ := named_of_nameable hg (p := κ) ⟨_, e, hs, h2, h3⟩
      obtain ⟨rs', hu, hρ'⟩ := (unitReads_iff (f := (κ, m, u, 0)) hP hI).mpr
        (Or.inl ⟨I, rs, hi, hρ⟩)
      exact ⟨D, mm, rv, _, rs', hD, hmm, hsh, hn, hu, hρ'⟩
    · obtain ⟨hgv, hty⟩ := siteEdge_label_ty hD' hm' he
      have hsite : Site w.ctx.prog w.ctx.evidence (κ ++ [.label lab, .position 1]) f :=
        .row ((hsr _ _).mp hs) hD' hm' hgv hty (le_refl 1)
      obtain ⟨rest, dd, h1, p0, m, u, ⟨dd0, e, h2, h3, h4⟩, h5⟩ := leads_site hL hsite
      rw [h2] at h5
      cases h5
      obtain ⟨D, mm, rv, hD, hmm, hsh, hn⟩ := named_of_nameable hg
        (p := κ ++ [.label lab, .position 1] ++ rest) ⟨_, e, (hsr _ _).mpr h1, h3, h4⟩
      obtain ⟨rs', hu, hρ'⟩ := (unitReads_iff
        (f := (κ ++ [.label lab, .position 1] ++ rest, m, u, 0)) hP hI).mpr
        (Or.inr ⟨κ, lab, 1, rest, I, rs, D', m', rfl, hi, hD', hm', hr, by simpa using hρ⟩)
      exact ⟨D, mm, rv, _, rs', hD, hmm, hsh, hn, hu, hρ'⟩

/-! ## The steps of the walk -/

/-- **What the global walk gives**: instances `Is` that `AInstanceAt` reaches, the root first, with
steps `E` (parent, child, the place read): each to a child, and one to every child. -/
structure WalkOk (w : World) (d l : Nat) (Is : List Instance) (E : Nat → Nat → Place → Prop) :
    Prop where
  root : Is[0]? = some (.mk w.ctx.prog.root [] [])
  reach : ∀ (k : Nat) I, Is[k]? = some I → ∃ κ rs, AInstanceAt w κ I rs
  sound : ∀ k x ρ, E k x ρ → ∃ I J, Is[k]? = some I ∧ Is[x]? = some J ∧ GChild w d l I J ρ
  complete : ∀ (k : Nat) I J ρ, Is[k]? = some I → GChild w d l I J ρ →
    ∃ x, E k x ρ ∧ Is[x]? = some J

/-- The instances on a way to one that has an own place. -/
inductive Wants (w : World) (d l : Nat) (Is : List Instance) (E : Nat → Nat → Place → Prop) :
    Nat → Prop where
  | own {k : Nat} {I : Instance} {σ : Place} (hI : Is[k]? = some I) (h : Own w d l I σ) :
      Wants w d l Is E k
  | step {k x : Nat} {ρ : Place} (h : E k x ρ) (hx : Wants w d l Is E x) : Wants w d l Is E k

theorem Wants.own_below (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake)
    {Is : List Instance} {E : Nat → Nat → Place → Prop} (W : WalkOk w d l Is E) {k : Nat}
    (h : Wants w d l Is E k) : ∀ {I κ rs}, Is[k]? = some I → AInstanceAt w κ I rs →
      ∃ κ' J rs' σ, AInstanceAt w κ' J (rs ++ rs') ∧ Own w d l J σ := by
  induction h with
  | own h1 h2 =>
    intro I κ rs h3 hi
    rw [h1] at h3
    cases h3
    exact ⟨κ, _, [], _, by simpa using hi, h2⟩
  | step h1 _ ih =>
    intro I κ rs h3 hi
    obtain ⟨I', J, h4, h5, hc⟩ := W.sound _ _ _ h1
    rw [h4] at h3
    cases h3
    obtain ⟨κ', J', rs', σ, h6, h7⟩ := ih h5 (hc.reach hP hI hi)
    exact ⟨κ', J', _, σ, by rw [List.append_assoc] at h6; exact h6, h7⟩

/-- The part from a reached instance to the one at an application of it is a site edge. -/
theorem edge_app (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {p : Key} {i J : Instance}
    {n : Nat} {rs rs' : List Place} (hi : AInstanceAt w p i rs)
    (hJ : AInstanceAt w (p ++ [.application n]) J rs') :
    SiteEdge w.ctx i.definition (.application n) J.definition := by
  have hsr := Ctx.sitesRight w.ctx
  rcases site_snoc_inv ((hsr _ _).mp (ainst_site hP hI hJ)) with
    ⟨n', d0, la, args, h1, h2, h3⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
  · cases h1
    cases Site.unique h2 ((hsr _ _).mp (ainst_site hP hI hi))
    exact Or.inl ⟨n, la, args, rfl, h3⟩
  · cases h1

/-- The part from a reached instance to a row of it is a site edge. -/
theorem edge_row (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {p : Key} {i J : Instance}
    {lab k : Nat} {rs rs' : List Place} (hi : AInstanceAt w p i rs)
    (hJ : AInstanceAt w (p ++ [.label lab, .position k]) J rs') :
    SiteEdge w.ctx i.definition (.label lab) J.definition := by
  have hsr := Ctx.sitesRight w.ctx
  have hs := (hsr _ _).mp (ainst_site hP hI hJ)
  obtain ⟨d0, f, h1, h2, h3⟩ := site_row_prefix (rest := []) (by simpa using hs)
  cases Site.unique h1 ((hsr _ _).mp (ainst_site hP hI hi))
  cases Site.unique h2 hs
  exact h3

/-- A child of an instance that the walk meets is met, with the places on the way to it. -/
theorem WalkOk.child {Is : List Instance} {E : Nat → Nat → Place → Prop} (W : WalkOk w d l Is E)
    {k : Nat} {i J : Instance} {rs : List Place} {ρ : Place} (hk : Is[k]? = some i)
    (hw : Wants w d l Is E k → ∀ ρ ∈ rs, ∃ k x, E k x ρ ∧ Wants w d l Is E x)
    (hc : GChild w d l i J ρ) : ∃ x : Nat, Is[x]? = some J ∧
      (Wants w d l Is E x → ∀ ρ' ∈ rs ++ [ρ], ∃ k x, E k x ρ' ∧ Wants w d l Is E x) := by
  obtain ⟨x, hx, hJ⟩ := W.complete k i J ρ hk hc
  refine ⟨x, hJ, fun hwx ρ' hρ' => ?_⟩
  rcases List.mem_append.mp hρ' with h | h
  · exact hw (.step hx hwx) ρ' h
  · rw [List.mem_singleton.mp h]
    exact ⟨k, x, hx, hwx⟩

/-- A reached instance whose definition leads to a unit is met, and when it is on a way to one with
an own place, the walk reads the places on the way to it. -/
theorem walk_reach (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake)
    {Is : List Instance} {E : Nat → Nat → Place → Prop} (W : WalkOk w d l Is E) {κ : Key}
    {I : Instance} {rs : List Place} (h : AInstanceAt w κ I rs)
    (hL : LeadsTo w d l I.definition) : ∃ k : Nat, Is[k]? = some I ∧
      (Wants w d l Is E k → ∀ ρ ∈ rs, ∃ k x, E k x ρ ∧ Wants w d l Is E x) :=
  match h with
  | .root => ⟨0, W.root, by simp⟩
  | .app hi he hm hp => by
    have hedge := edge_app hP hI hi (.app hi he hm hp)
    obtain ⟨k, hk, hw⟩ := walk_reach hP hI W hi (.edge hedge hL)
    refine W.child hk hw (Or.inl ⟨_, _, hedge, hL, _, _, he, hm, ?_, rfl⟩)
    rw [hi.path_eq]; exact hp
  | .row hi hD hmm hr ht hf hp => by
    have hedge := edge_row hP hI hi (.row hi hD hmm hr ht hf hp)
    obtain ⟨k, hk, hw⟩ := walk_reach hP hI W hi (.edge hedge hL)
    obtain ⟨-, dd, -, -, rfl⟩ := row_ready hP hI hi (ainst_site hP hI hi) hD hmm hr ht hf hp
    obtain ⟨x, h1, h2⟩ := W.child hk hw
      (Or.inr ⟨_, _, hedge, hL, _, _, _, hD, hmm, hr, ht, by rw [hi.path_eq]; exact hp, by simp,
        rfl⟩)
    exact ⟨x, h1, by simpa [Thunk.reads] using h2⟩
termination_by structural h

/-- **The global walk reads the global reads**: the own places of the instances it meets, and what
its steps to instances on a way to one with an own place read. -/
theorem walk_exact (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake)
    (hg : Gate w.ctx d l) {Is : List Instance} {E : Nat → Nat → Place → Prop}
    (W : WalkOk w d l Is E) (ρ : Place) : GlobalRead w d l ρ ↔
      (∃ (k : Nat) (I : Instance), Is[k]? = some I ∧ Own w d l I ρ) ∨
        ∃ k x, E k x ρ ∧ Wants w d l Is E x := by
  rw [globalRead_iff hP hI hg]
  constructor
  · rintro ⟨κ, I, rs, σ, hi, ho, hρ⟩
    obtain ⟨k, hk, h⟩ := walk_reach hP hI W hi ho.leads
    rcases hρ with hρ | rfl
    · exact Or.inr (h (.own hk ho) ρ hρ)
    · exact Or.inl ⟨k, I, hk, ho⟩
  · rintro (⟨k, I, hk, ho⟩ | ⟨k, x, hE, hw⟩)
    · obtain ⟨κ, rs, hi⟩ := W.reach k I hk
      exact ⟨κ, I, rs, ρ, hi, ho, Or.inr rfl⟩
    · obtain ⟨I, J, h1, h2, hc⟩ := W.sound _ _ _ hE
      obtain ⟨κ, rs, hi⟩ := W.reach k I h1
      obtain ⟨κ', J', rs', σ, h3, h4⟩ := hw.own_below hP hI W h2 (hc.reach hP hI hi)
      exact ⟨κ', J', _, σ, h3, h4, Or.inl (by simp)⟩

end Lemma.Link.Globals
