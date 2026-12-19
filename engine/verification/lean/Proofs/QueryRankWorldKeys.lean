module
public import Proofs.QueryRankWorldBase

/-! The read group: forcing a thunk below a place,
the member that a projection reads, the members of the key of an instance that `unique` and `index`
read, the keys that the world rule `keys` reads (`RKR.Keys`, `RKR.keys_nil`, `RKR.keys_cons`,
`RKR.keys_none`) and the table that `unique` and `index` give. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## Values, thunks and frames -/

/-- An element of a list value below a place is below it. -/
theorem RKR.goodT_asList {κ : Place} {v : Value} {ts : List Thunk} {t : Thunk}
    (hv : GoodV w A κ v) (ha : v.asList? = some ts) (ht : t ∈ ts) : GoodT w A κ t := by
  cases hv with
  | list h =>
    simp only [Value.asList?, Option.some.injEq] at ha
    subst ha
    exact h t ht
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at ha
    subst ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.inst (hi r hr))
  | _ => simp [Value.asList?] at ha

/-- The instance of a value below a place is good. -/
theorem RKR.goodI_of {κ : Place} {j : Instance} (h : GoodV w A κ (.inst j)) : GoodI w A j := by
  cases h with
  | inst h => exact h

theorem RKR.goodI_rows {i : Instance} (h : GoodI w A i) : Key.rows i.path ≤ w.rowDepth := by
  cases h with
  | mk hr _ _ _ => exact hr

theorem RKR.goodI_zero {i : Instance} (h : GoodI w A i) :
    i.path.head? = some (.position 0) → w.Rows := by
  cases h with
  | mk _ hz _ _ => exact hz

theorem RKR.goodF_inst {Φ : Frame} (h : GoodF w A Φ) : GoodI w A Φ.instance := by
  cases h with
  | mk hi _ => exact hi

/-- A row one deeper passes through one more row. -/
theorem RKR.rows_row (p : Key) (a b : Nat) :
    Key.rows (p ++ [.label a, .position b]) = Key.rows p + 1 := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

/-- What a thunk below `κ` reads is below every place above `κ`. -/
theorem RKR.reads_lt {κ π : Place} {t : Thunk} (ht : GoodT w A κ t) (hlt : μ w A κ < μ w A π) :
    ∀ r ∈ t.reads, GoodP w A r ∧ μ w A r < μ w A π := by
  intro r hr
  cases ht with
  | ready => simp [Thunk.reads] at hr
  | pending hg hle =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact ⟨hg, lt_of_le_of_lt hle hlt⟩

/-- Forcing a thunk below `κ`, read by a place `π` above `κ`: its reads are below `π`, and so are the
values it gives. -/
theorem RKR.forces {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome} {κ π : Place}
    (h : Forces M t rt o) (ht : GoodT w A κ t) (hlt : μ w A κ < μ w A π)
    (hM : ∀ r ∈ rt, ∀ o', M r = some o' → RKOut w A r o') :
    (∀ r ∈ rt, GoodP w A r ∧ μ w A r < μ w A π) ∧ OutRk w A π o := by
  cases h with
  | ready =>
    cases ht with
    | ready hv =>
      exact ⟨fun r hr => by simp at hr, fun v' hv' => by cases hv'; exact hv.mono (le_of_lt hlt)⟩
  | pending hM' =>
    cases ht with
    | pending hg hle =>
      have hl := lt_of_le_of_lt hle hlt
      refine ⟨fun r hr => ?_, OutRk.mono (hM _ (by simp) _ hM' hg) (le_of_lt hl)⟩
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨hg, hl⟩

/-- The outcomes that `Gets` reads are those of its places. -/
theorem RKR.gets_mem {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ o ∈ os, ∃ p ∈ ps, M p = some o := by
  induction h with
  | nil => simp
  | cons hM _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, List.mem_cons_self, hM⟩
    · obtain ⟨p, hp, h⟩ := ih o ho
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

/-! ## A projection -/

/-- The operand of a good projection is good and below it. -/
theorem RKR.project_operand (H : TS.Hyp w A) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) :
    GoodP w A ⟨Φ, e⟩ ∧ μ w A ⟨Φ, e⟩ < μ w A ⟨Φ, .project e l ds ty⟩ := by
  obtain ⟨ht, -⟩ := hg.inv
  have h := part_lt H (p := e) (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) (by simp) ht
    (not_leaf (by simp) (by simp [Expr.IsGiven]))
  exact ⟨goodP_same hg h.1, h.2⟩

/-- In a world that gives no row that its request does not make, no good instance is one of the rows
that a request may yet give. -/
theorem RKR.not_rowPath (H : RHyp w A) {j : Instance} (hj : GoodI w A j) : j.path ≠ rowPath :=
  fun hp => H.norows (RKR.goodI_zero hj (by rw [hp]; rfl))

/-- The member that a good projection reads in a good instance that its operand may be is good and
below it: of a lower rank, or of a rank that is not higher in a row of the instance of the frame,
one row deeper, so with fewer rows left. -/
theorem RKR.project_lt (H : TS.Hyp w A) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} {j : Instance} {D : Definition} {m : MemberDecl}
    (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hjI : GoodI w A j) (hD : w.ctx.prog.definitions[j.definition]? = some D)
    (hm : D.member l = some m)
    (hrow : (∃ (d : Nat) (Γ : Scope) (ops : List (Nat × Nat)) (a : Ann) (dd : Nat),
      d = Φ.instance.definition ∧ OccR w.ctx.prog A d Γ ops Φ.operators Φ.owner e a ∧
      FrameTyW w.ctx.prog A Φ Γ ∧ Typed w.ctx.prog Γ e (.elem (.row dd))) → j.path ≠ rowPath) :
    GoodP w A ⟨j.frame l, m.expr⟩ ∧ μ w A ⟨j.frame l, m.expr⟩ < μ w A ⟨Φ, .project e l ds ty⟩ := by
  have hR := H.setup.planned.hranked
  obtain ⟨ht, -⟩ := hg.inv
  have hO := TS.mayOut_ok H hj
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => TS.rigid_not_inst h0 j rfl
  have hfacts : ∀ r l', TiedW w A ⟨Φ, .project e l ds ty⟩ r l' →
      InstTyW w.ctx.prog A j ∧ ((A.member j.definition l).rank < r ∨
        (RowOfW w.ctx.prog Φ j ∧ j.path ≠ rowPath ∧ (A.member j.definition l).rank ≤ r)) := by
    intro r l' h
    obtain ⟨d, Γ, ops, a, hd, hocc, hF, h1, -⟩ := tiedW_inv (by simp) h
    have hP : PlaceTyW w.ctx.prog A ⟨Φ, .project e l ds ty⟩ d Γ a := ⟨hocc.toOcc, hF⟩
    obtain ⟨pa, hpa⟩ := TS.occ_part H hP.1 rfl (by simp [Expr.IsGiven])
      (show e ∈ (Expr.project e l ds ty).parts by simp [Expr.parts])
    obtain ⟨pr, hpr⟩ := (hocc.ranked hR).exists_part
      (show e ∈ (Expr.project e l ds ty).parts by simp [Expr.parts])
    have hoe := OccR.part hocc hpr.1 rfl (by simp [Expr.IsGiven])
    have hPe : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ pa := ⟨hpa, hF⟩
    obtain ⟨T0, hT0⟩ := TS.typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | project hT1 _ _ =>
      obtain ⟨j', hj', hi, S, hS, hjS⟩ := TS.outOK_elem_val hO hrig hPe hT1
      cases hj'
      simp only [Elem.instDefs, Option.some.injEq] at hS
      subst hS h1
      refine ⟨hi, ?_⟩
      rcases (hocc.ranked hR).project_inv _ hjS with h' | ⟨hty, h'⟩
      · exact Or.inl h'
      · have hv := hO _ rfl hrig d Γ pa hPe _ hty
        cases hv with
        | row _ _ hr' => exact Or.inr ⟨hr', hrow ⟨d, Γ, ops, pr, _, hd, hoe, hF, hty⟩, h'⟩
        | scalar h0 => exact absurd (TS.ofElem_rigid _ _ h0) hrig
  obtain ⟨r0, l0, h0⟩ := ht
  obtain ⟨hgm, htm⟩ := member_good H hjI (hfacts r0 l0 h0).1 hD hm
  refine ⟨hgm, mu_lt ⟨r0, l0, h0⟩ (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_⟩
  refine ⟨_, _, htm, ?_⟩
  rcases (hfacts r l' h).2 with h' | ⟨hrow, hnr, h'⟩
  · exact Or.inl h'
  · rcases Nat.lt_or_ge (A.member j.definition l).rank r with h'' | h''
    · exact Or.inl h''
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      rcases hrow with ⟨D', m', jj, -, -, -, hjeq⟩ | hjeq
      swap
      · exact absurd (by rw [hjeq]; rfl) hnr
      have hpath : j.path = Φ.instance.path ++ [.label m'.label, .position jj] := by
        rw [hjeq]; rfl
      have hrj := RKR.goodI_rows hjI
      rw [hpath, RKR.rows_row] at hrj
      show w.rowDepth - Key.rows j.path < w.rowDepth - Key.rows Φ.instance.path
      rw [hpath, RKR.rows_row]
      omega

/-! ## The keys of `unique` and `index` -/

/-- A member of the key of a good instance of the definitions of the elements of the list of a good
`unique` or `index` is good and below it (`Ranked.keyed`). -/
theorem RKR.keyPlace_lt (H : TS.Hyp w A) {Φ : Frame} {x l : Expr} {j : Instance}
    {ps : List Place} {p : Place} (hg : GoodP w A ⟨Φ, x⟩) (hx : x = .unique l ∨ x = .index l)
    (hjI : GoodI w A j)
    (hjs : ∀ (d : Nat) (Γ : Scope) (pa : Ann) (E : Elem),
      PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ pa → Typed w.ctx.prog Γ l (.list E) →
      InstTyW w.ctx.prog A j ∧ ∀ s, E.instDefs = some s → j.definition ∈ s)
    (hk : keyPlaces w.ctx.prog j = some ps) (hp : p ∈ ps) :
    GoodP w A p ∧ μ w A p < μ w A ⟨Φ, x⟩ := by
  have hR := H.setup.planned.hranked
  obtain ⟨ht, -⟩ := hg.inv
  have hse : ∀ m u, x ≠ .sizeOf m u := by rcases hx with rfl | rfl <;> simp
  have hn : x.bodyOp? = none := by rcases hx with rfl | rfl <;> rfl
  have hgv : ¬ x.IsGiven := by rcases hx with rfl | rfl <;> simp [Expr.IsGiven]
  have hmemp : l ∈ x.parts := by rcases hx with rfl | rfl <;> simp [Expr.parts]
  have hfacts : ∀ r l', TiedW w A ⟨Φ, x⟩ r l' → InstTyW w.ctx.prog A j ∧
      ∀ D, w.ctx.prog.definitions[j.definition]? = some D → ∀ k ∈ D.key,
        (A.member j.definition k).rank < r := by
    intro r l' h
    obtain ⟨d, Γ, ops, a, -, hocc, hF, h1, -⟩ := tiedW_inv hse h
    obtain ⟨E, s, hT, hs, hkr⟩ := (hocc.ranked hR).keyed_inv hx
    obtain ⟨pa, hpa⟩ := TS.occ_part H hocc.toOcc hn hgv hmemp
    obtain ⟨hi, hjs'⟩ := hjs d Γ pa E ⟨hpa, hF⟩ hT.1
    subst h1
    exact ⟨hi, hkr j.definition (hjs' s hs)⟩
  obtain ⟨r0, l0, h0⟩ := ht
  obtain ⟨D, k, m, hD, hkD, hkm, rfl⟩ := Lemma.Ir.keyPlaces_mem hk hp
  obtain ⟨hgm, htm⟩ := member_good H hjI (hfacts r0 l0 h0).1 hD hkm
  refine ⟨hgm, mu_lt ⟨r0, l0, h0⟩ (not_leaf (by rcases hx with rfl | rfl <;> simp) hgv)
    fun r l' h => ⟨_, _, htm, Or.inl ((hfacts r l' h).2 D hD k hkD)⟩⟩

/-- The members of the key of a good instance that an element of the list of a good `unique` or
`index` may force to are good and below it. -/
theorem RKR.keyPlaces_elem (H : TS.Hyp w A) {Φ : Frame} {x l : Expr} {t : Thunk} {j : Instance}
    {ps : List Place} {p : Place} (hg : GoodP w A ⟨Φ, x⟩) (hx : x = .unique l ∨ x = .index l)
    (ht : ElemFrom w ⟨Φ, l⟩ t) (hj : ForceOut w t (.val (.inst j))) (hjI : GoodI w A j)
    (hk : keyPlaces w.ctx.prog j = some ps) (hp : p ∈ ps) :
    GoodP w A p ∧ μ w A p < μ w A ⟨Φ, x⟩ := by
  refine RKR.keyPlace_lt H hg hx hjI (fun d Γ pa E hP hT => ?_) hk hp
  have hel : ThunkTyW w.ctx.prog A Φ t (.elem E) := TS.elemFrom_ok H ht d Γ pa hP _ hT
  exact TS.inst_fact (TS.forceOut_ok H hj _ rfl (fun h0 => Value.Rigid.ne_inst h0 j rfl) Φ _ hel)

/-- What the world rule `keys` reads and gives, for elements below `κ` read by a place `π` above `κ`
whose good instances that elements may force to have the members of their keys good and below `π`.
The premise is on the instances of the elements, not on every instance among the outcomes: an
instance that is a value of a member of a key need not have its key below `π`. -/
def RKR.Keys (w : World) (A : Annotations) (ts : List Thunk) (rs : List Place)
    (os : List Outcome) : Prop :=
  ∀ κ π : Place, μ w A κ < μ w A π → (∀ t ∈ ts, GoodT w A κ t) →
    (∀ t ∈ ts, ∀ j, ForceOut w t (.val (.inst j)) → GoodI w A j → ∀ ps,
      keyPlaces w.ctx.prog j = some ps → ∀ p ∈ ps, GoodP w A p ∧ μ w A p < μ w A π) →
    (∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π) ∧ ∀ x ∈ os, OutRk w A π x

theorem RKR.keys_nil : RKR.Keys w A [] [] [] :=
  fun _ _ _ _ _ => ⟨by simp, by simp⟩

theorem RKR.keys_cons {t : Thunk} {rest : List Thunk} {j : Instance} {ps rr : List Place}
    {oks os : List Outcome} (h : ForceOut w t (.val (.inst j)))
    (hR : RKForce w A t (.val (.inst j))) (hp : keyPlaces w.ctx.prog j = some ps)
    (hl : oks.length = ps.length)
    (hkR : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → RKOut w A p x)
    (hrR : RKR.Keys w A rest rr os) :
    RKR.Keys w A (t :: rest) (t.reads ++ ps ++ rr) (.val (.inst j) :: (oks ++ os)) := by
  intro κ π hlt hts hkp
  have ht := hts t List.mem_cons_self
  have hjI : GoodI w A j := RKR.goodI_of (hR κ ht _ rfl)
  have hps := hkp t List.mem_cons_self j h hjI ps hp
  obtain ⟨ih1, ih2⟩ := hrR κ π hlt (fun t' h' => hts t' (List.mem_cons_of_mem _ h'))
    (fun t' h' => hkp t' (List.mem_cons_of_mem _ h'))
  refine ⟨fun r hr => ?_, fun x hx => ?_⟩
  · simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact RKR.reads_lt ht hlt r hr
    · exact hps r hr
    · exact ih1 r hr
  · rcases List.mem_cons.mp hx with rfl | hx
    · intro v hv
      cases hv
      exact .inst hjI
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hx
        have hn' : n < ps.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hn).1
        have hpn : ps[n]? = some ps[n] := List.getElem?_eq_getElem hn'
        obtain ⟨hgp, hlp⟩ := hps _ (List.mem_of_getElem? hpn)
        exact OutRk.mono (hkR n _ x hpn hn hgp) (le_of_lt hlp)
      · exact ih2 x hx

theorem RKR.keys_none {t : Thunk} {rest : List Thunk} {o : Outcome} {rr : List Place}
    {os : List Outcome} (hn : o.NoValue) (hrR : RKR.Keys w A rest rr os) :
    RKR.Keys w A (t :: rest) (t.reads ++ rr) (o :: os) := by
  intro κ π hlt hts hkp
  obtain ⟨ih1, ih2⟩ := hrR κ π hlt (fun t' h' => hts t' (List.mem_cons_of_mem _ h'))
    (fun t' h' => hkp t' (List.mem_cons_of_mem _ h'))
  refine ⟨fun r hr => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact RKR.reads_lt (hts t List.mem_cons_self) hlt r hr
    · exact ih1 r hr
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact outRk_noValue hn
    · exact ih2 x hx

/-- The instances and the key values of the rows that `parseRows` reads are among the values it
reads. -/
theorem RKR.parseRows_mem (P : Program) :
    ∀ (fuel : Nat) (vs : List Value) (rows : List (Instance × List Value)),
      P.parseRows fuel vs = some rows →
      ∀ r ∈ rows, Value.inst r.1 ∈ vs ∧ ∀ x ∈ r.2, x ∈ vs
  | 0, vs, rows, h => by
    cases vs with
    | nil =>
      simp only [Program.parseRows, Option.some.injEq] at h
      subst h
      simp
    | cons x xs => simp [Program.parseRows] at h
  | fuel + 1, vs, rows, h => by
    cases vs with
    | nil =>
      simp only [Program.parseRows, Option.some.injEq] at h
      subst h
      simp
    | cons x xs =>
      cases x with
      | inst j =>
        simp only [Program.parseRows] at h
        obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
        by_cases hlt : xs.length < n
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨rest, hrest, rfl⟩ := h
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _
              (List.mem_of_mem_take hx)⟩
          · obtain ⟨h1, h2⟩ := RKR.parseRows_mem P fuel _ rest hrest r hr
            exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_drop h1),
              fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_drop (h2 x hx))⟩
      | bool _ => simp [Program.parseRows] at h
      | num _ => simp [Program.parseRows] at h
      | amt _ _ | radical _ _ => simp [Program.parseRows] at h
      | text _ => simp [Program.parseRows] at h
      | range _ _ => simp [Program.parseRows] at h
      | list _ => simp [Program.parseRows] at h
      | keyed _ => simp [Program.parseRows] at h

/-- The table that `unique` and `index` give from outcomes below a place is below it. -/
theorem RKR.keyedOut_rk {π : Place} {Φ : Frame} {os : List Outcome} {b : Bool} {o : Outcome}
    (hos : ∀ x ∈ os, OutRk w A π x) (ho : strict os (keyedOut w.ctx Φ b) = some o) :
    OutRk w A π o := by
  rcases FKeyed.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, hm, hf⟩
  · intro v hv
    cases hv
  obtain ⟨rows, hrows, hc⟩ := FKeyed.keyedOut_cases hf
  rcases hc with ⟨S, hS, rfl⟩ | ⟨-, x, rfl⟩ | ⟨-, -, rfl⟩
  · intro v hv
    cases hv
  · intro v hv
    cases hv
    exact .bool
  · intro v hv
    cases hv
    have hval : ∀ y ∈ vs, GoodV w A π y := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := TS.mapM_mem hm y hy
      cases x with
      | val v' =>
        simp only [Outcome.value?, Option.some.injEq] at hxy
        subst hxy
        exact hos _ hx _ rfl
      | violation S hS => simp [Outcome.value?] at hxy
    have hmem := RKR.parseRows_mem _ _ _ _ hrows
    exact .keyed (fun r hr => RKR.goodI_of (hval _ (hmem r hr).1))
      (fun r hr x hx => hval x ((hmem r hr).2 x hx))

/-- `Keys`, the keys that a good `unique` or `index` reads in its rule, of elements below its list
of instances of the definitions of their type: below it. -/
theorem RKR.keysC (H : TS.Hyp w A) {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Lemma.Ir.Keys w.ctx M ts rs os) {Φ : Frame} {x l : Expr}
    (hg : GoodP w A ⟨Φ, x⟩) (hx : x = .unique l ∨ x = .index l)
    (hlt : μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, x⟩) :
    (∀ t ∈ ts, GoodT w A ⟨Φ, l⟩ t) →
    (∀ t ∈ ts, ∀ (d : Nat) (Γ : Scope) (pa : Ann) (E : Elem),
      PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ pa → Typed w.ctx.prog Γ l (.list E) →
      ThunkTyW w.ctx.prog A Φ t (.elem E)) →
    RKMemo w A M rs →
    (∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A ⟨Φ, x⟩) ∧ ∀ o ∈ os, OutRk w A ⟨Φ, x⟩ o := by
  induction h with
  | nil => exact fun _ _ _ => ⟨by simp, by simp⟩
  | @cons t rest j ps rt rr oks os hf hp hk _ ih =>
    intro hts hty hM
    have ht := hts t List.mem_cons_self
    obtain ⟨hrt, hjo⟩ := RKR.forces hf ht hlt
      (fun r hr o' h' => (hM r (by simp [hr]) o' h').2)
    have hjI : GoodI w A j := RKR.goodI_of (hjo _ rfl)
    have hOK : ∀ r ∈ rt, ∀ o', M r = some o' → TS.OutOK w A r o' :=
      fun r hr o' h' => TS.mayOut_ok H (hM r (by simp [hr]) o' h').1
    have hjs : ∀ (d : Nat) (Γ : Scope) (pa : Ann) (E : Elem),
        PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ pa → Typed w.ctx.prog Γ l (.list E) →
        InstTyW w.ctx.prog A j ∧ ∀ s, E.instDefs = some s → j.definition ∈ s :=
      fun d Γ pa E hP hT => TS.inst_fact ((TS.forces_ok hf hOK
        (hty t List.mem_cons_self d Γ pa E hP hT)).2 _ rfl
        (fun h0 => Value.Rigid.ne_inst h0 j rfl))
    have hps : ∀ p ∈ ps, GoodP w A p ∧ μ w A p < μ w A ⟨Φ, x⟩ :=
      fun p hp' => RKR.keyPlace_lt H hg hx hjI hjs hp hp'
    obtain ⟨ih1, ih2⟩ := ih (fun t' h' => hts t' (List.mem_cons_of_mem _ h'))
      (fun t' h' => hty t' (List.mem_cons_of_mem _ h')) (fun r hr o' h' => hM r (by simp [hr]) o' h')
    refine ⟨fun r hr => ?_, fun o hO => ?_⟩
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact hrt r hr
      · exact hps r hr
      · exact ih1 r hr
    · rcases List.mem_cons.mp hO with rfl | hO
      · exact hjo
      · rcases List.mem_append.mp hO with hO | hO
        · obtain ⟨p, hp', hMp⟩ := RKR.gets_mem hk o hO
          obtain ⟨hgp, hlp⟩ := hps p hp'
          exact OutRk.mono ((hM p (by simp [hp']) o hMp).2 hgp) (le_of_lt hlp)
        · exact ih2 o hO
  | @none t rest o rt rr os hf hn _ ih =>
    intro hts hty hM
    obtain ⟨hrt, -⟩ := RKR.forces hf (hts t List.mem_cons_self) hlt
      (fun r hr o' h' => (hM r (by simp [hr]) o' h').2)
    obtain ⟨ih1, ih2⟩ := ih (fun t' h' => hts t' (List.mem_cons_of_mem _ h'))
      (fun t' h' => hty t' (List.mem_cons_of_mem _ h')) (fun r hr o' h' => hM r (by simp [hr]) o' h')
    refine ⟨fun r hr => ?_, fun o' hO => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hrt r hr
      · exact ih1 r hr
    · rcases List.mem_cons.mp hO with rfl | hO
      · exact outRk_noValue hn
      · exact ih2 o' hO

end Rank

end QueryDepthW

end Lemma.Ir
