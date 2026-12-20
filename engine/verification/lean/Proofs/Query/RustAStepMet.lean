module

public import Proofs.Query.RustSearchRule

/-! **The records of the places met** when the paths of a supplied value are followed
(`follow_alone`, `FollowOk`): an application, or a `given` whose rows the request gives (`Met`). Such
a place has one outcome in the world, the one that its rule gives from every memo, and an exact
record (`met_record`); its only witness is that outcome (`solo_witness`).

`metR`: the records given, and at a place met that is not given its exact record. So the entries met
are fixed entries of the search of the `given` (`metR_fix`, `metR_pinned`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank
open Lemma.Link.QuerySearch Lemma.Link.Follow

/-- The facts of a world of a query that the rules take. -/
structure QWorld (w : Late.World) (A : Annotations) : Prop where
  fam : FamWorld w A
  fixed : TS.RowsFixed w
  pinned : Record.RowsPinned w
  sufficient : ∀ (R : Place → ARec) (π : Place), Searched π.expr → SufficientAt w R π
  lates : w.cut → ∀ p, ∃ a, RecordJoin.LateRep w p a

theorem qWorld_widening {c : Ctx} {A : Annotations} (hS : Setup c A) : QWorld (c.widening A).whole A where
  fam := famW_widening hS
  fixed := TS.rowsFixed_widening hS _
  pinned := Record.rowsPinned_widening hS
  sufficient := fun R _ hk => sufficientAt_widening hS R hk
  lates := fun h => h.elim

/-- The records of the round before in a world of a query. -/
theorem QWorld.table {w : Late.World} {A : Annotations} (W : QWorld w A) (R : Place → ARec) :
    ∃ E, Record.LateTable w R E := by
  by_cases hc : w.cut
  · exact ⟨fun p => Classical.choose (W.lates hc p), fun h => absurd hc h,
      fun _ p => Classical.choose_spec (W.lates hc p)⟩
  · exact ⟨R, fun _ => rfl, fun h => absurd h hc⟩

variable {w : Late.World} {A : Annotations}

/-! ## A place with one outcome, an instance or a list -/

/-- The rep of one instance. -/
theorem exact_inst (j : Instance) :
    Exact (Clo (fun o => o = .val (.inst j))) (.plain false ⟨[], [j], []⟩) := by
  have hno : ¬ Spread (fun o : Outcome => o = .val (.inst j)) := by
    rintro (⟨o, rfl, hp⟩ | ⟨o₁, o₂, rfl, rfl, hne⟩)
    · exact Lemma.Ir.val_not_present _ hp
    · exact hne.1 rfl
  refine exact_congr (fun o => (clo_of_not hno o).symm) ?_
  exact
    { top := ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨o, ho, hp⟩ => by subst ho; exact (Lemma.Ir.val_not_present _ hp).elim⟩
      single := fun r hr => by cases hr
      plain := fun f p hp => by
        cases hp
        refine ⟨fun v hv h => ?_, ⟨fun ⟨o, ho, hn⟩ => by subst ho; exact (hn _ rfl).elim, fun h => by cases h⟩⟩
        cases h
        exact Lemma.Ir.Value.Rigid.ne_inst hv j rfl
      lists := fun f p hp v hl => by
        cases hp
        simp only [List.not_mem_nil, iff_false]
        rintro h
        cases h
        obtain ⟨ts, h⟩ := hl
        cases h
      listsLike := fun v hv => by simp [ARep.parts] at hv
      topLists := fun p hp => by cases hp
      insts := fun j' => by simp [ARep.parts]
      other := fun v _ _ hj => by
        simp only [ARep.parts, List.not_mem_nil, iff_false]
        rintro h
        cases h
        exact hj j rfl
      otherKind := fun v hv => by simp [ARep.parts] at hv }

/-- The rep of one list. -/
theorem exact_list (ts : List Thunk) :
    Exact (Clo (fun o => o = .val (.list ts))) (.plain false ⟨[.list ts], [], []⟩) := by
  have hl : (Value.list ts).IsListLike := ⟨ts, rfl⟩
  have hno : ¬ Spread (fun o : Outcome => o = .val (.list ts)) := by
    rintro (⟨o, rfl, hp⟩ | ⟨o₁, o₂, rfl, rfl, hne⟩)
    · exact Lemma.Ir.val_not_present _ hp
    · exact hne.1 rfl
  refine exact_congr (fun o => (clo_of_not hno o).symm) ?_
  exact
    { top := ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨o, ho, hp⟩ => by subst ho; exact (Lemma.Ir.val_not_present _ hp).elim⟩
      single := fun r hr => by cases hr
      plain := fun f p hp => by
        cases hp
        refine ⟨fun v hv h => ?_, ⟨fun ⟨o, ho, hn⟩ => by subst ho; exact (hn _ rfl).elim, fun h => by cases h⟩⟩
        cases h
        exact rigid_not_listLike hv hl
      lists := fun f p hp v _ => by
        cases hp
        simp
      listsLike := fun v hv => by
        simp only [ARep.parts, List.mem_singleton] at hv
        exact hv ▸ hl
      topLists := fun p hp => by cases hp
      insts := fun j' => by simp [ARep.parts]
      other := fun v _ hn _ => by
        simp only [ARep.parts, List.not_mem_nil, iff_false]
        rintro h
        cases h
        exact hn hl
      otherKind := fun v hv => by simp [ARep.parts] at hv }

/-- **The only witness of a place with one outcome**, an instance or a list, is that outcome. -/
theorem solo_witness {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) {v : Value}
    (hv : (∃ j, v = .inst j) ∨ v.IsListLike) (ho : Late.MayOut w ρ (.val v))
    (hu : ∀ x, Late.MayOut w ρ x → x = .val v) (c : Ctx) (m : Mode) :
    .val v ∈ witnesses c ρ a.rep m ∧ ∀ x ∈ witnesses c ρ a.rep m, x = .val v := by
  have hnt : ¬ Late.MayBePresent w ρ := fun ⟨o, hm, hp⟩ => by
    rw [hu o hm] at hp; exact Lemma.Ir.val_not_present _ hp
  have hr : ¬ v.Rigid := by
    intro hr
    rcases hv with ⟨j, rfl⟩ | hl
    · exact Lemma.Ir.Value.Rigid.ne_inst hr j rfl
    · exact rigid_not_listLike hr hl
  obtain ⟨p, hp⟩ : ∃ p, a.rep = .plain false p := by
    rcases hrep : a.rep with p | r | ⟨f, p⟩
    · exact absurd (h.top.mp ⟨p, hrep⟩) hnt
    · obtain ⟨hrr, hall⟩ := h.single r hrep
      have := (hall _).mp ho
      cases this
      exact absurd hrr hr
    · cases f with
      | false => exact ⟨p, rfl⟩
      | true =>
        obtain ⟨o, hm, hn⟩ := (h.plain true p hrep).2.mpr rfl
        rw [hu o hm] at hn
        exact (hn v rfl).elim
  constructor
  · refine parts_mem ?_
    rcases hv with ⟨j, rfl⟩ | hl
    · exact inst_mem ((h.insts j).mp ho)
    · have := (h.lists v hl).mp ho
      rw [hp] at this ⊢
      exact list_mem this
  · intro x hx
    have hx' : x ∈ partOuts p := by
      rw [hp] at hx
      cases m <;> simpa [witnesses] using hx
    obtain ⟨v', rfl, -⟩ := partOuts_cases hx'
    obtain ⟨y, hy, -, he⟩ := witness_real h c m hx
    rw [← he v' rfl]
    exact hu y hy

/-! ## The places met -/

/-- The rule of a list of rows of a type of rows gives a list. -/
theorem rows_list {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr} {rs : List Place}
    {o : Outcome} {D : Definition} {mm : MemberDecl} (hb : Φ.instance.argument l = none)
    (hrows : ∃ k, c.req (Φ.instance.path ++ [.label l]) = some (.rows k))
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hmm : D.member l = some mm)
    (hT : ∃ dd, mm.ty = .list (.inst {dd}) ∨ mm.ty = .list (.row dd))
    (hs : Step c M ⟨Φ, .given l fb⟩ rs o) : ∃ ts, o = .val (.list ts) := by
  obtain ⟨dd, hT'⟩ := hT
  obtain ⟨k, hk⟩ := hrows
  cases hs with
  | givenBound hb' => rw [hb] at hb'; cases hb'
  | givenSupplied _ hD' hm' hr' hsup =>
    rw [hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    rw [hk] at hr'
    cases hr'
    rcases hT' with hT' | hT' <;> rw [hT'] at hsup
    · cases hsup with
      | wrong hw => exact absurd Shape.rowsInst hw
      | rowsInst => exact ⟨_, rfl⟩
    · cases hsup with
      | wrong hw => exact absurd Shape.rowsRow hw
      | rowsRow => exact ⟨_, rfl⟩
  | givenFallback _ hr' => rw [hk] at hr'; cases hr'
  | givenPresent _ hr' => rw [hk] at hr'; cases hr'

/-- The outcome of a place met is the only one of the place, an instance or a list. -/
theorem met_solo (W : QWorld w A) {e : Entry} (hm : Met w.ctx e) :
    (∀ x, Late.MayOut w e.place x → x = e.outcome) ∧
      ((∃ j, e.outcome = .val (.inst j)) ∨ ∃ ts, e.outcome = .val (.list ts)) := by
  obtain ⟨⟨Φ, x⟩, o, rds⟩ := e
  obtain ⟨hp, hf⟩ := hm
  have ho := stepFree_mayOut (w := w) hf
  dsimp only at hp hf ho ⊢
  rcases hp with ⟨f, n, args, he⟩ | ⟨l, fb, he, hb, ⟨k, hk⟩, D, m, hD, hmm, hme, dd, hT⟩
  · simp only at he
    subst he
    have := TS.apply_mayOut ho
    subst this
    exact ⟨fun x hx => TS.apply_mayOut hx, Or.inl ⟨_, rfl⟩⟩
  · simp only at he hb hk hD
    subst he
    have hfix : ∀ x, Late.MayOut w ⟨Φ, .given l fb⟩ x → x = o := fun x hx => by
      have h1 := W.fixed Φ l fb x hx hb ⟨k, hk⟩ ⟨D, m, hD, hmm, hme, dd, hT⟩ (fun _ => none)
      exact (Step.det (Lemma.Ir.Memo.Agree.refl' _) h1 (hf.2.2 _)).2
    refine ⟨hfix, Or.inr ?_⟩
    exact rows_list hb ⟨k, hk⟩ hD hmm ⟨dd, hT⟩ (hf.2.2 fun _ => none)

/-- **A place met has an exact record.** -/
theorem met_record (W : QWorld w A) {e : Entry} (hg : Late.GoodP w A e.place) (hm : Met w.ctx e) :
    ∃ a, Late.ARec.Rep w e.place a := by
  obtain ⟨hu, hkind⟩ := met_solo W hm
  have ho := stepFree_mayOut (w := w) hm.2
  obtain ⟨st, hst⟩ : ∃ st, Exact (Clo (fun o => o = e.outcome)) st := by
    rcases hkind with ⟨j, hj⟩ | ⟨ts, hts⟩
    · rw [hj]; exact ⟨_, exact_inst j⟩
    · rw [hts]; exact ⟨_, exact_list ts⟩
  obtain ⟨⟨Φ, x⟩, o, rds⟩ := e
  obtain ⟨hp, hf⟩ := hm
  dsimp only at hp hf ho hg hu hst ⊢
  obtain ⟨E, hE⟩ := W.table fun _ => ⟨ARep.empty, [], [], [], false⟩
  refine ⟨_, Record.aRecord_rep (E := E) (S := fun o' => o' = o) (st := st) (sr := []) (ur := [])
    (R := fun _ => ⟨ARep.empty, [], [], [], false⟩)
    { F := W.fam, good := hg, rows := W.pinned, st := hst
      S1 := fun _ h => h ▸ ho
      S2 := fun x ⟨M, rs, h, hV⟩ => Or.inl (hu x (Late.MayOut.step h hV))
      S3 := fun x ⟨e, l, ds, ty, _, _, _, h, _⟩ => by
        rcases hp with ⟨f, n, args, he⟩ | ⟨l, fb, he, -⟩ <;> simp only at he <;> subst he <;> cases h
      table := hE
      srAll := ?_, sr := fun ρ h => (by cases h), ur := ?_, uses := ?_ }⟩
  · -- nothing is read
    intro M rs x ρ hA hV hρ
    exfalso
    rcases hp with ⟨f, n, args, he⟩ | ⟨l, fb, he, hb, ⟨k, hk⟩, D, m, hD, hmm, hme, dd, hT⟩
    · simp only at he
      subst he
      cases hA with
      | step hs _ _ => cases hs; cases hρ
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    · simp only at he hb hk hD
      subst he
      cases hA with
      | step hs _ _ =>
        cases hs with
        | givenBound hb' => rw [hb] at hb'; cases hb'
        | givenSupplied _ hD' hm' hr' hsup =>
          rw [hD] at hD'
          cases hD'
          rw [hmm] at hm'
          cases hm'
          rw [hk] at hr'
          cases hr'
          rcases hT with hT' | hT' <;> rw [hT'] at hsup <;> cases hsup <;> cases hρ
        | givenFallback _ hr' => rw [hk] at hr'; cases hr'
        | givenPresent _ hr' => rw [hk] at hr'; cases hr'
      | supplied => cases hρ
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · -- rows name no path
    intro ρ
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨Φ', l', fb', D', m', rv, f, rs, h1, hb', hD', hm', hr, -, hN, -⟩
    exfalso
    rcases hp with ⟨f', n, args, he⟩ | ⟨l, fb, he, hb, ⟨k, hk⟩, D, m, hD, hmm, hme, dd, hT⟩
    · simp only at he
      subst he
      cases h1
    · simp only at he hb hk hD
      subst he
      cases h1
      change w.ctx.req (Φ.instance.path ++ [.label _]) = _ at hr
      rw [hk] at hr
      cases hr
      cases hN
  · -- no record is recalled
    rcases hp with ⟨f', n, args, he⟩ | ⟨l, fb, he, hb, ⟨k, hk⟩, -⟩
    · simp only at he
      subst he
      exact
        { elemList := fun lp h => (by simp [elemList?] at h)
          elemElems := fun _ lp h => (by simp [elemList?] at h)
          pickList := fun l h => (by simp [Expr.picksFrom?] at h)
          pickElems := fun _ l h => (by simp [Expr.picksFrom?] at h)
          bodyList := fun l b h => (by simp [Expr.bodyOp?] at h)
          body := fun l b h => (by simp at h)
          keyList := fun _ l h => (by simp [Record.keyList?] at h)
          keyElems := fun _ l h => (by simp [Record.keyList?] at h)
          pass := fun ρ _ h => h.elim
          operand := fun e l ds ty h => (by simp at h)
          member := fun e l ds ty j m h => (by simp at h)
          fallback := fun l e h => (by simp at h)
          endElem := fun l first v ts e Ψ h => (by simp at h)
          findCond := fun l c v ts k t h => (by simp at h)
          findElem := fun l c v ts k e Ψ h => (by simp at h) }
    · simp only at he hb hk
      subst he
      exact
        { elemList := fun lp h => (by simp [elemList?] at h)
          elemElems := fun _ lp h => (by simp [elemList?] at h)
          pickList := fun l h => (by simp [Expr.picksFrom?] at h)
          pickElems := fun _ l h => (by simp [Expr.picksFrom?] at h)
          bodyList := fun l b h => (by simp [Expr.bodyOp?] at h)
          body := fun l b h => (by simp at h)
          keyList := fun _ l h => (by simp [Record.keyList?] at h)
          keyElems := fun _ l h => (by simp [Record.keyList?] at h)
          pass := fun ρ _ h => by
            obtain ⟨e, Ψ, h, -⟩ := h
            simp only at h
            rw [hb] at h
            cases h
          operand := fun e l ds ty h => (by simp at h)
          member := fun e l ds ty j m h => (by simp at h)
          fallback := fun l' e h _ hr => by
            simp only [Expr.given.injEq] at h
            obtain ⟨rfl, -⟩ := h
            rw [show Φ.keyOf l = Φ.instance.path ++ [.label l] from rfl, hk] at hr
            cases hr
          endElem := fun l first v ts e Ψ h => (by simp at h)
          findCond := fun l c v ts k t h => (by simp at h)
          findElem := fun l c v ts k e Ψ h => (by simp at h) }

/-! ## The records with the places met -/

/-- The records given; at a place met that is not given, its exact record. -/
noncomputable def metR (w : Late.World) (gv : List Place) (es : List Entry) (R : Place → ARec) :
    Place → ARec := fun ρ =>
  if h : ρ ∉ gv ∧ (∃ e ∈ es, e.place = ρ) ∧ ∃ a, Late.ARec.Rep w ρ a then Classical.choose h.2.2 else R ρ

theorem metR_given {gv : List Place} {es : List Entry} {R : Place → ARec} {ρ : Place}
    (h : ρ ∈ gv) : metR w gv es R ρ = R ρ := by
  simp [metR, h]

variable {gv : List Place} {es : List Entry} {R : Place → ARec}

theorem metR_met (W : QWorld w A) (hA : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hes : ∀ e ∈ es, Met w.ctx e) (hg : ∀ e ∈ es, Late.GoodP w A e.place) {e : Entry} (he : e ∈ es) :
    Late.ARec.Rep w e.place (metR w gv es R e.place) := by
  by_cases h : e.place ∈ gv
  · rw [metR_given h]; exact hA _ h
  · have hx : e.place ∉ gv ∧ (∃ e' ∈ es, e'.place = e.place) ∧ ∃ a, Late.ARec.Rep w e.place a :=
      ⟨h, ⟨e, he, rfl⟩, met_record W (hg e he) (hes e he)⟩
    unfold metR
    rw [dite_eq_left hx]
    exact Classical.choose_spec hx.2.2

/-- The only witness of a place met is its outcome. -/
theorem metR_witness (W : QWorld w A) (hA : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hes : ∀ e ∈ es, Met w.ctx e) (hg : ∀ e ∈ es, Late.GoodP w A e.place) {e : Entry} (he : e ∈ es)
    (m : Mode) :
    e.outcome ∈ witnesses w.ctx e.place (metR w gv es R e.place).rep m ∧
      ∀ x ∈ witnesses w.ctx e.place (metR w gv es R e.place).rep m, x = e.outcome := by
  obtain ⟨hu, hk⟩ := met_solo W (hes e he)
  have ho := stepFree_mayOut (w := w) (hes e he).2
  obtain ⟨v, hv, hvk⟩ : ∃ v, e.outcome = .val v ∧ ((∃ j, v = .inst j) ∨ v.IsListLike) := by
    rcases hk with ⟨j, hj⟩ | ⟨ts, hts⟩
    · exact ⟨_, hj, Or.inl ⟨j, rfl⟩⟩
    · exact ⟨_, hts, Or.inr ⟨ts, rfl⟩⟩
  rw [hv] at hu ho ⊢
  exact solo_witness (metR_met W hA hes hg he) hvk ho hu w.ctx m

theorem metR_fix (W : QWorld w A) (hA : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hnd : (es.map (·.place)).Nodup) (hes : ∀ e ∈ es, Met w.ctx e)
    (hg : ∀ e ∈ es, Late.GoodP w A e.place) (m : Mode) : FixOk w A (metR w gv es R) m es where
  nodup := hnd
  recs := fun _ he => metR_met W hA hes hg he
  good := hg
  wit := fun _ he => (metR_witness W hA hes hg he m).1

theorem metR_pinned (W : QWorld w A) (hA : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    (hes : ∀ e ∈ es, Met w.ctx e) (hg : ∀ e ∈ es, Late.GoodP w A e.place) (m : Mode) :
    PinnedF w (metR w gv es R) m es := fun ρ v h x hx => by
  obtain ⟨e, he, rfl, rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists h
  exact (metR_witness W hA hes hg he m).2 x hx

theorem metR_repsAt {look : eval.query.astep.Look} {heap : eval.heap.Heap}
    (P : RepsAt w A look heap gv R) : RepsAt w A look heap gv (metR w gv es R) where
  env := P.env
  rows := P.rows
  reps := ⟨P.reps.1, (List.forall₂_iff_get.mp P.reps.2 |> fun h => List.forall₂_iff_get.mpr
    ⟨h.1, fun i h1 h2 => by rw [metR_given (List.get_mem _ _)]; exact h.2 i h1 h2⟩)⟩
  recs := fun ρ h => by rw [metR_given h]; exact P.recs ρ h
  goods := P.goods
  repLen := P.repLen
  psLen := P.psLen

end Lemma.Link.QueryAStep
