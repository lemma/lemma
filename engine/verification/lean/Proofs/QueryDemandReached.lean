module
public import Proofs.QueryDemandEntry

/-! In the world of the requests that widen the request, every root that
canonicalizing a place that `query` asks for meets is reached (`Reached`): the panic of
`World::class_root` ("in the widening world a place below a root is below a reached root") is
unreachable.

The check `Reach` adds to the check of the regions that an instance at a sited path is the one that
`AInstanceAt` reaches there, and that every root on its path is reached. The world keeps it
(`worldCheck_reach`): an application at a sited path is the application of the evidence in the
frame of its owner (`app_evidence`), so `AInstanceAt.app` reaches what it makes; a row that the
request gives is an element of the list that the request gives (`AInstanceAt.row`); the row at the
position `0` of an unsettled `given` of the widening world is of a member with no fallback
(`KeyOfNoFallback`), so reading a unit along a path reads its list (`RowsRead`), and `AInstanceAt.row`
reaches the row (`Reached`). The swap of a root for a root of its class keeps it (`aInst_swap`): the
root swapped is on the path, so reached, and so is its representative, whose roots are then roots
and reached (`reps_reach`), with no premise on the choice of the representatives. The places of an answer satisfy it
(`entry_reach`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-! ## The application of the evidence -/

/-- An occurrence is in a root of its definition whose owner is the owner of the occurrence, in the
body of no list operator when it binds nothing. -/
theorem occR_root {P : Program} {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)}
    {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR P A d Γ ns ops oe ow e a) :
    ¬ e.IsSizeOf → ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d, r.1 = ow ∧
      ∃ (F : Nat) (b : Bool), (e, F, b, a) ∈ Expr.occ 0 r.2.2 r.2.1 ∧ (ns = [] → b = false) := by
  have hne : ∀ {e : Expr} {p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  induction h with
  | @member D m hD hm =>
    intro _
    exact ⟨D, hD, (some m.label, m.expr, A.member d m.label),
      List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩), rfl, 0, false,
      by simp [Expr.occ, Expr.occFuel_succ], fun _ => rfl⟩
  | sizeOf hD ht hr => intro hs; exact absurd trivial hs
  | @size D t r hD ht hr =>
    intro _
    exact ⟨D, hD, (none, r.size, A.size d t.measure r.name),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩), rfl,
      0, false, by simp [Expr.occ, Expr.occFuel_succ], fun _ => rfl⟩
  | @part Γ ns ops oe ow e p a pa ho hp hn hg ih =>
    intro _
    obtain ⟨D, hD, r, hr, hro, F, b, hm, hfl⟩ := ih (hne (List.of_mem_zip hp).1)
    obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp
    have := Expr.mem_occ_child hm hc
    simp only at h1 h2
    rw [h1, h2] at this
    exact ⟨D, hD, r, hr, hro, c.2.2.1, c.2.2.2, this,
      fun hns => by rw [children_flag_none hn c hc]; exact hfl hns⟩
  | @operand Γ ns ops oe ow e l b a al ab ho hb hp ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, hro, F, bb, hm, hfl⟩ := ih (hne (List.of_mem_zip hmem).1)
    exact ⟨D, hD, r, hr, hro, F, bb,
      Expr.mem_occ_child hm (children_operand (F := F) (b := bb) hb hp), hfl⟩
  | @body Γ ns ops oe ow e l b a al ab E ho hb hp hT T₀ hty hrb ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, hro, F, bb, hm, -⟩ := ih (hne (List.of_mem_zip hmem).1)
    exact ⟨D, hD, r, hr, hro, al.total + F, true,
      Expr.mem_occ_child hm (children_body (F := F) (b := bb) hb hp), fun h => absurd h (by simp)⟩
  | @fallback Γ ns ops oe ow l fb a pa f ho hp ih =>
    intro _
    obtain ⟨D, hD, r, hr, hro, F, b, hm, hfl⟩ := ih (by simp [Expr.IsSizeOf])
    have hp' : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp'
    have := Expr.mem_occ_child hm hc
    simp only at h1 h2
    rw [h1, h2] at this
    have hn : (Expr.given l fb).bodyOp? = none := by simp [Expr.bodyOp?]
    exact ⟨D, hD, r, hr, hro, c.2.2.1, c.2.2.2, this,
      fun hns => by rw [children_flag_none hn c hc]; exact hfl hns⟩

/-- **An application at a good place that binds nothing is the application of the evidence of its
name in the frame of its owner.** -/
theorem app_evidence (hS : Setup w.ctx A L) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) (hpos : Φ.positions = []) :
    w.ctx.evidence.application Φ.instance.definition n = some (Φ.owner, .apply f n args) := by
  obtain ⟨⟨r0, l0, d1, Γ, ns, ops, a, hd1, hoccR, hFT, -⟩, -⟩ := hg.inv
  have hΓ : Γ.definition = d1 := hoccR.definition
  cases hFT with
  | mk hw hi hd hl hn hb hz =>
    have hdd : Φ.instance.definition = d1 := hd.trans hΓ
    have hbound : Φ.bound = [] := List.map_eq_nil_iff.mp hpos
    have hns : ns = [] := by
      have h1 : Γ.binders.length = 0 := by
        rw [← hl]
        simp [hbound]
      rw [h1] at hn
      exact List.length_eq_zero_iff.mp hn
    obtain ⟨D, hD, r, hr, hro, F, b, hm, hflag⟩ := occR_root hoccR (by simp [Expr.IsSizeOf])
    have hb : b = false := hflag hns
    subst hb
    change w.ctx.evidence.application Φ.instance.definition n = some (Φ.owner, .apply f n args)
    rw [hdd]
    exact (hS.agrees.2.2 _ n _ _).mpr ⟨D, hD, r, hr, hro,
      (.apply f n args, F, false, a), hm, rfl, rfl, f, args, rfl⟩

/-! ## The instances that `AInstanceAt` reaches -/

/-- The instance that an application makes at a sited path is reached, when the instance of its
frame is reached at a sited path. -/
theorem reach_app (hS : Setup w.ctx A L) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩)
    (hi : Sited w Φ.instance.path → ∃ rs, AInstanceAt w Φ.instance.path Φ.instance rs)
    (hm : MayOut w ⟨Φ, .apply f n args⟩ (.val (.inst (.mk f (Φ.instance.path ++
      [.application n] ++ Φ.positions.map Segment.position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ)))))) :
    Sited w (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position) →
      ∃ rs, AInstanceAt w (Φ.instance.path ++ [.application n] ++
        Φ.positions.map Segment.position) (.mk f (Φ.instance.path ++ [.application n] ++
        Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ))) rs := by
  rintro ⟨q, dd, hmq, hs⟩
  obtain ⟨a', b', rfl, ha, hb⟩ := matches_append hmq
  obtain ⟨q', x, rfl, hq, hx⟩ := matches_append ha
  obtain ⟨t, rfl, ht⟩ := matches_one hx
  rw [seg_app ht] at hs
  obtain ⟨ps', rfl, hlen⟩ := matches_positions hb
  have hpos : Φ.positions = [] := by
    by_contra hne
    have hne' : ps' ≠ [] := by
      intro h0
      subst h0
      exact hne (List.length_eq_zero_iff.mp hlen.symm)
    exact (site_pos_none (Ctx.sitesRight w.ctx) hne' (by simpa using hs)).elim
  have hps : ps' = [] := by
    rw [hpos] at hlen
    exact List.length_eq_zero_iff.mp hlen
  subst hps
  rw [List.map_nil, List.append_nil] at hs
  obtain ⟨d0, l, args', hs0, -⟩ := site_app_inv (Ctx.sitesRight w.ctx) hs
  obtain ⟨rs, hI⟩ := hi ⟨q', d0, hq, hs0⟩
  have he := app_evidence hS hg hpos
  rcases Φ with ⟨i, bs, o⟩
  have hbs : bs = [] := List.map_eq_nil_iff.mp hpos
  subst hbs
  refine ⟨rs ++ [⟨i.frameOf o, .apply f n args⟩], ?_⟩
  simp only [Frame.positions, Frame.bound, List.map_nil, List.append_nil] at hm ⊢
  exact AInstanceAt.app hI he hm rfl

/-- The depth of a list of rows with no arguments. -/
theorem rows_depth (N : Nat) (ts : List Thunk)
    (h : ∀ t ∈ ts, ∃ d p, t = .ready (.inst (.mk d p []))) :
    (Outcome.val (.list ts)).DepthLE N := by
  refine Value.DepthLE.list fun t ht => ?_
  obtain ⟨d, p, rfl⟩ := h t ht
  exact Thunk.DepthLE.ready (Value.DepthLE.inst (Instance.DepthLE.mk (by simp)))

/-- A row that the request gives of a list of the instance of a good `given` is reached, when the
instance is reached at a sited path. -/
theorem reach_row (E : Env w A L) {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} {dd n : Nat} (hg : GoodP w A ⟨Φ, .given l fb⟩)
    (hi : Sited w Φ.instance.path → ∃ rs, AInstanceAt w Φ.instance.path Φ.instance rs)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n)) (j : Nat) (hj : j < n) :
    Sited w (Φ.instance.path ++ [.label l, .position (j + 1)]) →
      ∃ rs, AInstanceAt w (Φ.instance.path ++ [.label l, .position (j + 1)])
        (.mk dd (Φ.instance.path ++ [.label l, .position (j + 1)]) []) rs := by
  intro hs
  obtain ⟨rs, hI⟩ := hi (sited_row hs)
  obtain ⟨⟨r0, l0, d1, Γ, ns, ops, a, hd1, hoccR, hFT, -⟩, -⟩ := hg.inv
  obtain ⟨-, -, -, hd2, D', m', hD', hm', hmx, -⟩ :=
    TS.GivenP.given_ctx E.hyp (show PlaceTyW w.ctx.prog A ⟨Φ, .given l fb⟩ d1 Γ ns a from
      ⟨hoccR.toOcc, hFT⟩)
  rw [hd2, hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  set i := Φ.instance with hiΦ
  let rows : List Thunk := (List.range n).map fun j =>
    Thunk.ready (.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) []))
  have hRS : ReadsSup w.ctx (fun _ => none) (i.frame l) i l m.ty m.ty (.rows n) []
      (.val (.list rows)) := by
    rcases hT with h | h <;> rw [h]
    · exact ReadsSup.rowsInst rfl
    · exact ReadsSup.rowsRow
  have hO : MayOut w ⟨i.frame l, .given l fb⟩ (.val (.list rows)) :=
    MayOut.step (M := fun _ => none)
      (AStep.step (Step.givenSupplied (fb := fb) hb hD hm hr hRS)
        (by simp [Place.IsElement]) (by simp [Expr.bodyOp?])
        (rows_depth _ _ fun t ht => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
          exact ⟨_, _, rfl⟩))
      (by simp)
  have ht : ElemFrom w ⟨i.frame l, m.expr⟩
      (.ready (.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) []))) := by
    rw [hmx]
    exact ElemFrom.list hO rfl (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  exact ⟨_, AInstanceAt.row hI hD hm ⟨hb, Or.inl ⟨n, hr⟩⟩ ht ForceOut.ready rfl⟩

/-- **The row at the position `0` of an unsettled `given` of the widening world is reached**, when
the instance is reached at a sited path. -/
theorem reach_sup {c : Ctx} {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {dd : Nat}
    (hms : MS c.evidence Φ.instance.definition Φ.instance.path)
    (hi : Sited (c.widening A L) Φ.instance.path →
      ∃ rs, AInstanceAt (c.widening A L) Φ.instance.path Φ.instance rs)
    (hb : Φ.instance.argument l = none)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
    (hs : (c.widening A L).Unsettled Φ l m.ty)
    (hN : Key.rows (Φ.keyOf l ++ [.position 0]) ≤ (c.widening A L).rowLimit) :
    Ren.Reached (c.widening A L) (Φ.keyOf l ++ [.position 0]) dd := by
  rcases hs with ⟨k, hk, hreq, hnf, hko⟩ | ⟨rv, f, -, hsh, hf, -⟩
  · obtain ⟨p, l', d', D', m', hkp, hsp, hD', hm', hge⟩ := hnf
    obtain ⟨a, b, rfl, ha, hb'⟩ := matches_append (show Key.Matches
      (Φ.instance.path ++ [.label l]) k from hk)
    obtain ⟨t, rfl, ht⟩ := matches_one hb'
    have htl := seg_label ht
    subst htl
    obtain ⟨rfl, hl⟩ := List.append_inj' hkp rfl
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hl
    have hd : d' = Φ.instance.definition := hms a ha d' hsp
    subst hd
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    obtain ⟨rs, hI⟩ := hi ⟨a, _, ha, hsp⟩
    have hnf : c.evidence.KeyOfNoFallback c.prog (a ++ [.label l]) :=
      ⟨a, l, _, D, m, rfl, hsp, hD, hm, hge⟩
    have hs' : (c.widening A L).Unsettled (Φ.instance.frame l) l m.ty := by
      left
      exact ⟨a ++ [.label l], (by simpa [Frame.keyOf, Instance.frame, Frame.instance] using hk),
        hreq, hnf, hko⟩
    have hO : MayOut (c.widening A L) ⟨Φ.instance.frame l, .given l none⟩
        (.val (.list [.ready (.inst (.mk dd (Φ.instance.path ++ [.label l, .position 0]) []))])) := by
      have := MayOut.step (M := fun _ => none)
        (AStep.supplied (w := c.widening A L) (Φ := Φ.instance.frame l) (fb := none) hb hD hm hs'
          (Supplied.rows hT hN))
        (by simp)
      simpa [Frame.keyOf, Instance.frame, Frame.instance] using this
    have ht : ElemFrom (c.widening A L) ⟨Φ.instance.frame l, m.expr⟩
        (.ready (.inst (.mk dd (Φ.instance.path ++ [.label l, .position 0]) []))) := by
      rw [hge]
      exact ElemFrom.list hO rfl (List.mem_singleton_self _)
    have hA := AInstanceAt.row hI hD hm ⟨hb, Or.inr hge⟩ ht ForceOut.ready rfl
    have e : Φ.keyOf l ++ [Segment.position 0] =
        Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    rw [e]
    exact ⟨_, hA⟩
  · obtain ⟨n, rfl⟩ := shape_rows hT hsh
    exact (names_rows hf).elim

/-! ## The check -/

/-- Every root on the key is a root that a walk reaches. -/
def RootsReached (w : World) (p : Key) : Prop :=
  ∀ n, RootAt p n → ∃ dd, IsRoot w (p.take n) dd ∧ Ren.Reached w (p.take n) dd

/-- The check of the reached roots: the check of the regions; an instance at a sited path is the one
that `AInstanceAt` reaches there; every root on its path is reached. -/
def Reach (w : World) : Check where
  inst i := (Region w).inst i ∧ (Sited w i.path → ∃ rs, AInstanceAt w i.path i rs) ∧
    RootsReached w i.path
  bind i t := (Region w).bind i t

theorem reach_region {Φ : Frame} (h : HoldF (Reach w) Φ) : HoldF (Region w) Φ :=
  hold_monoF (C := Reach w) (fun _ h => h.1) (fun _ _ _ h => h) h

theorem rootsReached_app {p : Key} (h : RootsReached w p) (n : Nat) (ps : List Nat) :
    RootsReached w (p ++ [.application n] ++ ps.map Segment.position) := by
  intro k hk
  obtain ⟨hle, hk'⟩ := rootAt_app hk
  rw [List.append_assoc, List.take_append_of_le_length hle]
  exact h k hk'

theorem rootsReached_row {p : Key} (h : RootsReached w p) (l j : Nat) :
    RootsReached w (p ++ [.label l, .position (j + 1)]) := by
  intro k hk
  rcases rootAt_row hk with ⟨hle, hk'⟩ | ⟨h0, -⟩
  · rw [List.take_append_of_le_length hle]
    exact h k hk'
  · omega

/-- **The widening world keeps the check of the reached roots.** -/
theorem worldCheck_reach {c : Ctx} (hS : Setup c A L) :
    WorldCheck (c.widening A L) A (Reach (c.widening A L)) := by
  have E := env_widening hS
  have R := worldCheck_region E
  exact
  { root := ⟨R.root, fun _ => ⟨[], AInstanceAt.root⟩, fun _ hn => (no_root_nil hn).elim⟩
    app := fun {Φ f n args} hg hF hm => by
      have hI := hF.instance'.holds
      exact ⟨R.app hg (reach_region hF) hm, reach_app E.hyp.setup hg hI.2.1 hm,
        rootsReached_app hI.2.2 n _⟩
    row := fun {Φ l fb D m dd n} hg hF hD hm hT hb hr j hj => by
      have hI := hF.instance'.holds
      exact ⟨R.row hg (reach_region hF) hD hm hT hb hr j hj,
        reach_row E hg hI.2.1 hD hm hT hb hr j hj, rootsReached_row hI.2.2 l j⟩
    sup := fun {Φ l D m dd} hF hb hD hm hT hs hN => by
      have hI := hF.instance'.holds
      have hReg := R.sup (reach_region hF) hb hD hm hT hs hN
      have hrch := reach_sup hI.1.1 hI.2.1 hb hD hm hT hs hN
      have hkey : Φ.keyOf l ++ [Segment.position 0] =
          Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
        simp [Frame.keyOf]
      have hR : IsRoot (c.widening A L) (Φ.keyOf l ++ [Segment.position 0]) dd :=
        ⟨Φ, l, D, m, rfl, hI.1.1, hD, hm, hT, hs⟩
      refine ⟨hReg, fun _ => hrch, fun k hk => ?_⟩
      change RootAt (Φ.keyOf l ++ [Segment.position 0]) k at hk
      show ∃ dd', IsRoot _ ((Φ.keyOf l ++ [Segment.position 0]).take k) dd' ∧
        Ren.Reached _ ((Φ.keyOf l ++ [Segment.position 0]).take k) dd'
      rw [hkey] at hk ⊢
      rcases rootAt_row hk with ⟨hle, hk'⟩ | ⟨-, rfl⟩
      · rw [List.take_append_of_le_length hle]
        exact hI.2.2 k hk'
      · have e : Φ.instance.path.length + 2 =
            (Φ.instance.path ++ [Segment.label l, Segment.position 0]).length := by simp
        rw [e, List.take_length, ← hkey]
        exact ⟨dd, hR, hrch⟩
    list := fun hg hF hm hv ht => R.list hg (reach_region hF) hm hv ht
    pend := fun hF => R.pend (reach_region hF) }

/-! ## The swap -/

theorem sited_shift (E : Env w A L) {R R' : Key} {dd : Nat} (hc : OneClass w R R' dd) {x : Key}
    (h : Sited w (R' ++ x)) : Sited w (R ++ x) := by
  obtain ⟨q, d, hm, hs⟩ := h
  obtain ⟨k', hk', hsk⟩ := key_shift hc.root2 hc.root1 E.openKey hm
  exact ⟨k', d, hk', by simpa using hsk [] d (by simpa using hs)⟩

theorem reached_swap (E : Env w A L) {R R' : Key} {dd d : Nat} (hc : OneClass w R R' dd) {y : Key}
    (h : Ren.Reached w (R ++ y) d) : Ren.Reached w (R' ++ y) d := by
  obtain ⟨rs, hA⟩ := h
  obtain ⟨rs0, rs1, rs2, heq, hfix, hbl, hoi, h'⟩ := aInst_swap E.hyp (E.wlaws hc) hc E.openKey hA
  have hr : rI (swapK R R') (.mk d (R ++ y) []) = .mk d (R' ++ y) [] := by
    simp [rI, rArgs, swap_below]
  rw [hr] at h'
  exact ⟨_, h'⟩

section Swap

variable {R R' : Key} {dd : Nat}

theorem reach_inst_swap (E : Env w A L) (hc : OneClass w R R' dd) (hR' : RootsOK w R')
    (hRR : RootsReached w R') {i : Instance} (h : (Reach w).inst i) (ho : oI (Below R R) i) :
    (Reach w).inst (rI (swapK R R') i) := by
  obtain ⟨hreg, hsit, hrr⟩ := h
  have hp : R <+: i.path := (oI_path _ ho).elim id id
  obtain ⟨x, hx⟩ := hp
  have hpath : (rI (swapK R R') i).path = R' ++ x := by rw [rI_path, ← hx, swap_below]
  refine ⟨inst_swap E hc hR' hreg ho, fun hs => ?_, fun n hn => ?_⟩
  · rw [hpath] at hs ⊢
    obtain ⟨rs, hA⟩ := hsit (by rw [← hx]; exact sited_shift E hc hs)
    rw [← hx] at hA
    obtain ⟨rs0, rs1, rs2, heq, hfix, hbl, hoi, h'⟩ := aInst_swap E.hyp (E.wlaws hc) hc E.openKey hA
    exact ⟨_, h'⟩
  · rw [hpath] at hn ⊢
    rcases root_cases hc hn with ⟨-, hn', he⟩ | ⟨m, hm, -, he, he'⟩
    · rw [he]
      exact hRR n hn'
    · obtain ⟨d, hd, hre⟩ := hrr m (by rw [← hx]; exact hm)
      rw [← hx, he'] at hd hre
      rw [he]
      exact ⟨d, isRoot_shift E hc hd, reached_swap E hc hre⟩

/-- **The swap of a root for a root of its class whose roots are roots and reached keeps the check
of the reached roots of a frame that holds only keys below the root.** -/
theorem reach_swap (E : Env w A L) (hc : OneClass w R R' dd) (hR' : RootsOK w R')
    (hRR : RootsReached w R') {Φ : Frame} (h : HoldF (Reach w) Φ) (ho : oF (Below R R) Φ) :
    HoldF (Reach w) (rF (swapK R R') Φ) :=
  hold_rF (fun _ hi hoi => reach_inst_swap E hc hR' hRR hi hoi)
    (fun _ _ hb hoi hot => bind_swap hc hb hoi hot) h ho

end Swap

/-- A root ends a path that it is a prefix of: it is a root on the path. -/
theorem rootAt_of_prefix {R k : Key} {dd : Nat} (hR : IsRoot w R dd) (hp : R <+: k) :
    RootAt k R.length ∧ k.take R.length = R := by
  obtain ⟨q, l, rfl⟩ := hR.shape
  obtain ⟨x, rfl⟩ := hp
  refine ⟨⟨by simp, l, ?_, ?_⟩, List.take_left' (by simp)⟩
  · rw [List.getElem?_append_left (by simp)]
    simp
  · rw [List.getElem?_append_left (by simp)]
    simp

/-- **The representative of a root that a frame of the reached roots is below has reached roots**:
the root is on the path of the frame, so reached, and so is its representative (`OneClass`), whose
instance `AInstanceAt` reaches satisfies the check. In the widening world the representatives need
no premise. -/
theorem reps_reach {c : Ctx} (hS : Setup c A L) (hch : ClassChoice (c.widening A L) ch) {R : Key}
    {dd : Nat} {Φ : Frame} (hR : IsRoot (c.widening A L) R dd)
    (hF : HoldF (Reach (c.widening A L)) Φ) (ho : oF (Below R R) Φ) :
    RootsOK (c.widening A L) (ch R) ∧ RootsReached (c.widening A L) (ch R) := by
  have E := env_widening hS
  have hp : R <+: Φ.instance.path := (oI_path _ ((oF_iff _ Φ).1 ho).1).elim id id
  obtain ⟨hn, ht⟩ := rootAt_of_prefix hR hp
  obtain ⟨dd', hR', hre⟩ := hF.instance'.holds.2.2 _ hn
  rw [ht] at hR' hre
  have he := isRoot_unique E hR hR'
  subst he
  have hO := hch.rep _ _ hR
  obtain ⟨rs, hA⟩ := hO.reached.mp hre
  have hI := (aInst_hold E (worldCheck_reach hS) hA
    (sited_iff.mpr ⟨_, isRoot_site E hO.root2⟩)).1.holds
  exact ⟨hI.1.2.1, hI.2.2⟩

/-- The check of the reached roots is a check that the demand of the widening world keeps, at every
root. -/
theorem demCheck_reach {c : Ctx} (hS : Setup c A L) (hch : ClassChoice (c.widening A L) ch)
    {M : Key → Prop} : DemCheck (c.widening A L) A ch (Reach (c.widening A L)) M where
  world := worldCheck_reach hS
  region h := reach_region h
  swap _ hR _ hF ho :=
    have hrr := reps_reach hS hch hR hF ho
    reach_swap (env_widening hS) (hch.rep _ _ hR) hrr.1 hrr.2 hF ho

/-- Every root that canonicalizing a place in a frame that satisfies a check that the demand keeps
meets is a root, and reached when the check is that of the reached roots. -/
theorem meets_reach {M : Key → Prop} (D : DemCheck w A ch (Reach w) M) {s : Nat} {π : Place}
    {R : Key} (h : Meets w ch s π R) (hM : ∀ R, Meets w ch s π R → M R)
    (hF : HoldF (Reach w) π.frame) : ∃ dd, IsRoot w R dd ∧ Ren.Reached w R dd := by
  induction h with
  | here hf _ => exact hF.instance'.holds.2.2 _ hf.1
  | next hf hs hr hb _ ih =>
    exact ih (fun R hm => hM R (Meets.next hf hs hr hb hm))
      (next_hold D (hM _ (Meets.here hf hs)) hr hb hF)

/-! ## The entries -/

/-- The check of an instance of an answer: no root on its path, at the site of every path it stands
for, and reached by `AInstanceAt` at a sited path. -/
def ReachA (w : World) : Check where
  inst i := NoRoot w.ctx.evidence i.definition i.path ∧
    (Sited w i.path → ∃ rs, AInstanceAt w i.path i rs)
  bind _ _ := True

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- **The frame of every entry of an answer of `total` satisfies the check of the answers in the
widening world.** -/
theorem entry_reachA (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (ReachA (c.widening A L)) e.place.frame := by
  have hA := hT.1
  have E := env_widening hS
  refine hold_all' (C := ReachA (c.widening A L)) hA (TotalLaw.placedIn hT)
    (HoldI.mk ⟨⟨ms_root c, fun _ h => no_root_nil h⟩, fun _ => ⟨[], AInstanceAt.root⟩⟩ (by simp))
    (fun i x hi hM hF => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    _ _ (List.mem_iff_getElem?.mp he).choose_spec
  have hmem := List.mem_of_getElem? hi
  obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
  have hg : GoodP (c.widening A L) A ⟨Φ, ex⟩ :=
    answer_good_widening hS (chOf c A L) hT _ hmem
  have hdep := answer_depth hS hT _ hmem
  have hs := hA.2 i _ hi
  refine step_hold (C := ReachA (c.widening A L))
    ⟨⟨ms_root c, fun _ h => no_root_nil h⟩, fun _ => ⟨[], AInstanceAt.root⟩⟩ ?_ ?_
    (fun _ _ _ _ _ _ _ => trivial) hM hF hs
  · intro f n args hx
    simp only at hx
    subst hx
    have hI := hF.instance'.holds
    cases hs
    have hm : MayOut (c.widening A L) ⟨Φ, .apply f n args⟩ _ :=
      MayOut.step (M := fun _ => none)
        (AStep.step Step.apply (by simp [Place.IsElement]) (by simp [Expr.bodyOp?]) hdep) (by simp)
    exact ⟨⟨ms_apply (w := c.widening A L) hS hg hI.1.1, fun k hk => hI.1.2 k (rootAt_app hk).2⟩,
      reach_app (w := c.widening A L) hS hg hI.2 hm⟩
  · intro l fb D m dd n hx hD hm hTy hb hr j hj
    simp only at hx
    subst hx
    have hI := hF.instance'.holds
    refine ⟨⟨ms_row (c := c) (i := Φ.instance) hI.1.1 hD hm hTy (j + 1), fun k hk => ?_⟩,
      reach_row E hg hI.2 hD hm hTy hb hr j hj⟩
    rcases rootAt_row hk with ⟨-, h⟩ | ⟨h, -⟩
    · exact hI.1.2 k h
    · omega

/-- **The entry frame invariant**: the frame of every entry of an answer of `total` satisfies the check
of the reached roots in the widening world. -/
theorem entry_reach (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (Reach (c.widening A L)) e.place.frame :=
  hold_monoF (C := ReachA (c.widening A L)) (C' := Reach (c.widening A L))
    (fun _ hi => ⟨⟨hi.1.1, fun n hn => (hi.1.2 n hn).elim, fun n hn => (hi.1.2 n hn).elim⟩, hi.2,
      fun n hn => (hi.1.2 n hn).elim⟩)
    (fun _ _ hi _ n hn => (hi.1.2 n hn).elim) (entry_reachA hS hT he)

/-! ## Reached roots in the widening world -/

/-- **Safety of `class_root` in the widening world**: from the place of an entry of an answer
of `total`, for every place that `query` asks for, every root that canonicalizing it meets is a
root and is reached. -/
theorem demand_reached (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch) {σ : Place} {R : Key}
    (h : DemRaw (c.widening A L) ch e.place σ) (hm : Meets (c.widening A L) ch 0 σ R) :
    ∃ dd, IsRoot (c.widening A L) R dd ∧ Ren.Reached (c.widening A L) R dd :=
  have D := demCheck_reach hS hch (M := fun _ => True)
  meets_reach D hm (fun _ _ => trivial) (hold_demRaw (env_widening hS) hch D
    (answer_good_widening hS _ hT e he) (fun _ _ _ _ => trivial) (entry_reach hS hT he) h)

end Demand

end Lemma.Ir
