module
public import Proofs.Query.RoomCountRenRoot
public import Proofs.Query.RoomCountMust
public import Proofs.TypeSound.P_OccB

/-! Layer 9 of the room (route B), REN, item 1 (lc-run-17): **every key below a root has at most
`Kb (bmax) (rho dd)` parts**, so at most `Kq = Kb (bmax) (rhoMax)`.

A key below a root is a prefix of the path of an instance that the run makes (the instance of a
frame, of a binder, of a value): the keys a cell reaches are the prefixes of the paths of the
instances it reaches. Such an instance is made (`MadeB`): the root; a row of a `given` member of a
made instance that is a list of rows of its definition; a root of the world (`IsRoot`, the row at
the position `0` of an unsettled `given`, which the swap of a root makes); or the instance of an
application at a good place in a frame of the regions of a made instance (`Step.apply`: the path of
the frame, the application and one position per binder of the frame).

Between rows an application goes to a definition of a smaller number (`Program.dnum`), so at most
one per definition, and each adds itself and at most `bmax` positions: the binders of the frame of
a good place of an application are the operators of its occurrence (`tied_apply`), which `allOcc`
lists with as many operands pushed (`occR_occE`), so at most `bmax` (`ops_le_bmax`). A row adds a
label and a position. So a path with `r` rows has at most `2 r + (r + 1) D (1 + bmax) = Kb bmax r`
parts (`madeB_len`), and at most `min N r ≤ rho dd` rows for its definition `dd` (`madeB_rho`,
as `site_rho`). A made instance has at most `rowLimit` rows, so its path has at most
`Kb (bmax) (rho dd) ≤ Kq` parts (`madeB_kq`).

The world keeps `MadeB` (`worldCheck_kb`, the check `KB`), the swap of a root for a root of its
class keeps it (`madeB_swap`), so the run keeps it (`keeps_kb`); the frames of the entries of the
answer satisfy it (`entry_kb_widening`, `entry_kb_accepting`), so every place of the table of
`query` and of `must` is in a frame of `KB` (`ids_kb_query`, `ids_kb_must`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.Ren Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain Lemma.Link.RoomLedger

/-! ## The occurrences of the applications in `allOcc` -/

section Occ

variable {P : Program} {A : Annotations} {N : Nat}

theorem not_sizeOf_of_part {e p : Expr} (hp : p ∈ e.parts) : ¬ e.IsSizeOf := by
  intro hs
  cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp

theorem not_sizeOf_of_bodyOp {e l b : Expr} (h : e.bodyOp? = some (l, b)) : ¬ e.IsSizeOf := by
  intro hs
  cases e <;> simp [Expr.IsSizeOf, Expr.bodyOp?] at hs h

theorem occEF_none (k : Nat) (E : Room.Env) {e : Expr} (a : Ann) (hn : e.bodyOp? = none) :
    occEF P A N (k + 1) E e a =
      (E, e, a) :: (e.parts.zip a.parts).flatMap fun p => occEF P A N k E p.1 p.2 := by
  simp only [occEF, hn]

theorem occEF_some (k : Nat) (E : Room.Env) {e l b : Expr} {a al ab : Ann}
    (hb : e.bodyOp? = some (l, b)) (ha : a.parts = [al, ab]) :
    occEF P A N (k + 1) E e a =
      (E, e, a) :: (occEF P A N k E l al ++ occEF P A N k (E.push (cnt P A N E l al)) b ab) := by
  simp only [occEF, hb, Expr.parts_of_bodyOp hb, ha]

/-- **An occurrence of the program is listed by `occE` of a root of its definition**, in an
environment with one operand pushed per enclosing list operator (as many as its operators). -/
theorem occR_occE {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR P A d Γ ns ops oe ow e a) :
    ¬ e.IsSizeOf → ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d, ∃ (E : Room.Env) (k : Nat),
      SizeOf.sizeOf e < k ∧
      (∀ x ∈ occEF P A N k E e a, x ∈ occE P A N (rootEnv P A N d) r.1 r.2) ∧
      E.ops.length = oe.length := by
  induction h with
  | @member D m hD hm =>
    intro _
    refine ⟨D, hD, (m.expr, A.member d m.label),
      Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩), rootEnv P A N d, _, Nat.lt_succ_self _,
      fun x hx => hx, ?_⟩
    simp [rootEnv]
  | @size D t r hD ht hr =>
    intro _
    refine ⟨D, hD, (r.size, A.size d t.measure r.name),
      Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩), rootEnv P A N d, _, Nat.lt_succ_self _,
      fun x hx => hx, ?_⟩
    simp [rootEnv]
  | sizeOf =>
    intro h
    exact absurd trivial h
  | @part Γ ns ops oe ow e p a pa ho hp hn hg ih =>
    intro _
    have hpe : p ∈ e.parts := (List.of_mem_zip hp).1
    obtain ⟨D, hD, r, hr, E, k, hk, hsub, hlen⟩ := ih (not_sizeOf_of_part hpe)
    have hlt := Expr.sizeOf_lt_of_mem_parts hpe
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨D, hD, r, hr, E, k, by omega, fun x hx => hsub x ?_, hlen⟩
    rw [occEF_none k E a hn]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(p, pa), hp, hx⟩)
  | @operand Γ ns ops oe ow e l b a al ab ho hb hp ih =>
    intro _
    obtain ⟨D, hD, r, hr, E, k, hk, hsub, hlen⟩ := ih (not_sizeOf_of_bodyOp hb)
    have hlt := Expr.sizeOf_lt_of_mem_parts (show l ∈ e.parts by simp [Expr.parts_of_bodyOp hb])
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨D, hD, r, hr, E, k, by omega, fun x hx => hsub x ?_, hlen⟩
    rw [occEF_some k E hb hp]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  | @body Γ ns ops oe ow e l b a al ab El ho hb hp hT T₀ hty hrb ih =>
    intro _
    obtain ⟨D, hD, r, hr, E, k, hk, hsub, hlen⟩ := ih (not_sizeOf_of_bodyOp hb)
    have hlt := Expr.sizeOf_lt_of_mem_parts (show b ∈ e.parts by simp [Expr.parts_of_bodyOp hb])
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨D, hD, r, hr, E.push (cnt P A N E l al), k, by omega, fun x hx => hsub x ?_, ?_⟩
    · rw [occEF_some k E hb hp]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
    · simp [Room.Env.push, hlen]
  | @fallback Γ ns ops oe ow l fb a pa f ho hp ih =>
    intro _
    obtain ⟨D, hD, r, hr, E, k, hk, hsub, hlen⟩ := ih (by simp [Expr.IsSizeOf])
    have hpe : f ∈ (Expr.given l fb).parts := by
      simpa [Expr.parts] using (List.of_mem_zip hp).1
    have hlt := Expr.sizeOf_lt_of_mem_parts hpe
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine ⟨D, hD, r, hr, E, k, by omega, fun x hx => hsub x ?_, hlen⟩
    rw [occEF_none k E a (by simp [Expr.bodyOp?])]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(f, pa), by simpa [Expr.parts] using hp, hx⟩)

/-- **The operators around an application are at most `bmax`.** -/
theorem ops_le_bmax {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)}
    {oe : List Expr} {ow : Option Nat} {f n : Nat} {args : List (Nat × Expr)} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow (.apply f n args) a) : oe.length ≤ bmax P A N := by
  obtain ⟨D, hD, r, hr, E, k, hk, hsub, hlen⟩ := occR_occE (N := N) h (by simp [Expr.IsSizeOf])
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hx : (E, Expr.apply f n args, a) ∈ occE P A N (rootEnv P A N d) r.1 r.2 :=
    hsub _ (by simp [occEF])
  have hall : (d, (E, Expr.apply f n args, a)) ∈ allOcc P A N := by
    unfold allOcc
    exact List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD,
      List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, hx, rfl⟩⟩⟩
  have := le_foldr_max' (List.mem_map_of_mem (f := fun o : Nat × Room.Env × Expr × Ann =>
    (match o.2.2.1 with
      | .apply _ _ _ => o.2.1.ops.length
      | _ => 0)) hall)
  rw [← hlen]
  exact this

end Occ

/-! ## Keys at a site, with the binders after the applications -/

section Len

variable {P : Program} {A : Annotations}

theorem succ_mul' (x y : Nat) : (x + 1) * y = x * y + y := by ring

/-- **A key at a site of `g` with the binders counted**: with `(1 + b)` times the number of `g`, at
most `rows * (2 + D (1 + b)) + D (1 + b)` (a site has no binder positions, `site_len` with the
applications weighted). -/
theorem site_lenB (hsh : Shaped P A) (hsc : Scoped P A) (b : Nat) {q : Key} {g : Nat}
    (h : Site P (Evidence.ofPlan P A) q g) :
    q.length + (1 + b) * P.dnum A g ≤
      Key.rows q * (2 + P.definitions.length * (1 + b)) + P.definitions.length * (1 + b) := by
  have hD : ∀ d, P.dnum A d ≤ P.definitions.length := QueryDepthW.Rank.finC_dnum_le P A
  induction h with
  | root =>
    have := Nat.mul_le_mul_left (1 + b) (hD P.root)
    simp only [List.length_nil, Key.rows, Key.rowsRev, List.reverse_nil, List.map_nil, Nat.zero_mul]
    rw [Nat.mul_comm P.definitions.length]
    omega
  | @app p d n f args hs ha ih =>
    obtain ⟨l, hl⟩ := ha
    obtain ⟨f', args', he, happ⟩ := QueryDepthW.Rank.finC_applies hsh hl
    simp only [Expr.apply.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    have hlt := Program.dnum_lt hsc happ
    have h1 := Nat.mul_le_mul_left (1 + b) (show P.dnum A f + 1 ≤ P.dnum A d by omega)
    rw [Nat.mul_add] at h1
    rw [QueryDepthW.Rank.finC_rows_app, List.length_append, List.length_singleton]
    omega
  | @row p d l f j D m hs hDd hm hg ht hj ih =>
    have h1 := Nat.mul_le_mul_left (1 + b) (hD f)
    have e1 : (1 + b) * P.definitions.length = P.definitions.length * (1 + b) := Nat.mul_comm _ _
    rw [QueryDepthW.Rank.finC_rows_row, List.length_append, succ_mul']
    simp only [List.length_cons, List.length_nil]
    omega

/-- The bound of `site_lenB` is `Kb b` of the rows. -/
theorem kb_of_lenB {D r len b x : Nat} (h : len + x ≤ r * (2 + D * (1 + b)) + D * (1 + b)) :
    len ≤ 2 * r + (r + 1) * D + (r + 1) * (D * b) := by
  have e : r * (2 + D * (1 + b)) + D * (1 + b) = 2 * r + (r + 1) * D + (r + 1) * (D * b) := by
    ring
  omega

/-- `Kb` grows with the rows. -/
theorem kb_mono (P : Program) (b : Nat) {r s : Nat} (h : r ≤ s) : Kb P b r ≤ Kb P b s := by
  unfold Kb Kd
  have h1 := Nat.mul_le_mul_right P.definitions.length (Nat.add_le_add_right h 1)
  have h2 := Nat.mul_le_mul_right (P.definitions.length * b) (Nat.add_le_add_right h 1)
  omega

end Len

/-! ## The instances the run makes -/

section Made

variable {w : World} {A : Annotations} {L : Limits}

/-- **An application at a good place**: an application of the program from the definition of its
frame, under at most `bmax` binders. -/
theorem good_applies (N : Nat) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) :
    w.ctx.prog.Applies A Φ.instance.definition f ∧ Φ.bound.length ≤ bmax w.ctx.prog A N := by
  obtain ⟨Γ, ns, ops, a, ho⟩ := tied_apply hg
  obtain ⟨D, hD, r, hr, -, F, b, hm, -⟩ := occR_root ho (by simp [Expr.IsSizeOf])
  refine ⟨⟨(Φ.instance.definition, f, args, b, a), ?_, rfl, rfl⟩, ?_⟩
  · unfold Program.applications
    refine List.mem_flatMap.mpr ⟨(D, Φ.instance.definition), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
    refine List.mem_filterMap.mpr ⟨(Expr.apply f n args, F, b, a), ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨r.2, List.mem_map.mpr ⟨r, hr, rfl⟩, hm⟩
  · have := ops_le_bmax (N := N) ho
    simpa [Frame.operators] using this

/-- **An instance the run makes**, with the rows of its rows typed: the root; a row of a `given`
member of a made instance of the regions that is a list of rows of its definition; a root of the
world (`IsRoot`); the instance of an application at a good place in a frame of the regions of a
made instance. Each at most `rowLimit` rows. -/
inductive MadeB (w : World) (A : Annotations) : Instance → Prop where
  | root : MadeB w A (.mk w.ctx.prog.root [] [])
  | row {i : Instance} {l : Nat} {D : Definition} {m : MemberDecl} {dd j : Nat}
      (hi : MadeB w A i) (hRg : (RegionL w).inst i)
      (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
      (hg : m.expr.IsGiven) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
      (hr : Key.rows (i.path ++ [.label l, .position j]) ≤ w.rowLimit) :
      MadeB w A (.mk dd (i.path ++ [.label l, .position j]) [])
  | rootRow {R : Key} {dd : Nat} (hR : IsRoot w R dd) (hr : Key.rows R ≤ w.rowLimit) :
      MadeB w A (.mk dd R [])
  | app {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (hg : GoodP w A ⟨Φ, .apply f n args⟩)
      (hRg : FramesSitedProof.HoldF (RegionL w) Φ) (hi : MadeB w A Φ.instance) :
      MadeB w A (appInstW Φ f n args)

/-- The site of a root, in the evidence of the plan. -/
theorem isRoot_siteP (E : Demand.Env w A L) {R : Key} {dd : Nat} (h : IsRoot w R dd) :
    Site w.ctx.prog (Evidence.ofPlan w.ctx.prog A) (zeroToOne R) dd := by
  have := (Ctx.sitesRight w.ctx _ _).mp (isRoot_site E h)
  unfold Ctx.evidence at this
  rwa [E.ann] at this

/-- **The rows of a made instance are at most `rowLimit`.** -/
theorem madeB_rows {i : Instance} (h : MadeB w A i) : Key.rows i.path ≤ w.rowLimit := by
  cases h with
  | root => simp [Instance.path, Key.rows, Key.rowsRev]
  | row _ _ _ _ _ _ hr => exact hr
  | rootRow _ hr => exact hr
  | @app Φ f n args hg _ _ =>
    rw [appInstW_path, RKB.rows_app]
    exact goodP_rows hg

/-- **The parts of the path of a made instance, with the binders counted**: `(1 + b)` times the
number of its definition and its parts at most `rows * (2 + D (1 + b)) + D (1 + b)`. -/
theorem madeB_lenB (E : Demand.Env w A L) {i : Instance} (h : MadeB w A i) :
    i.path.length + (1 + bmax w.ctx.prog A L.rows) * w.ctx.prog.dnum A i.definition ≤
      Key.rows i.path * (2 + w.ctx.prog.definitions.length * (1 + bmax w.ctx.prog A L.rows)) +
        w.ctx.prog.definitions.length * (1 + bmax w.ctx.prog A L.rows) := by
  have hD : ∀ d, w.ctx.prog.dnum A d ≤ w.ctx.prog.definitions.length :=
    QueryDepthW.Rank.finC_dnum_le w.ctx.prog A
  generalize hb : bmax w.ctx.prog A L.rows = b
  induction h with
  | root =>
    have := Nat.mul_le_mul_left (1 + b) (hD w.ctx.prog.root)
    simp only [Instance.path, Instance.definition, List.length_nil, Key.rows, Key.rowsRev,
      List.reverse_nil, List.map_nil, Nat.zero_mul]
    rw [Nat.mul_comm w.ctx.prog.definitions.length]
    omega
  | @row i l D m dd j _ _ _ _ _ _ _ ih =>
    have h1 := Nat.mul_le_mul_left (1 + b) (hD dd)
    have e1 : (1 + b) * w.ctx.prog.definitions.length =
        w.ctx.prog.definitions.length * (1 + b) := Nat.mul_comm _ _
    rw [show (Instance.mk dd (i.path ++ [.label l, .position j]) []).path =
      i.path ++ [.label l, .position j] from rfl,
      show (Instance.mk dd (i.path ++ [.label l, .position j]) []).definition = dd from rfl]
    rw [QueryDepthW.Rank.finC_rows_row, List.length_append, succ_mul']
    simp only [List.length_cons, List.length_nil]
    omega
  | @rootRow R dd hR _ =>
    have := site_lenB E.shaped E.scope b (isRoot_siteP E hR)
    rw [zeroToOne_length, rows_zeroToOne] at this
    exact this
  | @app Φ f n args hg _ _ ih =>
    obtain ⟨happ, hbd⟩ := good_applies L.rows hg
    rw [hb] at hbd
    have hlt := Program.dnum_lt E.scope happ
    have h1 := Nat.mul_le_mul_left (1 + b)
      (show w.ctx.prog.dnum A f + 1 ≤ w.ctx.prog.dnum A Φ.instance.definition by omega)
    rw [Nat.mul_add] at h1
    have hpl : (appInstW Φ f n args).path.length = Φ.instance.path.length + 1 + Φ.bound.length := by
      rw [appInstW_path]
      simp [Frame.positions]
      omega
    have hdf : (appInstW Φ f n args).definition = f := rfl
    rw [hpl, hdf, appInstW_path, RKB.rows_app]
    omega

/-- **The path of a made instance has at most `Kb (bmax)` of its rows parts.** -/
theorem madeB_kb (E : Demand.Env w A L) {i : Instance} (h : MadeB w A i) :
    i.path.length ≤ Kb w.ctx.prog (bmax w.ctx.prog A L.rows) (Key.rows i.path) := by
  have := kb_of_lenB (madeB_lenB E h)
  unfold Kb Kd
  omega

/-- **The rows of a made instance that `k` steps of `rhoF` follow** (as `site_rhoF`). -/
theorem madeB_rhoF (E : Demand.Env w A L) {i : Instance} (h : MadeB w A i) (N : Nat) :
    ∀ k, min (N + 1) (min (Key.rows i.path)
      ((k + w.ctx.prog.dnum A i.definition) / (w.ctx.prog.definitions.length + 1))) ≤
      rhoF w.ctx.prog A N k i.definition := by
  have hD : ∀ d, w.ctx.prog.dnum A d ≤ w.ctx.prog.definitions.length :=
    QueryDepthW.Rank.finC_dnum_le w.ctx.prog A
  have hz : ∀ d, (0 + w.ctx.prog.dnum A d) / (w.ctx.prog.definitions.length + 1) = 0 := fun d =>
    Nat.div_eq_of_lt (by have := hD d; omega)
  induction h with
  | root =>
    intro k
    simp [Instance.path, Key.rows, Key.rowsRev]
  | @row i l D m dd j _ _ hDd hm hg hT _ ih =>
    intro k
    rw [show (Instance.mk dd (i.path ++ [.label l, .position j]) []).path =
      i.path ++ [.label l, .position j] from rfl,
      show (Instance.mk dd (i.path ++ [.label l, .position j]) []).definition = dd from rfl]
    cases k with
    | zero => rw [hz]; simp
    | succ k =>
      have h1 := ih k
      have h2 : min (rhoF w.ctx.prog A N k i.definition + 1) (N + 1) ≤
          rhoF w.ctx.prog A N (k + 1) dd := rhoStep_row hDd hm hg hT
      have h3 : (k + 1 + w.ctx.prog.dnum A dd) / (w.ctx.prog.definitions.length + 1) ≤
          (k + w.ctx.prog.dnum A i.definition) / (w.ctx.prog.definitions.length + 1) + 1 := by
        rw [← Nat.add_div_right _ (Nat.succ_pos _)]
        exact Nat.div_le_div_right (by have := hD dd; omega)
      rw [QueryDepthW.Rank.finC_rows_row]
      omega
  | @rootRow R dd hR _ =>
    intro k
    have := site_rhoF (N := N) E.shaped E.scope (isRoot_siteP E hR) k
    rw [rows_zeroToOne] at this
    exact this
  | @app Φ f n args hg _ _ ih =>
    intro k
    obtain ⟨happ, -⟩ := good_applies L.rows hg
    have hdf : (appInstW Φ f n args).definition = f := rfl
    rw [hdf, appInstW_path, RKB.rows_app]
    cases k with
    | zero => rw [hz]; simp
    | succ k =>
      have hlt := Program.dnum_lt E.scope happ
      have h1 := ih k
      have h2 : rhoF w.ctx.prog A N k Φ.instance.definition ≤ rhoF w.ctx.prog A N (k + 1) f :=
        rhoStep_app happ
      have h3 : (k + 1 + w.ctx.prog.dnum A f) / (w.ctx.prog.definitions.length + 1) ≤
          (k + w.ctx.prog.dnum A Φ.instance.definition) / (w.ctx.prog.definitions.length + 1) :=
        Nat.div_le_div_right (by omega)
      omega

/-- **A made instance with `r` rows has `min N r ≤ rho` of its definition.** -/
theorem madeB_rho (E : Demand.Env w A L) {i : Instance} (h : MadeB w A i) (N : Nat) :
    min N (Key.rows i.path) ≤ rho w.ctx.prog A N i.definition := by
  have h1 := madeB_rhoF E h N (depthFuel w.ctx.prog N)
  have h2 : N + 1 ≤ (depthFuel w.ctx.prog N + w.ctx.prog.dnum A i.definition) /
      (w.ctx.prog.definitions.length + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    unfold depthFuel
    exact Nat.le_add_right _ _
  unfold rho
  omega

/-- **The definition of a made instance is a definition of the program.** -/
theorem madeB_lt (E : Demand.Env w A L) {i : Instance} (h : MadeB w A i) :
    i.definition < w.ctx.prog.definitions.length := by
  cases h with
  | root => exact E.typed.1
  | @row i l D m dd j _ _ hD hm _ hT _ =>
    have hmem := List.mem_of_find?_eq_some hm
    have hwf := ((E.typed.2.2 _ D hD).2.1 m hmem).1
    rcases hT with ht | ht
    · rw [ht] at hwf
      exact hwf.2 dd (Finset.mem_singleton_self dd)
    · rw [ht] at hwf
      exact hwf.2
  | @rootRow R dd hR hr =>
    obtain ⟨dd', hs', hlt, -⟩ :=
      sited_root_len E (sited_iff.mpr ⟨dd, isRoot_site E hR⟩) hR.shape (E.hyp.rows ▸ hr)
    rw [isRoot_site E hR] at hs'
    cases hs'
    exact hlt
  | @app Φ f n args hg _ _ =>
    obtain ⟨⟨a, ha, -, rfl⟩, -⟩ := good_applies L.rows hg
    exact E.scope.2.1 a ha

/-- **Every key below a root has at most `Kq` parts**: the path of a made instance has at most
`Kb (bmax) (rho dd)` parts, `dd` its definition, so at most `Kq`; so has every prefix of it. -/
theorem madeB_kq (E : Demand.Env w A L) {i : Instance} (h : MadeB w A i) :
    i.path.length ≤ Kb w.ctx.prog (bmax w.ctx.prog A L.rows) (rho w.ctx.prog A L.rows i.definition) ∧
      i.path.length ≤ Kq w.ctx.prog A L.rows := by
  have hr := madeB_rows h
  rw [E.hyp.rows] at hr
  have h1 := madeB_rho E h L.rows
  have h2 : Key.rows i.path ≤ rho w.ctx.prog A L.rows i.definition := by omega
  have h3 := (madeB_kb E h).trans (kb_mono _ _ h2)
  exact ⟨h3, h3.trans (kb_mono _ _ (rho_le_rhoMax (madeB_lt E h)))⟩

/-- **Every key below a root has at most `Kq` parts**: a prefix of the path of a made instance. -/
theorem madeB_prefix_kq (E : Demand.Env w A L) {i : Instance} (h : MadeB w A i) {k : Key}
    (hk : k <+: i.path) : k.length ≤ Kq w.ctx.prog A L.rows :=
  hk.length_le.trans (madeB_kq E h).2

end Made

/-! ## The world and the run keep the made instances -/

section Check

variable {w : World} {A : Annotations} {L : Limits}

/-- **The check of the made instances**: made (`MadeB`) and in the regions; binders in the regions. -/
def KB (w : World) (A : Annotations) : Check where
  inst i := MadeB w A i ∧ (RegionL w).inst i
  bind Φ _ t _ := (RegionL w).bind Φ.instance t

theorem regionF_kb {Φ : Frame} (h : HoldF (KB w A) Φ) : FramesSitedProof.HoldF (RegionL w) Φ :=
  MadeXProof.toRF (C := KB w A) (C' := RegionL w) (fun _ h => h.2) (fun _ _ _ _ h => h) h

theorem madeB_of_kb {Φ : Frame} (h : HoldF (KB w A) Φ) : MadeB w A Φ.instance :=
  h.instance'.holds.1

/-- **The world keeps `KB`.** -/
theorem worldCheck_kb (E : Demand.Env w A L) : WorldCheck w A (KB w A) where
  root := ⟨.root, (worldCheck_regionL E).root⟩
  app {Φ f n args} hg hF hm :=
    ⟨MadeB.app hg (regionF_kb hF) (madeB_of_kb hF), (worldCheck_regionL E).app hg (regionF_kb hF) hm⟩
  row {Φ l fb D m dd n} hg hF hD hm hT hb hr j hj := by
    have hI := regionF_kb hF
    have hk := E.hyp.setup.intake.1 _ (by rw [hr]; simp)
    refine ⟨MadeB.row (madeB_of_kb hF) hF.instance'.holds.2 hD hm
      (given_of_key (regionL_inst hI.instance').1 hk (keyOf_matches hk) hD hm) hT ?_,
      (worldCheck_regionL E).row hg hI hD hm hT hb hr j hj⟩
    rw [E.hyp.rows]
    exact Ctx.Intake.rows_le E.hyp.setup.intake hr (by omega) (by omega)
  sup {Φ l D m dd} hF hb hD hm hT hs hN :=
    ⟨MadeB.rootRow ⟨Φ, l, D, m, rfl, (regionL_inst (regionF_kb hF).instance').1, hD, hm, hT, hs⟩ hN,
      (worldCheck_regionL E).sup (regionF_kb hF) hb hD hm hT hs hN⟩
  list {π v ts j t} hg hF _ hm hv ht _ _ _ :=
    (worldCheck_regionL E).list hg (regionF_kb hF) hm hv (List.mem_of_getElem? ht)
  pend {Φ op l b} _ _ hF := (worldCheck_regionL E).pend (regionF_kb hF)

theorem rI_definition (fk : Key → Key) (i : Instance) : (rI fk i).definition = i.definition := by
  cases i
  rfl

section Swap

variable {R R' : Key} {dd : Nat}

/-- **The swap of a root for a root of its class keeps a made instance** below the root. -/
theorem madeB_swap (E : Demand.Env w A L) (hO : OneClass w R R' dd) {i : Instance}
    (h : MadeB w A i) : (RegionL w).inst i → oI (Below R R) i → MadeB w A (rI (swapK R R') i) := by
  have hR := hO.root1
  have hW := E.wlaws hO
  have hrw : ∀ k, Below R R' k → Key.rows (swapK R R' k) = Key.rows k :=
    fun k hk => rows_swap hO hk
  induction h with
  | root =>
    intro _ ho
    have hp : R <+: [] := (oI_path _ ho).elim id id
    obtain ⟨q, l, hq⟩ := hR.shape
    rw [List.prefix_nil] at hp
    rw [hp] at hq
    simp at hq
  | @row i l D m dd0 j hi hRg hD hm hg hT hr ih =>
    intro hRc ho
    have hp : R <+: i.path ++ [.label l, .position j] := (oI_path _ ho).elim id id
    by_cases hpi : R <+: i.path
    · obtain ⟨hn, ht⟩ := rootAt_of_prefix hR hpi
      have hoi : oI (Below R R) i := by
        have := hRg.2 _ hn
        rwa [ht] at this
      have hsw : swapK R R' (i.path ++ [.label l, .position j]) =
          swapK R R' i.path ++ [.label l, .position j] := by
        rw [swap_one hp, swap_one hpi, List.append_assoc,
          List.drop_append_of_le_length hpi.length_le]
      have hrI : rI (swapK R R') (.mk dd0 (i.path ++ [.label l, .position j]) []) =
          .mk dd0 ((rI (swapK R R') i).path ++ [.label l, .position j]) [] := by
        rw [rI_path, ← hsw]
        simp [rI, rArgs]
      rw [hrI]
      refine MadeB.row (ih hRg hoi) (instL_swap E hO hRg hoi) (by rw [rI_definition]; exact hD)
        hm hg hT ?_
      rw [rI_path, ← hsw, rows_swap hO (Or.inl hp)]
      exact hr
    · obtain ⟨y, hy⟩ := hp
      have hRe : R = i.path ++ [.label l, .position j] := by
        rcases List.eq_nil_or_concat y with rfl | ⟨y', s, rfl⟩
        · simpa using hy
        · exfalso
          have hy' : (R ++ y') ++ [s] = (i.path ++ [.label l]) ++ [.position j] := by
            simpa using hy
          have h1 := (List.append_inj' hy' rfl).1
          rcases List.eq_nil_or_concat y' with rfl | ⟨y'', s', rfl⟩
          · rw [List.append_nil] at h1
            have := hR.last
            rw [h1] at this
            simp at this
          · have h2 : (R ++ y'') ++ [s'] = i.path ++ [.label l] := by simpa using h1
            exact hpi ⟨y'', (List.append_inj' h2 rfl).1⟩
      have hj : j = 0 := by
        have := hR.last
        rw [hRe] at this
        simpa using this
      subst hj
      have hdd : dd = dd0 := by
        have hz := isRoot_site E hR
        rw [hRe] at hz
        exact hRc.1 _ (matches_zeroToOne _) dd hz
      subst hdd
      have hrI : rI (swapK R R') (.mk dd (i.path ++ [.label l, .position 0]) []) = .mk dd R' [] := by
        rw [← hRe]
        simp [rI, rArgs, swap_one (List.prefix_refl R)]
      rw [hrI]
      refine MadeB.rootRow hO.root2 ?_
      rw [← hO.rows, hRe]
      exact hr
  | @rootRow R0 dd0 hR0 hr =>
    intro _ ho
    have hp : R <+: R0 := (oI_path _ ho).elim id id
    obtain ⟨y, hy⟩ := hp
    have hsw : swapK R R' R0 = R' ++ y := by
      rw [← hy, swap_one (List.prefix_append _ _), List.drop_left]
    have hrows := rows_swap hO (Or.inl (show R <+: R0 from ⟨y, hy⟩))
    rw [← hy] at hR0
    have hrI : rI (swapK R R') (.mk dd0 R0 []) = .mk dd0 (R' ++ y) [] := by
      rw [← hsw]
      simp [rI, rArgs]
    rw [hrI]
    refine MadeB.rootRow (isRoot_shift E hO hR0) ?_
    rw [← hsw, hrows]
    exact hr
  | @app Φ f n args hg hRg _ ih =>
    intro _ ho
    obtain ⟨q, l, hq⟩ := hR.shape
    have hpre : R <+: Φ.instance.path := by
      have hp : R <+: (appInstW Φ f n args).path := (oI_path _ ho).elim id id
      rw [hq] at hp ⊢
      have hp' : q ++ [.label l, .position 0] <+: Φ.instance.path ++
          ([.application n] ++ Φ.positions.map Segment.position) := by
        rw [← List.append_assoc]; exact hp
      exact root_prefix_app hp'
    obtain ⟨hn, ht⟩ := rootAt_of_prefix hR hpre
    have hoΦ : oF (Below R R) Φ := by
      have := regionL_frame hRg hn
      rwa [ht] at this
    have hp : oP (Below R R') (⟨Φ, .apply f n args⟩ : Place) :=
      oF_mono (fun _ hk => hk.elim Or.inl Or.inl) hoΦ
    have hsw : rI (swapK R R') (appInstW Φ f n args) =
        appInstW (rF (swapK R R') Φ) f n args := by
      rw [hq] at hpre ⊢
      exact swap_appInstW hpre
    rw [hsw]
    refine MadeB.app ((goodP_iff hW.laws hrw hp).mpr hg) (regionL_swap E hO hRg hoΦ) ?_
    rw [OutcomeChain.rF_instance]
    exact ih (regionL_inst hRg.instance') (oF_instance _ hoΦ)

/-- **The swap of a root for a root of its class keeps a frame of `KB`** below the root. -/
theorem kb_swap (E : Demand.Env w A L) (hO : OneClass w R R' dd) {Φ : Frame}
    (hF : HoldF (KB w A) Φ) (ho : oF (Below R R) Φ) : HoldF (KB w A) (rF (swapK R R') Φ) :=
  Lemma.Ir.FrameHold.hold_rF (K := Below R R) (C := KB w A) (C' := KB w A)
    (fun _ hi hoi => ⟨madeB_swap E hO hi.1 hi.2 hoi, instL_swap E hO hi.2 hoi⟩)
    (fun _ _ _ _ hc hΨ ht => by
      show (RegionL w).bind (rF (swapK R R') _).instance _
      rw [OutcomeChain.rF_instance]
      exact bind_swap hO hc (oF_instance _ hΨ) ht) hF ho

end Swap

/-- **The run keeps `KB`.** -/
theorem keeps_kb (E : Demand.Env w A L) : Keeps w A (KB w A) :=
  keeps_of E (worldCheck_kb E) fun hO' _ hF ho => kb_swap E hO' hF ho

/-- **A made instance of a frame of `KB` has at most `Kq` parts on its path.** -/
theorem kb_kq (E : Demand.Env w A L) {Φ : Frame} (h : HoldF (KB w A) Φ) :
    Φ.instance.path.length ≤ Kb w.ctx.prog (bmax w.ctx.prog A L.rows)
        (rho w.ctx.prog A L.rows Φ.instance.definition) ∧
      Φ.instance.path.length ≤ Kq w.ctx.prog A L.rows :=
  madeB_kq E (madeB_of_kb h)

end Check

/-! ## The entries and the places of the run -/

section Entries

variable {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}

/-- **The frame of every entry of the answer of `total` satisfies `KB` in the widening world.** -/
theorem entry_kb_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (KB (c.widening A L) A) e.place.frame := by
  have E : Demand.Env (c.widening A L) A L := env_widening hS
  have hA := hT.1
  have hall := hT.placedIn
  have hgood : ∀ a ∈ es, GoodP (c.widening A L) A a.place :=
    answer_good_widening hS (chOf c A L) hT
  have hbind : ∀ (Φ : Frame) (op l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat)
      (a : Entry), HasEntry es ⟨Φ, op⟩ → op.bodyOp? = some (l, b) → a ∈ es →
      a.place = ⟨Φ, l⟩ → a.outcome = .val v → v.asList? = some ts → ts[j]? = some t →
      (KB (c.widening A L) A).bind Φ op t (j + 1) := by
    intro Φ op l b v ts t j a hE _ _ _ _ _ _
    obtain ⟨e', he', hep⟩ := hE
    have hpath : Segment.position 0 ∉ Φ.instance.path := by
      have := entry_path hS hA hall he'
      rw [hep] at this
      exact this
    exact fun n hn => absurd (MadeXProof.zero_of_rootAt hn) hpath
  have hroot : (KB (c.widening A L) A).inst (.mk c.prog.root [] []) :=
    ⟨.root, (worldCheck_regionL E).root⟩
  refine (ReachHold.placedIn_holdF (C := KB (c.widening A L) A) (HoldI.mk hroot (by simp))
    (fun i x hi hM hF => ?_) (fun Φ op l b v ts t j hE _ hb hl hv ht => ?_)).all hA hall e he
  · have hmem := List.mem_of_getElem? hi
    have hgx := hgood x hmem
    obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hs := hA.2 i _ hi
    refine step_hold (C := KB (c.widening A L) A) hroot (fun f n args hex => ?_)
      (fun l fb D m dd n hex hD hm hTy hb hr j hj => ?_) (fun l b v ts hb hl hv j t ht => ?_) hM hF hs
    · simp only at hex
      subst hex
      exact ⟨MadeB.app hgx (regionF_kb hF) (madeB_of_kb hF),
        MadeXProof.regionL_app E hgx (regionF_kb hF)⟩
    · have hk : (c.widening A L).ctx.evidence.KeyOf (c.widening A L).ctx.prog
          (Φ.instance.path ++ [.label l]) := hS.intake.1 _ (by rw [hr]; simp)
      refine ⟨MadeB.row (madeB_of_kb hF) hF.instance'.holds.2 hD hm
        (given_of_key (regionL_inst (regionF_kb hF).instance').1 hk (keyOf_matches hk) hD hm) hTy ?_,
        MadeXProof.regionL_row (regionF_kb hF) hD hm hTy j⟩
      rw [E.hyp.rows]
      exact Ctx.Intake.rows_le hS.intake hr (by omega) (by omega)
    · obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hl
      exact hbind Φ ex l b v ts t j a ⟨_, hmem, rfl⟩ hb (List.mem_of_getElem? hka) hap hao hv ht
  · obtain ⟨k, a, hka, hap, hao⟩ := RKA.entry_of_memo hl
    exact hbind Φ op l b v ts t j a hE hb (List.mem_of_getElem? hka) hap hao hv ht

/-- **The frame of every entry of the answer of `total` satisfies `KB` in the accepting world.** -/
theorem entry_kb_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (KB (c.accepting A L) A) e.place.frame := by
  have E : Demand.Env (c.accepting A L) A L := env_accepting hS
  have hA := hT.1
  have hall := hT.placedIn
  have hgood : ∀ a ∈ es, GoodP (c.accepting A L) A a.place :=
    answer_good_accepting hS (chOfA c A L) hT
  have hbind : ∀ (Φ : Frame) (op l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat)
      (a : Entry), HasEntry es ⟨Φ, op⟩ → op.bodyOp? = some (l, b) → a ∈ es →
      a.place = ⟨Φ, l⟩ → a.outcome = .val v → v.asList? = some ts → ts[j]? = some t →
      (KB (c.accepting A L) A).bind Φ op t (j + 1) := by
    intro Φ op l b v ts t j a hE _ _ _ _ _ _
    obtain ⟨e', he', hep⟩ := hE
    have hpath : Segment.position 0 ∉ Φ.instance.path := by
      have := entry_path hS hA hall he'
      rw [hep] at this
      exact this
    exact fun n hn => absurd (MadeXProof.zero_of_rootAt hn) hpath
  have hroot : (KB (c.accepting A L) A).inst (.mk c.prog.root [] []) :=
    ⟨.root, (worldCheck_regionL E).root⟩
  refine (ReachHold.placedIn_holdF (C := KB (c.accepting A L) A) (HoldI.mk hroot (by simp))
    (fun i x hi hM hF => ?_) (fun Φ op l b v ts t j hE _ hb hl hv ht => ?_)).all hA hall e he
  · have hmem := List.mem_of_getElem? hi
    have hgx := hgood x hmem
    obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hs := hA.2 i _ hi
    refine step_hold (C := KB (c.accepting A L) A) hroot (fun f n args hex => ?_)
      (fun l fb D m dd n hex hD hm hTy hb hr j hj => ?_) (fun l b v ts hb hl hv j t ht => ?_) hM hF hs
    · simp only at hex
      subst hex
      exact ⟨MadeB.app hgx (regionF_kb hF) (madeB_of_kb hF),
        MadeXProof.regionL_app E hgx (regionF_kb hF)⟩
    · have hk : (c.accepting A L).ctx.evidence.KeyOf (c.accepting A L).ctx.prog
          (Φ.instance.path ++ [.label l]) := hS.intake.1 _ (by rw [hr]; simp)
      refine ⟨MadeB.row (madeB_of_kb hF) hF.instance'.holds.2 hD hm
        (given_of_key (regionL_inst (regionF_kb hF).instance').1 hk (keyOf_matches hk) hD hm) hTy ?_,
        MadeXProof.regionL_row (regionF_kb hF) hD hm hTy j⟩
      rw [E.hyp.rows]
      exact Ctx.Intake.rows_le hS.intake hr (by omega) (by omega)
    · obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hl
      exact hbind Φ ex l b v ts t j a ⟨_, hmem, rfl⟩ hb (List.mem_of_getElem? hka) hap hao hv ht
  · obtain ⟨k, a, hka, hap, hao⟩ := RKA.entry_of_memo hl
    exact hbind Φ op l b v ts t j a hE hb (List.mem_of_getElem? hka) hap hao hv ht

/-- **Every place of the table of `query` is in a frame of `KB`**, when the records of the run are
exact; so the path of its instance has at most `Kq` parts. -/
theorem ids_kb_query {ch : Key → Key} {rec : Place → ARec → Prop} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π : Place}
    (h : Ids .query (c.widening A L) ch e.place rec π) :
    GoodP (c.widening A L) A π ∧ HoldF (KB (c.widening A L) A) π.frame ∧
      π.frame.instance.path.length ≤ Kq c.prog A L.rows := by
  have E : Demand.Env (c.widening A L) A L := env_widening hS
  have H := worldCheck_kb E
  obtain ⟨hg, hF⟩ := ids_hold E (keeps_kb E) hch
    (fun σ a hg hF ha => rep_hold H E.ranked hg hF (hrep σ a ha))
    (answer_good_widening hS (chOf c A L) hT e he) (entry_kb_widening hS hT he) h
  exact ⟨hg, hF, (kb_kq E hF).2⟩

/-- **Every place of the table of `must` is in a frame of `KB`**, when the records of the run are
exact; so the path of its instance has at most `Kq` parts. -/
theorem ids_kb_must {ch : Key → Key} {rec : Place → ARec → Prop} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) {π : Place}
    (h : Ids .must (c.accepting A L) ch e.place rec π) :
    GoodP (c.accepting A L) A π ∧ HoldF (KB (c.accepting A L) A) π.frame ∧
      π.frame.instance.path.length ≤ Kq c.prog A L.rows := by
  have E : Demand.Env (c.accepting A L) A L := env_accepting hS
  have H := worldCheck_kb E
  obtain ⟨hg, hF⟩ := ids_hold E (keeps_kb E) hch
    (fun σ a hg hF ha => rep_hold H E.ranked hg hF (hrep σ a ha))
    (answer_good_accepting hS (chOfA c A L) hT e he) (entry_kb_accepting hS hT he) h
  exact ⟨hg, hF, (kb_kq E hF).2⟩

end Entries

end Lemma.Link.RoomCount
