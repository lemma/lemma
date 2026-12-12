module

public import Proofs.QueryOutcomeChainClosurePaths
public import Proofs.QueryPinnedUnique
public import Proofs.QueryFix

/-! Part OE of goal 5, run 21: **(F1) of `PathsOK` from pinning** (`madeX_unique`).

Run 20 left (F1): two instances of a chain with one path and one definition are one. The plan of run
20 was a `μ`-based provenance (an instance-relative `ElemsBelow`). That cannot give (F1): two
instances of one application at one path differ only when the binders of their maker frames differ at
one position of one list place, and `μ` orders levels, not outcomes: the list place may have had two
outcomes with other elements at that position, and nothing in `μ` relates the outcome a frame was
made from to the outcome another frame was made from. What does relate them is **pinning**: a good
list place that does not change has one outcome (`pinned_unique`, `pinned_uniqueA`), and a list
operator steps over the elements of its list only when the list does not change (`AStep.step`,
`AStep.found`). So:

- `IdxS`: a binder at a position `j + 1` is the element `j` of a list value of its list place that a
  source admits (`SrcW`: a list outcome of a good place that does not change, what the step of its
  operator made it from);
- `frame_pin`: two good frames with `IdxS` of a source with one value at each place (`PinS`), one
  instance, owner, operators and positions are one (`PinW`: a good place that does not change has one
  outcome, `pin_widening`, `pin_accepting`, so `SrcW` has one value, `pinS_of_pinW`);
- `MadeX`: the instances the world makes, with their makers (the root, a row of a member of a list of
  rows of a made instance, an application at a good place in a frame with `IdxS` of a made instance);
- `madeX_unique`: two made instances with one path are one (by the names of the applications of a
  definition, distinct in a planned program: `Scoped`, `apply_key_unique`).

Then (F1) holds for every chain whose instances are made (`pathsOK₁_of_madeX`). What is left for
(F1) is that the instances of the chains are `MadeX` (a world check as `madeC`, with the entries of
the accepting world). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

variable {w : World} {A : Annotations}

/-! ## Pinned list places -/

/-- **A good place that does not change has one outcome.** -/
def PinW (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (o o' : Outcome), GoodP w A π → ¬ w.Changes π → MayOut w π o → MayOut w π o' →
    o = o'

open QueryDepthW.Fix in
theorem pin_widening {c : Ctx} {L : Limits} (hS : Setup c A L) : PinW (c.widening A L) A := by
  intro π o o' hg hnc h h'
  refine pinned_unique hS hg (fun hm => hnc ?_) h h'
  exact (fix_good (fix_exists hS)
    (good_of_with (w := c.wideningCh A L (fun _ => False)) (Ch := chOf c A L) hg)).mpr hm

open QueryDepthW.Fix in
theorem pin_accepting {c : Ctx} {L : Limits} (hS : Setup c A L) : PinW (c.accepting A L) A := by
  intro π o o' hg hnc h h'
  refine pinned_uniqueA hS hg (fun hm => hnc ?_) h h'
  exact (fix_good (fix_existsA hS)
    (good_of_with (w := c.acceptingCh A L (fun _ => False)) (Ch := chOfA c A L) hg)).mpr hm

/-! ## Binders made from the element of a list outcome at their position -/

/-- **A list outcome of a good place that does not change**: the sources of the binders of the
frames of the world `w`. -/
def SrcW (w : World) (A : Annotations) (κ : Place) (v : Value) : Prop :=
  GoodP w A κ ∧ ¬ w.Changes κ ∧ MayOut w κ (.val v)

/-- **The binders of `Φ` are the elements at their positions of a source**: a binder at the position
`j + 1` is the element `j` of a list value `Src` admits at the list place of its operator in the
frame outside it. -/
def IdxS (Src : Place → Value → Prop) (Φ : Frame) : Prop :=
  ∀ (k : Nat) (t : Thunk) (j : Nat) (op : Expr), Φ.bound[k]? = some ((t, j + 1), op) →
    ∃ l b v ts, op.bodyOp? = some (l, b) ∧ Src ⟨outside Φ.instance Φ.bound Φ.owner k, l⟩ v ∧
      v.asList? = some ts ∧ ts[j]? = some t

/-- A source with one value at each place. -/
def PinS (Src : Place → Value → Prop) : Prop := ∀ κ v v', Src κ v → Src κ v' → v = v'

theorem pinS_of_pinW (h : PinW w A) : PinS (SrcW w A) :=
  fun κ _ _ ⟨hg, hnc, hv⟩ ⟨_, _, hv'⟩ => Outcome.val.inj (h κ _ _ hg hnc hv hv')

/-- **Two good frames whose binders are the elements at their positions, with one instance, owner,
operators and positions, are one.** -/
theorem frame_pin {Src : Place → Value → Prop} (hpin : PinS Src) {Φ Ψ : Frame}
    (hg : GoodF w A Φ) (hg' : GoodF w A Ψ) (hI : IdxS Src Φ) (hI' : IdxS Src Ψ) (hi : Φ.instance = Ψ.instance) (ho : Φ.owner = Ψ.owner)
    (hop : Φ.operators = Ψ.operators) (hpos : Φ.positions = Ψ.positions) : Φ = Ψ := by
  by_contra hne
  have hb : Φ.bound ≠ Ψ.bound := fun hb => hne (frame_ext hi hb ho)
  obtain ⟨xs, ys, rest, β, β', op, h1, h2, h3⟩ := fork_of_ne hop hb
  have hlen : Φ.bound.length = Ψ.bound.length := by
    have := congrArg List.length hop
    simpa [Frame.operators] using this
  have hxy : xs.length = ys.length := by
    rw [h1, h2] at hlen
    simp at hlen
    omega
  obtain ⟨t, j⟩ := β
  obtain ⟨t', j'⟩ := β'
  have hk : Φ.bound[xs.length]? = some ((t, j), op) := by rw [h1]; simp
  have hk' : Ψ.bound[xs.length]? = some ((t', j'), op) := by rw [h2, hxy]; simp
  have hjj : j = j' := by
    have := congrArg (·[xs.length]?) hpos
    simp only [Frame.positions, List.getElem?_map, hk, hk', Option.map_some] at this
    exact Option.some.inj this
  subst hjj
  have hX : outside Φ.instance Φ.bound Φ.owner xs.length =
      outside Ψ.instance Ψ.bound Ψ.owner xs.length := by
    have e : ∀ (zs : List ((Thunk × Nat) × Expr)) x, (zs ++ x :: rest).drop (zs.length + 1) = rest :=
      fun zs x => by
        rw [List.drop_append, List.drop_of_length_le (by omega)]
        simp
    simp only [outside]
    rw [hi, ho, h1, h2, e, hxy, e]
  obtain ⟨i, bs, ow⟩ := Φ
  obtain ⟨i', bs', ow'⟩ := Ψ
  cases j with
  | zero =>
    cases hg with
    | mk _ hgb =>
    cases hg' with
    | mk _ hgb' =>
    have e1 := hgb _ _ _ _ hk
    have e2 := hgb' _ _ _ _ hk'
    cases e1 with
    | zero hbo _ =>
      cases e2 with
      | zero hbo' _ =>
        rw [hbo] at hbo'
        cases hbo'
        exact h3 (by simp only [Frame.instance, Frame.bound, Frame.owner] at hX; rw [hX])
      | pos _ hj _ => exact hj rfl
    | pos _ hj _ => exact hj rfl
  | succ j =>
    obtain ⟨l, b, v, ts, hbo, hv, hts, htj⟩ := hI _ _ _ _ hk
    obtain ⟨l', b', v', ts', hbo', hv', hts', htj'⟩ := hI' _ _ _ _ hk'
    rw [hbo] at hbo'
    cases hbo'
    simp only [Frame.instance, Frame.bound, Frame.owner] at hX hv' hv
    rw [← hX] at hv'
    have hvv := hpin _ _ _ hv hv'
    subst hvv
    rw [hts] at hts'
    cases hts'
    rw [htj] at htj'
    cases htj'
    exact h3 rfl

/-! ## Paths -/

theorem last_inj {α : Type} {X Y : List α} {a b : α} (h : X ++ [a] = Y ++ [b]) : X = Y ∧ a = b := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

/-- **The path of an application instance determines the path of its maker, the application and
the positions.** -/
theorem app_path_inj {p₁ p₂ : Key} {n₁ n₂ : Nat} {ps₁ : List Nat} :
    ∀ {ps₂ : List Nat}, p₁ ++ [.application n₁] ++ ps₁.map Segment.position =
      p₂ ++ [.application n₂] ++ ps₂.map Segment.position → p₁ = p₂ ∧ n₁ = n₂ ∧ ps₁ = ps₂ := by
  induction ps₁ using List.reverseRecOn with
  | nil =>
    intro ps₂ h
    rcases List.eq_nil_or_concat ps₂ with rfl | ⟨ys, y, rfl⟩
    · simp only [List.map_nil, List.append_nil] at h
      obtain ⟨h1, h2⟩ := last_inj h
      cases h2
      exact ⟨h1, rfl, rfl⟩
    · simp only [List.map_nil, List.append_nil, List.concat_eq_append, List.map_append,
        List.map_cons, ← List.append_assoc] at h
      exact absurd (last_inj h).2 (by simp)
  | append_singleton ps x ih =>
    intro ps₂ h
    rcases List.eq_nil_or_concat ps₂ with rfl | ⟨ys, y, rfl⟩
    · simp only [List.map_nil, List.append_nil, List.map_append, List.map_cons,
        ← List.append_assoc] at h
      exact absurd (last_inj h).2 (by simp)
    · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
        ← List.append_assoc] at h
      obtain ⟨h1, h2⟩ := last_inj h
      cases h2
      obtain ⟨hp, hn, hps⟩ := ih h1
      exact ⟨hp, hn, by rw [hps, List.concat_eq_append]⟩

/-- **A row is no application instance.** -/
theorem row_ne_app (q : Key) (l k : Nat) (p : Key) (n : Nat) (ps : List Nat) :
    q ++ [.label l, .position k] ≠ p ++ [.application n] ++ ps.map Segment.position := by
  intro h
  rw [show q ++ [Segment.label l, .position k] = (q ++ [.label l]) ++ [.position k] by simp] at h
  rcases List.eq_nil_or_concat ps with rfl | ⟨ys, y, rfl⟩
  · simp only [List.map_nil, List.append_nil] at h
    exact absurd (last_inj h).2 (by simp)
  · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc] at h
    have h1 := (last_inj h).1
    rcases List.eq_nil_or_concat ys with rfl | ⟨zs, z, rfl⟩
    · simp only [List.map_nil, List.append_nil] at h1
      exact absurd (last_inj h1).2 (by simp)
    · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
        ← List.append_assoc] at h1
      exact absurd (last_inj h1).2 (by simp)

theorem row_path_inj {q₁ q₂ : Key} {l₁ l₂ k₁ k₂ : Nat}
    (h : q₁ ++ [.label l₁, .position k₁] = q₂ ++ [.label l₂, .position k₂]) :
    q₁ = q₂ ∧ l₁ = l₂ ∧ k₁ = k₂ := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
  exact ⟨h1, h2⟩

/-! ## One occurrence of each application of a definition -/

/-- The name of an application. -/
def appName : Expr → Option Nat
  | .apply _ n _ => some n
  | _ => none

theorem flatMap_eq_of {α β γ : Type} {xs : List α} {f : α → List β} {k : α → γ} {G : γ → List β}
    (h : ∀ x ∈ xs, f x = G (k x)) : xs.flatMap f = (xs.map k).flatMap G := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **The keys of the occurrences of an expression are the occurrences, expression by expression.** -/
theorem occK_map : ∀ (fuel : Nat) (oe : List Expr) (F : Nat) (b : Bool) (a : Ann) (e : Expr),
    (Expr.occK fuel oe a e).map (·.2.1) = (Expr.occFuel fuel F b a e).map (·.1)
  | 0, _, _, _, _, _ => rfl
  | k + 1, oe, F, b, a, e => by
    rw [Expr.occK_succ, Expr.occFuel_succ, List.map_cons, List.map_cons, List.map_flatMap,
      List.map_flatMap]
    congr 1
    let G : Expr × Ann → List Expr := fun x => (Expr.occFuel k 0 false x.2 x.1).map (·.1)
    have e1 : (Expr.childrenK oe a e).flatMap (fun c => (Expr.occK k c.2.2 c.2.1 c.1).map (·.2.1)) =
        ((Expr.childrenK oe a e).map fun c => (c.1, c.2.1)).flatMap G :=
      flatMap_eq_of fun c _ => occK_map k c.2.2 0 false c.2.1 c.1
    have e2 : (Expr.children F b a e).flatMap
        (fun c => (Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1).map (·.1)) =
        ((Expr.children F b a e).map fun c => (c.1, c.2.1)).flatMap G :=
      flatMap_eq_of fun c _ => (occK_map k [] c.2.2.1 c.2.2.2 c.2.1 c.1).symm.trans
        (occK_map k [] 0 false c.2.1 c.1)
    rw [e1, e2, childrenK_shape oe F b a e]

/-- Two elements of a list that `φ` names alike are one, when the names are distinct. -/
theorem eq_of_filterMap_nodup {α : Type} {φ : α → Option Nat} :
    ∀ {L : List α}, (L.filterMap φ).Nodup → ∀ {x y : α} {n : Nat}, x ∈ L → y ∈ L →
      φ x = some n → φ y = some n → x = y
  | [], _, _, _, _, hx, _, _, _ => by simp at hx
  | z :: L, hN, x, y, n, hx, hy, hxn, hyn => by
    rw [List.filterMap_cons] at hN
    have hT : (L.filterMap φ).Nodup := by
      cases hz : φ z with
      | none => rw [hz] at hN; exact hN
      | some m => rw [hz] at hN; exact (List.nodup_cons.mp hN).2
    have hmem : ∀ {u : α}, u ∈ L → φ u = some n → n ∈ L.filterMap φ :=
      fun hu hun => List.mem_filterMap.mpr ⟨_, hu, hun⟩
    rcases List.mem_cons.mp hx with hxz | hxL
    · rcases List.mem_cons.mp hy with hyz | hyL
      · rw [hxz, hyz]
      · rw [hxz] at hxn
        rw [hxn] at hN
        exact absurd (hmem hyL hyn) (List.nodup_cons.mp hN).1
    · rcases List.mem_cons.mp hy with hyz | hyL
      · rw [hyz] at hyn
        rw [hyn] at hN
        exact absurd (hmem hxL hxn) (List.nodup_cons.mp hN).1
      · exact eq_of_filterMap_nodup hT hxL hyL hxn hyn

/-- The keys of the roots of a definition. -/
noncomputable def rootKeys (A : Annotations) (d : Nat) (D : Definition) :
    List (Option Nat × List Expr × Expr) :=
  (D.rootsOf A d).flatMap fun r => (Expr.keysK r.2.2 r.2.1).map fun k => (r.1, k.1, k.2.1)

theorem names_eq (A : Annotations) (d : Nat) (D : Definition) :
    D.names A d = (rootKeys A d D).filterMap fun x => appName x.2.2 := by
  have h1 : (D.occs A d 0).map (·.1) = (rootKeys A d D).map (·.2.2) := by
    unfold Definition.occs Definition.roots rootKeys
    rw [List.map_flatMap, List.map_flatMap, List.flatMap_map]
    congr 1
    funext r
    simp only [List.map_map, Function.comp_def]
    exact (occK_map _ [] 0 false r.2.2 r.2.1).symm
  have h2 : D.names A d = ((D.occs A d 0).map (·.1)).filterMap appName := by
    unfold Definition.names
    rw [List.filterMap_map]
    congr 1
  rw [h2, h1, List.filterMap_map]
  rfl

theorem mem_rootKeys_of_apply {A : Annotations} {d : Nat} {D : Definition}
    {ow : Option Nat} {oe : List Expr} {f n : Nat} {args : List (Nat × Expr)}
    (h : (ow, oe, Expr.apply f n args) ∈ keysOf A d D) : (ow, oe, Expr.apply f n args) ∈ rootKeys A d D := by
  unfold keysOf at h
  rcases List.mem_append.mp h with h | h
  · exact h
  · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨u, -, hu⟩ := List.mem_map.mp ht
    simp at hu

/-- **One occurrence of each application of a definition** (the names of the applications of a
definition are distinct in a planned program, `Scoped`): two occurrences of applications with one
name in one definition have one owner, operators, definition applied and arguments. -/
theorem apply_key_unique {P : Program} (hsc : Scoped P A) {d : Nat} {Γ Γ' : Scope}
    {ns ns' : List Nat} {ops ops' : List (Nat × Nat)} {oe oe' : List Expr} {ow ow' : Option Nat}
    {f f' n : Nat} {args args' : List (Nat × Expr)} {a a' : Ann}
    (h : OccR P A d Γ ns ops oe ow (.apply f n args) a)
    (h' : OccR P A d Γ' ns' ops' oe' ow' (.apply f' n args') a') :
    ow = ow' ∧ oe = oe' ∧ f = f' ∧ args = args' := by
  obtain ⟨D, hD, hk⟩ := occR_key h
  obtain ⟨D', hD', hk'⟩ := occR_key h'
  rw [hD] at hD'
  cases hD'
  have hN := hsc.1 d D hD
  rw [names_eq] at hN
  have := eq_of_filterMap_nodup (φ := fun x => appName x.2.2) hN (mem_rootKeys_of_apply hk)
    (mem_rootKeys_of_apply hk') (n := n) rfl rfl
  simp only [Prod.mk.injEq, Expr.apply.injEq] at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2⟩

/-! ## The instances the world makes, with their makers -/

/-- **The instances the world makes**: the root; a row of a member of a made instance of the regions
that is a list of rows of its definition; a root of the world (`IsRoot`: the row at the position `0`
of an unsettled `given`, which the swap of a root for the representative of its class makes, run 22);
an application at a good place in a frame of the regions whose binders are the elements at their
positions, of a made instance. -/
inductive MadeX (w : World) (A : Annotations) (Src : Place → Value → Prop) : Instance → Prop where
  | root : MadeX w A Src (.mk w.ctx.prog.root [] [])
  | row {i : Instance} {l : Nat} {D : Definition} {m : MemberDecl} {dd k : Nat}
      (hi : MadeX w A Src i) (hRg : FramesSitedProof.HoldI (RegionL w) i)
      (hD : w.ctx.prog.definitions[i.definition]? = some D)
      (hm : D.member l = some m) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) :
      MadeX w A Src (.mk dd (i.path ++ [.label l, .position k]) [])
  | rootRow {R : Key} {dd : Nat} (hR : Ren.IsRoot w R dd) : MadeX w A Src (.mk dd R [])
  | app {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (hg : GoodP w A ⟨Φ, .apply f n args⟩)
      (hI : IdxS Src Φ) (hRg : FramesSitedProof.HoldF (RegionL w) Φ) (hi : MadeX w A Src Φ.instance) :
      MadeX w A Src (appInstW Φ f n args)

theorem root_ne_nil {R : Key} {dd : Nat} (h : Ren.IsRoot w R dd) : R ≠ [] := by
  obtain ⟨q, l, rfl⟩ := h.shape
  simp

/-- A made instance with sources `Src` is made with any sources that `Src` implies. -/
theorem MadeX.mono {Src Src' : Place → Value → Prop} (hS : ∀ κ v, Src κ v → Src' κ v)
    {i : Instance} (h : MadeX w A Src i) : MadeX w A Src' i := by
  induction h with
  | root => exact .root
  | row _ hRg hD hm hT ih => exact .row ih hRg hD hm hT
  | rootRow hR => exact .rootRow hR
  | app hg hI hRg _ ih =>
    refine .app hg (fun k t j op hk => ?_) hRg ih
    obtain ⟨l, b, v, ts, hb, hv, hts, ht⟩ := hI k t j op hk
    exact ⟨l, b, v, ts, hb, hS _ _ hv, hts, ht⟩

/-- **A made instance is at the site of every path its path stands for.** -/
theorem madeX_ms {L : Limits} (E : Demand.Env w A L) {Src : Place → Value → Prop} {i : Instance}
    (h : MadeX w A Src i) : Ren.MS w.ctx.evidence i.definition i.path := by
  induction h with
  | root => exact Ren.ms_root w.ctx
  | row _ _ hD hm hT ih => exact Ren.ms_row ih hD hm hT _
  | rootRow hR => exact Ren.root_ms hR
  | app hg _ _ _ ih => exact Ren.ms_apply E.hyp.setup hg ih

/-- **A row at a root has the definition of the root.** -/
theorem row_root_def {L : Limits} (E : Demand.Env w A L) {R : Key} {dd dd' : Nat}
    (hR : Ren.IsRoot w R dd) (hms : Ren.MS w.ctx.evidence dd' R) : dd = dd' :=
  hms _ (Demand.matches_zeroToOne R) dd (Demand.isRoot_site E hR)

theorem tied_apply {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) :
    ∃ Γ ns ops a, OccR w.ctx.prog A Φ.instance.definition Γ ns ops Φ.operators Φ.owner
      (.apply f n args) a := by
  cases hg with
  | mk ht _ =>
    obtain ⟨-, -, d, Γ, ns, ops, a, hd, ho, -, -⟩ := ht
    subst hd
    exact ⟨Γ, ns, ops, a, ho⟩

/-- **Two made instances with one path are one** (in a world whose good places that do not change
have one outcome, of a planned program). -/
theorem madeX_unique {L : Limits} {Src : Place → Value → Prop} (E : Demand.Env w A L)
    (hpin : PinS Src) {i₁ : Instance} (h₁ : MadeX w A Src i₁) :
    ∀ {i₂ : Instance}, MadeX w A Src i₂ → i₁.path = i₂.path → i₁ = i₂ := by
  have hsc : Scoped w.ctx.prog A := E.scope
  induction h₁ with
  | root =>
    intro i₂ h₂ hp
    cases h₂ with
    | root => rfl
    | row => exact absurd (congrArg List.length hp) (by simp [Instance.path])
    | rootRow hR =>
      exact absurd hp (by simpa [Instance.path] using (root_ne_nil hR).symm)
    | app => exact absurd (congrArg List.length hp) (by simp [appInstW, Instance.path])
  | @rootRow R₁ d₁ hR₁ =>
    intro i₂ h₂ hp
    cases h₂ with
    | root => exact absurd hp (by simpa [Instance.path] using root_ne_nil hR₁)
    | @rootRow R₂ d₂ hR₂ =>
      have hp' : R₁ = R₂ := hp
      subst hp'
      rw [Demand.isRoot_unique E hR₁ hR₂]
    | @row i₂ l₂ D₂ m₂ dd₂ k₂ hi₂ hRg₂ hD₂ hm₂ hT₂ =>
      have hp' : R₁ = i₂.path ++ [.label l₂, .position k₂] := hp
      subst hp'
      have hms : Ren.MS w.ctx.evidence dd₂ (i₂.path ++ [.label l₂, .position k₂]) :=
        madeX_ms E (.row (k := k₂) hi₂ hRg₂ hD₂ hm₂ hT₂)
      rw [row_root_def E hR₁ hms]
    | @app Φ f n args _ _ _ _ =>
      exfalso
      obtain ⟨q, l, hq⟩ := hR₁.shape
      change _ = (appInstW Φ f n args).path at hp
      rw [appInstW_path, hq] at hp
      exact row_ne_app _ _ _ _ _ _ hp
  | @row i₁ l₁ D₁ m₁ dd₁ k₁ hi₁ hRg₁ hD₁ hm₁ hT₁ ih =>
    intro i₂ h₂ hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [Instance.path])
    | @rootRow R₂ d₂ hR₂ =>
      have hp' : i₁.path ++ [.label l₁, .position k₁] = R₂ := hp
      subst hp'
      have hms : Ren.MS w.ctx.evidence dd₁ (i₁.path ++ [.label l₁, .position k₁]) :=
        madeX_ms E (.row (k := k₁) hi₁ hRg₁ hD₁ hm₁ hT₁)
      rw [row_root_def E hR₂ hms]
    | @row i₂ l₂ D₂ m₂ dd₂ k₂ hi₂ _ hD₂ hm₂ hT₂ =>
      change i₁.path ++ _ = i₂.path ++ _ at hp
      obtain ⟨hq, rfl, rfl⟩ := row_path_inj hp
      have := ih hi₂ hq
      subst this
      rw [hD₁] at hD₂
      cases hD₂
      rw [hm₁] at hm₂
      cases hm₂
      have hdd : dd₁ = dd₂ := by
        rcases hT₁ with h1 | h1 <;> rcases hT₂ with h2 | h2 <;> rw [h1] at h2 <;>
          simp_all
      rw [hdd]
    | @app Φ f n args _ _ _ _ =>
      rw [appInstW_path] at hp
      exact absurd hp (row_ne_app _ _ _ _ _ _)
  | @app Φ₁ f₁ n₁ args₁ hg₁ hI₁ _ hi₁ ih =>
    intro i₂ h₂ hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [appInstW, Instance.path])
    | row =>
      rw [appInstW_path] at hp
      exact absurd hp.symm (row_ne_app _ _ _ _ _ _)
    | rootRow hR₂ =>
      exfalso
      obtain ⟨q, l, hq⟩ := hR₂.shape
      change (appInstW Φ₁ f₁ n₁ args₁).path = _ at hp
      rw [appInstW_path, hq] at hp
      exact row_ne_app _ _ _ _ _ _ hp.symm
    | @app Φ₂ f₂ n₂ args₂ hg₂ hI₂ _ hi₂ =>
      rw [appInstW_path, appInstW_path] at hp
      obtain ⟨hpp, rfl, hpos⟩ := app_path_inj hp
      have hii := ih hi₂ hpp
      obtain ⟨Γ₁, ns₁, ops₁, a₁, ho₁⟩ := tied_apply hg₁
      obtain ⟨Γ₂, ns₂, ops₂, a₂, ho₂⟩ := tied_apply hg₂
      rw [hii] at ho₁
      obtain ⟨how, hoe, rfl, rfl⟩ := apply_key_unique hsc ho₁ ho₂
      have hΦ : Φ₁ = Φ₂ :=
        frame_pin hpin (goodP_frame hg₁) (goodP_frame hg₂) hI₁ hI₂ hii how hoe hpos
      rw [hΦ]

/-- **(F1) for a chain whose instances are made.** -/
theorem pathsOK₁_of_madeX {L : Limits} {Src : Place → Value → Prop} (E : Demand.Env w A L)
    (hpin : PinS Src) {cs : List Place} (hM : ∀ ρ ∈ cs, MadeX w A Src ρ.frame.instance) :
    ∀ ρ ∈ cs, ∀ σ ∈ cs, ρ.frame.instance.path = σ.frame.instance.path →
      ρ.frame.instance.definition = σ.frame.instance.definition →
        ρ.frame.instance = σ.frame.instance :=
  fun ρ hρ σ hσ hp _ => madeX_unique E hpin (hM ρ hρ) (hM σ hσ) hp

end OutcomeChain


/-! ## `ChainPaths` from made chains, the cross pinning and (F2) -/

namespace OutcomeChain

variable {w : World} {A : Annotations}

/-- **The sources of the binders of the chains of a setup**: a list outcome of a good place that does
not change in `w`, or, when `w` is the accepting world of the setup, in its widening world (the
frames of the entries of the answer bind the concrete lists of the request, run 18). -/
def SrcC (w : World) (A : Annotations) (c : Ctx) (L : Limits) (κ : Place) (v : Value) : Prop :=
  SrcW w A κ v ∨ (w = c.accepting A L ∧ SrcW (c.widening A L) A κ v)

/-- **Premise (the cross pinning)**: a good place that changes neither in the accepting world nor in
the widening world of a setup has one list value in both. -/
def PinCross (A : Annotations) : Prop :=
  ∀ (c : Ctx) (L : Limits), Setup c A L → ∀ κ v v', SrcW (c.accepting A L) A κ v →
    SrcW (c.widening A L) A κ v' → v = v'

theorem pinS_srcC {c : Ctx} {L : Limits} (hS : Setup c A L)
    (hw : w = c.widening A L ∨ w = c.accepting A L) (hX : PinCross A) : PinS (SrcC w A c L) := by
  have hW : PinS (SrcW w A) := by
    rcases hw with rfl | rfl
    · exact pinS_of_pinW (pin_widening hS)
    · exact pinS_of_pinW (pin_accepting hS)
  intro κ v v' h h'
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨hw', h'⟩
  · exact hW κ v v' h h'
  · subst hw'
    exact hX c L hS κ v v' h h'
  · exact (hX c L hS κ v' v h' h).symm
  · exact pinS_of_pinW (pin_widening hS) κ v v' h h'

end OutcomeChain

namespace OutcomeReach

open OutcomeChain Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **Premise (the instances of the chains are made)**: at a reached place that is no unknown element
and no list operator whose list may change, for a step of its rule over outcomes of the world, there is
a setup of the world such that the instances of every chain in what the rule takes from its frame or
makes are `MadeX` with the sources of that setup. -/
def ChainMadeX (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ∃ (c : Ctx) (L : Limits), Setup c A L ∧ (w = c.widening A L ∨ w = c.accepting A L) ∧
      ChainsHold (fun cs => ∀ ρ ∈ cs, MadeX w A (SrcC w A c L) ρ.frame.instance) M π

/-- **Premise ((F2) of the chains)**: the paths of two instances of a chain do not branch in the
positions that follow one application after one key. -/
def ChainF2 (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => ∀ ρ ∈ cs, ∀ σ ∈ cs, ∀ (Y : Key) (n : Nat) (ps₁ ps₂ : List Nat),
      Y ++ [.application n] ++ ps₁.map Segment.position <+: ρ.frame.instance.path →
      Y ++ [.application n] ++ ps₂.map Segment.position <+: σ.frame.instance.path →
      ps₁.length = ps₂.length → ps₁ = ps₂) M π

/-- **`ChainPaths` from made chains, the cross pinning and (F2).** -/
theorem chainPaths_of_madeX (h1 : ChainMadeX w A) (hX : PinCross A) (h2 : ChainF2 w A) :
    ChainPaths w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨c, L', hS, hw, hM⟩ := h1 π M rs o hπ hel hch hs hv
  have E : Env w A L' := by rcases hw with rfl | rfl; exacts [env_widening hS, env_accepting hS]
  exact (hM.and (h2 π M rs o hπ hel hch hs hv)).imp fun cs ⟨hm, hf⟩ =>
    ⟨pathsOK₁_of_madeX E (pinS_srcC hS hw hX) hm, hf⟩

/-- **`WorldDepth` from made chains, the cross pinning and (F2).** -/
theorem worldDepth_of_madeX (h1 : ChainMadeX w A) (hX : PinCross A) (h2 : ChainF2 w A) :
    WorldDepth w A :=
  worldDepth_of_paths (chainPaths_of_madeX h1 hX h2)

end OutcomeReach

end Lemma.Ir
