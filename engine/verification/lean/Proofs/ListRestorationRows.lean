module
public import Specification.Ir.ListRestorationRows
public import Proofs.QueryStepFacts
public import Proofs.RankFamA7
public import Proofs.Order
public import Proofs.Reports.ReportsCompleteHolds
public import Proofs.PassedReads
public import Proofs.QueryDecide

@[expose] public section

namespace Lemma.Ir.RecursiveRows

open QueryFinitePattern

variable {B : Bindings} {i j : Instance} {l k n x : Nat} {e : Expr}
  {c : Ctx} {M : Memo} {o : Outcome}

/-- Applications actually written inside a binding are still subject
to the ordinary application graph, including transitive dependencies. -/
theorem application_descent {P : Program} {A : Annotations} (scopeOk : Scoped P A)
    (ok : Admitted P A B) {d f appName : Nat} {args : List (Nat × Expr)} {Γ : Scope}
    (mem : (x,e) ∈ B d l) (occ : P.InScope ⟨d, []⟩ e Γ (.apply f appName args)) :
    P.dnum A f < P.dnum A d ∧ ¬ Relation.ReflTransGen (P.Applies A) f d := by
  obtain ⟨D, _, hd, _, _, _, _, all⟩ := ok d l (List.ne_nil_of_mem mem)
  obtain ⟨_, _, _, _, _, _, _, apps⟩ := all (x,e) mem
  obtain ⟨b, ann, ha⟩ := apps Γ f appName args occ
  obtain ⟨r, hr, ho⟩ := List.mem_flatMap.mp ha
  have recorded : (d, f, args, b, ann) ∈ P.applications A :=
    Program.mem_applications.mpr ⟨D, hd, r, hr, _, ho, appName, rfl, rfl, rfl⟩
  have edge : P.Applies A d f := ⟨_, recorded, rfl, rfl⟩
  refine ⟨P.dnum_lt scopeOk edge, fun back => scopeOk.2.2.2.2 d ?_⟩
  suffices ∀ g, Relation.ReflTransGen (P.Applies A) f g →
      Relation.TransGen (P.Applies A) d g from this d back
  intro g h
  induction h with
  | refl => exact .single edge
  | tail _ step ih => exact .tail ih step

theorem binding (ok : Admitted c.prog c.ann B) (mem : (x,e) ∈ B i.definition l) :
    (child B i l k).argument x = some (.pending e (i.frame l)) := by
  obtain ⟨_, _, _, _, _, _, unique, _⟩ :=
    ok i.definition l (List.ne_nil_of_mem mem)
  cases eq : (child B i l k).argument x with
  | none =>
    have found : ((child B i l k).arguments.find? (·.1 = x)).isSome := by
      apply List.find?_isSome.mpr
      exact ⟨(x, .pending e (i.frame l)), List.mem_map.mpr ⟨(x,e), mem, rfl⟩, by simp⟩
    have someArg : ((child B i l k).argument x).isSome := by
      rw [Instance.argument, Option.isSome_map]
      exact found
    rw [eq] at someArg
    contradiction
  | some t =>
    obtain ⟨_, y, hy, rfl⟩ := RankA.argument_mem eq
    have same := List.inj_on_of_nodup_map unique hy mem rfl
    cases same
    rfl

theorem unbound (absent : x ∉ (B i.definition l).map Prod.fst) :
    (child B i l k).argument x = none := by
  cases eq : (child B i l k).argument x with
  | none => rfl
  | some t => exact False.elim (absent (RankA.argument_mem eq).1)

/-- This is the entire read trace for a bound input, even on a violation.
The child never substitutes its own subject for the owner's sources. -/
theorem owner_read (ok : Admitted c.prog c.ann B) (mem : (x,e) ∈ B i.definition l)
    (fb : Option Expr) (value : M ⟨i.frame l, e⟩ = some o) :
    Step c M ⟨(child B i l k).frame x, .given x fb⟩ [⟨i.frame l, e⟩] o :=
  .givenBound (binding ok mem) (.pending value)

theorem owner_only (ok : Admitted c.prog c.ann B) (mem : (x,e) ∈ B i.definition l)
    {fb : Option Expr} {rs : List Place} (step :
      Step c M ⟨(child B i l k).frame x, .given x fb⟩ rs o) :
    rs = [⟨i.frame l, e⟩] ∧ M ⟨i.frame l, e⟩ = some o := by
  have bound := binding (k := k) ok mem
  cases step with
  | givenBound hb force =>
    rw [show ((child B i l k).frame x).instance = child B i l k from rfl, bound] at hb
    cases hb
    cases force with
    | pending h => exact ⟨rfl, h⟩
  | givenSupplied hb | givenFallback hb | givenPresent hb =>
    exact absurd (bound.symm.trans hb) (by simp)

theorem sibling_inputs {a b : Nat} (diff : a ≠ b) :
    (child B i l a).path ++ [.label x] ≠ (child B i l b).path ++ [.label x] := by
  simp [child, Instance.path, diff]

theorem supplied_depth (edge : Supplied c B j i) :
    Key.rows j.path = Key.rows i.path + 1 := by
  obtain ⟨l, n, _, mem⟩ := edge
  obtain ⟨k, _, eq⟩ := List.mem_map.mp mem
  cases eq
  exact finP_rows_row i.path l (k + 1)

theorem supplied_bound (intake : c.Intake) (edge : Supplied c B j i) :
    Key.rows j.path ≤ c.rowDepth + 1 := by
  obtain ⟨l, n, req, mem⟩ := edge
  obtain ⟨k, _, eq⟩ := List.mem_map.mp mem
  cases eq
  exact intake.rows_le req

/-- Different components can point in different directions. In particular
a child inherits its rate from the owner while the owner sums child totals.
The bound comes from the actual finite request. -/
theorem termination (intake : c.Intake) (B : Bindings) (inherits : Nat → Bool) :
    WellFounded (Reads c B inherits) := by
  let height (r : Nat) (i : Instance) :=
    if inherits r then Key.rows i.path else c.rowDepth + 1 - Key.rows i.path
  let measureSite (s : Site) :=
    (s.component, height s.component s.instanceOf, s.layer)
  apply (invImage measureSite (Prod.lex Nat.lt_wfRel
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf.mono
  intro a b edge
  change Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (measureSite a) (measureSite b)
  cases edge with
  | lower h => exact .left _ _ h
  | localRead h => exact .right _ (.right _ h)
  | owner h row =>
    apply Prod.Lex.right
    apply Prod.Lex.left
    simp [height, h, supplied_depth row]
  | total h row =>
    apply Prod.Lex.right
    apply Prod.Lex.left
    have bound := supplied_bound intake row
    have depth := supplied_depth row
    simp only [height, h, Bool.false_eq_true, ↓reduceIte]
    omega

theorem no_cycle (intake : c.Intake) (B : Bindings) (inherits : Nat → Bool) (s : Site) :
    ¬ Relation.TransGen (Reads c B inherits) s s :=
  (termination intake B inherits).transGen.irrefl.irrefl s

/-- Within one component every path, even through intermediate rules
and projections, is monotone in the component's chosen direction. -/
theorem direction {inherits : Nat → Bool} {a b : Site}
    (chain : Relation.TransGen (Reads c B inherits) a b) :
    a.component ≤ b.component ∧ (a.component = b.component →
      if inherits a.component then Key.rows a.instanceOf.path ≤ Key.rows b.instanceOf.path
      else Key.rows b.instanceOf.path ≤ Key.rows a.instanceOf.path) := by
  have one : ∀ u v, Reads c B inherits u v →
      u.component ≤ v.component ∧ (u.component = v.component →
      if inherits u.component then Key.rows u.instanceOf.path ≤ Key.rows v.instanceOf.path
      else Key.rows v.instanceOf.path ≤ Key.rows u.instanceOf.path) := by
    intro u v edge
    cases edge with
    | lower h => exact ⟨h.le, fun eq => False.elim (h.ne eq)⟩
    | localRead => simp
    | owner h row => simp [h, supplied_depth row]
    | total h row => simp [h, supplied_depth row]
  induction chain with
  | single step => exact one _ _ step
  | @tail mid last _ step ih =>
    have right := one mid last step
    refine ⟨ih.1.trans right.1, fun eq => ?_⟩
    have same := le_antisymm ih.1 (right.1.trans eq.ge)
    have first := ih.2 same
    have second := right.2 (same.symm.trans eq)
    rw [← same] at second
    cases h : inherits a.component <;> simp [h] at first second ⊢ <;> omega

/-- An owner cannot depend, through any number of intermediate references,
on a deeper row to which this component supplies an input. -/
theorem no_descendant_input {inherits : Nat → Bool} {r a b : Nat}
    (owner : inherits r = true) (deeper : Key.rows i.path < Key.rows j.path) :
    ¬ Relation.TransGen (Reads c B inherits) ⟨j,r,a⟩ ⟨i,r,b⟩ := by
  intro chain
  have bound := (direction chain).2 rfl
  exact deeper.not_ge (by simpa [owner] using bound)

/-- A structural induction principle for recursive member values. Global
or bound inputs need not shrink. Only the recursive row argument does. -/
theorem row_induction (intake : c.Intake) (B : Bindings) (P : Instance → Prop)
    (step : ∀ i, (∀ j, Supplied c B j i → P j) → P i) (root : Instance) : P root := by
  have wf : WellFounded (Supplied c B) := by
    apply (measure (fun i : Instance => c.rowDepth + 1 - Key.rows i.path)).wf.mono
    intro j i edge
    change c.rowDepth + 1 - Key.rows j.path < c.rowDepth + 1 - Key.rows i.path
    have bound := supplied_bound intake edge
    have depth := supplied_depth edge
    omega
  exact wf.induction root step

/-- The binder of a sum points to the child, while its enclosing frame
still belongs to the owner. -/
theorem child_binder (Φ : Frame) (op : Expr) :
    Step c M ⟨Φ.extend op (.ready (.inst (child B i l k))) k, .binder 0⟩ []
      (.val (.inst (child B i l k))) :=
  .binder (t := .ready (.inst (child B i l k))) rfl .ready

/-- One body per child, in supplied order. The body can project a recursive
total and read any other bound or global operands. The same strict sum
handles both, preserving the order of violations. -/
theorem total (Φ : Frame) (list body : Expr) (ty : Elem) (values : Fin n → Outcome)
    (rows : M ⟨Φ, list⟩ = some (.val (.list (children B i l n))))
    (each : ∀ j : Fin n, M ⟨Φ.extend (.sum list body ty)
      (.ready (.inst (child B i l (j.val + 1)))) (j.val + 1), body⟩ = some (values j))
    (result : strict (List.ofFn values) (sumOut c Φ ty) = some o) :
    Step c M ⟨Φ, .sum list body ty⟩
      (⟨Φ, list⟩ :: elementPlaces (.sum list body ty) Φ (children B i l n) body) o ∧
    (o.sources = Sources.dedup ((List.ofFn values).flatMap Outcome.sources) ∨
      (List.ofFn values).flatMap Outcome.sources = []) := by
  refine ⟨.sum rows rfl ?_ result, strict_sources rfl result⟩
  apply Decide.gets_iff.mpr
  rw [List.forall₂_iff_get]
  refine ⟨by simp [elementPlaces, children], ?_⟩
  intro j hj hv
  simp only [elementPlaces, children, List.get_eq_getElem, List.getElem_mapIdx,
    List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact each ⟨j, by simpa using hv⟩

/-- An empty sheet returns the dimensioned zero without reading a factor. -/
theorem empty_total (Φ : Frame) (list body : Expr) (ty : Elem) (zero : Value)
    (rows : M ⟨Φ, list⟩ = some (.val (.list []))) (z : zeroOf ty = some zero) :
    Step c M ⟨Φ, .sum list body ty⟩ [⟨Φ, list⟩] (.val zero) := by
  apply Step.sum (ts := []) (os := []) rows rfl .nil
  simp [strict, sumOut, z, foldOut]

/-- A missing unbound input is reported on the individual child. The
label is established by the declaration's subject, with no row binder. -/
theorem missing_child {D : Definition} {m : MemberDecl}
    (hd : c.prog.definitions[i.definition]? = some D)
    (hm : D.member x = some m) (about : m.about = x)
    (absent : x ∉ (B i.definition l).map Prod.fst)
    (missing : c.req (i.path ++ [.label l, .position k, .label x]) = none) :
    Step c M ⟨(child B i l k).frame x, .given x none⟩ []
      (.violation [⟨⟨i.path ++ [.label l, .position k], some x, []⟩, .present⟩] (by simp)) := by
  have step : Step c M ⟨(child B i l k).frame x, .given x none⟩ []
      (c.raise ((child B i l k).frame x) .present) :=
    .givenPresent (unbound absent) (by
      change c.req ((i.path ++ [.label l, .position k]) ++ [.label x]) = none
      simpa using missing)
  have subj : c.about ((child B i l k).frame x) = some x := by
    change (c.prog.definitions[i.definition]?).bind (fun D => (D.member x).map (·.about)) = some x
    simp [hd, hm, about]
  unfold Ctx.raise Ctx.subject at step
  simp only [subj] at step
  exact step

end Lemma.Ir.RecursiveRows
