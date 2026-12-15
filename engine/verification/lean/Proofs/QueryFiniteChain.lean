module
public import Proofs.ApplicationFirst
public import Proofs.QueryFiniteChainLen

/-! Part Fin (c), the chains (`finChains`): the chains of `AInstanceAt` whose places a good place
reads are finitely many. A chain is the root, or a shorter chain with one step more; a step is fixed
by finitely many choices: the application of a name in the definition of the instance (finitely
many in a program) and an instance that it may be, or a member of the definition, an element of its
list and an instance that the element may be. The places of a step are read by the good place, so
they are good and below it, and have finitely many instances and elements (`finIH`). With the chains
at most `finCBound` long (`finC_chainLen`), there are finitely many. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-- The members and expressions of the applications in a definition. -/
noncomputable def finCApps (P : Program) (A : Annotations) (d : Nat) : List (Option Nat × Expr) :=
  match P.definitions[d]? with
  | some D => (D.rootsOf A d).flatMap fun r => r.2.1.outside.map fun x => (r.1, x)
  | none => []

/-- The application with a name in a definition, in the evidence of a plan, is one of
`finCApps`. -/
theorem finC_app_mem {P : Program} {A : Annotations} {d n : Nat} {l : Option Nat} {e : Expr}
    (h : (Evidence.ofPlan P A).application d n = some (l, e)) : (l, e) ∈ finCApps P A d := by
  change P.application A d n = some (l, e) at h
  obtain ⟨D, hD, r, hr, hrl, hx, -⟩ :=
    Program.mem_applicationsAt_outside.mp (List.mem_of_head? h)
  unfold finCApps
  rw [hD]
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨(l, e).2, hx, by rw [hrl]⟩⟩

/-- A member of a definition is in its list of members, with its label. -/
theorem finC_member_mem {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

section Chains

variable {w : World} {A : Annotations}

/-- The places of the application steps from an instance. -/
def finCQApp (w : World) (i : Instance) : Set Place :=
  {q | ∃ n l e, w.ctx.evidence.application i.definition n = some (l, e) ∧ q = ⟨i.frameOf l, e⟩}

/-- The places of the row steps from an instance. -/
def finCQRow (w : World) (i : Instance) : Set Place :=
  {q | ∃ l D m, w.ctx.prog.definitions[i.definition]? = some D ∧ D.member l = some m ∧
    q = ⟨i.frame l, m.expr⟩}

theorem finC_qApp_finite (i : Instance) : (finCQApp w i).Finite := by
  refine ((finCApps w.ctx.prog w.ctx.ann i.definition).finite_toSet.image
    (fun le => (⟨i.frameOf le.1, le.2⟩ : Place))).subset ?_
  rintro q ⟨n, l, e, he, rfl⟩
  exact ⟨(l, e), finC_app_mem he, rfl⟩

theorem finC_qRow_finite (i : Instance) : (finCQRow w i).Finite := by
  cases hD : w.ctx.prog.definitions[i.definition]? with
  | none =>
    refine Set.finite_empty.subset ?_
    rintro q ⟨l, D, m, hD', -, -⟩
    rw [hD] at hD'
    cases hD'
  | some D0 =>
    refine (D0.members.finite_toSet.image
      (fun m => (⟨i.frame m.label, m.expr⟩ : Place))).subset ?_
    rintro q ⟨l, D, m, hD', hm, rfl⟩
    rw [hD] at hD'
    cases hD'
    obtain ⟨hmem, hl⟩ := finC_member_mem hm
    exact ⟨m, hmem, by subst hl; rfl⟩

/-- The chains from `π` of keys at most `n` long. -/
def finCUpTo (w : World) (π : Place) (n : Nat) : Set (Key × Instance × List Place) :=
  {x | (AInstanceAt w x.1 x.2.1 x.2.2 ∧ ∀ ρ ∈ x.2.2, MayRead' w π ρ) ∧ x.1.length ≤ n}

/-- The chains one application step longer than those of `Y`. -/
def finCAppExt (w : World) (π : Place) (Y : Set (Key × Instance × List Place)) :
    Set (Key × Instance × List Place) :=
  ⋃ y ∈ Y, ⋃ q ∈ finCQApp w y.2.1, (fun j : Instance => (j.path, j, y.2.2 ++ [q])) ''
    {j | MayOut w q (.val (.inst j)) ∧ MayRead' w π q}

/-- The chains one row step longer than those of `Y`. -/
def finCRowExt (w : World) (π : Place) (Y : Set (Key × Instance × List Place)) :
    Set (Key × Instance × List Place) :=
  ⋃ y ∈ Y, ⋃ q ∈ finCQRow w y.2.1, ⋃ t ∈ {t | ElemFrom w q t ∧ MayRead' w π q},
    (fun r : Instance => (r.path, r, y.2.2 ++ [q] ++ t.reads)) '' {r | ForceOut w t (.val (.inst r))}

theorem finC_appExt_finite (hR : RankedWorld w A) {π : Place} (hg : GoodP w A π)
    (hIH : finIH w A π) {Y : Set (Key × Instance × List Place)} (hY : Y.Finite) :
    (finCAppExt w π Y).Finite := by
  refine hY.biUnion fun y _ => (finC_qApp_finite y.2.1).biUnion fun q _ => Set.Finite.image _ ?_
  by_cases hq : MayRead' w π q
  · obtain ⟨hqg, hlt⟩ := hR.read hg hq
    refine (((hIH q hqg hlt).2.1).preimage
      (f := fun j : Instance => [Thunk.ready (.inst j)]) ?_).subset ?_
    · intro j _ j' _ h
      simpa using h
    · rintro j ⟨hj, -⟩
      exact ⟨_, hj, .inst⟩
  · refine Set.finite_empty.subset ?_
    rintro j ⟨-, h⟩
    exact hq h

theorem finC_rowExt_finite (hR : RankedWorld w A) {π : Place} (hg : GoodP w A π)
    (hIH : finIH w A π) {Y : Set (Key × Instance × List Place)} (hY : Y.Finite) :
    (finCRowExt w π Y).Finite := by
  refine hY.biUnion fun y _ => (finC_qRow_finite y.2.1).biUnion fun q _ => ?_
  by_cases hq : MayRead' w π q
  · obtain ⟨hqg, hlt⟩ := hR.read hg hq
    refine (Set.Finite.subset (hIH q hqg hlt).2.2
      (fun t (ht : t ∈ {t | ElemFrom w q t ∧ MayRead' w π q}) => ht.1)).biUnion
      fun t (ht : t ∈ {t | ElemFrom w q t ∧ MayRead' w π q}) => ?_
    exact (fin_thunk_insts hR hIH hqg hlt ht.1).image _
  · refine Set.finite_empty.subset ?_
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, ⟨-, h⟩, -⟩ := hx
    exact hq h

theorem finC_mem_upTo {π : Place} {n : Nat} {κ : Key} {i : Instance} {rs : List Place}
    (hA : AInstanceAt w κ i rs) (hrd : ∀ ρ ∈ rs, MayRead' w π ρ) (hlen : κ.length ≤ n) :
    (κ, i, rs) ∈ finCUpTo w π n := by
  unfold finCUpTo
  exact ⟨⟨hA, hrd⟩, hlen⟩

theorem finC_mem_appExt {π : Place} {Y : Set (Key × Instance × List Place)}
    {y : Key × Instance × List Place} {q : Place} {j : Instance} (hy : y ∈ Y)
    (hq : q ∈ finCQApp w y.2.1) (hj : MayOut w q (.val (.inst j))) (hr : MayRead' w π q) :
    (j.path, j, y.2.2 ++ [q]) ∈ finCAppExt w π Y := by
  unfold finCAppExt
  exact Set.mem_biUnion hy (Set.mem_biUnion hq ⟨j, ⟨hj, hr⟩, rfl⟩)

theorem finC_mem_rowExt {π : Place} {Y : Set (Key × Instance × List Place)}
    {y : Key × Instance × List Place} {q : Place} {t : Thunk} {r : Instance} (hy : y ∈ Y)
    (hq : q ∈ finCQRow w y.2.1) (ht : ElemFrom w q t) (hr : MayRead' w π q)
    (hf : ForceOut w t (.val (.inst r))) :
    (r.path, r, y.2.2 ++ [q] ++ t.reads) ∈ finCRowExt w π Y := by
  unfold finCRowExt
  exact Set.mem_biUnion hy (Set.mem_biUnion hq (Set.mem_biUnion (x := t) ⟨ht, hr⟩ ⟨r, hf, rfl⟩))

/-- A chain at most `n + 1` long is the root, or one step longer than a chain at most `n` long. -/
theorem finC_upTo_succ {π : Place} (n : Nat) :
    finCUpTo w π (n + 1) ⊆ {([], .mk w.ctx.prog.root [] [], [])} ∪
      finCAppExt w π (finCUpTo w π n) ∪ finCRowExt w π (finCUpTo w π n) := by
  rintro ⟨κ, i, rs⟩ ⟨⟨hA, hrd⟩, hlen⟩
  simp only at hA hrd hlen
  cases hA with
  | root => exact Or.inl (Or.inl rfl)
  | app hi he h hp =>
    refine Or.inl (Or.inr ?_)
    rw [← hp]
    refine finC_mem_appExt (finC_mem_upTo hi (fun ρ hρ => hrd ρ (List.mem_append_left _ hρ)) ?_)
      ⟨_, _, _, he, rfl⟩ h (hrd _ (List.mem_append_right _ (List.mem_singleton_self _)))
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  | row hi hD hmm hr ht h hp =>
    refine Or.inr ?_
    rw [← hp]
    refine finC_mem_rowExt
      (finC_mem_upTo hi (fun ρ hρ => hrd ρ (List.mem_append_left _ (List.mem_append_left _ hρ))) ?_)
      ⟨_, _, _, hD, hmm, rfl⟩ ht
      (hrd _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega

theorem finC_upTo_zero {π : Place} :
    finCUpTo w π 0 ⊆ {([], .mk w.ctx.prog.root [] [], [])} := by
  rintro ⟨κ, i, rs⟩ ⟨⟨hA, -⟩, hlen⟩
  simp only at hA hlen
  cases hA with
  | root => rfl
  | app _ _ _ _ => simp at hlen
  | row _ _ _ _ _ _ _ => simp at hlen

theorem finC_upTo_finite (hR : RankedWorld w A) {π : Place} (hg : GoodP w A π)
    (hIH : finIH w A π) : ∀ n, (finCUpTo w π n).Finite
  | 0 => (Set.finite_singleton _).subset finC_upTo_zero
  | n + 1 =>
    ((((Set.finite_singleton _).union (finC_appExt_finite hR hg hIH (finC_upTo_finite hR hg hIH n))).union
      (finC_rowExt_finite hR hg hIH (finC_upTo_finite hR hg hIH n)))).subset (finC_upTo_succ n)

/-- (c) In a ranked world whose chains are at most `B` long, they are finitely many. -/
theorem finC_chains_of_len (hR : RankedWorld w A) {B : Nat} (hB : finChainLen w A B) :
    finChains w A := by
  intro π hg hIH
  refine (finC_upTo_finite hR hg hIH B).subset ?_
  rintro ⟨κ, i, rs⟩ ⟨hA, hrd⟩
  exact ⟨⟨hA, hrd⟩, hB π κ i rs hg hA hrd⟩

end Chains

/-- (c) The chains of the widening world are at most `finCBound` long. -/
theorem fin_chainLen_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    finChainLen (c.widening A L) A (finCBound (c.widening A L)) :=
  finC_chainLen (ranked_widening hS _) (hS.ann ▸ hS.planned.haccepted.hshaped) (hS.ann ▸ hS.planned.haccepted.hscope) hS.ann

/-- (c) The chains of the accepting world are at most `finCBound` long. -/
theorem fin_chainLen_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    finChainLen (c.accepting A L) A (finCBound (c.accepting A L)) :=
  finC_chainLen (ranked_accepting hS _) (hS.ann ▸ hS.planned.haccepted.hshaped) (hS.ann ▸ hS.planned.haccepted.hscope) hS.ann

/-- (c) The chains of the widening world are finitely many. -/
theorem fin_chains_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    finChains (c.widening A L) A :=
  finC_chains_of_len (ranked_widening hS _) (fin_chainLen_widening hS)

/-- (c) The chains of the accepting world are finitely many. -/
theorem fin_chains_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    finChains (c.accepting A L) A :=
  finC_chains_of_len (ranked_accepting hS _) (fin_chainLen_accepting hS)

end Rank

end QueryDepthW

end Lemma.Ir
