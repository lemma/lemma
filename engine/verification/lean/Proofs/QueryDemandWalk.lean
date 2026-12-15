module
public import Proofs.QueryDemandCanon
public import Proofs.QueryRenameInv

/-! Walks (part B3a): the chains of `AInstanceAt` at sited keys of a bounded length are finitely many
(`chains_finite`), so a walk over sited keys demands finitely many places
(`walk_finite`), as every chain whose places are good is at most `finCBound` long; each is a good leaf at an instance on the way (`walk_props`). The walks to a root
that canonicalizing meets and the walks of a unit that a `given` reads have such keys
(`toRoot_keys`, `toUnit_keys`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Chains -/

/-- An instance that `AInstanceAt` reaches at a sited key is good and well typed, and the places
read to find it are good leaves. -/
theorem chain_good (E : Env w A L) {κ : Key} {i : Instance} {rs : List Place}
    (hi : AInstanceAt w κ i rs) (hs : Sited w κ) :
    GoodI w A i ∧ InstTyW w.ctx.prog A i ∧ (∀ d q, Key.Matches κ q →
      w.ctx.evidence.site q = some d → i.definition = d) ∧ ∀ r ∈ rs, GoodP w A r ∧ LeafW w r := by
  obtain ⟨q, dd, hm, hsq⟩ := hs
  obtain ⟨hgi, -, hrs⟩ := aInstR E.hyp hi q dd hm hsq
  exact ⟨hgi, (TS.aInst_ok E.hyp hi).1, fun d q' hm' hs' => (aInstR E.hyp hi q' d hm' hs').2.1,
    hrs⟩

/-- The chains of `AInstanceAt` at sited keys at most `n` long. -/
def Chains (w : World) (n : Nat) : Set (Key × Instance × List Place) :=
  {x | AInstanceAt w x.1 x.2.1 x.2.2 ∧ x.1.length ≤ n ∧ Sited w x.1}

/-- The good application places of the instances of chains. -/
def AppExt (w : World) (A : Annotations) (Y : Set (Key × Instance × List Place)) :
    Set (Key × Instance × List Place) :=
  ⋃ y ∈ Y, ⋃ q ∈ QueryDepthW.Rank.finCQApp w y.2.1 ∩ {q | GoodP w A q},
    (fun j : Instance => (j.path, j, y.2.2 ++ [q])) '' {j | MayOut w q (.val (.inst j))}

/-- The good row lists of the instances of chains, and the rows they give. -/
def RowExt (w : World) (A : Annotations) (Y : Set (Key × Instance × List Place)) :
    Set (Key × Instance × List Place) :=
  ⋃ y ∈ Y, ⋃ q ∈ QueryDepthW.Rank.finCQRow w y.2.1 ∩ {q | GoodP w A q},
    ⋃ t ∈ {t | ElemFrom w q t},
      (fun r : Instance => (r.path, r, y.2.2 ++ [q] ++ t.reads)) '' {r | ForceOut w t (.val (.inst r))}

/-- An element of a good place is an instance in finitely many ways. -/
theorem force_finite (E : Env w A L) {q : Place} (hq : GoodP w A q) {t : Thunk}
    (ht : ElemFrom w q t) : {r | ForceOut w t (.val (.inst r))}.Finite := by
  cases t with
  | ready v =>
    refine Set.Subsingleton.finite fun r₁ h₁ r₂ h₂ => ?_
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    cases h₁
    cases h₂
    rfl
  | pending e Ψ =>
    have hg := (E.ranked.elem hq ht).1
    refine ((E.branch _ hg).2.2.1).subset ?_
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    cases hr with
    | pending h => exact h

theorem appExt_finite (E : Env w A L) {Y : Set (Key × Instance × List Place)} (hY : Y.Finite) :
    (AppExt w A Y).Finite :=
  hY.biUnion fun y _ => ((QueryDepthW.Rank.finC_qApp_finite y.2.1).inter_of_left _).biUnion
    fun q hq => ((E.branch q hq.2).2.2.1).image _

theorem rowExt_finite (E : Env w A L) {Y : Set (Key × Instance × List Place)} (hY : Y.Finite) :
    (RowExt w A Y).Finite :=
  hY.biUnion fun y _ => ((QueryDepthW.Rank.finC_qRow_finite y.2.1).inter_of_left _).biUnion
    fun q hq => ((E.branch q hq.2).2.1).biUnion fun _ ht => (force_finite E hq.2 ht).image _

theorem chains_succ (E : Env w A L) (n : Nat) :
    Chains w (n + 1) ⊆ {([], .mk w.ctx.prog.root [] [], [])} ∪ AppExt w A (Chains w n) ∪
      RowExt w A (Chains w n) := by
  rintro ⟨κ, i, rs⟩ ⟨hA, hlen, hs⟩
  simp only at hA hlen hs
  cases hA with
  | root => exact Or.inl (Or.inl rfl)
  | @app p i0 j n' l e rs0 hi he h hp =>
    have hs0 := sited_app hs
    obtain ⟨hgi, hT, -, -⟩ := chain_good E hi hs0
    have hq := (RKP.app_good E.hyp hgi hT he).1
    refine Or.inl (Or.inr ?_)
    rw [← hp]
    refine Set.mem_biUnion (x := (p, i0, rs0)) ⟨hi, ?_, hs0⟩
      (Set.mem_biUnion ⟨⟨_, _, _, he, rfl⟩, hq⟩ ⟨i, h, rfl⟩)
    simp only [List.length_append, List.length_singleton] at hlen
    simp only
    omega
  | @row p i0 r l k D m t rs0 hi hD hmm hr ht h hp =>
    have hs0 := sited_row hs
    obtain ⟨hgi, hT, -, -⟩ := chain_good E hi hs0
    have hq := (member_good E.hyp hgi hT hD hmm).1
    refine Or.inr ?_
    rw [← hp]
    refine Set.mem_biUnion (x := (p, i0, rs0)) ⟨hi, ?_, hs0⟩
      (Set.mem_biUnion ⟨⟨_, _, _, hD, hmm, rfl⟩, hq⟩ (Set.mem_biUnion (x := t) ht ⟨i, h, rfl⟩))
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    simp only
    omega

/-- **The chains of `AInstanceAt` at sited keys at most `n` long are finitely many.** -/
theorem chains_finite (E : Env w A L) : ∀ n, (Chains w n).Finite
  | 0 => by
    refine (Set.finite_singleton ([], Instance.mk w.ctx.prog.root [] [], ([] : List Place))).subset ?_
    rintro ⟨κ, i, rs⟩ ⟨hA, hlen, -⟩
    simp only at hA hlen
    cases hA with
    | root => rfl
    | app _ _ _ _ => simp at hlen
    | row _ _ _ _ _ _ _ => simp at hlen
  | n + 1 =>
    ((((Set.finite_singleton _).union (appExt_finite E (chains_finite E n))).union
      (rowExt_finite E (chains_finite E n)))).subset (chains_succ E n)

/-! ## What a walk demands -/

/-- Keys of a walk: every key that ends at an instance is sited. -/
def WalkKeys (w : World) (K : Key → Prop) : Prop :=
  ∀ k, K k → Boundary k → Sited w k

/-- A chain whose places are good is at most `finCBound` long. -/
theorem chain_len (E : Env w A L) {κ : Key} {i : Instance} {rs : List Place}
    (hi : AInstanceAt w κ i rs) (hg : ∀ r ∈ rs, GoodP w A r) : κ.length ≤ finCBound w := by
  have h1 := finC_inv E.shaped E.scope E.ann hi
  have h2 := finC_rows_le hi hg
  have h3 := Nat.mul_le_mul_right (w.ctx.prog.definitions.length + 2) h2
  unfold finCBound
  omega

/-- An element of a list that reading a unit along a path reads is ready. -/
theorem walk_elem_ready (E : Env w A L) {κ : Key} {i : Instance} {rs : List Place} {l : Nat}
    {D : Definition} {m : MemberDecl} (hi : AInstanceAt w κ i rs)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w.RowsRead i l m) {e : Expr} {Ψ : Frame}
    (ht : ElemFrom w ⟨i.frame l, m.expr⟩ (.pending e Ψ)) : False := by
  obtain ⟨fb, hfb, hor⟩ := rowsRead_given E.hyp hi hD hm hr
  rw [hfb] at ht
  rcases given_elem ht hr.1 hor with h | ⟨d, j, h, -⟩
  · exact oF_false Ψ ((oT_pending _ _ _).1 h)
  · cases h

theorem boundary_app (κ : Key) (n : Nat) : Boundary (κ ++ [.application n]) :=
  Or.inr (Or.inl ⟨n, by simp⟩)

theorem boundary_row (κ : Key) (l j : Nat) : Boundary (κ ++ [.label l, .position j]) :=
  Or.inr (Or.inr ⟨j, by simp⟩)

/-- **A walk over sited keys demands finitely many places.** -/
theorem walk_finite (E : Env w A L) {K : Key → Prop} (hK : WalkKeys w K) :
    {σ | WalkDem w K σ}.Finite := by
  refine ((chains_finite E (finCBound w)).biUnion fun y _ =>
    ((QueryDepthW.Rank.finC_qApp_finite (w := w) y.2.1).union
      (QueryDepthW.Rank.finC_qRow_finite (w := w) y.2.1))).subset ?_
  intro σ hσ
  cases hσ with
  | @app κ i rs n l e hi hk he =>
    have hs := sited_app (hK _ hk (boundary_app κ n))
    exact Set.mem_biUnion (x := (κ, i, rs))
      ⟨hi, chain_len E hi fun r hr => ((chain_good E hi hs).2.2.2 r hr).1, hs⟩
      (Or.inl ⟨_, _, _, he, rfl⟩)
  | @list κ i rs l j D m hi hk hD hm hr =>
    have hs := sited_row (hK _ hk (boundary_row κ l j))
    exact Set.mem_biUnion (x := (κ, i, rs))
      ⟨hi, chain_len E hi fun r hr => ((chain_good E hi hs).2.2.2 r hr).1, hs⟩
      (Or.inr ⟨_, _, _, hD, hm, rfl⟩)
  | elem hi _ hD hm hr ht => exact (walk_elem_ready E hi hD hm hr ht).elim

/-- A walk over more keys demands more places. -/
theorem walk_mono {K K' : Key → Prop} (hKK : ∀ k, K k → K' k) {σ : Place} (h : WalkDem w K σ) :
    WalkDem w K' σ := by
  cases h with
  | app hi hk he => exact .app hi (hKK _ hk) he
  | list hi hk hD hm hr => exact .list hi (hKK _ hk) hD hm hr
  | elem hi hk hD hm hr ht => exact .elem hi (hKK _ hk) hD hm hr ht

/-- **What a walk over sited keys demands is a good leaf at the path of an instance on the way.** -/
theorem walk_props (E : Env w A L) {K : Key → Prop} (hK : WalkKeys w K) {σ : Place}
    (h : WalkDem w K σ) :
    GoodP w A σ ∧ LeafW w σ ∧ ((∃ n, K (Place.path σ ++ [.application n])) ∨
      ∃ l j, K (Place.path σ ++ [.label l, .position j])) := by
  cases h with
  | @app κ i rs n l e hi hk he =>
    have hs := hK _ hk (boundary_app κ n)
    obtain ⟨hgi, hT, -, -⟩ := chain_good E hi (sited_app hs)
    obtain ⟨hg, hl⟩ := RKP.app_good E.hyp hgi hT he
    refine ⟨hg, hl, Or.inl ⟨n, ?_⟩⟩
    have hp : Place.path ⟨i.frameOf l, e⟩ = κ := hi.path_eq
    rw [hp]
    exact hk
  | @list κ i rs l j D m hi hk hD hm hr =>
    have hs := hK _ hk (boundary_row κ l j)
    obtain ⟨hgi, hT, hdef, -⟩ := chain_good E hi (sited_row hs)
    have hg := (member_good E.hyp hgi hT hD hm).1
    have hp : Place.path ⟨i.frame l, m.expr⟩ = κ := hi.path_eq
    refine ⟨hg, ?_, Or.inr ⟨l, j, by rw [hp]; exact hk⟩⟩
    -- the member is a `given` of a list of rows or instances: the site of the row says so
    obtain ⟨q, dd, hmq, hsq⟩ := hs
    obtain ⟨q0, j', rfl, hm0⟩ := RKP.matches_row hmq
    obtain ⟨d0, D', m', hs0, hD', hm', hty⟩ :=
      FramesSitedProof.site_row_inv (Ctx.sitesRight w.ctx) hsq
    have hid := hdef d0 q0 hm0 hs0
    rw [hid, hD'] at hD
    cases hD
    rw [hm'] at hm
    cases hm
    have hDi : w.ctx.prog.definitions[i.definition]? = some D := by rw [hid]; exact hD'
    obtain ⟨fb, hfb, -⟩ := rowsRead_given E.hyp hi hDi hm' hr
    refine Or.inr ⟨l, fb, D, m, dd, by rw [hfb], hr.1, hDi, hm', hty, ?_⟩
    rcases hr.2 with hn | hg'
    · exact Or.inl hn
    · rw [hfb] at hg'
      cases hg'
      exact Or.inr rfl
  | elem hi _ hD hm hr ht => exact (walk_elem_ready E hi hD hm hr ht).elim

/-! ## The keys of the walks -/

/-- The keys of a walk to a sited root. -/
theorem toRoot_keys {R : Key} (hs : Sited w R) : WalkKeys w (ToRoot R) := by
  intro k hk hb
  obtain ⟨x, rfl⟩ := hk
  exact sited_prefix hs hb

/-- The keys of a walk for a sited key of a unit. -/
theorem toUnit_keys {f : Key} {dd : Nat} (hs : w.ctx.evidence.site f = some dd) :
    WalkKeys w (ToUnit f) := by
  intro k hk hb
  obtain ⟨q, ⟨x, rfl⟩, hm⟩ := hk
  obtain ⟨d0, hs0⟩ := site_boundary ((Ctx.sitesRight w.ctx _ _).mp hs) q x rfl
    (matches_boundary hm hb)
  exact ⟨q, d0, hm, (Ctx.sitesRight w.ctx _ _).mpr hs0⟩

end Demand

end Lemma.Ir
