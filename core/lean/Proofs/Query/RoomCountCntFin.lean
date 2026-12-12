module
public import Proofs.Query.RoomCountCntNodes

/-! Layer 9 of the room (route B), CNT for `query`, premise `hfin` of `places_fit_widening_ncard`:
**the far places of a canonical place of the table of `query` are finitely many**
(`restOf_finite`).

The far places of `π'` (`RestOf`) are its reads, the places its element rules recall outside its
instance (`ElemFar`), and the reads and families of the records of such places. With exact records
(`hrep`) every read of a record is a read of its place (`readsOwn`) and
every family is reached from its place by reads (`familiesRead`), so the far places are among the
places that the places `π'` recalls reach. These are good places (`RankedWorld`), finitely
many (`finW_branch`), and a good place reaches finitely many places (`fin_reach_of_branch`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-- Reads other than the global reads, followed from a place, are reads. -/
theorem reaches_of_own {π σ : Place} (h : Relation.ReflTransGen (MayReadOwn w) π σ) :
    Reaches w π σ := by
  induction h with
  | refl => exact .here
  | tail _ hr ih => exact .read ih (Record.mayReadOwn_mayRead hr)

/-- The members a projection `π` recalls at the instances of its operand. -/
def MemberFar (w : World) (π : Place) : Set Place :=
  {ρ | ∃ Φ e l ds ty j D m, π = ⟨Φ, .project e l ds ty⟩ ∧ MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧
    w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧ ρ = ⟨j.frame l, m.expr⟩}

/-- The pending elements of the lists of the places whose elements `π` takes. -/
def ElemsFar (w : World) (π : Place) : Set Place :=
  ⋃ q ∈ finOperands π, {ρ | ∃ e Ψ, ElemFrom w q (.pending e Ψ) ∧ ρ = ⟨Ψ, e⟩}

/-- What an element rule of a place recalls outside its instance is a member at an instance of its
operand or a pending element of a list of its operand. -/
theorem elemFar_cover {π ρ : Place} (h : ElemFar w π ρ) : ρ ∈ MemberFar w π ∪ ElemsFar w π := by
  cases h with
  | member hj hD hm => exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl, hj, hD, hm, rfl⟩
  | @picked Φ x l e Ψ hx hl =>
    refine Or.inr (Set.mem_biUnion (x := ⟨Φ, l⟩) (Or.inr ⟨l, Or.inl hx, rfl⟩) ⟨e, Ψ, hl, rfl⟩)
  | @head Φ l e Ψ v ts hl hv =>
    refine Or.inr (Set.mem_biUnion (x := ⟨Φ, l⟩) (Or.inr ⟨l, Or.inl rfl, rfl⟩)
      ⟨e, Ψ, ElemFrom.list hl hv List.mem_cons_self, rfl⟩)
  | @tail Φ l e Ψ v ts hl hv hlt =>
    refine Or.inr (Set.mem_biUnion (x := ⟨Φ, l⟩) (Or.inr ⟨l, Or.inl rfl, rfl⟩)
      ⟨e, Ψ, ElemFrom.list hl hv (List.mem_of_getLast? hlt), rfl⟩)
  | @found Φ l c e Ψ v ts k hl hv hk =>
    refine Or.inr (Set.mem_biUnion (x := ⟨Φ, l⟩) (Or.inr ⟨l, Or.inl rfl, rfl⟩)
      ⟨e, Ψ, ElemFrom.list hl hv (List.mem_of_getElem? hk), rfl⟩)

section Good

variable {c : Ctx}

/-- The members a good projection of the widening world recalls are good, and finitely many. -/
theorem memberFar_good (hS : Setup c A L) {π ρ : Place} (hg : GoodP (c.widening A L) A π)
    (h : ρ ∈ MemberFar (c.widening A L) π) : GoodP (c.widening A L) A ρ := by
  have H := TS.hyp_widening hS (chOf c A L)
  have hR := ranked_widening hS (chOf c A L)
  obtain ⟨Φ, e, l, ds, ty, j, D, m, rfl, hj, hD, hm, rfl⟩ := h
  have hpe := hR.project hg
  exact (RKR.project_lt H hg hj (RKR.goodI_of (hR.out hpe.1 hj _ rfl)) hD hm).1

theorem memberFar_finite (hS : Setup c A L) {π : Place} (hg : GoodP (c.widening A L) A π) :
    (MemberFar (c.widening A L) π).Finite := by
  have hR := ranked_widening hS (chOf c A L)
  have hB := QueryFinite.finW_branch hS
  obtain ⟨Φ, x⟩ := π
  cases x with
  | project e l ds ty =>
    let f : Instance → Place := fun j =>
      match (c.prog.definitions[j.definition]?).bind (·.member l) with
      | some m => ⟨j.frame l, m.expr⟩
      | none => ⟨Φ, e⟩
    refine ((hB _ (hR.project hg).1).2.2.1.image f).subset ?_
    rintro ρ ⟨Φ', e', l', ds', ty', j, D, m, heq, hj, hD, hm, rfl⟩
    simp only [Place.mk.injEq, Expr.project.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    refine ⟨j, hj, ?_⟩
    have hD' : c.prog.definitions[j.definition]? = some D := hD
    simp only [f, hD', Option.bind_some, hm]
  | _ =>
    refine Set.finite_empty.subset ?_
    rintro ρ ⟨Φ', e', l', ds', ty', j, D, m, heq, -⟩
    cases heq

/-- The pending elements of the lists a good place takes elements of are good, and finitely
many. -/
theorem elemsFar_good (hS : Setup c A L) {π ρ : Place} (hg : GoodP (c.widening A L) A π)
    (h : ρ ∈ ElemsFar (c.widening A L) π) : GoodP (c.widening A L) A ρ := by
  have hR := ranked_widening hS (chOf c A L)
  obtain ⟨q, hq, e, Ψ, hq', rfl⟩ := Set.mem_iUnion₂.mp h
  exact (hR.elem (fin_operands_below hR hg hq).1 hq').1

theorem elemsFar_finite (hS : Setup c A L) {π : Place} (hg : GoodP (c.widening A L) A π) :
    (ElemsFar (c.widening A L) π).Finite := by
  have hR := ranked_widening hS (chOf c A L)
  have hB := QueryFinite.finW_branch hS
  refine Set.Finite.biUnion (fin_operands_finite π) fun q hq => ?_
  let f : Thunk → Place := fun t =>
    match t with
    | .pending e Ψ => ⟨Ψ, e⟩
    | .ready _ => q
  refine ((hB q (fin_operands_below hR hg hq).1).2.1.image f).subset ?_
  rintro ρ ⟨e, Ψ, ht, rfl⟩
  exact ⟨_, ht, rfl⟩

/-- **The far places of a good place of the widening world are finitely many**, for records that
are exact. -/
theorem restOf_finite_good (hS : Setup c A L) {ch : Key → Key} {π₀ : Place}
    {rec : Place → ARec → Prop} (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    {π' : Place} (hg : GoodP (c.widening A L) A π') :
    (RestOf (c.widening A L) ch π₀ rec π').Finite := by
  have hR := ranked_widening hS (chOf c A L)
  have hB := QueryFinite.finW_branch hS
  have hReach : ∀ π, GoodP (c.widening A L) A π → {σ | Reaches (c.widening A L) π σ}.Finite :=
    fin_reach_of_branch hR fun π h => (hB π h).1
  let Far : Set Place := {τ | MayReadOwn (c.widening A L) π' τ ∨ ElemFar (c.widening A L) π' τ}
  have hFarSub : Far ⊆ {τ | MayRead' (c.widening A L) π' τ} ∪
      (MemberFar (c.widening A L) π' ∪ ElemsFar (c.widening A L) π') := by
    rintro τ (h | h)
    · exact Or.inl (Record.mayReadOwn_mayRead h)
    · exact Or.inr (elemFar_cover h)
  have hFarFin : Far.Finite :=
    ((hB π' hg).1.union ((memberFar_finite hS hg).union (elemsFar_finite hS hg))).subset hFarSub
  have hFarGood : ∀ τ ∈ Far, GoodP (c.widening A L) A τ := by
    intro τ hτ
    rcases hFarSub hτ with h | h | h
    · exact (hR.read hg h).1
    · exact memberFar_good hS hg h
    · exact elemsFar_good hS hg h
  have hRec : ∀ τ a σ, rec τ a → σ ∈ a.reads ++ a.families → Reaches (c.widening A L) τ σ := by
    intro τ a σ ha hσ
    rcases List.mem_append.mp hσ with hr | hf
    · exact .read .here (Record.mayReadOwn_mayRead ((hrep τ a ha).readsOwn σ hr))
    · exact reaches_of_own ((hrep τ a ha).familiesRead σ hf)
  refine (hFarFin.union (Set.Finite.biUnion hFarFin fun τ hτ => hReach τ (hFarGood τ hτ))).subset ?_
  rintro σ ⟨-, -, hr | hf | ⟨τ, a, hτ, -, ha, hσ⟩⟩
  · exact Or.inl (Or.inl hr)
  · exact Or.inl (Or.inr hf)
  · exact Or.inr (Set.mem_biUnion hτ (hRec τ a σ ha hσ))

variable {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}

/-- **`hfin` of `places_fit_widening_ncard`: the far places of each canonical place of the table
of `query` are finitely many**, with the run's choice of representatives and exact records. -/
theorem restOf_finite (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) :
    ∀ π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec,
      (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π').Finite := by
  intro π' hK
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  exact restOf_finite_good hS hrep (ids_cw_widening hS hT he hch hrep hK.1).1

/-- **`places ≤ Pid` for `query` with `hfin` discharged**: `places_fit_widening_ncard` with the far
places finite (`restOf_finite`); the node weights (`hnode`) and the families of the records (`FamsRec`) remain
premises. -/
theorem places_fit_widening_node (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hreq : c.RequestRepresentable) (hsize : SizeFams (c.widening A L) rec)
    (hfam : FamsRec (c.widening A L) (firstMet (c.widening A L) T) rec)
    (hnode : ∀ s : Finset Place,
      (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) →
      ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A s d)
          (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩),
            (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π).ncard).sum ≤
          Cm * (x.2.rr c.prog A L.rows + x.2.mat c.prog A L.rows)) :
    FinLe {π | Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec π}
      (Pid c.prog A L.rows) :=
  places_fit_widening_ncard hS hT he hG hrep hreq hsize hfam (restOf_finite hS hT he hG hrep) hnode

/-- **What the planner gives an occurrence of a `name`** with no abstract frame: `3` per frame (one
read, `rd`, and nothing materialized, `Occ.mat`). The record of a canonical `name` of a member that
projects a list of `m` instances has the `m` members as families (`FamsRec`: the families of the
record of the member, whose families are the members at the instances, each its own family when
`Top`); counted at the `name`, `m - 1` of them non-canonical exceed `3`, so `RestOf` holds no
family of the record of the canonical place itself; those families are counted where they are far
places (`fam_far`). -/
theorem name_occ_weight (P : Program) (A : Annotations) (N : Nat) (o : Occ) (l : Nat)
    (he : o.e = .name l) (hs : o.abs = []) :
    Cm * (o.rr P A N + o.mat P A N) = 3 * o.F := by
  obtain ⟨d, W, C, e, a, F, xs, pr⟩ := o
  simp only at he hs
  subst he hs
  simp [Occ.rr, Occ.rdC, Occ.sa, Occ.rdW, Occ.mat, rd0, rd, rd1, Cm, Expr.bodyOp?]

end Good

end Lemma.Link.RoomCount
