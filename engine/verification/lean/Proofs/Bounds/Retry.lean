module

public import Proofs.Query.StableRuns
public import Proofs.Query.SizeSpare

/-! Charge a retry to the rule at the original table index. A growing table keeps the
price of every existing index. In particular a lookup with many candidates cannot
raise the price of an unrelated rule. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Classical

variable {w₀ : World} {A : Annotations} {S : Start} {C : Caps} {e P I N W L K : Nat}
    {wd wd' : eval.query.world.World} {ps ps' : List Place} {id d : Nat} {π : Place}

/-- The bound proved for one run of this rule by `astep_size`. -/
noncomputable def retryLen (w₀ : World) (A : Annotations) (S : Start)
    (C : Caps) (e P N : Nat) (π : Place) : Nat :=
  runLen { C with insts := askedInstances w₀ A S π } e P N

/-- Count a finished place as fully paid, even if some operands were never read. -/
noncomputable def paidBy (w₀ : World) (A : Annotations) (S : Start)
    (price : Place → Nat) (wd : eval.query.world.World) (ps : List Place) : Nat :=
  ∑ i ∈ Finset.range ps.length, askedFor w₀ A S wd ps i * (ps[i]?.map price).getD 0

variable {price : Place → Nat}

private theorem paidBy_gain_of (hp : ps <+: ps') (atId : ps[id]? = some π)
    (gain : ∀ i, i < ps.length → askedFor w₀ A S wd ps i + (if i = id then d else 0) ≤
      askedFor w₀ A S wd' ps' i) :
    paidBy w₀ A S price wd ps + d * price π ≤ paidBy w₀ A S price wd' ps' := by
  have hi := (List.getElem?_eq_some_iff.mp atId).1
  have he : d * price π = ∑ i ∈ Finset.range ps.length, if i = id then d * price π else 0 := by
    simp [hi]
  unfold paidBy
  rw [he, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i hi' => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hp.length_le))
  have hi' := Finset.mem_range.mp hi'
  have present := List.getElem?_eq_getElem hi'
  have h := Nat.mul_le_mul_right ((ps[i]?.map price).getD 0) (gain i hi')
  rw [QueryWays.pre_get hp present, ← present]
  rw [Nat.add_mul] at h
  by_cases eq : i = id
  · subst i
    simpa [atId] using h
  · simpa [eq] using h

private theorem askedFor_kept (hp : ps <+: ps') {i : Nat} (hi : i < ps.length)
    (asked : wd'.finished.val[i]? = some true ∨ askedAt wd i ≤ askedAt wd' i)
    (finished : wd.finished.val[i]? = some true → wd'.finished.val[i]? = some true) :
    askedFor w₀ A S wd ps i ≤ askedFor w₀ A S wd' ps' i := by
  unfold askedFor
  rw [askCap_mono hp hi]
  split
  · rename_i h
    rw [ite_eq_left (finished h)]
  · split
    · exact Nat.min_le_right _ _
    · rename_i h
      have := asked.resolve_left h
      omega

/-- Every newly asked operand pays the price of its own place on a successful step. -/
theorem paidBy_gain (hp : ps <+: ps') (atId : ps[id]? = some π)
    (hf : wd.finished.val[id]? ≠ some true)
    (hd : askedAt wd id + d ≤ askCap w₀ A S ps id) (G : Gains d id wd wd') :
    paidBy w₀ A S price wd ps + d * price π ≤ paidBy w₀ A S price wd' ps' := by
  refine paidBy_gain_of hp atId fun i hi => ?_
  by_cases h : i = id
  · subst i
    unfold askedFor
    rw [ite_eq_left rfl, ite_eq_right hf, askCap_mono hp hi]
    split
    · omega
    · rename_i h1
      have := G.more.resolve_left h1
      omega
  · rw [ite_eq_right h, Nat.add_zero]
    exact askedFor_kept hp hi (G.asked i) (G.finished i)

/-- A traversal which only keeps records incurs no new charge. -/
theorem paidBy_keeps (hp : ps <+: ps') (G : Keeps wd wd') :
    paidBy w₀ A S price wd ps ≤ paidBy w₀ A S price wd' ps' := by
  unfold paidBy
  refine (Finset.sum_le_sum fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hp.length_le))
  have hi := Finset.mem_range.mp hi
  have present := List.getElem?_eq_getElem hi
  rw [QueryWays.pre_get hp present, ← present]
  exact Nat.mul_le_mul_right _ (askedFor_kept hp hi (.inr (G.asked i)) (G.finished i))

/-- A partial table contains each created place at most once. Unpaid slots may
already exist for places not yet made, and are omitted before changing index. -/
private theorem paidTable_le (hn : ps.Nodup) (hf : {π | MadeP w₀ A S π}.Finite)
    {f : Nat → Nat} (cap : ∀ i, f i ≤ askCap w₀ A S ps i)
    (made : ∀ i ρ, ps[i]? = some ρ → f i ≠ 0 → MadeP w₀ A S ρ) :
    (∑ i ∈ Finset.range ps.length, f i * (ps[i]?.map price).getD 0) ≤
      ∑ᶠ ρ ∈ {ρ | MadeP w₀ A S ρ}, (w₀.asked A S ρ).ncard * price ρ := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, ← Finset.sum_filter_ne_zero]
  let charge : Option Place → Nat := fun o =>
    (o.map fun ρ => (w₀.asked A S ρ).ncard * price ρ).getD 0
  set F := (Finset.range ps.length).filter (fun i => f i * (ps[i]?.map price).getD 0 ≠ 0)
  have inj : ∀ i ∈ F, ∀ j ∈ F, ps[i]? = ps[j]? → i = j := by
    intro i hi j _ he
    exact (List.Nodup.getElem?_inj (by simpa using (Finset.mem_filter.mp hi).1) hn).mp he
  have sub : F.image (ps[·]?) ⊆ hf.toFinset.image some := by
    intro o ho
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    have hp := List.getElem?_eq_getElem (Finset.mem_range.mp hi)
    rw [hp]
    exact Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr (made i _ hp
      (fun z => hg (by rw [z, Nat.zero_mul]))))
  calc
    _ ≤ ∑ i ∈ F, charge ps[i]? := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hp := List.getElem?_eq_getElem (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have bound := cap i
      rw [askCap_at hp] at bound
      rw [hp]
      exact Nat.mul_le_mul_right _ bound
    _ = ∑ o ∈ F.image (ps[·]?), charge o := (Finset.sum_image (f := charge) inj).symm
    _ ≤ ∑ o ∈ hf.toFinset.image some, charge o := Finset.sum_le_sum_of_subset sub
    _ = _ := by
      rw [Finset.sum_image fun a _ b _ h => Option.some.inj h]
      rfl

variable (hn : ps.Nodup) (hf : {π | MadeP w₀ A S π}.Finite)
    (hm : ∀ i ρ, ps[i]? = some ρ → wd.finished.val[i]? = some true ∨ askedAt wd i ≠ 0 →
      MadeP w₀ A S ρ)

include hm in
private theorem paid_made (i : Nat) (ρ : Place) (atId : ps[i]? = some ρ)
    (used : askedFor w₀ A S wd ps i ≠ 0) : MadeP w₀ A S ρ := by
  apply hm i ρ atId
  unfold askedFor at used
  split at used
  · exact .inl ‹_›
  · exact .inr fun z => used (by rw [z, Nat.zero_min])

include hn hf hm in
theorem paidBy_top :
    paidBy w₀ A S (retryLen w₀ A S C e P N) wd ps ≤ retryCost w₀ A S C e P N :=
  paidTable_le hn hf askedFor_le (paid_made hm)

include hn hf hm in
/-- Even when a rule stops before updating its record, its attempted retries
fit the remaining charge. Other places keep the prices of their own reads. -/
theorem paidBy_stop (atId : ps[id]? = some π) (made : MadeP w₀ A S π)
    (unfinished : wd.finished.val[id]? ≠ some true)
    (hd : askedAt wd id + d ≤ askCap w₀ A S ps id) :
    paidBy w₀ A S (retryLen w₀ A S C e P N) wd ps + d * retryLen w₀ A S C e P N π ≤
      retryCost w₀ A S C e P N := by
  let price := retryLen w₀ A S C e P N
  let more := fun i => if i = id then d else 0
  have eq : d * price π = ∑ i ∈ Finset.range ps.length, more i * (ps[i]?.map price).getD 0 := by
    have hi := (List.getElem?_eq_some_iff.mp atId).1
    have value := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans atId)
    simp [more,ite_mul,hi,value]
  change paidBy w₀ A S price wd ps + d * price π ≤ _
  unfold paidBy
  rw [eq, ← Finset.sum_add_distrib]
  simp_rw [← Nat.add_mul]
  refine paidTable_le hn hf (fun i => ?_) (fun i ρ hi hg => ?_)
  · by_cases h : i = id
    · subst i
      simp only [askedFor,ite_eq_right unfinished,more,ite_eq_left rfl]
      omega
    · simpa [more,h] using (askedFor_le (w₀ := w₀) (A := A) (S := S) (wd := wd) (ps := ps) i)
  · by_cases h : i = id
    · subst i
      cases atId.symm.trans hi
      exact made
    · exact paid_made hm i ρ hi (by simpa [more,h] using hg)

variable {M k g : Nat} {st st' : List Nat}

/-- What remains to spend, with each rule's unpaid retries at its own rate. -/
noncomputable def weightedSpare (w₀ : World) (A : Annotations) (S : Start)
    (C : Caps) (e P N k M : Nat) (wd : eval.query.world.World)
    (ps : List Place) (st : List Nat) : Nat :=
  stepsLeft P wd st * k + (P - wd.met.entries.val.length) * M +
    (retryCost w₀ A S C e P N - paidBy w₀ A S (retryLen w₀ A S C e P N) wd ps)

theorem weightedSpare_step
    (hs : stepsLeft P wd' st' < stepsLeft P wd st)
    (hg : g ≤ P - wd.met.entries.val.length)
    (met : wd.met.entries.val.length + g ≤ wd'.met.entries.val.length)
    (gain : paidBy w₀ A S (retryLen w₀ A S C e P N) wd ps + d * retryLen w₀ A S C e P N π ≤
      paidBy w₀ A S (retryLen w₀ A S C e P N) wd' ps')
    (top : paidBy w₀ A S (retryLen w₀ A S C e P N) wd' ps' ≤ retryCost w₀ A S C e P N) :
    k + g * M + d * retryLen w₀ A S C e P N π +
      weightedSpare w₀ A S C e P N k M wd' ps' st' ≤
      weightedSpare w₀ A S C e P N k M wd ps st := by
  have one := Nat.mul_le_mul_right k (show 1 + stepsLeft P wd' st' ≤ stepsLeft P wd st by omega)
  have paths := Nat.mul_le_mul_right M (show g + (P - wd'.met.entries.val.length) ≤
    P - wd.met.entries.val.length by omega)
  rw [Nat.add_mul, Nat.one_mul] at one
  rw [Nat.add_mul] at paths
  unfold weightedSpare
  omega

theorem weightedSpare_stop (hs : 1 ≤ stepsLeft P wd st)
    (hg : g ≤ P - wd.met.entries.val.length)
    (attempt : paidBy w₀ A S (retryLen w₀ A S C e P N) wd ps + d * retryLen w₀ A S C e P N π ≤
      retryCost w₀ A S C e P N) :
    k + g * M + d * retryLen w₀ A S C e P N π ≤
      weightedSpare w₀ A S C e P N k M wd ps st := by
  have one := Nat.mul_le_mul_right k hs
  rw [Nat.one_mul] at one
  have paths := Nat.mul_le_mul_right M hg
  unfold weightedSpare
  omega

theorem weightedSpare_keeps (hs : stepsLeft P wd' st' ≤ stepsLeft P wd st)
    (met : wd.met.entries.val.length ≤ wd'.met.entries.val.length)
    (hp : ps <+: ps') (G : Keeps wd wd') :
    weightedSpare w₀ A S C e P N k M wd' ps' st' ≤
      weightedSpare w₀ A S C e P N k M wd ps st := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right k hs)
    (Nat.mul_le_mul_right M (Nat.sub_le_sub_left met P)))
    (Nat.sub_le_sub_left (paidBy_keeps hp G) _)

include hn hf hm in
/-- The uniform price still suffices even partway through a round. The
difference on paid indices can never exceed that over all made places. -/
theorem weightedSpare_le_spare
    (B : Bounds w₀ A S P I N W L K) (caps : CapsOf C P I (w₀.forms A S) L (w₀.elems A S)) :
    weightedSpare w₀ A S C e P N k M wd ps st ≤
      spare w₀ A S P k M (runLen C e P N) wd ps st := by
  let price := retryLen w₀ A S C e P N
  let extra := fun ρ => (C.insts - askedInstances w₀ A S ρ) * (2 + 7 * C.len * C.keys)
  have total (ρ : Place) : runLen C e P N = price ρ + extra ρ := by
    have le := (askedInstances_le B ρ).trans caps.insts.le
    unfold price retryLen extra runLen
    rw [astepLen_excess C e P N _ le]
    dsimp only
    generalize askedInstances w₀ A S ρ = i at *
    generalize C.insts = j at *
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left]
    ring
  have paid : asksDone w₀ A S wd ps * runLen C e P N =
      paidBy w₀ A S price wd ps + paidBy w₀ A S extra wd ps := by
    unfold asksDone paidBy
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [List.getElem?_eq_getElem hi, total ps[i], Nat.mul_add]
    rfl
  have upper := paidTable_le (price := extra) hn hf askedFor_le (paid_made hm)
  have exactCost := retryCost_excess B caps e
  change w₀.asks A S * runLen C e P N = retryCost w₀ A S C e P N +
    ∑ᶠ ρ ∈ {ρ | MadeP w₀ A S ρ}, (w₀.asked A S ρ).ncard * extra ρ at exactCost
  change paidBy w₀ A S extra wd ps ≤ _ at upper
  unfold weightedSpare spare
  rw [Nat.sub_mul (w₀.asks A S), exactCost, paid]
  change _ + (retryCost w₀ A S C e P N - paidBy w₀ A S price wd ps) ≤ _
  omega

/-- Both accounting methods use the same Rust loop. A caller relying on
the uniform allowance can keep its existing invariant. -/
inductive RetryMode where
  | uniform
  | perPlace

namespace RetryMode

variable (mode : RetryMode)

noncomputable def rate (mode : RetryMode) (w₀ : World) (A : Annotations) (S : Start)
    (C : Caps) (e P N : Nat) (π : Place) : Nat :=
  match mode with
  | .uniform => runLen C e P N
  | .perPlace => retryLen w₀ A S C e P N π

noncomputable def total (mode : RetryMode) (w₀ : World) (A : Annotations) (S : Start)
    (C : Caps) (e P N : Nat) : Nat :=
  match mode with
  | .uniform => w₀.asks A S * runLen C e P N
  | .perPlace => retryCost w₀ A S C e P N

noncomputable def left (mode : RetryMode) (w₀ : World) (A : Annotations) (S : Start)
    (C : Caps) (e P N k M : Nat) (wd : eval.query.world.World)
    (ps : List Place) (st : List Nat) : Nat :=
  match mode with
  | .uniform => spare w₀ A S P k M (runLen C e P N) wd ps st
  | .perPlace => weightedSpare w₀ A S C e P N k M wd ps st

noncomputable def due (mode : RetryMode) (w₀ : World) (A : Annotations) (S : Start)
    (C : Caps) (e P N k M : Nat) (wd : eval.query.world.World)
    (h : eval.heap.Heap) (ps : List Place) (st : List Nat) : Nat :=
  held wd h + mode.left w₀ A S C e P N k M wd ps st

theorem floor {c : Ctx} (caps : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S))
    (B : Bounds w₀ c.ann S P I N W L K) (e : Nat) (π : Place) :
    retryLen w₀ c.ann S C e P N π ≤ mode.rate w₀ c.ann S C e P N π := by
  cases mode
  · exact asked_runLen caps B e π
  · exact Nat.le_refl _

theorem keeps (hs : stepsLeft P wd' st' ≤ stepsLeft P wd st)
    (met : wd.met.entries.val.length ≤ wd'.met.entries.val.length)
    (hp : ps <+: ps') (G : Keeps wd wd') :
    mode.left w₀ A S C e P N k M wd' ps' st' ≤ mode.left w₀ A S C e P N k M wd ps st := by
  cases mode
  · exact spare_keeps hs met hp G
  · exact weightedSpare_keeps hs met hp G

theorem step (hs : stepsLeft P wd' st' < stepsLeft P wd st)
    (hg : g ≤ P - wd.met.entries.val.length)
    (met : wd.met.entries.val.length + g ≤ wd'.met.entries.val.length)
    (hp : ps <+: ps') (atId : ps[id]? = some π)
    (openId : wd.finished.val[id]? ≠ some true)
    (asks : askedAt wd id + d ≤ askCap w₀ A S ps id)
    (G : Gains d id wd wd') (nodup : ps'.Nodup) (finite : {ρ | MadeP w₀ A S ρ}.Finite)
    (made : ∀ i ρ, ps'[i]? = some ρ → wd'.finished.val[i]? = some true ∨ askedAt wd' i ≠ 0 →
      MadeP w₀ A S ρ) :
    k + g * M + d * mode.rate w₀ A S C e P N π + mode.left w₀ A S C e P N k M wd' ps' st' ≤
      mode.left w₀ A S C e P N k M wd ps st := by
  cases mode
  · exact spare_step hs hg met
      (asksDone_gain hp (List.getElem?_eq_some_iff.mp atId).1 openId asks G)
      (asksDone_top nodup finite made)
  · exact weightedSpare_step hs hg met (paidBy_gain hp atId openId asks G)
      (paidBy_top nodup finite made)

include hn hf hm in
theorem stop (hs : 1 ≤ stepsLeft P wd st) (hg : g ≤ P - wd.met.entries.val.length)
    (atId : ps[id]? = some π) (made : MadeP w₀ A S π)
    (openId : wd.finished.val[id]? ≠ some true)
    (asks : askedAt wd id + d ≤ askCap w₀ A S ps id) :
    k + g * M + d * mode.rate w₀ A S C e P N π ≤ mode.left w₀ A S C e P N k M wd ps st := by
  cases mode
  · exact spare_stop hs hg (asksDone_le hn hf hm atId made openId asks)
  · exact weightedSpare_stop hs hg (paidBy_stop hn hf hm atId made openId asks)

end RetryMode

/-- Growth in held storage and decrease in the remaining allowance are
measured in the same units. -/
noncomputable abbrev weightedDue := RetryMode.perPlace.due

end Lemma.Size
