module
public import Proofs.Query.RoomLedgerWorld
public import Proofs.Query.RoomLedgerOperand
public import Proofs.QueryDemandStep
public import Proofs.Query.RustWorldRulesAStep
public import Proofs.Query.RustWorldAdvance
public import Proofs.Query.RustWorldEnsure

/-! The room of `compute`, route B, layer 4 (rd-run-16): **the runs at a place** (`GhostInv`).

The ledger counts the runs of the abstract step at each place (`LedgerInv.runCount`) and a run may
open at `π` only while they are below `U.mult π` (`ledger_open`). The Rust keeps them within
`1 + |F π|` (`F π` the places `π` may stop at, `RetryStop`) by two facts:
- a run at `π` that ends `Err` asks for a place it demands that is not asked yet, and the places
  asked for by `π` stay until `π` is finished;
- once a run at the places asked ends `Ok` (`SD π gs`, the determinism of the step), no later run at
  the same places ends `Err`; the runs after it end at a rule error of `compute`, whose place is not
  asked and is finished before `π` runs again (the stack order of `ensure`, `Fact2`), so the places
  of the rule errors are distinct.
`GhostInv` holds the rule errors of each place not finished (`eg π`, a ghost) and bounds the runs at
it by the own reads asked plus the ghost, which are distinct places of `F π`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-! ## The runs at a place -/

/-- The runs at `π` of the ledger. -/
noncomputable def cnt (π : Place) (rs : Runs) : Nat := (rs.map Prod.fst).count π

/-- **The runs from `rs0` to `rs`**: the same number at every place but `π`, at most `k` more at
`π`. -/
def RunsFrom (π : Place) (rs0 rs : Runs) (k : Nat) : Prop :=
  (∀ ρ, ρ ≠ π → cnt ρ rs = cnt ρ rs0) ∧ cnt π rs ≤ cnt π rs0 + k

theorem runsFrom_refl (π : Place) (rs : Runs) (k : Nat) : RunsFrom π rs rs k :=
  ⟨fun _ _ => rfl, Nat.le_add_right _ _⟩

theorem cnt_append_run (rs : Runs) (π ρ : Place) (u : Nat) :
    cnt ρ (rs ++ [(π, u)]) = cnt ρ rs + if π = ρ then 1 else 0 := by
  unfold cnt
  simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_singleton]
  by_cases h : π = ρ
  · subst h; simp
  · simp [h, beq_iff_eq]

theorem cnt_bump (rs : Runs) (π ρ : Place) (u u' : Nat) :
    cnt ρ (rs ++ [(π, u')]) = cnt ρ (rs ++ [(π, u)]) := by
  rw [cnt_append_run, cnt_append_run]

/-- A run more at `π`. -/
theorem runsFrom_open {π : Place} {rs0 rs : Runs} {k : Nat} (h : RunsFrom π rs0 rs k) (u : Nat) :
    RunsFrom π rs0 (rs ++ [(π, u)]) (k + 1) := by
  refine ⟨fun ρ hρ => ?_, ?_⟩
  · rw [cnt_append_run, ite_eq_right_iff.mpr (fun e => absurd e.symm hρ), Nat.add_zero]; exact h.1 ρ hρ
  · rw [cnt_append_run, ite_eq_left_iff.mpr (fun e => absurd rfl e)]; have := h.2; omega

/-- The cells of the last run change, not the runs. -/
theorem runsFrom_bump {π : Place} {rs0 rs : Runs} {k : Nat} {u : Nat}
    (h : RunsFrom π rs0 (rs ++ [(π, u)]) k) (u' : Nat) : RunsFrom π rs0 (rs ++ [(π, u')]) k := by
  refine ⟨fun ρ hρ => ?_, ?_⟩
  · rw [cnt_bump rs π ρ u u']; exact h.1 ρ hρ
  · rw [cnt_bump rs π π u u']; exact h.2

theorem runsFrom_mono {π : Place} {rs0 rs : Runs} {k k' : Nat} (h : RunsFrom π rs0 rs k)
    (hk : k ≤ k') : RunsFrom π rs0 rs k' :=
  ⟨h.1, h.2.trans (Nat.add_le_add_left hk _)⟩

theorem runsFrom_trans {π : Place} {rs0 rs1 rs2 : Runs} {k k' : Nat} (h : RunsFrom π rs0 rs1 k)
    (h' : RunsFrom π rs1 rs2 k') : RunsFrom π rs0 rs2 (k + k') :=
  ⟨fun ρ hρ => (h'.1 ρ hρ).trans (h.1 ρ hρ), by have := h.2; have := h'.2; omega⟩

/-! ## Stopping places -/

/-- A stop must be justified both by the demand relation and by the operand
the implementation actually needs. In particular a possible future unit of
an unsupplied given does not make the step retry. -/
def RetryStop (w : World) (π σ : Place) : Prop :=
  DemE w π σ ∧ OperandNeed w π σ

theorem retryStop_own {w π σ} (h : MayReadOwn w π σ) : RetryStop w π σ :=
  ⟨.inl (.read (Record.mayReadOwn_mayRead h)), .inl (.read h)⟩

theorem retryStops_finite {w A L π} (E : Demand.Env w A L) (good : GoodP w A π) :
    {σ | RetryStop w π σ}.Finite := by
  apply ((demands_finite E good).union (RecordJoin.elemList? π).toList.finite_toSet).subset
  intro σ h
  exact h.1.imp_right fun eq => by simp [eq]

/-- Every distinct stop can consume a run. Completion consumes one more. -/
noncomputable def retryMult (w : World) (π : Place) : Nat :=
  {σ | RetryStop w π σ}.ncard + 1

theorem retryCover {w A L π} (E : Demand.Env w A L) (good : GoodP w A π) :
    ∃ F : Finset Place, (∀ σ, RetryStop w π σ ↔ σ ∈ F) ∧ F.card + 1 = retryMult w π := by
  have fin := retryStops_finite E good
  exact ⟨fin.toFinset, fun σ => fin.mem_toFinset.symm, by rw [retryMult, Set.ncard_eq_toFinset_card _ fin]⟩

/-- Only own reads in the asked vector pay for runs. The general representation
of a world allows a larger initial vector. Its remaining entries stay constant
during the step and contribute only to the loop's termination measure. -/
noncomputable def ownAsked (w : World) (π : Place) (gs : List Place) : List Place :=
  gs.filter fun σ => decide (MayReadOwn w π σ)

noncomputable def otherAsked (w : World) (π : Place) (gs : List Place) : Nat :=
  gs.length - (ownAsked w π gs).length

theorem asked_split (w : World) (π : Place) (gs : List Place) :
    (ownAsked w π gs).length + otherAsked w π gs = gs.length :=
  Nat.add_sub_of_le (List.length_filter_le ..)

theorem otherAsked_append {w π} (gs : List Place) {ns : List Place}
    (own : ∀ σ ∈ ns, MayReadOwn w π σ) :
    otherAsked w π (gs ++ ns) = otherAsked w π gs := by
  have eq : ownAsked w π ns = ns := List.filter_eq_self.mpr fun σ h => decide_eq_true (own σ h)
  have app : ownAsked w π (gs ++ ns) = ownAsked w π gs ++ ownAsked w π ns := List.filter_append _ _
  rw [otherAsked, app, eq, List.length_append, List.length_append, otherAsked]
  omega

theorem ownAsked_bound {w π} {gs eg : List Place} {F : Finset Place}
    (nd : (gs ++ eg).Nodup) (stops : ∀ σ ∈ eg, RetryStop w π σ)
    (cover : ∀ σ, RetryStop w π σ → σ ∈ F) :
    (ownAsked w π gs).length + eg.length ≤ F.card := by
  rw [← List.length_append]
  apply RoomLedger.length_le_card ((List.Sublist.append (List.filter_sublist ..) (List.Sublist.refl eg)).nodup nd)
  intro σ h
  rcases List.mem_append.mp h with read | rule
  · exact cover σ (retryStop_own (of_decide_eq_true (List.mem_filter.mp read).2))
  · exact cover σ (stops σ rule)

/-! ## The ghost of the runs -/

/-- **The runs at the places not finished** (rd-run-16), with `eg π` the places the rule errors of
the earlier runs at `π` stopped at (a ghost) and `SD` the determinism of the step (a run at `π` with
the places `gs` given ends `Ok` exactly when `SD π gs`). A place of `ex` is exempt from `run` (the
place `compute` has just computed, before `advance` marks it finished). At a place not finished:
the runs are at most the own reads asked plus the ghost, the ghost holds no place asked, and a ghost
place means a run at the places asked ended `Ok`. The ghost is nodup and each of its places one
`π` may stop at (`RetryStop`); a place not of the table has no run and no ghost, and a place not
finished with a ghost waits. -/
structure GhostInv (nodes : List ir.program.Node) (SD : Place → List Place → Prop) (w : World)
    (heap : eval.heap.Heap) (W : eval.query.world.World) (ps : List Place) (rs : Runs)
    (eg : Place → List Place) (ex : Place → Prop) : Prop where
  run : ∀ (i : Nat) (π : Place) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
    W.finished.val[i]? = some false → ¬ ex π → W.asked.val[i]? = some v →
    ∃ gs, List.Forall₂ (PlaceRep nodes heap) v.val gs ∧ cnt π rs ≤ (ownAsked w π gs).length + (eg π).length ∧
      (∀ x ∈ eg π, x ∉ gs) ∧ (eg π ≠ [] → SD π gs)
  nodup : ∀ π, (eg π).Nodup
  dem : ∀ π, ∀ x ∈ eg π, RetryStop w π x
  out : ∀ π, π ∉ ps → cnt π rs = 0 ∧ eg π = []
  wait : ∀ (i : Nat) (π : Place), ps[i]? = some π → W.finished.val[i]? = some false →
    eg π ≠ [] → W.waiting.val[i]? = some true

/-- **The runs `astep` may open at `π`**: at the places asked `gs`, one more than the places of `F`
not asked yet, or, when a run at `gs` ended `Ok` already (`SD π gs`), one. -/
def RunsLeftD (w : World) (nodes : List ir.program.Node) (U : Univ) (F : Finset Place)
    (SD : Place → List Place → Prop) (π : Place) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (rs : Runs) : Prop :=
  ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place) (gs : List Place), ps[i]? = some π →
    W.asked.val[i]? = some v → List.Forall₂ (PlaceRep nodes heap) v.val gs →
    cnt π rs + (F.card + otherAsked w π gs + 1 - gs.length) ≤ U.mult π ∨ (SD π gs ∧ cnt π rs + 1 ≤ U.mult π)

section Ghost

variable {nodes : List ir.program.Node} {SD : Place → List Place → Prop} {w : World} {wid : Bool}

theorem not_mem_of_ge {ps ps' : List Place} (hp : ps <+: ps') (hnd : ps'.Nodup) {i : Nat}
    {π : Place} (hi : ps'[i]? = some π) (hil : ps.length ≤ i) : π ∉ ps := by
  intro hm
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  have hj' := getElem?_of_prefix hp hj
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have := idx_eq hnd hi hj'
  omega

/-- The places of the asked vector of a place of the table. -/
theorem asked_places {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T : List Key} (hr : WorldRep nodes heap W w wid ps T) {i : Nat} {π : Place}
    {v : alloc.vec.Vec eval.outcome.Place} (hi : ps[i]? = some π) (hv : W.asked.val[i]? = some v) :
    ∃ gs, List.Forall₂ (PlaceRep nodes heap) v.val gs ∧ ∀ ρ ∈ gs, Demands w π ρ :=
  exists_forall₂_placeRep (hr.askedDem i π v hi hv)

/-- **The ghost is kept** by a world that keeps the finished places, the places waiting and the
places asked of the places not exempt, with the runs at them kept. -/
theorem ghost_keep {heap heap' : eval.heap.Heap} {W W' : eval.query.world.World}
    {ps ps' : List Place} {T T' : List Key} {rs rs' : Runs} {eg : Place → List Place}
    {ex ex' : Place → Prop} (h : GhostInv nodes SD w heap W ps rs eg ex)
    (hr : WorldRep nodes heap W w wid ps T) (hr' : WorldRep nodes heap' W' w wid ps' T')
    (he : HeapExtends heap heap') (hp : ps <+: ps')
    (hkf : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hkw : ∃ k, W'.waiting.val = W.waiting.val ++ List.replicate k false)
    (ha : AskedKeep W W' (fun i => ∀ π, ps[i]? = some π → ¬ ex' π))
    (hex : ∀ π, ex π → ex' π) (hc : ∀ π, ¬ ex' π → cnt π rs' = cnt π rs)
    (hcx : ∀ π, π ∉ ps → cnt π rs' = cnt π rs) :
    GhostInv nodes SD w heap' W' ps' rs' eg ex' := by
  have hnd' : ps'.Nodup := hr'.table.2.1
  refine ⟨fun i π v hi hf hx hv => ?_, h.nodup, h.dem, fun π hπ => ?_, fun i π hi hf hn => ?_⟩
  · by_cases hil : i < ps.length
    · obtain ⟨π0, hπ0⟩ : ∃ π0, ps[i]? = some π0 := ⟨_, List.getElem?_eq_getElem hil⟩
      have e : π0 = π := Option.some.inj ((getElem?_of_prefix hp hπ0).symm.trans hi)
      subst e
      obtain ⟨b, hb⟩ : ∃ b, W.finished.val[i]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by rw [hr.finishedLen]; exact hil)⟩
      cases b
      · obtain ⟨v0, hv0⟩ : ∃ v0, W.asked.val[i]? = some v0 :=
          ⟨_, List.getElem?_eq_getElem (by rw [hr.askedLen]; exact hil)⟩
        have e := (ha i v0 (fun π' h' => by rw [hπ0] at h'; cases h'; exact hx) hv0).symm.trans hv
        cases e
        obtain ⟨gs, hgs, h1, h2, h3⟩ := h.run i π0 _ hπ0 hb (fun h' => hx (hex _ h')) hv0
        exact ⟨gs, hgs.imp fun _ _ hq => heapExtends_place he hq, by rw [hc π0 hx]; exact h1, h2, h3⟩
      · rw [hkf i hb] at hf; cases hf
    · have hn := not_mem_of_ge hp hnd' hi (by omega)
      obtain ⟨h0, he0⟩ := h.out π hn
      obtain ⟨gs, hgs, -⟩ := asked_places hr' hi hv
      exact ⟨gs, hgs, by rw [hcx π hn, h0]; omega, by rw [he0]; simp, by rw [he0]; simp⟩
  · have hn : π ∉ ps := fun hm => hπ (hp.subset hm)
    rw [hcx π hn]; exact h.out π hn
  · by_cases hil : i < ps.length
    · obtain ⟨π0, hπ0⟩ : ∃ π0, ps[i]? = some π0 := ⟨_, List.getElem?_eq_getElem hil⟩
      have e : π0 = π := Option.some.inj ((getElem?_of_prefix hp hπ0).symm.trans hi)
      subst e
      obtain ⟨b, hb⟩ : ∃ b, W.finished.val[i]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by rw [hr.finishedLen]; exact hil)⟩
      cases b
      · obtain ⟨k, hk3⟩ := hkw
        rw [hk3]; exact getElem?_append_of (h.wait i π0 hπ0 hb hn)
      · rw [hkf i hb] at hf; cases hf
    · exact absurd (h.out π (not_mem_of_ge hp hnd' hi (by omega))).2 hn

/-- **An exempt place that is finished is no longer exempt.** -/
theorem ghost_unexempt {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {rs : Runs} {eg : Place → List Place} {ex ex' : Place → Prop}
    (h : GhostInv nodes SD w heap W ps rs eg ex)
    (hfin : ∀ (i : Nat) (π : Place), ps[i]? = some π → ex π → ¬ ex' π →
      W.finished.val[i]? = some true) :
    GhostInv nodes SD w heap W ps rs eg ex' := by
  refine ⟨fun i π v hi hf hx hv => ?_, h.nodup, h.dem, h.out, h.wait⟩
  by_cases hxe : ex π
  · rw [hfin i π hi hxe hx] at hf; cases hf
  · exact h.run i π v hi hf hxe hv

/-- **The runs left at `π` from the ghost** (`RunsLeftD`): the own reads asked and the ghost of `π` are
distinct places of `F`, so the runs at `π` are at most `|F|`; with no ghost, at most the places
asked. -/
theorem ghost_budget {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T : List Key} {rs : Runs} {eg : Place → List Place} {ex : Place → Prop}
    (h : GhostInv nodes SD w heap W ps rs eg ex) (hr : WorldRep nodes heap W w wid ps T)
    (hwe : WfExprs nodes) (hw : WfHeap nodes heap) {i : Nat} {π : Place} (hi : ps[i]? = some π)
    (hf : W.finished.val[i]? = some false) (hx : ¬ ex π) {U : Univ} {F : Finset Place}
    (hF : ∀ σ, RetryStop w π σ → σ ∈ F) (hm : F.card + 1 ≤ U.mult π) :
    RunsLeftD w nodes U F SD π W heap ps rs := by
  intro i' v gs hi' hv hgs
  have hnd : ps.Nodup := hr.table.2.1
  have e := idx_eq hnd hi' hi
  subst e
  obtain ⟨gs', hgs', h1, h2, h3⟩ := h.run i' π v hi hf hx hv
  have e := forall₂_placeRep_fun hgs' hgs
  subst e
  have hgnd : gs'.Nodup := forall₂_placeRep_nodup hwe hw hgs' (hr.askedNodup _ _ hv)
  have hall : (gs' ++ eg π).Nodup :=
    List.nodup_append.mpr ⟨hgnd, h.nodup π, fun a ha b hb e => by subst e; exact h2 a hb ha⟩
  have hle := ownAsked_bound hall (h.dem π) hF
  have split := asked_split w π gs'
  by_cases he : eg π = []
  · left
    rw [he, List.length_nil] at h1
    omega
  · right
    exact ⟨h3 he, by omega⟩

/-- **`advance` finishes the exempt place**: its id finished, its places asked cleared, the ghost
holds with no place exempt. -/
theorem ghost_finish {heap : eval.heap.Heap} {W W' : eval.query.world.World} {ps : List Place}
    {rs : Runs} {eg : Place → List Place} {ρ : Place} {id : Nat}
    (h : GhostInv nodes SD w heap W ps rs eg (· = ρ)) (hnd : ps.Nodup) (hid : ps[id]? = some ρ)
    (hf : W'.finished.val = W.finished.val.set id true)
    (ha : ∀ i, i ≠ id → W'.asked.val[i]? = W.asked.val[i]?)
    (hwt : W'.waiting = W.waiting) :
    GhostInv nodes SD w heap W' ps rs eg (fun _ => False) := by
  have hne : ∀ (i : Nat) (π : Place), ps[i]? = some π → W'.finished.val[i]? = some false → i ≠ id := by
    intro i π _ hfi he
    rw [he, hf] at hfi
    have hl : id < W.finished.val.length := by
      have := (List.getElem?_eq_some_iff.mp hfi).1
      rw [List.length_set] at this; exact this
    rw [List.getElem?_set_self hl] at hfi
    cases hfi
  have hfin : ∀ (i : Nat) (π : Place), ps[i]? = some π → W'.finished.val[i]? = some false →
      W.finished.val[i]? = some false := by
    intro i π hi hfi
    have := hne i π hi hfi
    rw [hf, List.getElem?_set_ne (Ne.symm this)] at hfi
    exact hfi
  refine ⟨fun i π v hi hfi _ hv => ?_, h.nodup, h.dem, h.out, fun i π hi hfi hn => ?_⟩
  · have hi' := hne i π hi hfi
    have hπ : π ≠ ρ := fun e => hi' (idx_eq hnd hi (e ▸ hid))
    rw [ha i hi'] at hv
    exact h.run i π v hi (hfin i π hi hfi) hπ hv
  · rw [hwt]; exact h.wait i π hi (hfin i π hi hfi) hn

/-- The ghost places of `π` stay finished in a world that keeps the finished places. -/
theorem egFin_keep {W W' : eval.query.world.World} {ps ps' : List Place} {eg : Place → List Place}
    {π : Place} (h : ∀ x ∈ eg π, ∃ j : Nat, ps[j]? = some x ∧ W.finished.val[j]? = some true)
    (hk : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hp : ps <+: ps') :
    ∀ x ∈ eg π, ∃ j : Nat, ps'[j]? = some x ∧ W'.finished.val[j]? = some true := by
  intro x hx
  obtain ⟨j, hj, hf⟩ := h x hx
  exact ⟨j, getElem?_of_prefix hp hj, hk j hf⟩

end Ghost

end Lemma.Link.QueryWorld
