module

public import Proofs.Query.RustAStepPlanned
public import Proofs.QueryDemandStep

/-! sl-run-3: **the static counts of one run of `abstract_step`** at a place `π`, in the world alone
(no heap): the places `π` demands (`asDem`), the witnesses of an exact record of a place
(`asWit`: three and the values of its parts, `AsPartV`), their most over the places `π` demands
(`asWitMax`), and the tree of a search over them (`asTree`). The tree of the search of a rule at
`π` with the exact records `R` of places `gs` that `π` demands, each once, is within `asTree`
(`searchEnv_T_le`), whatever the heap. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.Demand Lemma.Link.QuerySearch

/-! ## The counts -/

/-- The values that the parts of an exact record of `ρ` hold: the values `ρ` may have that are not
rigid, and no list when `ρ` may have a `present` source (a `top` record holds its lists as its
family). -/
def AsPartV (w : World) (ρ : Place) : Set Value :=
  {v | MayOut w ρ (.val v) ∧ ¬ v.Rigid ∧ ¬ (MayBePresent w ρ ∧ v.IsListLike)}

/-- The witnesses of an exact record of `ρ` in any mode: at most three that are no value of a part
(`present`, `true`, `false`, or the final violation), and the values of its parts. -/
noncomputable def asWit (w : World) (ρ : Place) : Nat := 3 + (AsPartV w ρ).ncard

/-- The places that `π` demands. -/
noncomputable def asDem (w : World) (π : Place) : Nat := {ρ | Demands w π ρ}.ncard

/-- The most witnesses of a place that `π` demands. -/
noncomputable def asWitMax (w : World) (π : Place) : Nat := sSup (asWit w '' {ρ | Demands w π ρ})

/-- The nodes of the tree of a search at `π` over the places it demands. -/
noncomputable def asTree (w : World) (π : Place) : Nat := treeSize (asWitMax w π) (asDem w π)

/-! ## The parts of an exact record -/

/-- The values of the parts. -/
def partVals (p : AParts) : List Value := p.insts.map Value.inst ++ p.lists ++ p.other

theorem partOuts_length (p : AParts) : (partOuts p).length = (partVals p).length := by
  simp [partOuts, partVals]

theorem inst_not_listLike (j : Instance) : ¬ (Value.inst j).IsListLike := by
  rintro ⟨ts, h⟩
  simp [Value.asList?] at h

/-- The parts of an exact record that is `top` or plain are the values of `AsPartV`, each once. -/
theorem partVals_iff {w : World} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) {p : AParts}
    (hp : a.rep = .top p ∨ ∃ f, a.rep = .plain f p)
    (hnd : p.lists.Nodup ∧ p.insts.Nodup ∧ p.other.Nodup) :
    (partVals p).Nodup ∧ ∀ v, v ∈ partVals p ↔ v ∈ AsPartV w ρ := by
  have hpp : a.rep.parts = p := by rcases hp with hp | ⟨f, hp⟩ <;> rw [hp] <;> rfl
  have hlist : ∀ v ∈ p.lists, MayOut w ρ (.val v) ∧ ¬ MayBePresent w ρ ∧ v.IsListLike := by
    intro v hv
    have hl : v.IsListLike := h.listsLike v (by rw [hpp]; exact hv)
    rcases hp with hp | ⟨f, hp⟩
    · rw [h.topLists p hp] at hv
      cases hv
    · refine ⟨(h.lists v hl).mpr (by rw [hp]; exact hv), fun hb => ?_, hl⟩
      obtain ⟨q, hq⟩ := h.top.mpr hb
      rw [hp] at hq
      cases hq
  have hother : ∀ v ∈ p.other, MayOut w ρ (.val v) ∧ ¬ v.Rigid ∧ ¬ v.IsListLike ∧
      ∀ j, v ≠ .inst j := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := h.otherKind v (by rw [hpp]; exact hv)
    exact ⟨(h.other v h1 h2 h3).mpr (by rw [hpp]; exact hv), h1, h2, h3⟩
  refine ⟨?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · simp only [partVals]
    refine List.Nodup.append (List.Nodup.append (hnd.2.1.map fun _ _ h => by cases h; rfl) hnd.1
      ?_) hnd.2.2 ?_
    · intro x hx hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact inst_not_listLike j (hlist _ hy).2.2
    · intro x hx hy
      obtain ⟨-, -, -, hj⟩ := hother x hy
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        exact hj j rfl
      · exact (hother x hy).2.2.1 (hlist x hx).2.2
  · simp only [partVals, List.mem_append, List.mem_map] at hv
    rcases hv with (⟨j, hj, rfl⟩ | hv) | hv
    · exact ⟨(h.insts j).mpr (by rw [hpp]; exact hj), fun hr => Value.Rigid.ne_inst hr j rfl,
        fun hb => inst_not_listLike j hb.2⟩
    · obtain ⟨h1, h2, h3⟩ := hlist v hv
      exact ⟨h1, Decide.listLike_not_rigid h3, fun hb => h2 hb.1⟩
    · obtain ⟨h1, h2, h3, -⟩ := hother v hv
      exact ⟨h1, h2, fun hb => h3 hb.2⟩
  · obtain ⟨hm, hr, hb⟩ := hv
    simp only [partVals, List.mem_append, List.mem_map]
    by_cases hj : ∃ j, v = .inst j
    · obtain ⟨j, rfl⟩ := hj
      have := (h.insts j).mp hm
      rw [hpp] at this
      exact Or.inl (Or.inl ⟨j, this, rfl⟩)
    · by_cases hl : v.IsListLike
      · have hL := (h.lists v hl).mp hm
        rcases hp with hp | ⟨f, hp⟩
        · exact absurd ⟨h.top.mp ⟨p, hp⟩, hl⟩ hb
        · rw [hp] at hL
          exact Or.inl (Or.inr hL)
      · have := (h.other v hr hl (fun j hv => hj ⟨j, hv⟩)).mp hm
        rw [hpp] at this
        exact Or.inr this

/-- **The parts of an exact record, counted**: as many as the values of `AsPartV`. -/
theorem partVals_length {w : World} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) {p : AParts}
    (hp : a.rep = .top p ∨ ∃ f, a.rep = .plain f p)
    (hnd : p.lists.Nodup ∧ p.insts.Nodup ∧ p.other.Nodup) :
    (partVals p).length = (AsPartV w ρ).ncard := by
  obtain ⟨hn, hiff⟩ := partVals_iff h hp hnd
  have he : AsPartV w ρ = ↑(partVals p).toFinset := by
    ext v
    rw [Finset.mem_coe, List.mem_toFinset]
    exact (hiff v).symm
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]

/-- **The witnesses of an exact record**, in any mode: at most `asWit`. -/
theorem witnesses_le_asWit {w : World} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a)
    (hnd : a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup)
    (c : Ctx) (m : Mode) : (witnesses c ρ a.rep m).length ≤ asWit w ρ := by
  unfold asWit
  cases hr : a.rep with
  | single r => cases m <;> simp only [witnesses, List.length_singleton] <;> omega
  | top p =>
    rw [hr] at hnd
    have := partVals_length h (Or.inl hr) hnd
    have hl := partOuts_length p
    cases m <;> simp only [witnesses, List.length_cons] <;> omega
  | plain f p =>
    rw [hr] at hnd
    have := partVals_length h (Or.inr ⟨f, hr⟩) hnd
    have hl := partOuts_length p
    cases f <;> cases m <;> simp [witnesses] <;> omega

/-! ## The search within the counts -/

/-- The places given, each once and each demanded by `π`: at most `asDem`. -/
theorem gs_le_asDem {w : World} {π : Place} {gs : List Place} (hfin : {ρ | Demands w π ρ}.Finite)
    (hnd : gs.Nodup) (hd : ∀ ρ ∈ gs, Demands w π ρ) : gs.length ≤ asDem w π := by
  unfold asDem
  rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun ρ hρ => hd ρ (List.mem_toFinset.mp hρ)) hfin

theorem asWit_le_max {w : World} {π ρ : Place} (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : Demands w π ρ) : asWit w ρ ≤ asWitMax w π :=
  le_csSup (hfin.image _).bddAbove ⟨ρ, hd, rfl⟩

/-- The witnesses of the places given, each an exact record of a place `π` demands: at most
`asWitMax`. -/
theorem witB_le_asWitMax {nodes : List ir.program.Node} {heap : eval.heap.Heap} {w : World}
    {π : Place} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (hw : WfHeap nodes heap) (hrr : ReadRepsRep nodes heap rr gs R)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) (c : Ctx) (m : Mode) : witB c R gs m ≤ asWitMax w π := by
  unfold witB
  refine foldr_max_le_of fun x hx => ?_
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r, hr⟩ := repRep_of_mem hrr hρ
  exact (witnesses_le_asWit (hA ρ hρ) (repRep_parts_nodup hw hr) c m).trans
    (asWit_le_max hfin (hd ρ hρ))

/-- **The full tree of the search of a rule at `π` is within `asTree`**, whatever the heap: the
places given are distinct places that `π` demands, their records exact. -/
theorem searchEnv_TB_le {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {w : World} {π : Place}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec} (Cr Cost : Nat)
    (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) :
    (searchEnv ctx heap w R gs π Cr Cost).TB ≤ asTree w π := by
  show treeSize (witB w.ctx R gs (modeOf π.expr)) gs.length ≤ _
  exact (treeSize_mono_B (witB_le_asWitMax hw hrr hA hfin hd w.ctx _) _).trans
    (treeSize_mono_D _ (gs_le_asDem hfin hrr.1.2.1 hd))

/-- **The tree of the search of a rule at `π` is within `asTree`**, whatever the heap: the places
given are distinct places that `π` demands, their records exact. -/
theorem searchEnv_T_le {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {w : World} {π : Place}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec} (Cr Cost : Nat)
    (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gs R)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) :
    (searchEnv ctx heap w R gs π Cr Cost).T ≤ asTree w π :=
  (LoopEnv.T_le_TB (wit_of_ps witB_le)).trans (searchEnv_TB_le Cr Cost hw hrr hA hfin hd)

end Lemma.Link.QueryAStep
