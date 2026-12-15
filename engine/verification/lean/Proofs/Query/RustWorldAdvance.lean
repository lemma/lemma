module
public import Proofs.Query.RustWorldEnsure

/-! Part C9a of goal 5, continued: `World::advance` of `engine/src/core/eval/query/world.rs` (`APost`).

A finished place is done. An undecided place is canonicalized (`canonicalize_spec`), which stops with
a place on the walk to a root, or decides it. A decided place whose canonical place `c` is another
place takes the record of `c` when `c` is finished (`materialize_spec`), else asks for `c`; a place
that is its own canonical place is computed (`ComputeSpec`, part C9b) and finished. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

theorem keepsW_of_keeps {W W' : eval.query.world.World} (h : Keeps W W') : KeepsW W W' := by
  obtain ⟨a, b, c, -⟩ := h
  exact ⟨a, b, c, rfl⟩

theorem keepsW_trans {W W' W'' : eval.query.world.World} (h : Keeps W W') (h' : KeepsW W' W'') :
    KeepsW W W'' := by
  obtain ⟨a, b, ⟨k, c⟩, d⟩ := h
  obtain ⟨a', b', ⟨k', c'⟩, -⟩ := h'
  exact ⟨fun i hi => a' i (a i hi), fun i j hi => b' i j (b i j hi),
    ⟨k + k', by
      show W''.waiting.val = _
      have c'' : W''.waiting.val = W'.waiting.val ++ List.replicate k' false := c'
      rw [c'', c, List.append_assoc, List.replicate_add]⟩, rfl⟩

/-- Two indices of one place of a table with no two equal places are equal. -/
theorem idx_eq {ps : List Place} (hnd : ps.Nodup) {i j : Nat} {π : Place} (hi : ps[i]? = some π)
    (hj : ps[j]? = some π) : i = j :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp (hi.trans hj.symm)

/-- The places asked for at an id stay finished places in a world that keeps the places asked for
and the finished places, with a grown heap and more places. -/
theorem allFin_keep {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {W W' : eval.query.world.World} {ps ps' : List Place} {S : Nat → Prop}
    (he : HeapExtends heap heap') (hp : ps <+: ps') (hk : Keeps W W') (ha : AskedKeep W W' S)
    {i : Nat} (hi : S i) (hil : i < W.asked.val.length)
    (h : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[i]? = some v →
      AllFin nodes heap W ps v.val) :
    ∀ v : alloc.vec.Vec eval.outcome.Place, W'.asked.val[i]? = some v →
      AllFin nodes heap' W' ps' v.val := by
  intro v hv
  have h0 : W.asked.val[i]? = some W.asked.val[i] := List.getElem?_eq_getElem hil
  have e := (ha i _ hi h0).symm.trans hv
  cases e
  exact allFin_mono he hp hk.1 (h _ h0)

/-- A world that keeps another, with more places, keeps the places waiting high. -/
theorem waitLe_keeps {W W' : eval.query.world.World} {ps ps' : List Place} {π : Place}
    (hk : Keeps W W') (hp : ps <+: ps') (hlen : W.waiting.val.length = ps.length)
    (h : WaitLe w A W ps π) : WaitLe w A W' ps' π := by
  intro i σ hi hσ
  obtain ⟨k, hk3⟩ := hk.2.2.1
  rw [hk3] at hi
  have hil : i < W.waiting.val.length := by
    by_contra hc
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at hi
    split at hi <;> simp at hi
  rw [List.getElem?_append_left hil] at hi
  have hps : ps[i]? = some ps[i] := List.getElem?_eq_getElem (by omega)
  have e := (getElem?_of_prefix hp hps).symm.trans hσ
  cases e
  exact h i _ hi hps

/-- **The decided part of `advance`**: the place `ρ` of `id`, not finished, decided as the place of
`c`. Another place: its record when `c` is finished (`materialize`), else `c` asked for; itself:
computed and finished. -/
theorem decided_spec {nodes : List ir.program.Node} (E : Demand.Env w A L) {wid : Bool}
    {g gc : Nat → Nat} (hg : Grows g) (hgc : Monotone gc) (hK : KidsSpec nodes g)
    (hn : WfExprs nodes) {G : List Key → Prop} {P : List Key → Place → Prop}
    {ρ : Place}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hC : ComputeSpec nodes W0.ctx w A wid gc G P)
    (hP : Done w T ρ ρ → P T ρ)
    (hext : HeapExtends heap0 heap) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hctx : W.ctx = W0.ctx)
    (hreq : RequestRep heap W0.ctx.request w.ctx.req)
    (hkp : KeepsR W0 W) (hps : ps0 <+: ps) (hpre : T0 <+: T) (hG : G T)
    (h : WorldRep nodes heap W w wid ps T) {id c : Usize} (hid : ps[id.val]? = some ρ)
    (hfin0 : W0.finished.val[id.val]? = some false) (hc : W.canon.val[id.val]? = some (some c)) (hwait : WaitLe w A W ps ρ)
    (hwant0 : W0.wanted.val = []) (hwt : W.waiting.val[id.val]? = some true)
    (hask : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v →
      AllFin nodes heap W ps v.val)
    {M : Nat} (hM : load W heap ps ≤ M) (hρM : (Place.path ρ).length ≤ M)
    {BT : Nat} (hBT : T.length + W.reached.entries.val.length + gc M ≤ BT)
    (hroom : (stepF g)^[M * (4 * M) + 3] M + gc M + 2 ≤ Usize.max) :
    (if c != id
      then do
        let b2 ← alloc.vec.Vec.index_usize W.finished c
        if b2
        then do
          let (self1, heap1) ← eval.query.world.World.materialize W heap id c
          ok (core.result.Result.Ok (), self1, heap1)
        else do
          let p ← eval.query.table.PlaceTable.place W.table c
          ok (core.result.Result.Err p, W, heap)
      else do
        let p ← eval.query.table.PlaceTable.place W.table id
        let (r, self1, heap1) ← eval.query.world.World.compute W heap p
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let pt ← eval.query.table.PlaceTable.set self1.table id val
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut_usize self1.finished id
          let (_, index_mut_back1) ← alloc.vec.Vec.index_mut_usize self1.asked id
          let v := index_mut_back true
          let v1 := index_mut_back1 (alloc.vec.Vec.new eval.outcome.Place)
          ok (core.result.Result.Ok (),
            { self1 with table := pt, finished := v, asked := v1 }, heap1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame eval.outcome.Place) residual
          ok (r1, self1, heap1)) ⦃ APost nodes w wid G ρ id W0 heap0 ps0 T0
        ((stepF g)^[M * (4 * M) + 3] M + gc M) BT ⦄ := by
  have hS := grows_stepF hg
  have hnd := h.table.2.1
  obtain ⟨π, π', v, ks, hπ, hπ', hv, hks, -, -, hcc, hd⟩ := h.canon id.val c hc
  rw [hid] at hπ
  cases hπ
  have hLe : load W heap ps ≤ (stepF g)^[M * (4 * M) + 3] M :=
    hM.trans (le_iterate hS _ M)
  by_cases hne : c = id
  · -- its own canonical place: computed
    have hne' := hne.symm
    subst hne'
    rw [hid] at hπ'
    cases hπ'
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine spec_bind (placeTable_place_spec h.table hid) ?_
    rintro p ⟨hp, -⟩
    have hgcL : gc (load W heap ps) ≤ gc M := hgc hM
    step with hC W heap ps T p ρ hctx hreq hw hcs h hG hp (List.mem_of_getElem? hid) hd (hP hd) hwait
      (by rw [hkp.1.1.2.2.2]; exact hwant0) (fun i hi => by rw [idx_eq hnd hi hid]; exact hwt)
      (fun i v hi hv => by rw [idx_eq hnd hi hid] at hv; exact hask v hv) (by omega) as
      ⟨r, W1, heap1, hext1, hw1, hcs1, hctx1, hkw1, hrk1, hak1, ps1, T1, hps1, hpre1, hG1, h1, hl1,
        hT1, hres⟩
    have hrk : RecKeep W0 W1 := recKeep_trans hkp.2.1 hkp.1.1.1 hrk1
    have hak : AskedKeep W0 W1 (fun i => i ≠ id.val) :=
      askedKeep_trans (askedKeep_sub hkp.1.2 fun _ _ => trivial)
        (askedKeep_sub hak1 fun i hi he => hi (idx_eq hnd he hid))
    cases r with
    | Err q =>
      obtain ⟨σ, hσ, hdem, hun, hwl, hwant, hfo⟩ := hres
      simp only [branch_err', bind_ok, from_residual_err', spec_ok]
      refine ⟨heapExtends_trans hext hext1, hw1, hcs1, hctx1.trans hctx, keepsW_trans hkp.1.1 hkw1,
        hrk, hak,
        ps1,
        T1, hps.trans hps1, hpre.trans hpre1, hG1, h1,
        le_trans hl1 (le_trans hgcL (Nat.le_add_left _ _)),
        le_trans hT1 ((Nat.add_le_add_left hgcL _).trans hBT), σ, hσ, hun,
        fun v hv => hfo id.val v (getElem?_of_prefix hps1 hid) hv,
        Or.inr (Or.inr ⟨done_prefix hpre1 hd, hdem,
          le_trans hwl (le_trans hgcL (Nat.le_add_left _ _)), fun x hx => ?_⟩)⟩
      rcases hwant x hx with hx' | hx'
      · left
        rw [← hkp.1.1.2.2.2]
        exact hx'
      · right
        exact hx'
    | Ok rc =>
      obtain ⟨hwant, a, hra, har⟩ := hres
      simp only [branch_ok', bind_ok]
      have hid1 : ps1[id.val]? = some ρ := getElem?_of_prefix hps1 hid
      have hidl1 : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid1).1
      refine spec_bind (placeTable_set_spec h1.table hidl1 rc) ?_
      rintro t ⟨ht, htp, hti, htr⟩
      have hfl : id.val < W1.finished.val.length := by rw [h1.finishedLen]; exact hidl1
      have hal : id.val < W1.asked.val.length := by rw [h1.askedLen]; exact hidl1
      simp only [index_mut_usize_ok (List.getElem?_eq_getElem hfl),
        index_mut_usize_ok (List.getElem?_eq_getElem hal), bind_ok]
      have hrl : id.val < W1.table.records.val.length := by rw [h1.table.2.2.1]; exact hidl1
      have htid : t.records.val[id.val]? = some rc := by
        rw [htr, List.getElem?_set_self hrl]
      have hfin1 : (alloc.vec.Vec.set W1.finished id true).val[id.val]? = some true := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hfl]
      obtain ⟨k1, k2, k3, -⟩ := hkw1
      have hfk : ∀ i : Nat, W1.finished.val[i]? = some true →
          (alloc.vec.Vec.set W1.finished id true).val[i]? = some true := fun i hi => by
        rw [alloc.vec.Vec.set_val_eq]; exact set_true_of _ hi
      have hav : (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val =
          W1.asked.val.set id.val (alloc.vec.Vec.new eval.outcome.Place) :=
        alloc.vec.Vec.set_val_eq _ _ _
      refine (spec_ok _).mpr ⟨heapExtends_trans hext hext1, hw1, hcs1, hctx1.trans hctx,
        keepsW_trans hkp.1.1 ⟨fun i hi => hfk i (k1 i hi), k2, k3, rfl⟩, recKeep_set hrk hfin0 htr,
        fun i v hi hv => ?_, ps1, T1,
        hps.trans hps1, hpre.trans hpre1, hG1, ?_, le_trans hl1 (le_trans hgcL (Nat.le_add_left _ _)),
        le_trans hT1 ((Nat.add_le_add_left hgcL _).trans hBT), by rw [hwant, hkp.1.1.2.2.2], hfin1⟩
      · show (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? = some v
        rw [hav, List.getElem?_set_ne (Ne.symm hi)]
        exact hak i v hi hv
      · refine ⟨h1.kind, ht, h1.canonLen, h1.swapsLen, ?_, h1.waitingLen, ?_, h1.undecided,
          h1.canon, ?_, h1.classes, h1.reached, h1.renamer, h1.swapsLe, ?_, ?_, h1.depths,
          h1.rowsLimit, h1.depthLimit, ?_, h1.globals, ?_, ?_⟩
        · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h1.finishedLen
        · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h1.askedLen
        · intro i π0 r0 hπ0 hfi hri
          by_cases hi : i = id.val
          · subst hi
            rw [hid1] at hπ0
            cases hπ0
            rw [htid] at hri
            cases hri
            exact ⟨a, hra, har⟩
          · have hfi' : W1.finished.val[i]? = some true := by
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
              exact hfi
            have hri' : W1.table.records.val[i]? = some r0 := by
              rw [htr, List.getElem?_set_ne (Ne.symm hi)] at hri
              exact hri
            exact h1.finished i π0 r0 hπ0 hfi' hri'
        · intro i π0 v hπ0 hv
          change (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? =
            some v at hv
          rw [hav] at hv
          by_cases hi : i = id.val
          · subst hi
            rw [List.getElem?_set_self hal] at hv
            cases hv
            intro x hx
            simp [alloc.vec.Vec.new] at hx
          · rw [List.getElem?_set_ne (Ne.symm hi)] at hv
            exact h1.askedDem i π0 v hπ0 hv
        · intro i v hwi hfi hv
          change (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? =
            some v at hv
          rw [hav] at hv
          by_cases hi : i = id.val
          · subst hi
            rw [List.getElem?_set_self hal] at hv
            cases hv
            intro x hx
            simp [alloc.vec.Vec.new] at hx
          · rw [List.getElem?_set_ne (Ne.symm hi)] at hv
            replace hfi : (W1.finished.val.set id.val true)[i]? = some false := by
              rw [← alloc.vec.Vec.set_val_eq]; exact hfi
            have hil : i < W1.finished.val.length := by
              have := (List.getElem?_eq_some_iff.mp hfi).1
              rw [List.length_set] at this; exact this
            exact allFin_mono (heapExtends_refl _) (List.prefix_refl _) hfk
              (h1.askedFin i v hwi (of_set_true hfi (List.getElem?_eq_getElem hil)) hv)
        · intro i v hv
          change (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? =
            some v at hv
          rw [hav] at hv
          by_cases hi : i = id.val
          · subst hi
            rw [List.getElem?_set_self hal] at hv
            cases hv
            simp [alloc.vec.Vec.new]
          · rw [List.getElem?_set_ne (Ne.symm hi)] at hv
            exact h1.askedNodup i v hv
        · intro i hfi
          show ∃ j : Usize, W1.canon.val[i]? = some (some j)
          by_cases hi : i = id.val
          · subst hi; exact ⟨_, k2 _ _ hc⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
            exact h1.finCanon i hfi
        · intro i j hfi hcj
          change W1.canon.val[i]? = some (some j) at hcj
          show (alloc.vec.Vec.set W1.finished id true).val[j.val]? = some true
          by_cases hi : i = id.val
          · subst hi
            rw [k2 _ _ hc] at hcj
            cases hcj
            exact hfin1
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
            exact hfk _ (h1.canonFin i j hfi hcj)
  · -- another place
    have hne' : (c != id) = true := bne_iff_ne.mpr hne
    simp only [hne', ↓reduceIte]
    have hcl : c.val < W.finished.val.length := by
      rw [h.finishedLen]; exact (List.getElem?_eq_some_iff.mp hπ').1
    obtain ⟨b, hb⟩ : ∃ b, W.finished.val[c.val]? = some b := ⟨_, List.getElem?_eq_getElem hcl⟩
    rw [index_usize_ok hb, bind_ok]
    have hρc : π' ≠ ρ := by
      intro e
      subst e
      exact hne (id_eq_of_place hnd hπ' hid)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (placeTable_place_spec h.table hπ') ?_
      rintro p ⟨hp, -⟩
      refine (spec_ok _).mpr ⟨hext, hw, hcs, hctx, keepsW_of_keeps hkp.1.1, hkp.2.1,
        askedKeep_sub hkp.1.2 fun _ _ => trivial, ps, T, hps, hpre, hG, h,
        hLe.trans (Nat.le_add_right _ _), le_trans (Nat.le_add_right _ _) hBT, π', hp,
        unfin_of hnd hπ' hb, fun v hv => finOr_of_allFin (hask v hv) _,
        Or.inr (Or.inl ⟨hkp.1.1.2.2.2, hd, hρc, c, hπ', hc, hcc⟩)⟩
    · simp only [↓reduceIte]
      have hvl : v.val.length ≤ M := (h.swapsLe id.val ρ v hid hv).trans hρM
      have hk : v.val.length * (4 * load W heap ps) + 3 ≤ M * (4 * M) + 3 := by
        have := Nat.mul_le_mul hvl (Nat.mul_le_mul_left 4 hM)
        omega
      have hm3 : (stepF g)^[v.val.length * (4 * load W heap ps) + 3] (load W heap ps) ≤
          (stepF g)^[M * (4 * M) + 3] M :=
        (iterate_mono hS _ hM).trans (iterate_le_iterate hS hk _)
      step with materialize_spec E hg hK hn hw h hc hb hv (by omega) as
        ⟨W2, heap2, he2, hw2, hcs2, W', t, hGr, hW2, htp, hti, r', htr, ps2, hps2, h2, hl2, hf2⟩
      refine ⟨heapExtends_trans hext he2, hw2, hcs2 hcs, ?_, ?_, ?_, ?_, ps2, T, hps.trans hps2, hpre,
        hG, h2, (hl2.trans hm3).trans (Nat.le_add_right _ _), ?_, ?_, hf2⟩
      · rw [hW2]
        obtain ⟨t', c', s', f', wt', a', r', rfl, -⟩ := hGr
        exact hctx
      · apply keepsW_of_keeps
        unfold Keeps
        obtain ⟨k1, k2, k3, k4⟩ := keeps_trans hkp.1.1 (keeps_grown hGr)
        refine ⟨fun i hi => ?_, fun i j hi => ?_, ?_, ?_⟩
        · show W2.finished.val[i]? = some true
          rw [hW2]
          show (W'.finished.set id true).val[i]? = some true
          rw [alloc.vec.Vec.set_val_eq]
          by_cases e : i = id.val
          · subst e
            have hl' : id.val < W'.finished.val.length := by
              by_contra hc'
              have := (List.getElem?_eq_some_iff.mp (k1 _ hi)).1
              omega
            rw [List.getElem?_set_self hl']
          · rw [List.getElem?_set_ne (Ne.symm e)]
            exact k1 i hi
        · show W2.canon.val[i]? = some (some j)
          rw [hW2]
          exact k2 i j hi
        · rw [hW2]
          exact k3
        · rw [hW2]
          exact k4
      · rw [hW2]
        exact recKeep_set (recKeep_trans hkp.2.1 hkp.1.1.1 (keepsR_grown hGr).2.1) hfin0 htr
      · rw [hW2]
        exact askedKeep_trans (askedKeep_sub hkp.1.2 fun _ _ => trivial) (askedKeep_grown hGr _)
      · obtain ⟨t', c', s', f', wt', a', r', rfl, -⟩ := hGr
        rw [hW2]
        exact le_trans (Nat.le_add_right _ _) hBT
      · rw [hW2]
        obtain ⟨t', c', s', f', wt', a', r', rfl, -⟩ := hGr
        exact hkp.1.1.2.2.2

/-- The load bound of `canonicalize` in `advance`, from the load `L` (`|path ρ| < L`). -/
def advM (g : Nat → Nat) (L : Nat) : Nat := (turnF g)^[L + 1] L

/-- The load bound of `advance`: `canonicalize`, then `materialize` or `compute`. -/
def advB (g gc : Nat → Nat) (L : Nat) : Nat :=
  (stepF g)^[advM g L * (4 * advM g L) + 3] (advM g L) + gc (advM g L)

theorem advM_ge {g : Nat → Nat} (hg : Grows g) (L : Nat) : 2 * L + 1 ≤ advM g L := by
  have hF := grows_turnF hg
  have h1 : turnF g L ≤ advM g L := by
    unfold advM
    have := iterate_le_iterate hF (show 1 ≤ L + 1 by omega) L
    simpa using this
  have h2 : stepF g L ≤ turnF g L := by
    have := iterate_le_iterate (grows_stepF hg) (show 1 ≤ 5 by omega) L
    unfold turnF
    simpa using this
  have h3 := stepF_ge g L
  omega

/-- **`World::advance`** of the place `ρ` of `id`: one move of the demand for it (`APost`). With
`ComputeSpec` (part C9b) and the premises of `canonicalize_spec`; the rooms are explicit, in the load
`L` of the world: `advB g gc L` for the load, `|T| + L + 3` for the roots met and `reached + L + 3`
for the table `reached`. The place waits and the places asked for by it are finished (`ensure`
gives both). -/
theorem advance_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) (E : Demand.Env w A L)
    {wid : Bool} {g gc : Nat → Nat} (hg : Grows g) (hgc : Monotone gc) (hK : KidsSpec nodes g)
    (h64 : Usize.max = 2 ^ 64 - 1)
    {G : List Key → Prop} {P : List Key → Place → Prop}
    {ρ : Place} {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hC : ComputeSpec nodes W.ctx w A wid gc G P)
    {ps : List Place} {T : List Key} (hP : ∀ T', T <+: T' → Done w T' ρ ρ → P T' ρ)
    (hwalk : WalkSpec nodes W.ctx w wid g)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldRep nodes heap W w wid ps T) (hG : G T) {id : Usize} (hid : ps[id.val]? = some ρ)
    (hM : W.canon.val[id.val]? = some none →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ H T ∧ ∀ T', H T' → G T')
    (hwait : WaitLe w A W ps ρ) (hwant0 : W.wanted.val = [])
    (hwt : W.waiting.val[id.val]? = some true)
    (hask : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v →
      AllFin nodes heap W ps v.val)
    (hroom : advB g gc (load W heap ps) + 2 ≤ Usize.max)
    (hroomT : T.length + load W heap ps + 3 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + load W heap ps + 3 ≤ Usize.max) :
    eval.query.world.World.advance W heap id ⦃ APost nodes w wid G ρ id W heap ps T
      (advB g gc (load W heap ps))
      (T.length + W.reached.entries.val.length + advB g gc (load W heap ps)) ⦄ := by
  have hS := grows_stepF hg
  have hF := grows_turnF hg
  have hnd := h.table.2.1
  obtain ⟨p0, -, hp0⟩ := Lists.forall₂_getElem?_right h.table.1 hid
  have hρc := placeRep_path_lt hw hp0
  have hcl : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  have hLM : load W heap ps ≤ advM g (load W heap ps) := by have := advM_ge hg (load W heap ps); omega
  have h2L := advM_ge hg (load W heap ps)
  have hMB : advM g (load W heap ps) ≤
      (stepF g)^[advM g (load W heap ps) * (4 * advM g (load W heap ps)) + 3]
        (advM g (load W heap ps)) := le_iterate hS _ _
  have hidl : id.val < W.finished.val.length := by
    rw [h.finishedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  unfold eval.query.world.World.advance
  obtain ⟨b, hb⟩ : ∃ b, W.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hidl⟩
  rw [vec_index_ok hb, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl' : id.val < W.canon.val.length := by
      rw [h.canonLen]; exact (List.getElem?_eq_some_iff.mp hid).1
    obtain ⟨o, ho⟩ : ∃ o, W.canon.val[id.val]? = some o := ⟨_, List.getElem?_eq_getElem hcl'⟩
    rw [vec_index_ok ho, bind_ok]
    cases o with
    | none =>
      obtain ⟨H, hMH, hHT, hHG⟩ := hM ho
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hk1 : (Place.path ρ).length + 1 ≤ load W heap ps + 1 := by omega
      have hcan : (turnF g)^[(Place.path ρ).length + 1] (load W heap ps) ≤
          advM g (load W heap ps) := iterate_le_iterate hF hk1 _
      step with canonicalize_spec hn hg hK h64 (canonModel_prefix hMH T) hwalk hreq hsite hw hcs h
        ⟨hHT, List.prefix_refl T⟩ hid (by unfold advB at hroom; omega) (by omega) (by omega) as
        ⟨r, W1, heap1, hpost⟩
      obtain ⟨hext1, hw1, hcs1, hctx1, hkp1, ps1, T1, hps1, ⟨hH1, hpre1⟩, h1, hl1, hT1, hR1, hres⟩ :=
        hpost
      have hG1 := hHG _ hH1
      have hask1 := allFin_keep hext1 hps1 hkp1.1.1 hkp1.1.2 trivial
        (by rw [h.askedLen]; exact (List.getElem?_eq_some_iff.mp hid).1) hask
      have hwt1 : W1.waiting.val[id.val]? = some true := by
        obtain ⟨k, hk⟩ := hkp1.1.1.2.2.1
        rw [hk]; exact getElem?_append_of hwt
      have hl1' : load W1 heap1 ps1 ≤ advM g (load W heap ps) := hl1.trans hcan
      have hBT1 : T1.length + W1.reached.entries.val.length + gc (advM g (load W heap ps)) ≤
          T.length + W.reached.entries.val.length + advB g gc (load W heap ps) := by
        have hT1' : T1.length ≤ T.length + (Place.path ρ).length + 1 := hT1
        have hR1' : W1.reached.entries.val.length ≤
            W.reached.entries.val.length + (Place.path ρ).length + 1 := hR1
        show _ ≤ _ + ((stepF g)^[advM g (load W heap ps) * (4 * advM g (load W heap ps)) + 3]
          (advM g (load W heap ps)) + gc (advM g (load W heap ps)))
        omega
      cases r with
      | Err q =>
        simp only [branch_err', bind_ok, from_residual_err', spec_ok]
        obtain ⟨π, s, n, σ, hl, hf, hσ, hwd, hun⟩ := hres
        exact ⟨hext1, hw1, hcs1, hctx1, keepsW_of_keeps hkp1.1.1, hkp1.2.1,
          askedKeep_sub hkp1.1.2 fun _ _ => trivial,
          ps1, T1, hps1, hpre1, hG1, h1, le_trans hl1' (le_trans hMB (Nat.le_add_right _ _)),
          le_trans (Nat.le_add_right _ _) hBT1, σ, hσ, hun,
          fun v hv => finOr_of_allFin (hask1 v hv) _,
          Or.inl ⟨hkp1.1.1.2.2.2, ho, π, s, n, hl, hf, hwd⟩⟩
      | Ok u =>
        simp only [branch_ok', bind_ok]
        obtain ⟨c, j, hd, hj, hcj⟩ := hres
        rw [index_usize_ok hj, bind_ok]
        exact decided_spec (W := W1) (heap := heap1) E hg hgc hK hn hC (hP T1 hpre1) hext1 hw1 hcs1 hctx1
          (gv_requestRep_ext hext1 hreq) hkp1 hps1
          hpre1 hG1 h1
          (getElem?_of_prefix hps1 hid) hb hj (waitLe_keeps hkp1.1.1 hps1 h.waitingLen hwait) hwant0 hwt1
          hask1 hl1' (le_trans (by omega) hLM) hBT1 (by unfold advB at hroom; omega)
    | some c =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      exact decided_spec E hg hgc hK hn hC (hP T (List.prefix_refl T)) (heapExtends_refl heap) hw hcs rfl
        hreq (keepsR_refl W)
        (List.prefix_refl ps) (List.prefix_refl T) hG h hid hb ho hwait hwant0 hwt hask hLM
        (le_trans (by omega) hLM)
        (Nat.add_le_add_left (Nat.le_add_left _ _) _) (by unfold advB at hroom; omega)
  · simp only [↓reduceIte]
    refine (spec_ok _).mpr ⟨heapExtends_refl heap, hw, hcs, rfl, keepsW_of_keeps (keeps_refl W),
      recKeep_same rfl, askedKeep_refl W _, ps, T,
      List.prefix_refl ps, List.prefix_refl T, hG, h, ?_, ?_, rfl, hb⟩
    · exact le_trans hLM (le_trans hMB (Nat.le_add_right _ _))
    · exact Nat.le_add_right _ _

end Lemma.Link.QueryWorld
