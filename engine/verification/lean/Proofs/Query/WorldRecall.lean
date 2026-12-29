module
public import Proofs.Query.StoredRecord
public import Proofs.Query.DirectWorld

public import Proofs.Query.WorldStep
public import Proofs.Query.WorldDemand

/-! **What the rules of `World::compute` (`world.rs`) call**: the room checks, the id of a place
(`rule_id`), the record of a place that is finished, or the place as one that is needed first
(`recall`, `rep`), and an id added to a set. `At` is where a rule is: the known world of `compute`
at its place `π`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Link.WorldId (from_err world_id_core getElem?_rep_false)

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}

/-- **Where a rule of `compute` is**: at the good place `π`, the place `pi` of the Rust, of the id
`id` of the known world `W`. -/
structure At (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Nat) (π : Place) (pi : eval.outcome.Place) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) : Prop where
  known : Known nodes c w R E id W heap ps
  at_ : ps[id]? = some π
  good : Late.GoodP w c.ann π
  rep : PlaceRep nodes heap pi π

section

variable {R E : Place → ARec} {id n : Nat} {π : Place} {pi : eval.outcome.Place}
  {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}

theorem At.next (A : At nodes c w R E id π pi W heap ps) (M : Move nodes c w id W heap ps W' heap' ps' n)
    (K : Known nodes c w R E id W' heap' ps') : At nodes c w R E id π pi W' heap' ps' :=
  ⟨K, QueryWays.pre_get M.step.places A.at_, A.good, heapExtends_place M.step.heap A.rep⟩

theorem At.refl (A : At nodes c w R E id π pi W heap ps) : Move nodes c w id W heap ps W heap ps 0 :=
  Move.refl A.known.core A.known.wf id

/-- A rule that only adds to the heap. -/
theorem At.grow (A : At nodes c w R E id π pi W heap ps) (he : HeapExtends heap heap')
    (hwf : WfHeap nodes heap') (hsm : CellsSmall heap') :
    Move nodes c w id W heap ps W heap' ps 0 ∧ At nodes c w R E id π pi W heap' ps := by
  have M : Move nodes c w id W heap ps W heap' ps 0 :=
    ⟨⟨he, hwf, rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, rfl, rfl, rfl, by simp, by simp,
      List.prefix_refl _, WorldMono.worldCore_mono A.known.core he hwf hsm⟩, by simp, fun _ _ => rfl,
      fun _ _ _ h => Or.inl h,
      fun _ h => Or.inl h, fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩
  exact ⟨M, A.next M (A.known.move M A.known.wanted fun _ h => Or.inl h)⟩

/-- A rule that changes nothing gives its result. -/
theorem At.ok (A : At nodes c w R E id π pi W heap ps) {T : Type} {t : T} {Q : T → List Place → Prop}
    (h : Q t ps) : Post nodes c w R E id π W heap ps (.Ok t) W heap Q :=
  ⟨ps, 0, A.refl, A.known, h⟩

/-! ## Room -/

/-- `table::room`. -/
theorem table_room_exact (i : Usize) : eval.query.table.room i ⦃ r => match r with
      | .Ok _ => i.val ≤ heapRoom
      | .Err h => h = .Stop .Index ∧ heapRoom < i.val ⦄ := by
  unfold eval.query.table.room
  refine spec_bind (Machine.room_spec i) ?_
  intro r hr
  cases r with
  | Ok _ => simpa using hr
  | Err s => exact (spec_ok _).mpr ⟨congrArg _ hr.1, hr.2⟩

theorem table_room_spec (i : Usize) : eval.query.table.room i ⦃ r => match r with
      | .Ok _ => i.val ≤ heapRoom
      | .Err h => h = .Stop .Index ⦄ := by
  refine spec_mono (table_room_exact i) ?_
  rintro (ok | stop) h
  · exact h
  · exact h.1

/-- **`World::room`**: the cells, the places and the ways are within an 8th of the indices, or a
stop for the indices. -/
theorem world_room_spec (hW : WorldCore nodes c w W heap ps) :
    eval.query.world.World.room W heap ⦃ r => match r with
      | .Ok _ => Fit heap 0 ∧ ps.length ≤ heapRoom ∧ W.ways.ways.val.length ≤ heapRoom
      | .Err h => h = .Stop .Index ⦄ := by
  unfold eval.query.world.World.room
  dsimp only
  refine spec_bind (table_room_spec _) ?_
  intro r hr
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine spec_bind (placeTable_len_spec hW.table) ?_
    intro n hn
    refine spec_bind (table_room_spec _) ?_
    intro r1 hr1
    cases r1 with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr1
    | Ok u1 =>
      simp only [bind_ok, eval.query.ways.Ways.count]
      refine spec_mono (table_room_spec _) ?_
      intro r2 hr2
      cases r2 with
      | Err h => exact hr2
      | Ok u2 =>
        dsimp only at hr hr1 hr2 ⊢
        rw [hn] at hr1
        exact ⟨by unfold Fit; simpa using hr, hr1, by simpa using hr2⟩

/-! ## Ids -/

/-- **`World::rule_id`**: the id of a place. -/
theorem rule_id_spec (A : At nodes c w R E id π pi W heap ps) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.rule_id W p ⦃ r => Post nodes c w R E id π W heap ps r.1 r.2 heap
      fun i ps' => ps'[i.val]? = some ρ ⦄ := by
  rw [Lemma.Link.WorldStorage.rule_eq]
  refine spec_bind (world_id_core A.known.core hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, n, hpre, hlen, hW1, he, hf, hwt, hpv, hask, hrec, hr⟩
  dsimp only at hW1 he hf hwt hpv hask hrec hr ⊢
  have hid : id < W.asked.val.length := by
    rw [A.known.core.askedLen]; exact (List.getElem?_eq_some_iff.mp A.at_).1
  have hasked : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place),
      W1.asked.val[i]? = some v → W.asked.val[i]? = some v ∨ v.val = [] := by
    intro i v hv
    rw [hask] at hv
    by_cases hi : i < W.asked.val.length
    · rw [List.getElem?_append_left hi] at hv
      exact Or.inl hv
    · rw [List.getElem?_append_right (by omega)] at hv
      have := (List.getElem?_eq_some_iff.mp hv).2
      simp only [List.getElem_replicate] at this
      subst this
      exact Or.inr (by simp [alloc.vec.Vec.new])
  have M : Move nodes c w id W heap ps W1 heap ps1 n := by
    refine ⟨⟨heapExtends_refl _, A.known.wf, by rw [he], by rw [he], hpre, hlen, by rw [he], by
      rw [he], by rw [he], by rw [he], hwt, hpv, by rw [he], hW1⟩, hf, fun i hi => ?_, fun i v _ => hasked i v,
      fun _ h => Or.inl (by rw [he] at h; exact h), fun i v hv => ⟨v, ?_, Nat.le_refl _⟩⟩
    swap
    · rw [hask, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv
    have hil : i < W.table.records.val.length := by
      rw [A.known.core.table.2.2.1, ← A.known.core.finishedLen]
      exact (List.getElem?_eq_some_iff.mp hi).1
    exact (QueryWays.pre_get hrec (List.getElem?_eq_getElem hil)).trans
      (List.getElem?_eq_getElem hil).symm
  have K : Known nodes c w R E id W1 heap ps1 :=
    A.known.move M (by rw [he]; exact A.known.wanted) fun v hv => hasked id v hv
  cases r with
  | Ok i => exact (spec_ok _).mpr ⟨ps1, n, M, K, hr⟩
  | Err s => exact (spec_ok _).mpr hr

/-- An id added to a set of places. -/
theorem PlacesOf.insert {s : eval.query.table.IdSet} {S : Place → Prop} (h : PlacesOf ps s S)
    (hroom : ps.length ≤ heapRoom + 1) {i : Usize} {ρ : Place} (hi : ps[i.val]? = some ρ) :
    eval.query.table.IdSet.insert s i ⦃ r => PlacesOf ps r.2 fun σ => S σ ∨ σ = ρ ⦄ := by
  have hlen := h.length
  obtain ⟨xs, hs, hl, hS⟩ := h
  have hbig := usize_big
  have hxl : xs.length ≤ ps.length := by rw [← idSetRep_length hs]; exact hlen
  refine spec_mono (idSet_insert_spec hs i (by omega)) ?_
  rintro ⟨b, s'⟩ h'
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨-, h'⟩ := h'
  dsimp only at h' ⊢
  have hmem : ∀ x, x ∈ (if i.val ∈ xs then xs else xs ++ [i.val]) ↔ x ∈ xs ∨ x = i.val := by
    intro x
    split
    · rename_i h
      exact ⟨Or.inl, fun hx => hx.elim id fun e => e ▸ h⟩
    · simp
  refine ⟨_, h', fun x hx => ?_, fun σ => ?_⟩
  · rcases (hmem x).mp hx with hx | rfl
    · exact hl x hx
    · exact hil
  · show S σ ∨ σ = ρ ↔ _
    rw [hS σ]
    constructor
    · rintro (⟨x, hx, hσ⟩ | rfl)
      · exact ⟨x, (hmem x).mpr (Or.inl hx), hσ⟩
      · exact ⟨i.val, (hmem _).mpr (Or.inr rfl), hi⟩
    · rintro ⟨x, hx, hσ⟩
      rcases (hmem x).mp hx with hx | rfl
      · exact Or.inl ⟨x, hx, hσ⟩
      · exact Or.inr (Option.some.inj (hσ.symm.trans hi))

/-! ## Records -/

/-- A place needed first is still needed first when a rule moves the world on. -/
theorem NeedOf.move {q : eval.outcome.Place} (h : NeedOf nodes c w W heap ps π q)
    (hW : WorldCore nodes c w W heap ps) {n : Nat} (M : Move nodes c w id W heap ps W' heap' ps' n) :
    NeedOf nodes c w W' heap' ps' π q := by
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ρ, heapExtends_place M.step.heap h1, h2, h3, fun i hi => ?_, h5⟩
  rw [M.finished]
  by_cases hil : i < ps.length
  · have hl := hW.finishedLen
    rw [List.getElem?_append_left (by omega)]
    exact h4 i (QueryWays.pre_get_lt M.step.places hil hi)
  · have h5 := (List.getElem?_eq_some_iff.mp hi).1
    have h6 := M.step.len
    have hl := hW.finishedLen
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]

/-- **`World::recall`** of a place below `π`: its record, `R ρ`, when it is finished; else the
place itself is needed first. -/
theorem recall_spec (A : At nodes c w R E id π pi W heap ps) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) (hb : Below w c.ann π ρ) :
    Lemma.Link.WorldStorage.directRecall W p ⦃ r => Post nodes c w R E id π W heap ps r.1 r.2 heap
      fun t ps' => RecAt nodes heap ps' r.2.ways w ρ t (R ρ) ⦄ := by
  rw [Lemma.Link.WorldStorage.recall_eq]
  refine spec_bind (rule_id_spec A hp) ?_
  rintro ⟨r, W1⟩ hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr.err
  | Ok i =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, n, M, K, hi⟩ := hr
    dsimp only at M K hi
    have hil : i.val < ps1.length := (List.getElem?_eq_some_iff.mp hi).1
    have hfl : i.val < W1.finished.val.length := by rw [K.core.finishedLen]; exact hil
    obtain ⟨b, hb1⟩ : ∃ b, W1.finished.val[i.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
    rw [vec_index_ok hb1, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨ps1, n, M, ?_, by rw [K.wanted]; exact List.nodup_singleton _, ?_, ?_⟩
      · rw [K.wanted]; have := usize_big; simp; omega
      · intro x hx
        rw [K.wanted, List.mem_singleton] at hx
        subst hx
        refine ⟨ρ, hp, hb.1, hb.2.1, fun j hj => ?_, hb.2.2⟩
        rw [(K.core.table.2.1.getElem?_inj hil).mp (hi.trans hj.symm)] at hb1
        exact hb1
      · intro v hv
        exact ⟨(K.asked v hv).1, fun q hq => Or.inl ((K.asked v hv).2 q hq)⟩
    | true =>
      simp only [↓reduceIte]
      refine spec_bind (placeTable_record_spec K.core.table hil) ?_
      intro r1 hr1
      obtain ⟨full,res,hrec⟩ := K.recs i.val ρ r1 hi hb1 hr1
      rw [res.material,bind_ok]
      refine spec_bind (record_copy_spec hrec.1 hrec.2.2.2) ?_
      rintro r2 ⟨h1, h2, h3⟩
      refine (spec_ok _).mpr ⟨ps1, n, M, K, h1, hrec.2.1, ?_, ?_⟩
      · rw [h3]; exact hrec.2.2.1
      · have h4 : r2.ways.items.val.length = full.ways.items.val.length := by
          simpa using congrArg List.length h3
        have := hrec.2.2.2
        unfold recSize at this ⊢
        rw [h2, h4]
        exact this

/-- **`World::late`**: the record that the round before found of a place, which is then one that the
rounds read late. -/
theorem late_spec (A : At nodes c w R E id π pi W heap ps) (hc : w.cut) {p : eval.outcome.Place}
    {ρ : Place} (hp : PlaceRep nodes heap p ρ) (hg : Near w c.ann π ρ) :
    Lemma.Link.WorldStorage.directLate W p ⦃ r => Post nodes c w R E id π W heap ps r.1 r.2 heap
      fun t ps' => LateAt nodes heap ps' r.2.ways t (E ρ) ∧ InLater r.2 ps' ρ ⦄ := by
  rw [Lemma.Link.WorldStorage.late_eq]
  refine spec_bind (rule_id_spec A hp) ?_
  rintro ⟨r, W1⟩ hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr.err
  | Ok i =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, n, M, K, hi⟩ := hr
    dsimp only at M K hi
    have hil : i.val < ps1.length := (List.getElem?_eq_some_iff.mp hi).1
    have hbig := usize_big
    obtain ⟨xs, hxs, hxl⟩ := K.core.later
    have hlen : xs.length ≤ ps1.length := nodup_lt_length hxs.2.1 fun x hx => by
      obtain ⟨_, h, -⟩ := hxl x hx
      exact (List.getElem?_eq_some_iff.mp h).1
    have hroom := K.core.placesRoom
    refine spec_bind (idSet_insert_spec hxs i (by omega)) ?_
    rintro ⟨b, s⟩ ⟨-, hs⟩
    dsimp only at hs
    simp only [uncurry]
    have hpl : i.val < W1.prev.val.length := by rw [K.core.prevLen]; exact hil
    have hrec := K.prev hc i.val ρ _ hi (List.getElem?_eq_getElem hpl)
    rw [vec_index_ok (List.getElem?_eq_getElem hpl), bind_ok]
    refine spec_bind (record_copy_spec hrec.1 hrec.2.2) ?_
    rintro r2 ⟨h1, h2, h3⟩
    have hmem : ∀ x, x ∈ s.items.val.map (·.val) ↔ x ∈ xs ∨ x = i.val := by
      intro x
      rw [hs.1]
      split
      · rename_i h
        exact ⟨Or.inl, fun hx => hx.elim (fun h => h) fun e => e ▸ h⟩
      · simp
    have hcore : WorldCore nodes c w { W1 with later := s } heap ps1 := { K.core with
      later := ⟨_, hs, fun x hx => by
        rw [← hs.1] at hx
        rcases (hmem x).mp hx with h | rfl
        · exact hxl x h
        · exact ⟨ρ, hi, hg.1⟩⟩ }
    have M2 : Move nodes c w id W1 heap ps1 { W1 with later := s } heap ps1 0 :=
      ⟨⟨heapExtends_refl _, K.wf, rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, rfl, rfl, rfl,
        by simp, by simp, by
          show W1.later.items.val.map (·.val) <+: s.items.val.map (·.val)
          rw [hs.1, hxs.1]
          split
          · exact List.prefix_refl _
          · exact List.prefix_append _ _, hcore⟩, by simp, fun _ _ => rfl, fun _ _ _ h => Or.inl h, fun x hx => by
        rcases (hmem x).mp hx with h | rfl
        · exact Or.inl (by rw [hxs.1]; exact h)
        · exact Or.inr ⟨π, ρ, QueryWays.pre_get M.step.places A.at_, hi, hg.2⟩, fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩
    refine (spec_ok _).mpr ⟨ps1, _, M.trans M2, K.move M2 K.wanted fun _ h => Or.inl h,
      ⟨h1, ?_, ?_⟩, i.val, hi, (hmem _).mpr (Or.inr rfl)⟩
    · rw [h3]; exact hrec.2.1
    · have h4 : r2.ways.items.val.length = (W1.prev.val[i.val]).ways.items.val.length := by
        simpa using congrArg List.length h3
      have := hrec.2.2
      unfold recSize at this ⊢
      rw [h2, h4]
      exact this

/-- **`World::rep`** of a place below `π`: the rep of its record. -/
theorem rep_spec (A : At nodes c w R E id π pi W heap ps) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) (hb : Below w c.ann π ρ) :
    Lemma.Link.WorldStorage.directRep W p ⦃ r => Post nodes c w R E id π W heap ps r.1 r.2 heap
      fun t _ => RepRep nodes heap t (R ρ).rep ∧ Late.ARec.Rep w ρ (R ρ) ⦄ := by
  unfold Lemma.Link.WorldStorage.directRep
  refine spec_bind (recall_spec A hp hb) ?_
  rintro ⟨r, W1⟩ hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact hr.err
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
    obtain ⟨ps1, n, M, K, h⟩ := hr
    exact ⟨ps1, n, M, K, h.1.1, h.2.1⟩

end

end Lemma.Link.WorldEnsure
