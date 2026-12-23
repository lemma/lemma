module

public import Proofs.Query.WalkStep
public import Proofs.Query.WalkCalls

/-! **The steps of a walk** (`World::app_step`, `World::row_step`, `World::walk_step`): each gives the
walk along the path with one more part. -/

@[expose] public section

open Classical Lemma.plan.occurrences.Direct.Insts

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.PathsSpec

variable {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- A part that is no row after its label adds no list to the way. -/
theorem not_row_app {P : Key} {n : Nat} (q : Key) (l j : Nat) :
    P ++ [Segment.application n] ≠ q ++ [.label l, .position j] := by
  intro h
  have := congrArg List.getLast? h
  simp at this

theorem not_row_label {P : Key} {n : Nat} (q : Key) (l j : Nat) :
    P ++ [Segment.label n] ≠ q ++ [.label l, .position j] := by
  intro h
  have := congrArg List.getLast? h
  simp at this

theorem not_row_position {P : Key} {i : Nat} (hP : ∀ q l, P ≠ q ++ [.label l]) (q : Key) (l j : Nat) :
    P ++ [Segment.position i] ≠ q ++ [.label l, .position j] := by
  intro h
  rw [show q ++ [Segment.label l, .position j] = (q ++ [.label l]) ++ [.position j] by simp] at h
  exact hP q l (List.append_inj' h rfl).1

/-- What a step gives: the walk along the key `Q`, with the walks made before it. -/
def Stepped (nodes : List ir.program.Node) (c : Ctx) (heap : eval.heap.Heap)
    (W W' : eval.query.world.World) (heap' : eval.heap.Heap) (Q : Key)
    (wk : eval.query.world.Walk) (ps' : List Place) : Prop :=
  Grew nodes heap heap' 5 ∧ SameWalks W W' ∧
    WalkRep nodes heap' ps' W'.ways (c.widening c.ann) Q wk

/-- A walk along a key with no instance. -/
theorem no_walk {ws : eval.query.ways.Ways} {w : World} {P Q : Key} {wk : eval.query.world.Walk}
    (h : WalkRep nodes heap ps ws w P wk) (hno : ∀ I rs, ¬ AInstanceAt w Q I rs)
    (hl : ∀ σ, ListsOnWay w Q σ ↔ ListsOnWay w P σ) :
    WalkRep nodes heap ps ws w Q { wk with state := none } :=
  ⟨Or.inl ⟨rfl, hno⟩, h.2.congr fun σ => (hl σ).symm⟩

/-- **`World::no_instances`**. -/
theorem no_instances_spec (A : At nodes c (wide c) R E id.val π pi W heap ps) {k : Usize} {P Q : Key}
    {wk : eval.query.world.Walk} (hk : W.walks.val[k.val]? = some wk)
    (h : WalkRep nodes heap ps W.ways (c.widening c.ann) P wk)
    (hno : ∀ I rs, ¬ AInstanceAt (c.widening c.ann) Q I rs)
    (hl : ∀ σ, ListsOnWay (c.widening c.ann) Q σ ↔ ListsOnWay (c.widening c.ann) P σ) :
    (do
      let w ← eval.query.world.World.no_instances W k
      ok (core.result.Result.Ok w, W, heap, ())) ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun wk' ps' =>
        Stepped nodes c heap W r.2.1 r.2.2.1 Q wk' ps' ⦄ := by
  unfold eval.query.world.World.no_instances
  rw [HeapSpec.vec_index_ok hk]
  simp only [bind_ok, spec_ok]
  exact A.ok ⟨(Grew.refl A.known.wf).mono (by omega), .refl W, no_walk h hno hl⟩

/-- **`World::app_step`**: the walk along the key `P` with the application `n` after it. -/
theorem app_step_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hfit : Fit heap 64)
    (hnl : ¬ LeafW (c.widening c.ann) π) {k n : Usize} {nl : Nat} (hn : NatRep n nl) {P : Key}
    {wk : eval.query.world.Walk} (hk : W.walks.val[k.val]? = some wk)
    (h : WalkRep nodes heap ps W.ways (c.widening c.ann) P wk) :
    eval.query.world.World.app_step
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      W heap k n () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun wk' ps' =>
        Stepped nodes c heap W r.2.1 r.2.2.1 (P ++ [.application nl]) wk' ps' ⦄ := by
  have hl := fun σ => Walk.listsOnWay_snoc (w := c.widening c.ann) (P := P)
    (s := .application nl) not_row_app (ρ := σ)
  unfold eval.query.world.World.app_step
  rw [HeapSpec.vec_index_ok hk, bind_ok]
  dsimp only
  rcases h.1 with ⟨hst, hno⟩ | ⟨⟨i, way⟩, I, rs, hst, hi, hI, hway⟩
  · rw [hst]
    simp only [spec_ok]
    refine A.ok ⟨(Grew.refl A.known.wf).mono (by omega), .refl W, no_walk h ?_ hl⟩
    intro J rs' hJ
    obtain ⟨I, rs0, -, -, hi, -⟩ := Walk.ainst_app.mp hJ
    exact hno I rs0 hi
  · rw [hst]
    dsimp only at hI hway ⊢
    simp only [direct_new_ids,WorldStorage.try_app_eq,
      Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind idSet_new_spec ?_
    intro s0 hs0
    refine spec_bind (app_children_spec hS hrep A hfit hnl hi (s := { «instance» := i, reads := s0 })
      hI (PlacesOf.empty hs0) hn) ?_
    rintro ⟨r, W1, heap1⟩ hr
    cases r with
    | Err x =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err
    | Ok out =>
    simp only [bind_ok]
    obtain ⟨ps1, n1, M1, K1, hg1, hsame1, hkids, -⟩ := hr
    dsimp only at M1 K1 hg1 hsame1 hkids
    have A1 := A.next M1 K1
    have hC := A.known.core
    refine spec_bind (state_of_spec A1 (Q := P ++ [.application nl]) (WayOf.move hC M1 hway) hkids
      (fun J ρ ⟨l, e, h1, h2, h3, h4⟩ => Walk.ainst_app.mpr
        ⟨I, rs, l, e, hi, h1, h2, h3, by rw [h4]⟩) ?_) ?_
    · intro J rs' hJ
      obtain ⟨I', rs0, l, e, hi', h1, h2, h3, h4⟩ := Walk.ainst_app.mp hJ
      obtain ⟨rfl, -⟩ := Walk.ainst_unique (planned_of hS) hS.intake hi _ _ hi'
      exact ⟨_, l, e, h1, h2, h3, rfl⟩
    rintro ⟨r, W2, ⟨⟩⟩ hr
    simp only [uncurry]
    cases r with
    | Err x =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err.after M1
    | Ok st =>
      simp only [bind_ok, spec_ok]
      obtain ⟨ps2, n2, M2, K2, hsame2, hst2⟩ := hr
      dsimp only at M2 K2 hsame2 hst2
      exact ⟨ps2, _, M1.trans M2, K2, hg1.mono (by omega), hsame1.trans hsame2, hst2,
        (WayOf.move hC (M1.trans M2) h.2).congr fun σ => (hl σ).symm⟩

/-- **`World::row_step`**: the walk along the key `P` with the row `j` of the member `l` after it,
when the member is a list of rows. -/
theorem row_step_spec (hS : Setup c c.ann)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hfit : Fit heap 16)
    (hnl : ¬ LeafW (c.widening c.ann) π) {k l j : Usize} {ln jn : Nat} (hl : NatRep l ln)
    (hj : j.val = jn) {P : Key}
    (hT : ∀ I rs D m, AInstanceAt (c.widening c.ann) P I rs →
      c.prog.definitions[I.definition]? = some D → D.member ln = some m →
      ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
    {wk : eval.query.world.Walk} (hk : W.walks.val[k.val]? = some wk)
    (h : WalkRep nodes heap ps W.ways (c.widening c.ann) P wk) :
    eval.query.world.World.row_step
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      W heap k l j () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun wk' ps' =>
        Stepped nodes c heap W r.2.1 r.2.2.1 (P ++ [.label ln, .position jn]) wk' ps' ⦄ := by
  have hP := planned_of hS
  have hIn := hS.intake
  have hC := A.known.core
  unfold eval.query.world.World.row_step
  rw [HeapSpec.vec_index_ok hk, bind_ok]
  dsimp only
  rcases h.1 with ⟨hst, hno⟩ | ⟨⟨i, way⟩, I, rs, hst, hi, hI, hway⟩
  · rw [hst]
    simp only [spec_ok]
    refine A.ok ⟨(Grew.refl A.known.wf).mono (by omega), .refl W, no_walk h ?_ fun σ => ?_⟩
    · intro J rs' hJ
      obtain ⟨I, rs0, -, -, hi, -⟩ := (Walk.ainst_row hP hIn).mp hJ
      exact hno I rs0 hi
    · rw [Walk.listsOnWay_row]
      refine ⟨fun h => h.elim _root_.id ?_, Or.inl⟩
      rintro ⟨I, rs, -, -, hi, -⟩
      exact (hno I rs hi).elim
  · rw [hst]
    dsimp only at hI hway ⊢
    have huniq : ∀ I' rs', AInstanceAt (c.widening c.ann) P I' rs' → I' = I ∧ rs' = rs :=
      Walk.ainst_unique hP hIn hi
    refine spec_bind (try_rows_place_spec hS A (hfit.mono (by omega)) hI hl) ?_
    rintro ⟨res, heap1, ⟨⟩⟩ ⟨o,rfl,hg1, ho⟩
    dsimp only at hg1 ho
    simp only [uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨M1, A1⟩ := A.grew hg1
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨ps, 0, M1, A1.known, hg1.mono (by omega), .refl W,
        no_walk (WalkRep.move hC M1 h) ?_ fun σ => ?_⟩
      · intro J rs' hJ
        obtain ⟨I', rs0, D, m, hi', hD, hm, hrr, -⟩ := (Walk.ainst_row hP hIn).mp hJ
        obtain ⟨rfl, -⟩ := huniq _ _ hi'
        exact ho D m hD hm hrr
      · rw [Walk.listsOnWay_row]
        refine ⟨fun h => h.elim _root_.id ?_, Or.inl⟩
        rintro ⟨I', rs', D, m, hi', hD, hm, hrr, -⟩
        obtain ⟨rfl, -⟩ := huniq _ _ hi'
        exact (ho D m hD hm hrr).elim
    | some p =>
    obtain ⟨D, m, hD, hm, hrr, hp⟩ := ho
    simp only
    simp only [direct_new_ids,WorldStorage.try_insert_eq,
      Std.bind_assoc,uncurry,bind_ok]
    refine spec_bind idSet_new_spec ?_
    intro s0 hs0
    refine spec_bind ((insert_id_same _ _ _).spec
      (insert_id_spec A1 hp (into := s0) (PlacesOf.empty hs0))) ?_
    rintro ⟨r, W2, own⟩ ⟨hr, hsame2⟩
    dsimp only at hsame2
    cases r with
    | Err x =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err.after M1
    | Ok _ =>
    simp only [WorldStorage.try_row_eq,Std.bind_assoc,uncurry,bind_ok]
    obtain ⟨ps2, n2, M2, K2, hown⟩ := hr
    dsimp only at M2 K2 hown
    have A2 := A1.next M2 K2
    refine spec_bind idSet_new_spec ?_
    intro sr hsr
    refine spec_bind (row_children_spec hS A2 ((hfit.grew hg1).mono (by omega)) hnl hi
      (s := { «instance» := i, reads := sr }) (heapExtends_instance hg1.1 hI) (PlacesOf.empty hsr)
      hl (fun D m hD hm _ => hT I rs D m hi hD hm) (some j)) ?_
    rintro ⟨r, W3, heap3⟩ hr
    have M12 := M1.trans M2
    cases r with
    | Err x =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err.after M12
    | Ok out =>
    simp only [bind_ok]
    obtain ⟨ps3, n3, M3, K3, hg3, hsame3, hkids, -⟩ := hr
    dsimp only at M3 K3 hg3 hsame3 hkids
    have A3 := A2.next M3 K3
    have M13 := M12.trans M3
    refine spec_bind (state_of_spec A3 (Q := P ++ [.label ln, .position jn])
      (WayOf.move hC M13 hway) hkids ?_ ?_) ?_
    · rintro J ρ ⟨D', m', y, h1, h2, h3, h4, h5, h6, h7⟩
      have hy : y = jn := by rw [h6 j.val rfl, hj]
      subst hy
      exact (Walk.ainst_row hP hIn).mpr ⟨I, rs, D', m', hi, h1, h2, h3, h4, h5, by rw [h7]⟩
    · intro J rs' hJ
      obtain ⟨I', rs0, D', m', hi', h1, h2, h3, h4, h5, h6⟩ := (Walk.ainst_row hP hIn).mp hJ
      obtain ⟨rfl, -⟩ := huniq _ _ hi'
      refine ⟨_, D', m', jn, h1, h2, h3, h4, h5, fun z hz => ?_, rfl⟩
      simp only [Option.map_some, Option.some.injEq] at hz
      omega
    rintro ⟨r, W4, ⟨⟩⟩ hr
    simp only [uncurry]
    cases r with
    | Err x =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err.after M13
    | Ok st =>
    simp only [direct_new_ids,direct_insert_id,Std.bind_assoc,uncurry,bind_ok]
    obtain ⟨ps4, n4, M4, K4, hsame4, hst4⟩ := hr
    dsimp only at M4 K4 hsame4 hst4
    have A4 := A3.next M4 K4
    have M14 := M13.trans M4
    refine spec_bind idSet_new_spec ?_
    intro sb hsb
    refine spec_bind ((WaysOf.empty hsb).insert K4.core.waysRoom (WayOf.move hC M14 h.2)) ?_
    rintro ⟨_, before⟩ hb
    dsimp only at hb
    refine spec_bind (hb.insert K4.core.waysRoom (WayOf.move hC M14 hway)) ?_
    rintro ⟨_, before1⟩ hb1
    dsimp only at hb1
    refine spec_bind (add_way_spec A4
      ((hown.mono M3.step.places).mono M4.step.places) hb1) ?_
    rintro ⟨r, W5, ⟨⟩⟩ hr
    simp only [uncurry]
    cases r with
    | Err x =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err.after M14
    | Ok lists =>
    simp only [bind_ok, spec_ok]
    obtain ⟨ps5, n5, M5, K5, hsame5, hw5⟩ := hr
    dsimp only at M5 K5 hsame5 hw5
    refine ⟨ps5, _, M14.trans M5, K5, (hg1.trans hg3).mono (by omega),
      (((SameWalks.trans hsame2 hsame3).trans hsame4).trans hsame5),
      StateRep.move K4.core M5 hst4, hw5.congr fun σ => ?_⟩
    rw [Walk.listsOnWay_row]
    constructor
    · rintro ((h | h) | (h | h) | h)
      · exact h.elim
      · exact Or.inr ⟨I, rs, D, m, hi, hD, hm, hrr, by simp [h]⟩
      · exact h.elim
      · exact Or.inl h
      · exact Or.inr ⟨I, rs, D, m, hi, hD, hm, hrr, List.mem_append_left _ h⟩
    · rintro (h | ⟨I', rs', D', m', hi', hD', hm', -, h⟩)
      · exact Or.inr (Or.inl (Or.inr h))
      · obtain ⟨rfl, rfl⟩ := huniq _ _ hi'
        rw [show c.prog.definitions[I'.definition]? = some D' from hD'] at hD
        cases hD
        rw [hm] at hm'
        cases hm'
        rcases List.mem_append.mp h with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr (by simpa using h))

/-- The lists of rows on the way along a key are typed as lists of one definition. -/
def RowsTyped (c : Ctx) (K : Key) : Prop :=
  ∀ P l j, P ++ [.label l, .position j] = K → ∀ I rs D m,
    AInstanceAt (c.widening c.ann) P I rs →
    c.prog.definitions[I.definition]? = some D → D.member l = some m →
    ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)

/-- **`World::walk_step`**: from the walk `k` along the key `P` of the path `before` the walk along
the key with the part `g` after it. -/
theorem walk_step_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hfit : Fit heap 16)
    (hnl : ¬ LeafW (c.widening c.ann) π) {wps : List Usize}
    (HW : WalksRep nodes heap ps W.ways (c.widening c.ann) W.walk_index W.walks.val wps)
    {k before : Usize} {P : Key} (hb : PathRep heap before.val P) (hmem : before ∈ wps)
    {s : eval.heap.Seg} {g : Segment} (hs : SegRep s g) (hT : RowsTyped c (P ++ [g]))
    {wk : eval.query.world.Walk} (hk : W.walks.val[k.val]? = some wk)
    (h : WalkRep nodes heap ps W.ways (c.widening c.ann) P wk) :
    eval.query.world.World.walk_step
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      W heap k before s () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun wk' ps' =>
        Stepped nodes c heap W r.2.1 r.2.2.1 (P ++ [g]) wk' ps' ⦄ := by
  unfold eval.query.world.World.walk_step
  cases s with
  | Label u =>
    cases g <;> simp only [SegRep] at hs
    exact no_instances_spec A hk h (fun _ _ => Walk.ainst_label)
      fun σ => Walk.listsOnWay_snoc not_row_label
  | Application u =>
    cases g <;> simp only [SegRep] at hs
    exact app_step_spec hS hrep A (hfit.mono (by omega)) hnl hs hk h
  | Position u =>
    cases g with
    | label _ => simp only [SegRep] at hs
    | application _ => simp only [SegRep] at hs
    | position g =>
    simp only [SegRep] at hs
    have hno : (∀ q l, P ≠ q ++ [.label l]) → (do
        let w ← eval.query.world.World.no_instances W k
        ok (core.result.Result.Ok w, W, heap, ())) ⦃ r =>
        Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun wk' ps' =>
          Stepped nodes c heap W r.2.1 r.2.2.1 (P ++ [.position g]) wk' ps' ⦄ := fun hP =>
      no_instances_spec A hk h (fun _ _ => Walk.ainst_position hP)
        fun σ => Walk.listsOnWay_snoc (not_row_position hP)
    cases hb with
    | nil hc =>
      simp only
      rw [given_index_cell heap before _ hc, bind_ok]
      exact hno (by simp)
    | @push _ o s1 P0 g1 hc hp0 hs1 =>
      simp only
      rw [given_index_cell heap before _ hc, bind_ok]
      cases s1 with
      | Application v =>
        cases g1 <;> simp only [SegRep] at hs1
        exact hno fun q l hq => by
          have := (List.append_inj' hq rfl).2
          simp at this
      | Position v =>
        cases g1 <;> simp only [SegRep] at hs1
        exact hno fun q l hq => by
          have := (List.append_inj' hq rfl).2
          simp at this
      | Label l =>
        cases g1 with
        | application _ => simp only [SegRep] at hs1
        | position _ => simp only [SegRep] at hs1
        | label ln =>
        simp only [SegRep] at hs1
        obtain ⟨hix, hlen, hwalks, habove⟩ := HW
        have hom := habove before hmem _ _ hc
        simp only
        refine spec_bind (ix_get hix o) ?_
        intro r hr
        cases r with
        | none => exact absurd hom hr
        | some ko =>
        dsimp only at hr ⊢
        have hkl : ko.val < W.walks.val.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hr).1
        have hko := List.getElem?_eq_getElem hkl
        obtain ⟨Q, hQ, hwk⟩ := hwalks _ _ _ hr hko
        obtain rfl : Q = P0 := Lists.pathFun hQ _ hp0
        rw [List.append_assoc] at hT ⊢
        exact row_step_spec hS A hfit hnl hs1 hs.1
          (fun I rs D m hi hD hm => hT Q ln g rfl I rs D m hi hD hm) hko hwk

end Lemma.Link.WorldEnsure
