module
public import Proofs.Reasons.TypingSizeRest
public import Proofs.Reasons.TypingMemberSpot
public import Proofs.Reasons.TypingMeasureBase

/-! The spot of the size of a unit: `size_spot_reasons` (`SizePiece`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem rowPairsTo_length_le (D : Definition) (m u T : Nat) :
    (rowPairsTo D m u T).length ≤ ((D.tables.take T).map fun t => t.rows.length).sum := by
  induction T with
  | zero => simp [rowPairsTo]
  | succ T ih =>
    rw [rowPairsTo_succ, List.length_append]
    by_cases hT : T < D.tables.length
    · obtain ⟨tb, htb⟩ : ∃ tb, D.tables[T]? = some tb := ⟨_, List.getElem?_eq_getElem hT⟩
      rw [htb]
      rw [List.take_add_one]
      simp only [htb, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      have : (if tb.measure = m then tableRowsTo tb T u tb.rows.length else []).length ≤
          tb.rows.length := by
        split
        · unfold tableRowsTo
          calc _ ≤ (List.range tb.rows.length).length := List.length_filterMap_le _ _
            _ = _ := by simp
        · simp
      omega
    · have : D.tables[T]? = none := List.getElem?_eq_none (by omega)
      rw [this]
      rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at ih
      simpa using ih

theorem rowPairsIn_length_le (D : Definition) (m u : Nat) :
    (rowPairsIn D m u).length ≤ (D.tables.map fun t => t.rows.length).sum := by
  have := rowPairsTo_length_le D m u D.tables.length
  rwa [List.take_length] at this

/-- The reports `SizeNoType` stand for the reasons of the paths, each once. -/
theorem snRep_tyAre (sp : plan.reports.Spot) (F : Reason → Prop) (rest : List plan.reports.Report)
    (Ls : List (List Nat × Bool)) (hrep : SNRep sp rest Ls) (hnd : (Ls.map Prod.fst).Nodup)
    (hF : ∀ q ∈ Ls, q.2 = true ↔ F (.sizeNoType q.1)) :
    TyAre sp F rest (fun c => ∃ q ∈ Ls, c = .sizeNoType q.1) := by
  induction hrep with
  | nil => exact (TyAre.nil sp F).congr (fun c => by simp)
  | @cons r q new' Ls' h hrest ih =>
    obtain ⟨hs, hk, ⟨v, hv, hvr⟩, hsec⟩ := h
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hF' : ∀ q' ∈ Ls', q'.2 = true ↔ F (.sizeNoType q'.1) := fun q' hq' =>
      hF q' (List.mem_cons_of_mem _ hq')
    have h1 := TyAre.single sp F r (.sizeNoType q.1) hs hk (by rw [hv]; exact hvr)
      (hsec.trans (hF q (List.mem_cons_self ..)))
    have h2 := ih hnd.2 hF'
    have h3 := h1.append h2 (by
      rintro c rfl ⟨q', hq', hc⟩
      injection hc with h
      exact hnd.1 (List.mem_map.mpr ⟨q', hq', h.symm⟩))
    refine h3.congr (fun c => ?_)
    simp only [List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨q, Or.inl rfl, h⟩
      · obtain ⟨q', hq', hc⟩ := h; exact ⟨q', Or.inr hq', hc⟩
    · rintro ⟨q', (rfl | hq'), hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨q', hq', hc⟩

/-- The reasons of the typing at the spot of a size, by the rows of the spot. -/
theorem size_tyQ_iff {P : Program} {A : Annotations} {L : Limits} {dl ml ul : Nat}
    {D : Definition} (hD : P.definitions[dl]? = some D) (c : Reason) :
    TyQ P A L (.size dl ml ul) c ↔
      (∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧ P.SizeFails A dl t r c) ∧
      (c.InExpression → ¬ P.TooManyOccurrences A) ∧
      (c.WalksExpression → Spot.RootFits P A (.size dl ml ul)) := by
  unfold TyQ Spot.Fails
  constructor
  · rintro ⟨⟨D', t, r, hD', ht, hm, hr, hn, hf⟩, h2, h3⟩
    rw [hD] at hD'
    cases hD'
    exact ⟨⟨t, ht, hm, r, hr, hn, hf⟩, h2, h3⟩
  · rintro ⟨⟨t, ht, hm, r, hr, hn, hf⟩, h2, h3⟩
    exact ⟨⟨D, t, r, hD, ht, hm, hr, hn, hf⟩, h2, h3⟩

theorem sizeFails_cases {P : Program} {A : Annotations} {d : Nat} {t : Table} {r : UnitRow}
    {c : Reason} (hf : P.SizeFails A d t r c) :
    c = .sizeTypeMismatch ∨ (∃ ns, c = .sizeNoType ns) ∨ c = .sizeNotPositive ∨
      c = .sizeReadsGiven ∨ c = .sizeNotFactorForm := by
  cases c <;> first | exact hf.elim | simp

/-- The part of the size spot where the evidence fits every row: the mismatch of the type of the sizes,
and the reasons `SizeNoType`. -/
theorem size_fit_part (hNT : NoTypeSpec) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} (hI : PlanInputs rp ra P A) (sh : plan.Shared)
    (hsh : TypingShared rp ra P A sh) (sp : plan.reports.Spot) (d m : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hm : NatRep m ml) (D : Definition) (hD : P.definitions[dl]? = some D)
    (rd : ir.program.Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (rows : Slice (Usize × Usize))
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    (hfit : ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
      Ann.Fits (A.size dl ml ul) r.size)
    (out : alloc.vec.Vec plan.reports.Report) (start : Usize) (hstart : start.val = out.val.length)
    (hroom : out.val.length + 2 * nameLimit + 1 < Usize.max) :
    Spec' (do
      let o ← plan.premises.size_ty rp m
      match o with
      | none => fail Error.panic
      | some want =>
        let b1 ← plan.typing_reasons.size_mismatch rp d want rows
        let out2 ←
          if b1 then
            do
            let wf ← plan.types.ty_wf rp d want
            let r ← plan.typing_reasons.report sp plan.reports.Reason.SizeTypeMismatch (¬ wf)
            alloc.vec.Vec.push out r
          else ok out
        plan.typing_reasons.size_no_type rp sh sp d rows start out2)
      (fun out' => ∃ new, out'.val = out.val ++ new ∧
        TyAre sp (TyF P A L (.size dl ml ul)) new (fun c =>
          (c = .sizeTypeMismatch ∧ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            (Typed.Has P ⟨dl, []⟩ r.size ∧ ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml))) ∨
          (∃ ns, c = .sizeNoType ns ∧ ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ Typed.NoTypeAt P ⟨dl, []⟩ r.size ns)) ∧
        new.length ≤ 2 ^ 33) := by
  have hp64 : Platform64 := hI.2.2.2.2.1.1
  have hmax := usize_max_64 hp64
  obtain ⟨o, ho, want, rfl, hwant⟩ := PremSpec_ok (PremSizeTy_spec Decide.dim_proof hI m ml hm)
  rw [ho]
  simp only [bind_ok]
  obtain ⟨b1, hb1, hb1i⟩ := PremSpec_ok (size_mismatch_spec hI d dl ml ul hd hD hrd hdr rows hrows
    hfit want hwant)
  rw [hb1]
  simp only [bind_ok]
  have hroom1 : out.val.length < Usize.max := by unfold nameLimit at hroom; omega
  have hmis : Spec' (if b1 = true then (do
        let wf ← plan.types.ty_wf rp d want
        let r ← plan.typing_reasons.report sp plan.reports.Reason.SizeTypeMismatch (¬ wf)
        alloc.vec.Vec.push out r) else ok out)
      (fun out2 => ∃ skip, out2.val = out.val ++ skip ∧
        TyAre sp (TyF P A L (.size dl ml ul)) skip (fun c => c = .sizeTypeMismatch ∧ ∃ t ∈ D.tables,
          t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
            (Typed.Has P ⟨dl, []⟩ r.size ∧ ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml))) ∧
        skip.length ≤ 1 ∧ ∀ r ∈ skip, ∀ p, r.reason ≠ plan.reports.Reason.SizeNoType p) := by
    by_cases hb : b1 = true
    · simp only [hb, ↓reduceIte]
      obtain ⟨wf, hwf, hwfi⟩ := tyWf_proof rp ra P A d want dl (P.sizeTy ml) hI hd hwant
      rw [hwf]
      simp only [bind_ok, plan.typing_reasons.report]
      refine Spec'.mono (Spec'.push out (⟨sp, plan.reports.Rejection.Typing,
        plan.reports.Reason.SizeTypeMismatch, decide (¬ wf = true)⟩ : plan.reports.Report) hroom1) ?_
      intro out2 hv
      refine ⟨[⟨sp, plan.reports.Rejection.Typing, plan.reports.Reason.SizeTypeMismatch,
        decide (¬ wf = true)⟩], hv, ?_, by simp, by simp⟩
      have hf : (decide (¬ wf = true)) = true ↔ TyF P A L (.size dl ml ul) .sizeTypeMismatch := by
        simp only [decide_eq_true_eq]
        rw [hwfi.not.symm.symm]
        constructor
        · intro h
          obtain ⟨t, ht, hmm, r, hr, hn, -⟩ := hb1i.mp hb
          exact ⟨D, t, r, hD, ht, hmm, hr, hn, by rw [hmm]; exact h⟩
        · rintro ⟨D', t, r, h1, ht, hmm, hr, hn, h⟩
          rw [hD] at h1; cases h1
          rw [hmm] at h; exact h
      refine (TyAre.single sp _ (⟨sp, plan.reports.Rejection.Typing,
        plan.reports.Reason.SizeTypeMismatch, decide (¬ wf = true)⟩ : plan.reports.Report)
        .sizeTypeMismatch rfl rfl trivial hf).congr (fun c => ?_)
      constructor
      · rintro rfl; exact ⟨rfl, hb1i.mp hb⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine Spec'.of_ok ⟨[], by simp, (TyAre.nil _ _).congr (fun c => ?_), by simp, by simp⟩
      constructor
      · intro h; exact h.elim
      · rintro ⟨-, h⟩; exact hb (hb1i.mpr h)
  refine Spec'.bind hmis ?_
  rintro out2 ⟨skip, hv2, hskipA, hskipl, hskipn⟩
  have hroom2 : out2.val.length + 2 * nameLimit < Usize.max := by
    rw [hv2]; simp only [List.length_append]; unfold nameLimit at hroom ⊢; omega
  refine Spec'.mono (size_outer_spec hNT hI sh hsh sp d dl ml ul hd D hD rd hrd hdr rows hrows hfit
    out.val skip hskipn out2 (by rw [hv2]) start hstart hroom2) ?_
  rintro out' ⟨rest, Ls, ho', hrep, hnd, hlen, hsem⟩
  refine ⟨skip ++ rest, ho', ?_, ?_⟩
  · refine (hskipA.append (snRep_tyAre sp _ rest Ls hrep hnd (fun q hq => ?_)) (by
      rintro c ⟨rfl, -⟩ ⟨q, -, h⟩; cases h)).congr (fun c => ?_)
    · obtain ⟨h1, -⟩ := (hsem.1 q.1).mp ⟨q, hq, rfl⟩
      rw [hsem.2.1 q hq]
      constructor
      · rintro ⟨-, t, ht, hmm, r, hr, hn, h⟩
        exact ⟨D, t, r, hD, ht, hmm, hr, hn, h⟩
      · rintro ⟨D', t, r, h1', ht, hmm, hr, hn, h⟩
        rw [hD] at h1'; cases h1'
        exact ⟨h1, t, ht, hmm, r, hr, hn, h⟩
    · constructor
      · rintro (h | ⟨q, hq, rfl⟩)
        · exact Or.inl h
        · obtain ⟨h1, h2⟩ := (hsem.1 q.1).mp ⟨q, hq, rfl⟩
          exact Or.inr ⟨q.1, rfl, h1, h2⟩
      · rintro (h | ⟨ns, rfl, h1, h2⟩)
        · exact Or.inl h
        · obtain ⟨q, hq, hqn⟩ := (hsem.1 ns).mpr ⟨h1, h2⟩
          exact Or.inr ⟨q, hq, by rw [hqn]⟩
  · have hrl := hrep.length_eq
    have hszNL : Ls ≠ [] → (A.size dl ml ul).size < nameLimit := by
      intro hne
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨-, t, ht, hmm, r, hr, hn, -⟩ := (hsem.1 q.1).mp ⟨q, hq, rfl⟩
      have := size_tree_lt (hI.2.2.2.2.2) hD ht hr
      rw [hmm, hn] at this; exact this
    simp only [List.length_append]
    by_cases hL : Ls = []
    · subst hL
      simp only [List.length_nil] at hrl
      omega
    · have := hszNL hL
      unfold nameLimit at this
      omega

theorem size_tyF_not {P : Program} {A : Annotations} {L : Limits} {dl ml ul : Nat} {c : Reason}
    (h1 : ∀ ns, c ≠ .sizeNoType ns) (h2 : c ≠ .sizeTypeMismatch) :
    ¬ TyF P A L (.size dl ml ul) c := by
  intro h
  unfold TyF Spot.Secondary at h
  cases c <;> first | exact h.elim | exact h2 rfl | exact h1 _ rfl

theorem size_q_iff {P : Program} {A : Annotations} {L : Limits} {dl ml ul : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) (b : Bool)
    (hbi : b = true ↔ ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
      Ann.Fits (A.size dl ml ul) r.size) (c : Reason) :
    (((b = true ∧ ((c = .sizeTypeMismatch ∧ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows,
          r.name = ul ∧ (Typed.Has P ⟨dl, []⟩ r.size ∧
            ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml))) ∨
        (∃ ns, c = .sizeNoType ns ∧ ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = ml ∧
          ∃ r ∈ t.rows, r.name = ul ∧ Typed.NoTypeAt P ⟨dl, []⟩ r.size ns)) ∨
      c = .sizeNotPositive ∧ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        ∃ q, r.size = .number q ∧ ¬ 0 < q) ∨
      c = .sizeReadsGiven ∧ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        (Expr.occ 0 (A.size dl ml ul) r.size).any (fun x => decide x.1.IsGiven) = true) ∨
      c = .sizeNotFactorForm ∧ ∃ fs, P.measures[ml]? = some (.derived fs) ∧
        ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧ ¬ Program.FactorSize fs r.size) ↔
      TyQ P A L (.size dl ml ul) c := by
  rw [size_tyQ_iff hD c]
  have hroot : Spot.RootFits P A (.size dl ml ul) ↔ b = true := by
    rw [hbi]
    constructor
    · intro h t ht hm r hr hn
      exact h D t r hD ht hm hr hn
    · intro h D' t r hD' ht hm hr hn
      rw [hD] at hD'; cases hD'
      exact h t ht hm r hr hn
  constructor
  · rintro ((((⟨hb, ⟨rfl, hE⟩ | ⟨ns, rfl, hT, hE⟩⟩ | ⟨rfl, hE⟩) | ⟨rfl, hE⟩) | ⟨rfl, hE⟩))
    · refine ⟨?_, fun h => by simp [Reason.InExpression] at h, fun _ => hroot.mpr hb⟩
      obtain ⟨t, ht, hm, r, hr, hn, h⟩ := hE
      exact ⟨t, ht, hm, r, hr, hn, by
        show Typed.Has P ⟨dl, []⟩ r.size ∧ ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy t.measure)
        rw [hm]; exact h⟩
    · refine ⟨?_, fun _ => hT, fun _ => hroot.mpr hb⟩
      obtain ⟨t, ht, hm, r, hr, hn, h⟩ := hE
      exact ⟨t, ht, hm, r, hr, hn, h⟩
    · refine ⟨?_, fun h => by simp [Reason.InExpression] at h, fun h => by simp [Reason.WalksExpression] at h⟩
      obtain ⟨t, ht, hm, r, hr, hn, h⟩ := hE
      exact ⟨t, ht, hm, r, hr, hn, h⟩
    · refine ⟨?_, fun h => by simp [Reason.InExpression] at h, fun h => by simp [Reason.WalksExpression] at h⟩
      obtain ⟨t, ht, hm, r, hr, hn, h⟩ := hE
      refine ⟨t, ht, hm, r, hr, hn, ?_⟩
      show (Expr.occ 0 (A.size dl t.measure r.name) r.size).any (fun x => decide x.1.IsGiven) = true
      rw [hm, hn]; exact h
    · refine ⟨?_, fun h => by simp [Reason.InExpression] at h, fun h => by simp [Reason.WalksExpression] at h⟩
      obtain ⟨fs, hfs, t, ht, hm, r, hr, hn, h⟩ := hE
      exact ⟨t, ht, hm, r, hr, hn, fs, by rw [hm]; exact hfs, h⟩
  · rintro ⟨⟨t, ht, hm, r, hr, hn, hf⟩, hi, hw⟩
    rcases sizeFails_cases hf with rfl | ⟨ns, rfl⟩ | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨hroot.mp (hw (by simp [Reason.WalksExpression])),
        Or.inl ⟨rfl, t, ht, hm, r, hr, hn, by rw [← hm]; exact hf⟩⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hroot.mp (hw (by simp [Reason.WalksExpression])),
        Or.inr ⟨ns, rfl, hi (by simp [Reason.InExpression]), t, ht, hm, r, hr, hn, hf⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨rfl, t, ht, hm, r, hr, hn, hf⟩))
    · refine Or.inl (Or.inr ⟨rfl, t, ht, hm, r, hr, hn, ?_⟩)
      have hf' : (Expr.occ 0 (A.size dl t.measure r.name) r.size).any
          (fun x => decide x.1.IsGiven) = true := hf
      rw [hm, hn] at hf'; exact hf'
    · obtain ⟨fs, hfs, h⟩ := hf
      exact Or.inr ⟨rfl, fs, by rw [← hm]; exact hfs, t, ht, hm, r, hr, hn, h⟩

/-- `size_spot_reasons` after its place is split. -/
def sizeSpotBody (program : ir.program.Program) (annotations : ir.annotations.Annotations)
    (shared : plan.Shared) (spot : plan.reports.Spot) (d m u : Usize)
    (out : alloc.vec.Vec plan.reports.Report) : Result (alloc.vec.Vec plan.reports.Report) := do
  let i := alloc.vec.Vec.len program.definitions
  if d < i
  then
    let rows ← plan.typing_reasons.matching_rows program d m u
    let start := alloc.vec.Vec.len out
    let s := alloc.vec.Vec.deref rows
    let b ← plan.typing_reasons.rows_fit program annotations d m u s
    let out1 ←
      if b
      then
        do
        let o ← plan.premises.size_ty program m
        match o with
        | none => fail Error.panic
        | some want =>
          let s1 := alloc.vec.Vec.deref rows
          let b1 ← plan.typing_reasons.size_mismatch program d want s1
          let out2 ←
            if b1
            then
              do
              let wf ← plan.types.ty_wf program d want
              let r ←
                plan.typing_reasons.report spot
                  plan.reports.Reason.SizeTypeMismatch (¬ wf)
              alloc.vec.Vec.push out r
            else ok out
          let s2 := alloc.vec.Vec.deref rows
          plan.typing_reasons.size_no_type program shared spot d s2 start out2
      else ok out
    let s1 := alloc.vec.Vec.deref rows
    let b1 ← plan.typing_reasons.size_not_positive program d s1
    let out2 ←
      if b1
      then
        do
        let r ←
          plan.typing_reasons.report spot plan.reports.Reason.SizeNotPositive
            false
        alloc.vec.Vec.push out1 r
      else ok out1
    let s2 := alloc.vec.Vec.deref rows
    let b2 ← plan.typing_reasons.size_reads_given program annotations d s2
    let out3 ←
      if b2
      then
        do
        let r ←
          plan.typing_reasons.report spot plan.reports.Reason.SizeReadsGiven
            false
        alloc.vec.Vec.push out2 r
      else ok out2
    let s3 := alloc.vec.Vec.deref rows
    let b3 ← plan.typing_reasons.size_not_factor_form program d m s3
    if b3
    then
      let r ←
        plan.typing_reasons.report spot plan.reports.Reason.SizeNotFactorForm
          false
      alloc.vec.Vec.push out3 r
    else ok out3
  else ok out

theorem sizePiece_proof : SizePiece := by
  intro hNT dd P A L rep hP hA hL sh hshared d m u dl ml ul hd hm hu out hout
  have hin : PlanInputs dd.program dd.annotations P A :=
    ⟨rep.1, rep.2.1, rep.2.2.1, rep.2.2.2.1, hP, hA⟩
  have hmax := usize_max_64 hP.1
  suffices hS : Spec' (plan.typing_reasons.size_spot_reasons dd.program dd.annotations sh
      (plan.reports.Spot.Size d m u) (d, m, u) out) (fun out' => ∃ new, out'.val = out.val ++ new ∧
        TyAre (plan.reports.Spot.Size d m u) (TyF P A L (.size dl ml ul)) new
          (TyQ P A L (.size dl ml ul)) ∧ new.length ≤ tyRoomNew) by
    obtain ⟨o, h1, new, h2, h3, h4⟩ := hS
    exact ⟨o, new, h1, h2, h3, h4⟩
  show Spec' (sizeSpotBody dd.program dd.annotations sh (plan.reports.Spot.Size d m u) d m u out) _
  unfold sizeSpotBody
  have hroomN : out.val.length + 2 * nameLimit + 4 < Usize.max := by
    unfold tyRoomIn at hout; unfold nameLimit; omega
  by_cases hdlt : d < alloc.vec.Vec.len dd.program.definitions
  · simp only [hdlt, ↓reduceIte]
    have hdl' : d.val < dd.program.definitions.val.length := (vec_len_lt _ d).mp hdlt
    have hget : dd.program.definitions.val[d.val]? = some dd.program.definitions.val[d.val] :=
      List.getElem?_eq_getElem hdl'
    obtain ⟨D, hD', hdr⟩ := forall₂_getElem? rep.1.1 hget
    have hD : P.definitions[dl]? = some D := by rw [← hd.1]; exact hD'
    have hP' := hP.2.2.1
    have hsum := hP'.2.2.2.2.1
    have hDmem : D ∈ P.definitions := List.mem_of_getElem? hD
    have hcap : (rowPairsIn D ml ul).length < nameLimit := by
      have h1 := rowPairsIn_length_le D ml ul
      have h2 := le_sum_of_mem' P.definitions (fun D => (D.tables.map fun t => t.rows.length).sum) hDmem
      omega
    obtain ⟨rows, hrowsE, hrows⟩ := PremSpec_ok (matching_rows_spec dd.program d m u _ D hget hdr
      (by rw [hm.1, hu.1]; unfold nameLimit at hcap; omega))
    rw [hrowsE]
    simp only [bind_ok]
    rw [hm.1, hu.1] at hrows
    have hdrow : (alloc.vec.Vec.deref rows).val.map (fun p => (p.1.val, p.2.val)) =
        rowPairsIn D ml ul := by rw [deref_val]; exact hrows
    obtain ⟨b, hb, hbi⟩ := PremSpec_ok (rows_fit_spec hin d m u dl ml ul hd hm hu hD hget hdr
      (alloc.vec.Vec.deref rows) hdrow)
    rw [hb]
    simp only [bind_ok]
    have hsp := plan.reports.Spot.Size d m u
    have hstartv : (alloc.vec.Vec.len out).val = out.val.length := alloc.vec.Vec.len_val out
    refine Spec'.bind (Q := fun out1 : alloc.vec.Vec plan.reports.Report => ∃ new1,
      out1.val = out.val ++ new1 ∧
      TyAre (plan.reports.Spot.Size d m u) (TyF P A L (.size dl ml ul)) new1
        (fun c => b = true ∧ ((c = .sizeTypeMismatch ∧ ∃ t ∈ D.tables, t.measure = ml ∧
          ∃ r ∈ t.rows, r.name = ul ∧ (Typed.Has P ⟨dl, []⟩ r.size ∧
            ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml))) ∨
          (∃ ns, c = .sizeNoType ns ∧ ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables,
            t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
              Typed.NoTypeAt P ⟨dl, []⟩ r.size ns))) ∧ new1.length ≤ 2 ^ 33) ?_ ?_
    · by_cases hbT : b = true
      · simp only [hbT]
        refine Spec'.mono (size_fit_part (L := L) hNT hin sh hshared _ d m dl ml ul hd hm D hD _ hget hdr
          (alloc.vec.Vec.deref rows) hdrow (hbi.mp hbT) out (alloc.vec.Vec.len out) hstartv
          (by unfold nameLimit; unfold nameLimit at hroomN; omega)) ?_
        rintro out' ⟨new, hnew, hare, hlen⟩
        refine ⟨new, hnew, hare.congr (fun c => ?_), hlen⟩
        exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
      · simp only [hbT]
        refine Spec'.of_ok ⟨[], by simp, (TyAre.nil _ _).congr (fun c => ?_), by simp⟩
        exact ⟨fun h => h.elim, fun h => by simpa using h.1⟩
    · rintro out1 ⟨new1, hv1, hare1, hl1⟩
      have hroom1 : out1.val.length < Usize.max := by
        rw [hv1]; simp only [List.length_append]; unfold nameLimit at hroomN; omega
      obtain ⟨bP, hbP, hbPi⟩ := PremSpec_ok (size_not_positive_spec d hget hdr
        (alloc.vec.Vec.deref rows) hdrow)
      rw [hbP]
      simp only [bind_ok]
      obtain ⟨o2, ho2, hv2, hl2⟩ := cond_push out1 hroom1 (plan.reports.Spot.Size d m u)
        plan.reports.Reason.SizeNotPositive bP
      rw [ho2]
      simp only [bind_ok]
      have hroom2 : o2.val.length < Usize.max := by
        rw [hv2, hv1]; simp only [List.length_append]; unfold nameLimit at hroomN
        split <;> simp <;> omega
      obtain ⟨bG, hbG, hbGi⟩ := PremSpec_ok (size_reads_given_spec hin d dl hd hD hdr
        (alloc.vec.Vec.deref rows) hdrow)
      rw [hbG]
      simp only [bind_ok]
      obtain ⟨o3, ho3, hv3, hl3⟩ := cond_push o2 hroom2 (plan.reports.Spot.Size d m u)
        plan.reports.Reason.SizeReadsGiven bG
      rw [ho3]
      simp only [bind_ok]
      have hroom3 : o3.val.length < Usize.max := by
        rw [hv3, hv2, hv1]; simp only [List.length_append]; unfold nameLimit at hroomN
        split <;> split <;> simp <;> omega
      obtain ⟨bF, hbF, hbFi⟩ := PremSpec_ok (size_not_factor_form_spec hin d m ml hm hget hdr
        (alloc.vec.Vec.deref rows) hdrow)
      rw [hbF]
      simp only [bind_ok]
      obtain ⟨o4, ho4, hv4, hl4⟩ := cond_push o3 hroom3 (plan.reports.Spot.Size d m u)
        plan.reports.Reason.SizeNotFactorForm bF
      rw [ho4]
      have hTP := tyAre_cond (plan.reports.Spot.Size d m u) (TyF P A L (.size dl ml ul))
        plan.reports.Reason.SizeNotPositive .sizeNotPositive trivial
        (size_tyF_not (fun ns h => by cases h) (fun h => by cases h)) bP _ hbPi
      have hTG := tyAre_cond (plan.reports.Spot.Size d m u) (TyF P A L (.size dl ml ul))
        plan.reports.Reason.SizeReadsGiven .sizeReadsGiven trivial
        (size_tyF_not (fun ns h => by cases h) (fun h => by cases h)) bG _ hbGi
      have hTF := tyAre_cond (plan.reports.Spot.Size d m u) (TyF P A L (.size dl ml ul))
        plan.reports.Reason.SizeNotFactorForm .sizeNotFactorForm trivial
        (size_tyF_not (fun ns h => by cases h) (fun h => by cases h)) bF _ hbFi
      refine Spec'.of_ok ⟨new1 ++ (if bP = true then [tyRep (plan.reports.Spot.Size d m u)
          plan.reports.Reason.SizeNotPositive false] else []) ++
        (if bG = true then [tyRep (plan.reports.Spot.Size d m u)
          plan.reports.Reason.SizeReadsGiven false] else []) ++
        (if bF = true then [tyRep (plan.reports.Spot.Size d m u)
          plan.reports.Reason.SizeNotFactorForm false] else []), ?_, ?_, ?_⟩
      · rw [hv4, hv3, hv2, hv1]; simp only [List.append_assoc]
      · have hd1 : ∀ c, (b = true ∧ ((c = Reason.sizeTypeMismatch ∧ ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ r ∈ t.rows, r.name = ul ∧ (Typed.Has P ⟨dl, []⟩ r.size ∧
              ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml))) ∨
            (∃ ns, c = Reason.sizeNoType ns ∧ ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables,
              t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
                Typed.NoTypeAt P ⟨dl, []⟩ r.size ns))) → c = Reason.sizeTypeMismatch ∨
            ∃ ns, c = Reason.sizeNoType ns := by
          rintro c ⟨-, ⟨h, -⟩ | ⟨ns, h, -⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨ns, h⟩
        refine (((hare1.append hTP (by
            intro c h1 h2
            obtain ⟨h2, -⟩ := h2
            rcases hd1 c h1 with h | ⟨ns, h⟩ <;> rw [h2] at h <;> cases h)).append hTG (by
            intro c h1 h2
            obtain ⟨h2, -⟩ := h2
            rcases h1 with h1 | ⟨h1, -⟩
            · rcases hd1 c h1 with h | ⟨ns, h⟩ <;> rw [h2] at h <;> cases h
            · rw [h2] at h1; cases h1)).append hTF (by
            intro c h1 h2
            obtain ⟨h2, -⟩ := h2
            rcases h1 with (h1 | ⟨h1, -⟩) | ⟨h1, -⟩
            · rcases hd1 c h1 with h | ⟨ns, h⟩ <;> rw [h2] at h <;> cases h
            · rw [h2] at h1; cases h1
            · rw [h2] at h1; cases h1)).congr (fun c => ?_)
        exact size_q_iff hD b hbi c
      · have e1 : ∀ (x : Bool) (r : plan.reports.Report), (if x = true then [r] else []).length ≤ 1 := by
          intro x r; split <;> simp
        have := e1 bP (tyRep (plan.reports.Spot.Size d m u) plan.reports.Reason.SizeNotPositive false)
        have := e1 bG (tyRep (plan.reports.Spot.Size d m u) plan.reports.Reason.SizeReadsGiven false)
        have := e1 bF (tyRep (plan.reports.Spot.Size d m u) plan.reports.Reason.SizeNotFactorForm false)
        simp only [List.length_append]
        unfold tyRoomNew
        omega
  · simp only [hdlt, ↓reduceIte]
    refine Spec'.of_ok ⟨[], by simp, (TyAre.nil _ _).congr (fun c => ?_), by simp⟩
    constructor
    · intro h; exact h.elim
    · rintro ⟨⟨D', t, r, hD', -⟩, -, -⟩
      have h1 : ¬ d.val < dd.program.definitions.val.length := fun h => hdlt ((vec_len_lt _ d).mpr h)
      have h2 : dd.program.definitions.val.length = P.definitions.length := rep.1.1.length_eq
      have := (List.getElem?_eq_some_iff.mp hD').1
      have h3 := hd.1
      omega

end Lemma.Link
