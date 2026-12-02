module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsFinish
public import Proofs.Reasons.LengthsCrowded
public import Proofs.Reasons.LengthsTables
public import Proofs.Reasons.LengthsSizeSpec
public import Proofs.Plan.LengthsTotalOk
public import Proofs.Plan.ReportsSpots
public import Proofs.Plan.ReportsAnnAll
public import Proofs.Reasons.LengthsReports

/-! `lengths_reasons::lengths_reports`: the reasons of the kind lengths at a spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem lengthsSecondaryAt_failsAt (P : Program) (A : Annotations) (N d : Nat) (e : Expr) (a : Ann)
    (ns : List Nat) (h : Long.SecondaryAt P A N d e a ns) : Long.FailsAt P A N d e a ns := by
  rcases h with ⟨h1, c, n, hw, hi, -⟩ | ⟨⟨h1, c, n, hw, hi, -⟩, -⟩
  · exact ⟨h1, c, n, hw, hi⟩
  · exact ⟨h1, c, n, hw, hi⟩

/-- The reports of the kind `lengths` at a spot where no cause holds. -/
theorem lengths_hQ_empty (P : Program) (A : Annotations) (L : Limits) (x : Spot)
    (hx : ∀ c, ¬ Spot.Fails P A L .lengths x c) :
    ∀ y : Report, (y ∈ Reports P A L ∧ y.kind = .lengths ∧ y.spot = x) ↔
      (y.kind = .lengths ∧ y.spot = x ∧
        ((∃ ns, y.reason = .length ns ∧ (fun _ => False) ns ∧
            (y.secondary = true ↔ (fun _ => False) ns)) ∨
          (y.reason = .total ∧ False ∧ y.secondary = false))) := by
  intro y
  constructor
  · rintro ⟨⟨hf, -⟩, hk, hs⟩
    rw [hk, hs] at hf
    exact absurd hf (hx _)
  · rintro ⟨-, -, h⟩
    rcases h with ⟨ns, -, h, -⟩ | ⟨-, h, -⟩ <;> exact absurd h id

theorem lengths_empty (P : Program) (A : Annotations) (L : Limits) (spot : plan.reports.Spot)
    (x : Spot) (hS : SpotRep spot x) (hx : ∀ c, ¬ Spot.Fails P A L .lengths x c)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val.length ≤ 2 ^ 62)
    (hmax : 2 ^ 62 + 2 ^ 33 < Usize.max) :
    (do
      let out1 ← plan.lengths_reasons.lengths_reports_loop spot out
        (alloc.vec.Vec.new plan.lengths_reasons.Found) 0#usize
      if false = true then
        alloc.vec.Vec.push out1
          ({ spot, rejection := plan.reports.Rejection.Lengths,
             reason := plan.reports.Reason.Total, secondary := false } : plan.reports.Report)
      else ok out1 : Result (alloc.vec.Vec plan.reports.Report)) ⦃ r =>
      ∃ new : List plan.reports.Report, r.val = out.val ++ new ∧ LenConcl P A L x new ⦄ :=
  lengths_finish P A L spot x hS (fun _ => False) (fun _ => False) False
    (lengths_hQ_empty P A L x hx) (alloc.vec.Vec.new plan.lengths_reasons.Found) []
    (by simp [alloc.vec.Vec.new]) (by simp) (by simp) (by simp) false (by simp) out
    (by simp; omega)

theorem lr_member_label (D : Definition) (ll : Nat) (m : MemberDecl) (hm : D.member ll = some m) :
    m.label = ll ∧ m ∈ D.members := by
  unfold Definition.member at hm
  exact ⟨by simpa using List.find?_some hm, List.mem_of_find?_eq_some hm⟩

/-- `find_member` gives the place of the first member with the label, as the Lean has it. -/
theorem lr_find_member_idx {nodes : List ir.program.Node} {rd : ir.program.Definition}
    {D : Definition} (hdr : DefRep nodes rd D) (label : Usize) :
    plan.measures.find_member rd label ⦃ r => match r with
      | none => D.member label.val = none
      | some k => ∃ mr md, rd.members.val[k.val]? = some mr ∧ D.members[k.val]? = some md ∧
          D.member label.val = some md ∧ MemberRep nodes mr md ⦄ := by
  refine spec_mono (Meas.find_member_spec rd label) ?_
  intro r hr
  have hrel := findIdx?_rel hdr.1 (p := fun x => decide (x.label = label))
    (q := fun y => decide (y.label = label.val)) (fun a b hab => by
      have := hab.1.1
      simp only [decide_eq_decide]
      constructor
      · intro h; rw [← this, h]
      · intro h; exact UScalar.eq_of_val_eq (by rw [this]; exact h))
  rw [hrel] at hr
  have hfi : D.members.find? (fun y => decide (y.label = label.val)) =
      (D.members.findIdx? (fun y => decide (y.label = label.val))).bind (D.members[·]?) :=
    List.find?_eq_bind_findIdx?_getElem?
  cases r with
  | none =>
    simp only [Option.map_none] at hr
    unfold Definition.member
    rw [hfi, ← hr]; rfl
  | some k =>
    simp only [Option.map_some] at hr
    have hlt := (List.findIdx?_eq_some_iff_getElem.mp hr.symm).1
    have hget : D.members[k.val]? = some D.members[k.val] := List.getElem?_eq_getElem hlt
    have hmem : D.member label.val = some D.members[k.val] := by
      unfold Definition.member
      rw [hfi, ← hr]; simp
    obtain ⟨mr, hmr, hrep⟩ := PremMember_of_rep hdr hget
    exact ⟨mr, _, hmr, hget, hmem, hrep⟩

theorem crowded_bind {α : Type} (rp : ir.program.Program)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (k : Bool → Result α) (e sc : U128)
    (c : Bool) (hcnt : plan.bound.counts rp occs = ok (e, sc))
    (hcrowd : plan.lengths_reasons.is_crowded e sc = ok c) :
    (do
      let (expressions, scopes) ← plan.bound.counts rp occs
      let crowded ← plan.lengths_reasons.is_crowded expressions scopes
      k crowded : Result α) = k c := by
  rw [hcnt]
  simp only [bind_ok]
  change (do let crowded ← plan.lengths_reasons.is_crowded e sc; k crowded : Result α) = k c
  rw [hcrowd]
  simp only [bind_ok]

theorem lengths_hQ_member (P : Program) (A : Annotations) (L : Limits) (e k : Nat) (D : Definition)
    (m : MemberDecl) (hD : P.definitions[e]? = some D) (hm : D.member k = some m) :
    ∀ y : Report, (y ∈ Reports P A L ∧ y.kind = .lengths ∧ y.spot = .member e k) ↔
      (y.kind = .lengths ∧ y.spot = .member e k ∧
        ((∃ ns, y.reason = .length ns ∧
            (Long.FailsAt P A L.rows e m.expr (A.member e k) ns ∧ ¬ P.TooManyOccurrences A) ∧
            (y.secondary = true ↔ Long.SecondaryAt P A L.rows e m.expr (A.member e k) ns)) ∨
          (y.reason = .total ∧ ¬ P.TotalOk A L.rows e m ∧ y.secondary = false))) := by
  intro y
  rw [reports_member_iff P A L e k D m hD hm y]
  simp only [and_assoc]

theorem lengths_hQ_size (P : Program) (A : Annotations) (L : Limits) (e n v : Nat) (D : Definition)
    (hD : P.definitions[e]? = some D) :
    ∀ y : Report, (y ∈ Reports P A L ∧ y.kind = .lengths ∧ y.spot = .size e n v) ↔
      (y.kind = .lengths ∧ y.spot = .size e n v ∧
        ((∃ ns, y.reason = .length ns ∧
            (¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = n ∧ ∃ r ∈ t.rows, r.name = v ∧
              Long.FailsAt P A L.rows e r.size (A.size e n v) ns) ∧
            (y.secondary = true ↔ ∃ t ∈ D.tables, t.measure = n ∧ ∃ r ∈ t.rows, r.name = v ∧
              Long.SecondaryAt P A L.rows e r.size (A.size e n v) ns)) ∨
          (y.reason = .total ∧ False ∧ y.secondary = false))) := by
  intro y
  rw [reports_size_iff P A L e n v D hD y]
  constructor
  · rintro ⟨hk, hs, ns, hr, hin, ⟨t, r, ht, htm, hr', hrn, hf⟩, hsec⟩
    refine ⟨hk, hs, Or.inl ⟨ns, hr, ⟨hin, t, ht, htm, r, hr', hrn, hf⟩, ?_⟩⟩
    constructor
    · intro h
      obtain ⟨t, r, ht, htm, hr', hrn, hsc⟩ := hsec.mp h
      exact ⟨t, ht, htm, r, hr', hrn, hsc⟩
    · rintro ⟨t, ht, htm, r, hr', hrn, hsc⟩
      exact hsec.mpr ⟨t, r, ht, htm, hr', hrn, hsc⟩
  · rintro ⟨hk, hs, h | ⟨-, h, -⟩⟩
    · obtain ⟨ns, hr, ⟨hin, t, ht, htm, r, hr', hrn, hf⟩, hsec⟩ := h
      refine ⟨hk, hs, ns, hr, hin, ⟨t, r, ht, htm, hr', hrn, hf⟩, ?_⟩
      constructor
      · intro h
        obtain ⟨t, ht, htm, r, hr', hrn, hsc⟩ := hsec.mp h
        exact ⟨t, r, ht, htm, hr', hrn, hsc⟩
      · rintro ⟨t, r, ht, htm, hr', hrn, hsc⟩
        exact hsec.mpr ⟨t, ht, htm, r, hr', hrn, hsc⟩
    · exact absurd h id

theorem lengths_reports_spec (hFlag : FlagLengths) (d : PlanData) (P : Program) (A : Annotations)
    (L : Limits) (hrep : PlanRep d P A L) (hRep : P.Representable)
    (hAnnRep : Annotations.Representable P A)
    (sh : plan.Shared) (hsh : LengthsShared d.program d.annotations P A L sh)
    (s : plan.reports.Spot) (x : Spot) (hsx : SpotRep s x)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val.length ≤ 2 ^ 62) :
    plan.lengths_reasons.lengths_reports d.program d.annotations d.limits sh s out ⦃ r =>
      ∃ new : List plan.reports.Report, r.val = out.val ++ new ∧ LenConcl P A L x new ⦄ := by
  obtain ⟨hP, hWf, hAnn, hw, hAt, hLim⟩ := hrep
  have hAll : AnnRepAll d.annotations A := annRepAll_of hAnn hAt hAnnRep.2.2
  have hinp : PlanInputs d.program d.annotations P A := ⟨hP, hWf, hAnn, hw, hRep, hAnnRep⟩
  have hl : LengthsRep ⟨d.program, d.annotations, alloc.vec.Vec.deref sh.facts.applications,
      d.limits.rows⟩ d.program d.annotations P A L.rows :=
    ⟨rfl, rfl, by simpa using hsh.2.1, hLim.2⟩
  have hmax : 2 ^ 62 + 2 ^ 33 < Usize.max := by rw [pl2_usize_max_64 hRep.1]; norm_num
  unfold plan.lengths_reasons.lengths_reports
  obtain ⟨crowded, e0, sc0, hcnt, hcrowd, hcr⟩ := crowded_spec d.program d.annotations P A hP sh hsh.1
  rw [crowded_bind _ _ _ e0 sc0 crowded hcnt hcrowd]
  rcases s with _ | m | dd | ⟨dd, ll⟩ | ⟨dd, mm, uu⟩
  · cases x with
    | program =>
      simp only [bind_ok]
      exact lengths_empty P A L _ .program hsx (by intro c h; simp [Spot.Fails] at h) out hout hmax
    | _ => exact absurd hsx (by simp [SpotRep])
  · cases x with
    | measure m' =>
      simp only [bind_ok]
      exact lengths_empty P A L _ _ hsx (by intro c h; simp [Spot.Fails] at h) out hout hmax
    | _ => exact absurd hsx (by simp [SpotRep])
  · cases x with
    | definition d' =>
      simp only [bind_ok]
      exact lengths_empty P A L _ _ hsx (by intro c h; simp [Spot.Fails] at h) out hout hmax
    | _ => exact absurd hsx (by simp [SpotRep])
  · cases x with
    | member e k =>
      obtain ⟨hde, hlk⟩ := hsx
      simp only
      have hpl : d.program.definitions.val.length = P.definitions.length := hP.1.length_eq
      by_cases hlt : dd < alloc.vec.Vec.len d.program.definitions
      · have hlt' : dd.val < d.program.definitions.val.length := (vec_len_lt _ dd).mp hlt
        have he : e < P.definitions.length := by have := hde.1; omega
        obtain ⟨D, hD⟩ : ∃ D, P.definitions[e]? = some D := ⟨P.definitions[e], by simp [he]⟩
        obtain ⟨rd, hrd, hdef⟩ := PremDef_of_rep hP hde hD
        simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index]
        rw [vec_idx dd hrd]
        simp only [bind_ok]
        step with lr_find_member_idx hdef ll as ⟨o, ho⟩
        cases o with
        | none =>
          simp only [bind_ok]
          refine lengths_empty P A L (plan.reports.Spot.Member dd ll) (.member e k) ⟨hde, hlk⟩ ?_ out hout hmax
          rintro c ⟨D', m', hD', hm', -⟩
          rw [hD] at hD'; cases hD'
          have : D.member ll.val = none := ho
          rw [← hlk.1, this] at hm'
          cases hm'
        | some mi =>
          obtain ⟨mr, md, hmr, hmd, hmem, hrep⟩ := ho
          have hkl : k = ll.val := hlk.1.symm
          have hmem' : D.member k = some md := by rw [hkl]; exact hmem
          obtain ⟨hmlab, hmmem⟩ := lr_member_label D k md hmem'
          have hDmem : D ∈ P.definitions := List.mem_of_getElem? hD
          have hQ := lengths_hQ_member P A L e k D md hD hmem'
          have hlabel : NatRep ll md.label := ⟨by rw [hmlab, hkl], by rw [hmlab]; exact hlk.2⟩
          have hHas : P.HasExpr md.expr :=
            ⟨D, hDmem, Or.inl ⟨md, hmmem, Relation.ReflTransGen.refl⟩⟩
          obtain ⟨fr, hfr, hfrv⟩ := forall₂_getElem?' hsh.2.2 (i := e) (b := e) (by simp [he])
          have hfr' : sh.frames.val[dd.val]? = some fr := by rw [hde.1]; exact hfr
          have hS0 : Spot.member e k = Spot.member e k := rfl
          have hbadd : ∀ ns, (Long.SecondaryAt P A L.rows e md.expr (A.member e k) ns) →
              Long.FailsAt P A L.rows e md.expr (A.member e k) ns :=
            fun ns h => lengthsSecondaryAt_failsAt P A L.rows e md.expr (A.member e k) ns h
          have hsmall : ∀ n : Nat, n ≤ 4294967295 → out.val.length + n + 1 < Usize.max := by
            intro n hn; omega
          by_cases hc : crowded = true
          · have hTMO : P.TooManyOccurrences A := hcr.mp hc
            simp only [hc, ↓reduceIte, bind_ok]
            obtain ⟨b, hbeq, hb⟩ := Decide.totalOk_proof d.program d.annotations P A
              ⟨d.program, d.annotations, sh.facts.applications.deref, d.limits.rows⟩ L.rows dd mi e D md
              hinp hl hde hD hmd
            rw [hbeq]
            simp only [bind_ok]
            exact lengths_finish P A L (plan.reports.Spot.Member dd ll) (.member e k) ⟨hde, hlk⟩
              (fun ns => Long.FailsAt P A L.rows e md.expr (A.member e k) ns ∧ ¬ P.TooManyOccurrences A)
              (fun ns => Long.SecondaryAt P A L.rows e md.expr (A.member e k) ns)
              (¬ P.TotalOk A L.rows e md) hQ (alloc.vec.Vec.new plan.lengths_reasons.Found) []
              (by simp [alloc.vec.Vec.new]) (by simp)
              (by intro ns; simp [hTMO]) (by intro ns; simp [hTMO])
              (decide ¬b = true) (by simp [hb]) out (by simp; omega)
          · have hTMO : ¬ P.TooManyOccurrences A := fun h => hc (hcr.mpr h)
            have hc' : crowded = false := by simpa using hc
            simp only [hc', Bool.false_eq_true, ↓reduceIte]
            rw [vec_idx dd hfr']
            simp only [bind_ok]
            rw [vec_idx mi hmr]
            simp only [bind_ok]
            step with PremMemberAnn_rep hAnn dd ll e D md hde hD hmmem hlabel as ⟨ar, har⟩
            rw [hmlab] at har
            have hS : annSize (A.member e k) ≤ 4294967295 := annSize_ref_le hw har
            step with root_failures_spec hFlag ⟨d.program, d.annotations, sh.facts.applications.deref,
              d.limits.rows⟩ d.program d.annotations P A L.rows hinp hw hP hAll hWf hRep hl dd e hde fr
              (by rw [hfrv]) mr.expr md.expr hrep.2.2.2 ar (A.member e k) har hS hHas
              (alloc.vec.Vec.new plan.lengths_reasons.Found) [] (by simp [alloc.vec.Vec.new])
              (by simp) (by simp; omega) as ⟨found1, Fs, hFs, hnd, hlen, hF1, hT1⟩
            obtain ⟨b, hbeq, hb⟩ := Decide.totalOk_proof d.program d.annotations P A
              ⟨d.program, d.annotations, sh.facts.applications.deref, d.limits.rows⟩ L.rows dd mi e D md
              hinp hl hde hD hmd
            rw [hbeq]
            simp only [bind_ok]
            exact lengths_finish P A L (plan.reports.Spot.Member dd ll) (.member e k) ⟨hde, hlk⟩
              (fun ns => Long.FailsAt P A L.rows e md.expr (A.member e k) ns ∧ ¬ P.TooManyOccurrences A)
              (fun ns => Long.SecondaryAt P A L.rows e md.expr (A.member e k) ns)
              (¬ P.TotalOk A L.rows e md) hQ found1 Fs hFs hnd
              (by intro ns; rw [hF1 ns]; simp [hTMO])
              (by
                intro ns; rw [hT1 ns]
                constructor
                · rintro (h | h)
                  · simp at h
                  · exact ⟨⟨hbadd ns h, hTMO⟩, h⟩
                · rintro ⟨-, h⟩; exact Or.inr h)
              (decide ¬b = true) (by simp [hb]) out (by simp at hlen; omega)
      · have hnone : P.definitions[e]? = none := by
          apply List.getElem?_eq_none
          have : ¬ dd.val < d.program.definitions.val.length := fun h => hlt ((vec_len_lt _ dd).mpr h)
          have := hde.1
          omega
        simp only [hlt, ↓reduceIte, bind_ok]
        refine lengths_empty P A L (plan.reports.Spot.Member dd ll) (.member e k) ⟨hde, hlk⟩ ?_
          out hout hmax
        rintro c ⟨D', m', hD', -⟩
        rw [hnone] at hD'; cases hD'
    | _ => exact absurd hsx (by simp [SpotRep])
  · cases x with
    | size e n v =>
      obtain ⟨hde, hmn, huv⟩ := hsx
      simp only
      have hpl : d.program.definitions.val.length = P.definitions.length := hP.1.length_eq
      by_cases hlt : dd < alloc.vec.Vec.len d.program.definitions
      · have hlt' : dd.val < d.program.definitions.val.length := (vec_len_lt _ dd).mp hlt
        have he : e < P.definitions.length := by have := hde.1; omega
        obtain ⟨D, hD⟩ : ∃ D, P.definitions[e]? = some D := ⟨P.definitions[e], by simp [he]⟩
        have hQ := lengths_hQ_size P A L e n v D hD
        obtain ⟨fr, hfr, hfrv⟩ := forall₂_getElem?' hsh.2.2 (i := e) (b := e) (by simp [he])
        have hfr' : sh.frames.val[dd.val]? = some fr := by rw [hde.1]; exact hfr
        by_cases hc : crowded = true
        · have hTMO : P.TooManyOccurrences A := hcr.mp hc
          simp only [hc, ↓reduceIte, hlt, bind_ok]
          exact lengths_finish P A L (plan.reports.Spot.Size dd mm uu) (.size e n v) ⟨hde, hmn, huv⟩
            (fun ns => ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = n ∧ ∃ r ∈ t.rows,
              r.name = v ∧ Long.FailsAt P A L.rows e r.size (A.size e n v) ns)
            (fun ns => ∃ t ∈ D.tables, t.measure = n ∧ ∃ r ∈ t.rows, r.name = v ∧
              Long.SecondaryAt P A L.rows e r.size (A.size e n v) ns)
            False hQ (alloc.vec.Vec.new plan.lengths_reasons.Found) []
            (by simp [alloc.vec.Vec.new]) (by simp)
            (by intro ns; simp [hTMO]) (by intro ns; simp [hTMO])
            false (by simp) out (by simp; omega)
        · have hTMO : ¬ P.TooManyOccurrences A := fun h => hc (hcr.mpr h)
          have hc' : crowded = false := by simpa using hc
          simp only [hc', Bool.false_eq_true, ↓reduceIte, hlt, alloc.vec.Vec.index_slice_index]
          rw [vec_idx dd hfr']
          simp only [bind_ok]
          step with size_failures_spec hFlag sh.facts.applications.deref d.limits.rows d.program
            d.annotations P A L.rows hinp hw hP hAnn hAll hWf hRep hl dd e hde fr (by rw [hfrv]) mm n hmn
            uu v huv D hD as ⟨found1, Fs, hFs, hnd, hlen, hF1, hT1⟩
          exact lengths_finish P A L (plan.reports.Spot.Size dd mm uu) (.size e n v) ⟨hde, hmn, huv⟩
            (fun ns => ¬ P.TooManyOccurrences A ∧ ∃ t ∈ D.tables, t.measure = n ∧ ∃ r ∈ t.rows,
              r.name = v ∧ Long.FailsAt P A L.rows e r.size (A.size e n v) ns)
            (fun ns => ∃ t ∈ D.tables, t.measure = n ∧ ∃ r ∈ t.rows, r.name = v ∧
              Long.SecondaryAt P A L.rows e r.size (A.size e n v) ns)
            False hQ found1 Fs hFs hnd
            (by intro ns; rw [hF1 ns]; simp [hTMO])
            (by
              intro ns; rw [hT1 ns]
              constructor
              · intro h
                refine ⟨⟨hTMO, ?_⟩, h⟩
                obtain ⟨t, ht, htm, r, hr, hrn, hs⟩ := h
                exact ⟨t, ht, htm, r, hr, hrn, lengthsSecondaryAt_failsAt P A L.rows e r.size _ ns hs⟩
              · rintro ⟨-, h⟩; exact h)
            false (by simp) out (by omega)
      · have hnone : P.definitions[e]? = none := by
          apply List.getElem?_eq_none
          have : ¬ dd.val < d.program.definitions.val.length := fun h => hlt ((vec_len_lt _ dd).mpr h)
          have := hde.1
          omega
        simp only [hlt, ↓reduceIte, bind_ok]
        refine lengths_empty P A L (plan.reports.Spot.Size dd mm uu) (.size e n v) ⟨hde, hmn, huv⟩ ?_
          out hout hmax
        rintro c ⟨D', t, r, hD', -⟩
        rw [hnone] at hD'; cases hD'
    | _ => exact absurd hsx (by simp [SpotRep])

end Lemma.Link
