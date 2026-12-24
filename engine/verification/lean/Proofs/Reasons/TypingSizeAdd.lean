module
public import Proofs.Reasons.TypingTransfer
public import Proofs.Reasons.TypingMemberSpot
public import Proofs.Steps.SimpleSame
public import Proofs.Reasons.ScopeCount

/-! `add_path` of `engine/src/core/plan/typing_reasons.rs`: a report `SizeNoType` of a path, once, with the
or of the flags. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The report is a `SizeNoType` of the path `pv`. -/
def HasPath (pv : List Usize) (r : plan.reports.Report) : Prop :=
  ∃ p : alloc.vec.Vec Usize, r.reason = plan.reports.Reason.SizeNoType p ∧ p.val = pv

/-- The report with the flag or'ed in where it is a `SizeNoType` of the path. -/
def bumpR (pv : List Usize) (sec : Bool) (r : plan.reports.Report) : plan.reports.Report :=
  match r.reason with
  | plan.reports.Reason.SizeNoType p =>
    if p.val = pv then { r with secondary := r.secondary || sec } else r
  | _ => r


/-- The test of `add_path_loop` for a report: the reason is a `SizeNoType` of the path. -/
theorem same_core (rs : plan.reports.Reason) (path : alloc.vec.Vec Usize) :
    Spec' (match rs with
      | plan.reports.Reason.Cycle => ok false
      | plan.reports.Reason.DuplicateName => ok false
      | plan.reports.Reason.AnnotationShape _ => ok false
      | plan.reports.Reason.UnresolvedName _ => ok false
      | plan.reports.Reason.UnknownDefinition _ => ok false
      | plan.reports.Reason.DuplicateArgument _ => ok false
      | plan.reports.Reason.ArgumentNotGiven _ => ok false
      | plan.reports.Reason.ApplicationOpen _ => ok false
      | plan.reports.Reason.Rank _ => ok false
      | plan.reports.Reason.UnitRank => ok false
      | plan.reports.Reason.RootOutOfRange => ok false
      | plan.reports.Reason.DuplicateMemberLabel => ok false
      | plan.reports.Reason.DuplicateTableMeasure => ok false
      | plan.reports.Reason.TableMeasureOutOfRange _ => ok false
      | plan.reports.Reason.DuplicateUnitName _ => ok false
      | plan.reports.Reason.DuplicateKeyLabel => ok false
      | plan.reports.Reason.KeyMemberMissing => ok false
      | plan.reports.Reason.KeyNotPart => ok false
      | plan.reports.Reason.FactorOutOfRange => ok false
      | plan.reports.Reason.FactorExponentZero => ok false
      | plan.reports.Reason.MeasureCycle => ok false
      | plan.reports.Reason.DimensionEmpty => ok false
      | plan.reports.Reason.DimensionTooLarge => ok false
      | plan.reports.Reason.OwnNotLinked => ok false
      | plan.reports.Reason.DeclaredTypeNotWellFormed => ok false
      | plan.reports.Reason.RowMemberType => ok false
      | plan.reports.Reason.RowArguments => ok false
      | plan.reports.Reason.RowFallbackNotEmpty => ok false
      | plan.reports.Reason.NoType _ => ok false
      | plan.reports.Reason.DeclaredTypeMismatch => ok false
      | plan.reports.Reason.GivenNotWhole => ok false
      | plan.reports.Reason.GivenLabelMismatch => ok false
      | plan.reports.Reason.InstanceNotBound => ok false
      | plan.reports.Reason.RequestMakesInstance => ok false
      | plan.reports.Reason.AboutMissing => ok false
      | plan.reports.Reason.GivenAboutOther => ok false
      | plan.reports.Reason.SizeNoType p =>
        let s := alloc.vec.Vec.deref p
        let s1 := alloc.vec.Vec.deref path
        ir.syntax.same_ids s s1
      | plan.reports.Reason.SizeTypeMismatch => ok false
      | plan.reports.Reason.SizeNotPositive => ok false
      | plan.reports.Reason.SizeReadsGiven => ok false
      | plan.reports.Reason.SizeNotFactorForm => ok false
      : Result Bool) (fun b => b = true ↔ ∃ p : alloc.vec.Vec Usize,
        rs = plan.reports.Reason.SizeNoType p ∧ p.val = path.val) := by
  cases rs with
  | SizeNoType p =>
    obtain ⟨b, hb, hbi⟩ := spec_imp_exists (Tt_same_ids (alloc.vec.Vec.deref p) (alloc.vec.Vec.deref path))
    refine ⟨b, hb, ?_⟩
    show b = true ↔ _
    rw [hbi, Lemma.Proofs.deref_val, Lemma.Proofs.deref_val]
    constructor
    · intro h; exact ⟨p, rfl, h⟩
    · rintro ⟨p', h, hv⟩
      injection h with h
      rw [h]; exact hv
  | _ => refine Spec'.of_ok ?_; simp

theorem add_path_loop_spec (path : alloc.vec.Vec Usize) (sec : Bool) (pre scan : List plan.reports.Report)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val = pre ++ scan) (start : Usize)
    (hstart : start.val = pre.length) :
    Spec' (plan.typing_reasons.add_path_loop path sec out false start) (fun r =>
      (r.2 = false ∧ r.1.val = pre ++ scan ∧ ∀ x ∈ scan, ¬ HasPath path.val x) ∨
      (r.2 = true ∧ ∃ j, ∃ x, scan[j]? = some x ∧ HasPath path.val x ∧
        r.1.val = pre ++ scan.set j (bumpR path.val sec x))) := by
  unfold plan.typing_reasons.add_path_loop
  apply loop_spec' (measure := fun (q : alloc.vec.Vec plan.reports.Report × Bool × Usize) =>
      if q.2.1 = true then 0 else out.val.length + 1 - q.2.2.val)
    (inv := fun q => start.val ≤ q.2.2.val ∧ q.2.2.val ≤ out.val.length ∧ q.1.val.length = out.val.length ∧
      ((q.2.1 = false ∧ q.1.val = pre ++ scan ∧
        ∀ x ∈ scan.take (q.2.2.val - start.val), ¬ HasPath path.val x) ∨
      (q.2.1 = true ∧ ∃ j, ∃ x, scan[j]? = some x ∧ HasPath path.val x ∧
        q.1.val = pre ++ scan.set j (bumpR path.val sec x))))
    (post := fun r : alloc.vec.Vec plan.reports.Report × Bool =>
      (r.2 = false ∧ r.1.val = pre ++ scan ∧ ∀ x ∈ scan, ¬ HasPath path.val x) ∨
      (r.2 = true ∧ ∃ j, ∃ x, scan[j]? = some x ∧ HasPath path.val x ∧
        r.1.val = pre ++ scan.set j (bumpR path.val sec x)))
  · rintro ⟨o, found, k⟩ ⟨hsk, hkl, hol, hI⟩
    simp only at hsk hkl hol hI ⊢
    unfold plan.typing_reasons.add_path_loop.body
    have hlen : out.val.length = pre.length + scan.length := by rw [hout]; simp
    by_cases hf : found = true
    · simp only [hf, ↓reduceIte]
      refine Spec'.of_ok ?_
      rcases hI with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 (by simp [hf])
      · exact Or.inr ⟨rfl, h2⟩
    · have hfF : found = false := Bool.eq_false_iff.mpr hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨-, hoe, hnone⟩ : found = false ∧ o.val = pre ++ scan ∧
          ∀ x ∈ scan.take (k.val - start.val), ¬ HasPath path.val x := by
        rcases hI with h | ⟨h, -⟩
        · exact h
        · exact absurd h (by simp [hfF])
      by_cases hc : k < alloc.vec.Vec.len o
      · simp only [hc, ↓reduceIte]
        have hc' : k.val < o.val.length := (vec_len_lt o k).mp hc
        have hj : k.val - start.val < scan.length := by omega
        have hget : o.val[k.val]? = some scan[k.val - start.val] := by
          rw [hoe, List.getElem?_append_right (by omega)]
          simp [hstart]
        rw [vecIndexOk _ _ hget]
        simp only [bind_ok]
        refine Spec'.bind (same_core scan[k.val - start.val].reason path) ?_
        intro same hsame
        by_cases hs : same = true
        · obtain ⟨p, hp, hpv⟩ := hsame.mp hs
          simp only [hs, ↓reduceIte]
          have hgeto : o.val[k.val]? = some o.val[k.val] := List.getElem?_eq_getElem hc'
          have hox : o.val[k.val] = scan[k.val - start.val] := by
            have := hget; rw [hgeto] at this; exact Option.some.inj this
          refine Spec'.bind (Q := fun r : alloc.vec.Vec plan.reports.Report × Bool =>
              r.2 = true ∧ r.1.val = pre ++ scan.set (k.val - start.val)
                (bumpR path.val sec scan[k.val - start.val])) ?_ ?_
          · simp only [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut k hgeto, bind_ok]
            have hsec : (if scan[k.val - start.val].secondary = true then ok true else ok sec :
                Result Bool) = ok (scan[k.val - start.val].secondary || sec) := by
              cases scan[k.val - start.val].secondary <;> simp
            rw [hsec]
            simp only [bind_ok, hox]
            refine Spec'.of_ok (a := (o.set k { scan[k.val - start.val] with
              secondary := scan[k.val - start.val].secondary || sec }, true))
              (Q := fun r : alloc.vec.Vec plan.reports.Report × Bool =>
                r.2 = true ∧ r.1.val = pre ++ scan.set (k.val - start.val)
                  (bumpR path.val sec scan[k.val - start.val])) ⟨rfl, ?_⟩
            show (o.set k _).val = _
            rw [alloc.vec.Vec.set_val_eq, hoe]
            have hx : bumpR path.val sec scan[k.val - start.val] =
                { scan[k.val - start.val] with secondary := scan[k.val - start.val].secondary || sec } := by
              unfold bumpR
              rw [hp]
              simp only [hpv, ite_true, hp]
            rw [hx]
            rw [List.set_append_right _ _ (by omega), ← hstart]
          · rintro ⟨out1, found1⟩ ⟨h1, h2⟩
            simp only at h1 h2
            obtain ⟨k1, hk1, hk1v⟩ := usize_succ k o.val.length hc' (by
              have := o.property; omega)
            rw [hk1]
            simp only [bind_ok]
            refine Spec'.of_ok ⟨⟨by show start.val ≤ k1.val; omega, by show k1.val ≤ out.val.length; omega, ?_, Or.inr ⟨h1, k.val - start.val, scan[k.val - start.val],
              List.getElem?_eq_getElem hj, ⟨p, hp, hpv⟩, h2⟩⟩, ?_⟩
            · rw [h2, hout]; simp
            · simp only [↓reduceIte, h1]
              omega
        · have hsF : same = false := Bool.eq_false_iff.mpr hs
          simp only [hsF, Bool.false_eq_true, ↓reduceIte, bind_ok]
          obtain ⟨k1, hk1, hk1v⟩ := usize_succ k o.val.length hc' (by
            have := o.property; omega)
          rw [hk1]
          simp only [bind_ok]
          refine Spec'.of_ok ⟨⟨by show start.val ≤ k1.val; omega, by show k1.val ≤ out.val.length; omega, hol, Or.inl ⟨rfl, hoe, ?_⟩⟩, ?_⟩
          · have h1 : k1.val - start.val = (k.val - start.val) + 1 := by omega
            rw [h1, List.take_add_one, List.getElem?_eq_getElem hj]
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hnone x hx
            · simp only [Option.toList_some, List.mem_singleton] at hx
              subst hx
              intro hh
              exact hs (hsame.mpr hh)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            omega
      · simp only [hc, ↓reduceIte]
        have hc' : ¬ k.val < o.val.length := fun h => hc ((vec_len_lt o k).mpr h)
        refine Spec'.of_ok (Or.inl ⟨rfl, hoe, ?_⟩)
        have : scan.take (k.val - start.val) = scan := by
          apply List.take_of_length_le; omega
        rw [this] at hnone
        exact hnone
  · have hl : out.val.length = pre.length + scan.length := by rw [hout]; simp
    refine ⟨by simp, by simp; omega, rfl, Or.inl ⟨rfl, hout, by simp [hstart]⟩⟩

/-- The reports `SizeNoType` that stand for the paths `Ls`, with their flags. -/
def SNRep (sp : plan.reports.Spot) (new : List plan.reports.Report) (Ls : List (List Nat × Bool)) :
    Prop :=
  List.Forall₂ (fun (r : plan.reports.Report) (q : List Nat × Bool) =>
    r.spot = sp ∧ r.rejection = plan.reports.Rejection.Typing ∧
      (∃ v, r.reason = plan.reports.Reason.SizeNoType v ∧ IndexPathRep v q.1) ∧
      (r.secondary = true ↔ q.2 = true)) new Ls

/-- The paths `Ls` are those that `S` holds of, and a path has the flag where `F` holds. -/
def SemOk (S F : List Nat → Prop) (Ls : List (List Nat × Bool)) : Prop :=
  (∀ x, (∃ q ∈ Ls, q.1 = x) ↔ S x) ∧ (∀ q ∈ Ls, q.2 = true ↔ F q.1) ∧ (∀ x, F x → S x)

theorem path_vals {p : alloc.vec.Vec Usize} {a : List Nat} (h : IndexPathRep p a) :
    p.val.map (·.val) = a := by
  unfold IndexPathRep at h
  generalize p.val = l at h
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.1, ih]

theorem path_inj {p p' : alloc.vec.Vec Usize} {a b : List Nat} (h : IndexPathRep p a)
    (h' : IndexPathRep p' b) : p.val = p'.val ↔ a = b := by
  rw [← path_vals h, ← path_vals h']
  constructor
  · intro e; rw [e]
  · intro e
    exact (List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy)) e

theorem forall₂_set {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (j : Nat) (a : α) (b : β) (hab : R a b) :
    List.Forall₂ R (l.set j a) (m.set j b) := by
  induction h generalizing j with
  | nil => simp
  | cons hr _ ih =>
    cases j with
    | zero => exact List.Forall₂.cons hab ‹_›
    | succ j => exact List.Forall₂.cons hr (ih j)

theorem hasPath_iff {sp : plan.reports.Spot} {rest : List plan.reports.Report}
    {Ls : List (List Nat × Bool)} (h : SNRep sp rest Ls) {path : alloc.vec.Vec Usize} {ns : List Nat}
    (hpath : IndexPathRep path ns) {j : Nat} {r : plan.reports.Report} {q : List Nat × Bool}
    (hr : rest[j]? = some r) (hq : Ls[j]? = some q) : HasPath path.val r ↔ q.1 = ns := by
  obtain ⟨q', hq', -, -, ⟨v, hv, hvr⟩, -⟩ := Lemma.Ir.forall₂_getElem? h hr
  rw [hq] at hq'
  cases hq'
  constructor
  · rintro ⟨p, hp, hpv⟩
    rw [hv] at hp
    injection hp with hp
    subst hp
    exact (path_inj hvr hpath).mp hpv
  · intro e
    exact ⟨v, hv, (path_inj hvr hpath).mpr e⟩

/-- Paths in an order that no path is before itself in are distinct. -/
theorem ordered_nodup {α : Type} {O : α → α → Prop} (irrefl : ∀ a, ¬ O a a) {l : List α}
    (h : l.Pairwise O) : l.Nodup := by
  refine List.Pairwise.imp ?_ h
  rintro a b before rfl
  exact irrefl a before

theorem add_path_spec {O : List Nat → List Nat → Prop} (irrefl : ∀ a, ¬ O a a) (sp : plan.reports.Spot) (pre skip rest : List plan.reports.Report)
    (Ls : List (List Nat × Bool)) (hrest : SNRep sp rest Ls) (hnd : (Ls.map Prod.fst).Pairwise O)
    (hskip : ∀ r ∈ skip, ∀ p, r.reason ≠ plan.reports.Reason.SizeNoType p)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val = pre ++ (skip ++ rest))
    (start : Usize) (hstart : start.val = pre.length) (path : alloc.vec.Vec Usize) (ns : List Nat)
    (hpath : IndexPathRep path ns) (sec : Bool) (S F : List Nat → Prop) (hsem : SemOk S F Ls)
    (hroom : out.val.length < Usize.max) (hord : ¬ S ns → ∀ x, S x → O x ns) :
    Spec' (SC.delivered (plan.typing_reasons.add_path SC.directReports ((),out) start sp path sec)) (fun out' =>
      ∃ rest' Ls', out'.val = pre ++ (skip ++ rest') ∧ SNRep sp rest' Ls' ∧
        (Ls'.map Prod.fst).Pairwise O ∧
        SemOk (fun x => S x ∨ x = ns) (fun x => F x ∨ (x = ns ∧ sec = true)) Ls' ∧
        out'.val.length ≤ out.val.length + 1) := by
  unfold plan.typing_reasons.add_path
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    SC.delivered_bind,SC.delivered_if,SC.delivered_value,Std.bind_pure]
  refine Spec'.bind (add_path_loop_spec path sec pre (skip ++ rest) out hout start hstart) ?_
  rintro ⟨out1, found⟩ (⟨hf, hout1, hno⟩ | ⟨hf, j, x, hjx, hx, hout1⟩)
  · simp only at hout1
    have hf' : found = false := hf
    subst hf'
    show Spec' (if false = true then ok out1 else (do
      let r ← plan.typing_reasons.report sp (plan.reports.Reason.SizeNoType path) sec
      alloc.vec.Vec.push out1 r)) _
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnotin : ∀ q ∈ Ls, q.1 ≠ ns := by
      intro q hq hqn
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
      obtain ⟨r, hr, -⟩ := forall₂_getElem?' hrest hj
      exact hno r (List.mem_append_right _ (List.mem_of_getElem? hr))
        ((hasPath_iff hrest hpath hr hj).mpr hqn)
    have hroom1 : out1.val.length < Usize.max := by rw [hout1, ← hout]; exact hroom
    simp only [plan.typing_reasons.report, bind_ok]
    refine Spec'.mono (Spec'.push out1 (⟨sp, plan.reports.Rejection.Typing,
      plan.reports.Reason.SizeNoType path, sec⟩ : plan.reports.Report) hroom1) ?_
    intro out' hv
    refine ⟨rest ++ [⟨sp, plan.reports.Rejection.Typing, plan.reports.Reason.SizeNoType path, sec⟩],
      Ls ++ [(ns, sec)], ?_, List.rel_append hrest (List.Forall₂.cons ⟨rfl, rfl, ⟨path, rfl, hpath⟩,
        Iff.rfl⟩ List.Forall₂.nil), ?_, ?_, ?_⟩
    · rw [hv, hout1]; simp
    · simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.pairwise_append.mpr ⟨hnd, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      obtain rfl := List.mem_singleton.mp hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      refine hord (fun present => ?_) _ ((hsem.1 _).mp ⟨q, hq, rfl⟩)
      obtain ⟨q', hq', same⟩ := (hsem.1 _).mpr present
      exact hnotin q' hq' same
    · obtain ⟨h1, h2, h3⟩ := hsem
      refine ⟨fun y => ?_, fun q hq => ?_, fun y hy => ?_⟩
      · constructor
        · rintro ⟨q, hq, rfl⟩
          rcases List.mem_append.mp hq with hq | hq
          · exact Or.inl ((h1 q.1).mp ⟨q, hq, rfl⟩)
          · simp only [List.mem_singleton] at hq; subst hq; exact Or.inr rfl
        · rintro (hy | rfl)
          · obtain ⟨q, hq, hqy⟩ := (h1 y).mpr hy
            exact ⟨q, List.mem_append_left _ hq, hqy⟩
          · exact ⟨(y, sec), List.mem_append_right _ (by simp), rfl⟩
      · rcases List.mem_append.mp hq with hq | hq
        · have hne := hnotin q hq
          rw [h2 q hq]
          constructor
          · exact Or.inl
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h hne
        · simp only [List.mem_singleton] at hq; subst hq
          have hnF : ¬ F ns := fun hF => by
            obtain ⟨q', hq', hq'1⟩ := (h1 ns).mpr (h3 _ hF)
            exact hnotin q' hq' hq'1
          simp only [true_and]
          constructor
          · intro h; exact Or.inr h
          · rintro (h | h)
            · exact absurd h hnF
            · exact h
      · rcases hy with hy | ⟨rfl, -⟩
        · exact Or.inl (h3 y hy)
        · exact Or.inr rfl
    · rw [hv, hout1, ← hout]; simp
  · have hf' : found = true := hf
    subst hf'
    simp only at hout1
    show Spec' (if true = true then ok out1 else (do
      let r ← plan.typing_reasons.report sp (plan.reports.Reason.SizeNoType path) sec
      alloc.vec.Vec.push out1 r)) _
    simp only [↓reduceIte]
    have hjs : skip.length ≤ j := by
      by_contra hlt
      push Not at hlt
      rw [List.getElem?_append_left hlt] at hjx
      obtain ⟨p, hp, -⟩ := hx
      exact hskip x (List.mem_of_getElem? hjx) p hp
    have hjr : rest[j - skip.length]? = some x := by
      rw [List.getElem?_append_right hjs] at hjx
      exact hjx
    obtain ⟨q0, hq0, hrel⟩ := Lemma.Ir.forall₂_getElem? hrest hjr
    have hq0ns : q0.1 = ns := (hasPath_iff hrest hpath hjr hq0).mp hx
    obtain ⟨hxs, hxk, ⟨v, hv, hvr⟩, hxsec⟩ := hrel
    obtain ⟨p, hp, hpv⟩ := hx
    have hbump : bumpR path.val sec x = { x with secondary := x.secondary || sec } := by
      unfold bumpR
      rw [hp]
      simp only [hpv, ite_true]
    have hlen0 : j - skip.length < rest.length := (List.getElem?_eq_some_iff.mp hjr).1
    have hlenL : j - skip.length < Ls.length := by
      rw [← hrest.length_eq]; exact hlen0
    have hq0g : Ls[j - skip.length] = q0 := by
      have := List.getElem?_eq_getElem hlenL
      rw [hq0] at this; exact (Option.some.inj this).symm
    have hm : (Ls.set (j - skip.length) (q0.1, q0.2 || sec)).map Prod.fst = Ls.map Prod.fst := by
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_map, List.getElem?_set]
      by_cases hi : j - skip.length = i
      · subst hi
        simp [hlenL, hq0g]
      · simp [hi]
    refine Spec'.of_ok ⟨rest.set (j - skip.length) (bumpR path.val sec x),
      Ls.set (j - skip.length) (q0.1, q0.2 || sec), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hout1, List.set_append_right _ _ hjs]
    · refine forall₂_set hrest _ _ _ ?_
      rw [hbump]
      refine ⟨hxs, hxk, ⟨v, hv, hvr⟩, ?_⟩
      simp only [Bool.or_eq_true]
      rw [hxsec]
    · rw [hm]; exact hnd
    · obtain ⟨h1, h2, h3⟩ := hsem
      have hnsS : S ns := (h1 ns).mp ⟨q0, List.mem_of_getElem? hq0, hq0ns⟩
      refine ⟨fun y => ?_, fun q hq => ?_, fun y hy => ?_⟩
      · have : (∃ q ∈ Ls.set (j - skip.length) (q0.1, q0.2 || sec), q.1 = y) ↔
            y ∈ Ls.map Prod.fst := by
          rw [← hm]
          constructor
          · rintro ⟨q, hq, rfl⟩; exact List.mem_map_of_mem hq
          · intro h
            obtain ⟨q, hq, e⟩ := List.mem_map.mp h
            exact ⟨q, hq, e⟩
        rw [this]
        constructor
        · intro hy
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
          exact Or.inl ((h1 q.1).mp ⟨q, hq, rfl⟩)
        · rintro (hy | rfl)
          · obtain ⟨q, hq, hqy⟩ := (h1 y).mpr hy
            exact List.mem_map.mpr ⟨q, hq, hqy⟩
          · exact List.mem_map.mpr ⟨q0, List.mem_of_getElem? hq0, hq0ns⟩
      · obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq
        simp only [List.getElem_set] at hqi
        by_cases hij : j - skip.length = i
        · simp only [hij, ↓reduceIte] at hqi
          subst hqi
          simp only [Bool.or_eq_true, h2 q0 (List.mem_of_getElem? hq0), hq0ns, true_and]
        · simp only [hij, ↓reduceIte] at hqi
          have hLi : i < Ls.length := by simpa using hi
          have hne : (Ls[i]).1 ≠ ns := by
            intro hh
            have heq : (Ls.map Prod.fst)[i]'(by simpa using hLi) =
                (Ls.map Prod.fst)[j - skip.length]'(by simpa using hlenL) := by
              simp [hh, ← hq0ns, hq0g]
            exact hij ((List.Nodup.getElem_inj_iff (ordered_nodup irrefl hnd)).mp heq).symm
          subst hqi
          rw [h2 _ (List.getElem_mem hLi)]
          constructor
          · exact Or.inl
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h hne
      · rcases hy with hy | ⟨rfl, -⟩
        · exact Or.inl (h3 y hy)
        · exact Or.inr rfl
    · rw [hout1, hout]; simp

theorem SemOk.congr {S S' F F' : List Nat → Prop} {Ls : List (List Nat × Bool)}
    (h : SemOk S F Ls) (hS : ∀ x, S x ↔ S' x) (hF : ∀ x, F x ↔ F' x) : SemOk S' F' Ls := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun x => (h1 x).trans (hS x), fun q hq => (h2 q hq).trans (hF q.1),
    fun x hx => (hS x).mp (h3 x ((hF x).mpr hx))⟩

/-- The loop of `size_no_type` over the paths of one row. -/
theorem size_inner_spec {O : List Nat → List Nat → Prop} (irrefl : ∀ a, ¬ O a a) (sp : plan.reports.Spot) (start : Usize)
    (found : alloc.vec.Vec (alloc.vec.Vec Usize × Bool)) (Lr : List (List Nat × Bool))
    (hfound : List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
      IndexPathRep p.1 q.1 ∧ p.2 = q.2) found.val Lr)
    (pre skip rest0 : List plan.reports.Report) (Ls : List (List Nat × Bool))
    (hrest : SNRep sp rest0 Ls) (hnd : (Ls.map Prod.fst).Pairwise O)
    (hskip : ∀ r ∈ skip, ∀ p, r.reason ≠ plan.reports.Reason.SizeNoType p)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val = pre ++ (skip ++ rest0))
    (hstart : start.val = pre.length) (S F : List Nat → Prop) (hsem : SemOk S F Ls)
    (hroom : out.val.length + Lr.length < Usize.max)
    (sorted : (Lr.map Prod.fst).Pairwise PathBefore)
    (hord : ∀ q ∈ Lr, ¬ S q.1 → ∀ x, (S x ∨ ∃ q' ∈ Lr, q'.1 = x ∧ PathBefore x q.1) → O x q.1) :
    Spec' (SC.delivered (plan.typing_reasons.size_failures SC.directReports sp start ((),out) found)) (fun out' =>
      ∃ rest' Ls', out'.val = pre ++ (skip ++ rest') ∧ SNRep sp rest' Ls' ∧ (Ls'.map Prod.fst).Pairwise O ∧
        SemOk (fun x => S x ∨ ∃ q ∈ Lr, q.1 = x)
          (fun x => F x ∨ ∃ q ∈ Lr, q.1 = x ∧ q.2 = true) Ls') := by
  have hlen : found.val.length = Lr.length := hfound.length_eq
  unfold plan.typing_reasons.size_failures plan.typing_reasons.size_failures_loop
  apply SC.delivered_spec.mpr
  apply loop_spec' (measure := fun (q : DiagnosticPaths × Unit × alloc.vec.Vec plan.reports.Report × Usize) =>
      found.val.length - q.2.2.2.val)
    (inv := fun q => UnreadPaths found q.1 q.2.2.2.val ∧
      q.2.2.2.val ≤ found.val.length ∧ q.2.2.1.val.length ≤ out.val.length + q.2.2.2.val ∧
      ∃ rest' Ls', q.2.2.1.val = pre ++ (skip ++ rest') ∧ SNRep sp rest' Ls' ∧
        (Ls'.map Prod.fst).Pairwise O ∧
        SemOk (fun x => S x ∨ ∃ q' ∈ Lr.take q.2.2.2.val, q'.1 = x)
          (fun x => F x ∨ ∃ q' ∈ Lr.take q.2.2.2.val, q'.1 = x ∧ q'.2 = true) Ls')
    (post := SC.Delivered (fun out' : alloc.vec.Vec plan.reports.Report => ∃ rest' Ls',
      out'.val = pre ++ (skip ++ rest') ∧ SNRep sp rest' Ls' ∧ (Ls'.map Prod.fst).Pairwise O ∧
        SemOk (fun x => S x ∨ ∃ q ∈ Lr, q.1 = x)
          (fun x => F x ∨ ∃ q ∈ Lr, q.1 = x ∧ q.2 = true) Ls'))
  · rintro ⟨remaining, ⟨⟩, o, j⟩ ⟨unread, hj, hol, rest', Ls', hoe, hrep', hnd', hsem'⟩
    simp only at unread hj hol hoe hsem' ⊢
    unfold plan.typing_reasons.size_failures_loop.body
    by_cases hc : j < alloc.vec.Vec.len remaining
    · simp only [hc, ↓reduceIte]
      have hc' : j.val < found.val.length := by
        rw [← unread.1]
        exact (vec_len_lt remaining j).mp hc
      have hget : found.val[j.val]? = some found.val[j.val] := List.getElem?_eq_getElem hc'
      obtain ⟨q, hq, hqr⟩ := Lemma.Ir.forall₂_getElem? hfound hget
      have current := (unread.2 j.val le_rfl).trans hget
      simp only [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut j current, bind_ok,
        plan.typing_reasons.take_failure, core.mem.swap, uncurry]
      let v1 := found.val[j.val].1
      have ordered : ¬ (S q.1 ∨ ∃ q' ∈ Lr.take j.val, q'.1 = q.1) →
          ∀ x, (S x ∨ ∃ q' ∈ Lr.take j.val, q'.1 = x) → O x q.1 := by
        intro fresh x earlier
        refine hord q (List.mem_of_getElem? hq) (fun h => fresh (.inl h)) x (earlier.imp id ?_)
        rintro ⟨q', mem, rfl⟩
        refine ⟨q', List.mem_of_mem_take mem, rfl, ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
        obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hq
        rw [List.length_take] at hi
        have := List.pairwise_iff_getElem.mp sorted i j.val (by simp; omega) (by simpa using hjl) (by omega)
        simpa using this
      have hol1 : o.val.length < Usize.max := by omega
      obtain ⟨out1,call,rest'', Ls'', ho1, hrep'', hnd'', hsem'', hlen1⟩ :=
        add_path_spec irrefl sp pre skip rest' Ls' hrep' hnd' hskip o hoe start hstart v1 q.1
          hqr.1 found.val[j.val].2 _ _ hsem' hol1 ordered
      rw [SC.delivered_ok.mp call]
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨j1, hj1, hj1v⟩ := usize_succ j found.val.length hc' (by have := found.property; omega)
      rw [hj1]
      simp only [bind_ok]
      refine Spec'.of_ok ⟨⟨?_, by show j1.val ≤ found.val.length; omega, ?_, rest'', Ls'', ho1, hrep'', hnd'', ?_⟩, by
        show found.val.length - j1.val < found.val.length - j.val; omega⟩
      · simp only [hj1v]
        exact unread.move _
      · show out1.val.length ≤ out.val.length + j1.val
        omega
      · show SemOk _ _ Ls''
        have htake : Lr.take j1.val = Lr.take j.val ++ [q] := by
          rw [hj1v, List.take_add_one, hq]; rfl
        refine hsem''.congr (fun x => ?_) (fun x => ?_)
        · rw [htake]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr ⟨h.choose, Or.inl h.choose_spec.1, h.choose_spec.2⟩
            · exact Or.inr ⟨q, Or.inr rfl, h.symm⟩
          · rintro (h | ⟨q', (h1 | rfl), h2⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨q', h1, h2⟩)
            · exact Or.inr h2.symm
        · rw [htake]
          simp only [List.mem_append, List.mem_singleton]
          rw [hqr.2]
          constructor
          · rintro ((h | ⟨q', h1, h2, h3⟩) | ⟨h, h'⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q', Or.inl h1, h2, h3⟩
            · exact Or.inr ⟨q, Or.inr rfl, h.symm, h'⟩
          · rintro (h | ⟨q', (h1 | rfl), h2, h3⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨q', h1, h2, h3⟩)
            · exact Or.inr ⟨h2.symm, h3⟩
    · simp only [hc, ↓reduceIte]
      have hc' : ¬ j.val < found.val.length := fun h => hc ((vec_len_lt remaining j).mpr (unread.1.symm ▸ h))
      refine Spec'.of_ok ⟨rest', Ls', hoe, hrep', hnd', ?_⟩
      have : j.val = Lr.length := by omega
      rw [this, List.take_length] at hsem'
      exact hsem'
  · refine ⟨UnreadPaths.initial found, by simp, by simp, rest0, Ls, by simpa using hout, hrest, hnd, ?_⟩
    simpa using hsem

end Lemma.Link
