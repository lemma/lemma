import Proofs.Answers
import Proofs.Meaning
import Specification.Written

/-! The answers of the generated functions have the meaning of `Specification/Meaning.lean`. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

/-! ## Combinators -/

section Combinators

variable {κ : Place → Meaning.Key} {D : Meaning.Definition} {σ : Meaning.Request} {α : Analyses}
  {ρ : List Meaning.Value}

/-- The place has the outcome of the term, where the variables have these values. -/
def Means (κ : Place → Meaning.Key) (D : Meaning.Definition) (σ : Meaning.Request)
    (ρ : List Meaning.Value) (α : Analyses) (q : Place) (t : Meaning.Term) : Prop :=
  ∃ o, WrittenOut κ (α q).outcome o ∧ Meaning.Evaluates D σ ρ t o

/-- A written veto with a reason other than `missing` is one. -/
theorem written_hard {r : Why} {o : Meaning.Outcome} (h : WrittenOut κ (.veto r) o)
    (hr : Provenance.IsHard r) : ∃ r', o = .veto r' ∧ r'.Hard := by
  cases h with
  | missing => exact absurd hr id
  | computation _ => exact ⟨_, rfl, trivial⟩
  | invalidData => exact ⟨_, rfl, trivial⟩
  | user => exact ⟨_, rfl, trivial⟩

theorem hard_none {a : Reading} (h : a.hard = none) :
    (∃ v, a.outcome = .value v) ∨ ∃ K, a.outcome = .veto (.missing K) := by
  unfold Reading.hard at h
  split at h
  · next v hv => exact .inl ⟨v, hv⟩
  · next K hK => exact .inr ⟨K, hK⟩
  · simp at h

/-- What is demanded in turn, up to the first veto that is not for missing data. -/
structure IsWalk {T : Type} (E : T → Meaning.Outcome → Prop)
    (W : List T → List Meaning.Outcome → Prop) : Prop where
  done : W [] []
  hard : ∀ {t ts r}, E t (.veto r) → r.Hard → W (t :: ts) [.veto r]
  goes : ∀ {t ts v os}, E t (.value v) → W ts os → W (t :: ts) (.value v :: os)
  lacks : ∀ {t ts K os}, E t (.veto (.missing K)) → W ts os → W (t :: ts) (.veto (.missing K) :: os)

theorem walks_walk : IsWalk (Meaning.Evaluates D σ ρ) (Meaning.Walks D σ ρ) :=
  ⟨.done, .hard, .goes, .lacks⟩

/-- What is after readings that are not hard is demanded. -/
theorem demanded_after : ∀ {rs : List Reading} {i : Nat}, i < rs.length →
    (∀ a ∈ rs.take i, a.hard = none) →
    (demandUntil Reading.Hard (readUntil Reading.Definitive rs))[i]? = some true
  | [], _, h, _ => by simp at h
  | a :: rs, 0, _, _ => by
    simp only [readUntil]
    split_ifs <;> simp [demandUntil]
  | a :: rs, i + 1, h, hs => by
    have ha : a.hard = none := hs a (by simp)
    have hd : ¬ Reading.Definitive a := fun hd => hd.2 ha
    have hn : ¬ Reading.Hard a := fun hn => hn ha
    simp only [readUntil, ite_eq_right hd, demandUntil, ite_eq_right hn, List.getElem?_cons_succ]
    exact demanded_after (by simpa using h) fun b hb => hs b (by simp [hb])

theorem demanded_read {ps : List Place} {rs : List Reading} (hl : ps.length = rs.length) {i : Nat}
    {q : Place} (hq : ps[i]? = some q) (hs : ∀ a ∈ rs.take i, a.hard = none) :
    (q, true) ∈ ps.zip (demandUntil Reading.Hard (readUntil Reading.Definitive rs)) := by
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hq, demanded_after (by omega) hs⟩)

/-- 7.4: what a strict operator demands. -/
theorem walk_means {T : Type} {E : T → Meaning.Outcome → Prop}
    {W : List T → List Meaning.Outcome → Prop} (hW : IsWalk E W) :
    ∀ {rs : List Reading} {ts : List T}, rs.length = ts.length →
    (∀ (i : Nat) a t, rs[i]? = some a → ts[i]? = some t → (∀ b ∈ rs.take i, b.hard = none) →
      ∃ o, WrittenOut κ a.outcome o ∧ E t o) →
    ∃ os, W ts os ∧
      ((∃ r r', ((readUntil Reading.Definitive rs).filterMap Reading.hard).head? = some r ∧
        os.getLast? = some (.veto r') ∧ r'.Hard ∧ WrittenOut κ (.veto r) (.veto r')) ∨
      ((∀ a ∈ readUntil Reading.Definitive rs, a.hard = none) ∧
        List.Forall₂ (fun a o => WrittenOut κ a.outcome o) rs os))
  | [], [], _, _ => ⟨[], hW.done, .inr ⟨by simp [readUntil], .nil⟩⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: rs, t :: ts, hl, h => by
    obtain ⟨o, ho, he⟩ := h 0 a t rfl rfl (by simp)
    cases hhard : a.hard with
    | some r =>
      obtain ⟨hr, hh⟩ := Provenance.hard_eq.mp hhard
      rw [hr] at ho
      obtain ⟨r', rfl, hh'⟩ := written_hard ho hh
      refine ⟨[.veto r'], hW.hard he hh', .inl ⟨r, r', ?_, by simp, hh', ho⟩⟩
      simp only [readUntil]
      split_ifs <;> simp [hhard]
    | none =>
      have hd : ¬ Reading.Definitive a := fun hd => hd.2 hhard
      obtain ⟨os, hw, hos⟩ := walk_means hW (rs := rs) (ts := ts) (by simpa using hl)
        fun i b t' hb ht hs => h (i + 1) b t' (by simpa using hb) (by simpa using ht) fun c hc => by
          rcases List.mem_cons.mp (by simpa using hc : c ∈ a :: rs.take i) with rfl | hc
          · exact hhard
          · exact hs c hc
      have hru : readUntil Reading.Definitive (a :: rs) = a :: readUntil Reading.Definitive rs := by
        simp only [readUntil, ite_eq_right hd]
      have hw' : W (t :: ts) (o :: os) := by
        rcases hard_none hhard with ⟨v, hv⟩ | ⟨K, hK⟩
        · rw [hv] at ho
          cases ho with
          | value _ => exact hW.goes he hw
        · rw [hK] at ho
          cases ho with
          | missing => exact hW.lacks he hw
      refine ⟨o :: os, hw', ?_⟩
      rw [hru]
      rcases hos with ⟨r, r', h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · refine .inl ⟨r, r', ?_, ?_, h3, h4⟩
        · rw [List.filterMap_cons_none hhard]; exact h1
        · rw [List.getLast?_cons, h2]; rfl
      · refine .inr ⟨?_, .cons ho h2⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hhard
        · exact h1 b hb

/-- 7.4: a strict operator, with a function that is written. -/
theorem strict_means {T : Type} {E : T → Meaning.Outcome → Prop}
    {W : List T → List Meaning.Outcome → Prop} (hW : IsWalk E W) {rs : List Reading} {ts : List T}
    (hl : rs.length = ts.length)
    (h : ∀ (i : Nat) a t, rs[i]? = some a → ts[i]? = some t →
      (∀ b ∈ rs.take i, b.hard = none) → ∃ o, WrittenOut κ a.outcome o ∧ E t o)
    {f : List Val → Out} {g : List Meaning.Value → Option Meaning.Outcome}
    (hf : ∀ vs ws, List.Forall₂ WrittenValue vs ws → (strict rs f).outcome = f vs →
      ∃ o, g ws = some o ∧ WrittenOut κ (f vs) o) :
    ∃ os o, W ts os ∧ Meaning.Strict g os o ∧ WrittenOut κ (strict rs f).outcome o := by
  obtain ⟨os, hw, hos⟩ := walk_means hW hl h
  have hout : (strict rs f).outcome =
      strictOut (readUntil Reading.Definitive rs) f := by simp [strict]
  rcases hos with ⟨r, r', h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine ⟨os, .veto r', hw, .stop h2 h3, ?_⟩
    rw [hout, strictOut, h1]
    exact h4
  · have hru := Provenance.readUntil_eq (stops := Reading.Definitive) (l := rs)
      fun a ha hd => hd.2 (h1 a ha)
    rw [hru] at h1 hout
    have hnone : rs.filterMap Reading.hard = [] := by
      rw [List.filterMap_eq_nil_iff]; exact h1
    have hlen := h2.length_eq
    have hget := (List.forall₂_iff_get.mp h2).2
    have hmem : ∀ o ∈ os, ∃ a ∈ rs, WrittenOut κ a.outcome o := fun o ho => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      exact ⟨_, List.getElem_mem _, hget i (by omega) hi⟩
    have hback : ∀ a ∈ rs, ∃ o ∈ os, WrittenOut κ a.outcome o := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨_, List.getElem_mem _, hget i hi (by omega)⟩
    have hsoft : ∀ a ∈ rs, (∃ v, a.outcome = .value v) ∨ ∃ K, a.outcome = .veto (.missing K) :=
      fun a ha => hard_none (h1 _ ha)
    by_cases hm : ∃ a ∈ rs, a.isMissing
    · have hso : (strict rs f).outcome = .veto (.missing (union (rs.map Reading.missing))) := by
        rw [hout, strictOut, hnone]
        simp only [List.head?_nil]
        rw [ite_eq_left hm]
      refine ⟨os, _, hw, .missing ?_ ?_, ?_⟩
      · intro r hr hh
        obtain ⟨a, ha, hwo⟩ := hmem _ hr
        rcases hsoft a ha with ⟨v, hv⟩ | ⟨K, hK⟩
        · rw [hv] at hwo; cases hwo
        · rw [hK] at hwo; cases hwo; exact hh
      · obtain ⟨a, ha, K, hK⟩ := hm
        obtain ⟨o, ho, hwo⟩ := hback a ha
        rw [hK] at hwo
        cases hwo
        exact ⟨_, ho⟩
      · rw [hso]
        have hset : {k | ∃ K, Meaning.Outcome.veto (.missing K) ∈ os ∧ k ∈ K} =
            κ '' union (rs.map Reading.missing) := by
          ext k
          constructor
          · rintro ⟨K, hK, hk⟩
            obtain ⟨a, ha, hwo⟩ := hmem _ hK
            rcases hsoft a ha with ⟨v, hv⟩ | ⟨K', hK'⟩
            · rw [hv] at hwo; cases hwo
            · rw [hK'] at hwo
              cases hwo
              obtain ⟨p, hp, rfl⟩ := hk
              refine ⟨p, ⟨a.missing, List.mem_map_of_mem ha, ?_⟩, rfl⟩
              simp [Reading.missing, hK', hp]
          · rintro ⟨p, ⟨s, hs, hp⟩, rfl⟩
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
            obtain ⟨o, ho, hwo⟩ := hback a ha
            rcases hsoft a ha with ⟨v, hv⟩ | ⟨K, hK⟩
            · simp [Reading.missing, hv] at hp
            · rw [hK] at hwo
              cases hwo
              simp only [Reading.missing, hK] at hp
              exact ⟨_, ho, p, hp, rfl⟩
        rw [hset]
        exact .missing
    · have hval : ∀ a ∈ rs, ∃ v, a.outcome = .value v := fun a ha =>
        (hsoft a ha).resolve_right fun ⟨K, hK⟩ => hm ⟨a, ha, K, hK⟩
      have key : ∀ {qs : List Reading} {os : List Meaning.Outcome},
          List.Forall₂ (fun a o => WrittenOut κ a.outcome o) qs os →
          (∀ a ∈ qs, ∃ v, a.outcome = .value v) →
          ∃ ws, os = ws.map Meaning.Outcome.value ∧
            List.Forall₂ WrittenValue (qs.filterMap Reading.value?) ws := by
        intro qs os hf
        induction hf with
        | nil => exact fun _ => ⟨[], rfl, .nil⟩
        | @cons q o qs os hq _ ih =>
          intro hv
          obtain ⟨ws, rfl, hws⟩ := ih fun q hq => hv q (by simp [hq])
          obtain ⟨v, hv⟩ := hv _ List.mem_cons_self
          rw [hv] at hq
          cases hq with
          | @value _ w hw =>
            refine ⟨w :: ws, rfl, ?_⟩
            have hv' : q.value? = some v := by unfold Reading.value?; rw [hv]
            rw [List.filterMap_cons_some hv']
            exact .cons hw hws
      obtain ⟨ws, rfl, hws⟩ := key h2 hval
      have hso : (strict rs f).outcome = f (rs.filterMap Reading.value?) := by
        rw [hout, strictOut, hnone]
        simp only [List.head?_nil]
        rw [ite_eq_right hm]
      obtain ⟨o, ho, hwo⟩ := hf _ ws hws hso
      exact ⟨ws.map Meaning.Outcome.value, o, hw, .value ho, by rw [hso]; exact hwo⟩

/-- 7.8: the check of a predicate. -/
theorem check_means {why : Why} {refusal : Nat → Meaning.Reason} {m : Nat} {a : Reading}
    {o : Meaning.Outcome} (hr : WrittenOut κ (.veto why) (.veto (refusal m)))
    (ho : WrittenOut κ a.outcome o) :
    WrittenOut κ (Specification.check why a).outcome (Meaning.check refusal m o) := by
  unfold Specification.check
  split_ifs with hf
  · rw [hf] at ho
    cases ho with
    | value hw =>
      cases hw
      exact hr
  · generalize ha : a.outcome = out at ho
    cases ho with
    | value hw =>
      cases hw with
      | @boolean b =>
        cases b with
        | false => exact absurd ha hf
        | true => exact .value .boolean
      | number => exact .value .number
    | missing => exact .missing
    | computation hc => exact .computation hc
    | invalidData => exact .invalidData
    | user => exact .user

/-- 7.8: the checks of a value. -/
theorem checks_walk {f : Nat → Meaning.Reason} {v : Meaning.Value} :
    IsWalk (fun (c : Meaning.Predicate) o =>
      ∃ o', Meaning.Evaluates D σ [v] c.condition o' ∧ o = Meaning.check f c.message o')
      (Meaning.Checks D σ f v) :=
  ⟨.all, fun ⟨_, h, he⟩ hh => .fails h he.symm hh, fun ⟨_, h, he⟩ hw => .holds h he.symm hw,
    fun ⟨_, h, he⟩ hw => .waits h he.symm hw⟩

open Classical in
/-- 7.5: what `and` or `or` demands. -/
theorem join_means {β : Bool} : ∀ {ps : List Place} {ts : List Meaning.Term},
    ps.length = ts.length →
    (∀ (i : Nat) q t, ps[i]? = some q → ts[i]? = some t → (q, true) ∈ junctionReads α β ps →
      Means κ D σ ρ α q t) →
    (∀ q ∈ ps, (q, true) ∈ junctionReads α β ps → ∀ v, (α q).outcome = .value v →
      ∃ b, v = .boolean b) →
    ∃ os, Meaning.Joins D σ ρ β ts os ∧
      (((∃ a ∈ readUntil (Reading.Decides β) (ps.map α), a.Absorbs β) ∧
        .value (.boolean β) ∈ os) ∨
      ((∀ a ∈ readUntil (Reading.Decides β) (ps.map α), ¬ a.Absorbs β) ∧
        List.Forall₂ (fun q o => WrittenOut κ (α q).outcome o ∧
          ∀ v, (α q).outcome = .value v → v = .boolean !β) ps os))
  | [], [], _, _, _ => ⟨[], .empty, .inr ⟨by simp [readUntil], .nil⟩⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | q :: ps, t :: ts, hl, h, hb => by
    have hreads : junctionReads α β (q :: ps) = (q, true) ::
        (if Reading.Decides β (α q) then [] else if Reading.Absorbs β (α q) then
          ps.zip ((readUntil (Reading.Decides β) (ps.map α)).map fun _ => false)
          else junctionReads α β ps) := by
      simp only [junctionReads, walkReads, List.map_cons, readUntil]
      split_ifs <;> simp [demandUntil, *]
    obtain ⟨o, ho, he⟩ := h 0 q t rfl rfl (by rw [hreads]; simp)
    by_cases hab : Reading.Absorbs β (α q)
    · have hab' := hab
      unfold Reading.Absorbs at hab'
      rw [hab'] at ho
      cases ho with
      | value hv =>
        cases hv
        refine ⟨[.value (.boolean β)], .absorbs he, .inl ⟨⟨α q, ?_, hab⟩, by simp⟩⟩
        simp only [List.map_cons, readUntil]
        split_ifs <;> simp
    · have hd : ¬ Reading.Decides β (α q) := fun hd => hab hd.2
      rw [ite_eq_right hd, ite_eq_right hab] at hreads
      obtain ⟨os, hj, hos⟩ := join_means (ps := ps) (ts := ts) (by simpa using hl)
        (fun i q' t' hq ht hm => h (i + 1) q' t' (by simpa using hq) (by simpa using ht)
          (by rw [hreads]; exact List.mem_cons_of_mem _ hm))
        fun q' hq hm => hb q' (by simp [hq]) (by rw [hreads]; exact List.mem_cons_of_mem _ hm)
      have hru : readUntil (Reading.Decides β) ((q :: ps).map α) =
          α q :: readUntil (Reading.Decides β) (ps.map α) := by
        simp only [List.map_cons, readUntil, ite_eq_right hd]
      have hnot : ∀ v, (α q).outcome = .value v → v = .boolean !β := by
        intro v hv
        obtain ⟨b, rfl⟩ := hb q (by simp) (by rw [hreads]; simp) v hv
        have : b ≠ β := fun hbβ => hab (by unfold Reading.Absorbs; rw [hv, hbβ])
        cases b <;> cases β <;> simp_all
      have hj' : Meaning.Joins D σ ρ β (t :: ts) (o :: os) := by
        cases hq : (α q).outcome with
        | value v =>
          rw [hq] at ho
          obtain rfl := hnot v hq
          cases ho with
          | value hw => cases hw; exact .passes he hj
        | veto r =>
          rw [hq] at ho
          cases ho <;> exact .vetoed he hj
      refine ⟨o :: os, hj', ?_⟩
      rw [hru]
      rcases hos with ⟨⟨a, ha, haa⟩, hm⟩ | ⟨h1, h2⟩
      · exact .inl ⟨⟨a, List.mem_cons_of_mem _ ha, haa⟩, List.mem_cons_of_mem _ hm⟩
      · refine .inr ⟨?_, .cons ⟨ho, hnot⟩ h2⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hab
        · exact h1 a ha

/-- 7.5: the outcome of operands of which none absorbs. -/
theorem unabsorbed {β : Bool} : ∀ {ps : List Place} {os : List Meaning.Outcome},
    List.Forall₂ (fun q o => WrittenOut κ (α q).outcome o ∧
      ∀ v, (α q).outcome = .value v → v = .boolean !β) ps os →
    (∃ r r' before after, ((ps.map α).filterMap Reading.why?).head? = some r ∧
      WrittenOut κ (.veto r) (.veto r') ∧ os = before ++ .veto r' :: after ∧
      ∀ o ∈ before, ∃ v, o = .value v) ∨
    (((ps.map α).filterMap Reading.why?).head? = none ∧ ∀ o ∈ os, o = .value (.boolean !β))
  | [], [], _ => .inr ⟨rfl, by simp⟩
  | q :: ps, o :: os, .cons ⟨ho, hv⟩ hrest => by
    cases hq : (α q).outcome with
    | veto r =>
      rw [hq] at ho
      have hwhy : (α q).why? = some r := by unfold Reading.why?; rw [hq]
      have : ∃ r', o = .veto r' := by cases ho <;> exact ⟨_, rfl⟩
      obtain ⟨r', rfl⟩ := this
      exact .inl ⟨r, r', [], os, by rw [List.map_cons, List.filterMap_cons_some hwhy]; rfl, ho, rfl,
        by simp⟩
    | value v =>
      rw [hq] at ho
      have hwhy : (α q).why? = none := by unfold Reading.why?; rw [hq]
      rw [List.map_cons, List.filterMap_cons_none hwhy]
      obtain rfl := hv v hq
      have hoe : o = .value (.boolean !β) := by
        cases ho with
        | value hw => cases hw; rfl
      subst hoe
      rcases unabsorbed hrest with ⟨r, r', before, after, h1, h2, rfl, h4⟩ | ⟨h1, h2⟩
      · refine .inl ⟨r, r', .value (.boolean !β) :: before, after, h1, h2, rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, rfl⟩
        · exact h4 x hx
      · refine .inr ⟨h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact h2 x hx

/-- 7.5: `and` and `or`. -/
theorem junction_means {β : Bool} {ps : List Place} {ts : List Meaning.Term}
    (hl : ps.length = ts.length)
    (h : ∀ (i : Nat) q t, ps[i]? = some q → ts[i]? = some t → (q, true) ∈ junctionReads α β ps →
      Means κ D σ ρ α q t)
    (hb : ∀ q ∈ ps, (q, true) ∈ junctionReads α β ps → ∀ v, (α q).outcome = .value v →
      ∃ b, v = .boolean b) :
    ∃ o, WrittenOut κ (junctionOf α β ps).outcome o ∧
      Meaning.Evaluates D σ ρ (.junction β ts) o := by
  obtain ⟨os, hj, hos⟩ := join_means hl h hb
  simp only [junctionOf, junction]
  rcases hos with ⟨⟨a, ha, haa⟩, hm⟩ | ⟨h1, h2⟩
  · refine ⟨.value (.boolean β), ?_, .junction hj (.absorbed hm)⟩
    split_ifs with hd
    · exact .value .boolean
    · simp only [Provenance.analysis_outcome, junctionOut]
      rw [ite_eq_left ⟨a, ha, haa⟩]
      exact .value .boolean
  · have hru := Provenance.readUntil_eq (stops := Reading.Decides β) (l := ps.map α)
      fun a ha hd => h1 a ha hd.2
    rw [hru] at h1 ⊢
    have hnd : ¬ ∃ a ∈ ps.map α, a.Decides β := fun ⟨a, ha, hd⟩ => h1 a ha hd.2
    rw [ite_eq_right hnd]
    simp only [Provenance.analysis_outcome, junctionOut]
    rw [ite_eq_right fun ⟨a, ha, hab⟩ => h1 a ha hab]
    rcases unabsorbed h2 with ⟨r, r', before, after, hr, hw, rfl, hbe⟩ | ⟨hn, hall⟩
    · refine ⟨.veto r', by rw [hr]; exact hw, .junction hj (.veto ?_ rfl hbe)⟩
      intro hm
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      have hlen := h2.length_eq
      have hi' := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨hw', hv'⟩ := (List.forall₂_iff_get.mp h2).2 i (by omega) hi'
      simp only [List.get_eq_getElem] at hw' hv'
      rw [(List.getElem?_eq_some_iff.mp hi).2] at hw'
      generalize α ps[i] = a at hw' hv'
      cases ha : a.outcome with
      | veto _ => rw [ha] at hw'; cases hw'
      | value v =>
        rw [ha] at hw'
        cases hw' with
        | value hwv =>
          cases hwv
          have := hv' _ ha
          simp at this
    · exact ⟨.value (.boolean !β), by rw [hn]; exact .value .boolean, .junction hj (.all hall)⟩

/-- 7.6: a choice, its branches from last to first. -/
theorem choose_means {d : Place} {td : Meaning.Term} :
    ∀ {cs : List (Place × Place)} {ts : List (Meaning.Term × Meaning.Term)},
    cs.length = ts.length →
    (∀ (i : Nat) c t, cs[i]? = some c → ts[i]? = some t →
      ((c.1, true) ∈ chooseReads α cs (some d) true → Means κ D σ ρ α c.1 t.1 ∧
        ∀ v, (α c.1).outcome = .value v → ∃ b, v = .boolean b) ∧
      ((c.2, true) ∈ chooseReads α cs (some d) true → Means κ D σ ρ α c.2 t.2)) →
    ((d, true) ∈ chooseReads α cs (some d) true → Means κ D σ ρ α d td) →
    ∃ o, WrittenOut κ (choose α cs (some d)).outcome o ∧ Meaning.Chooses D σ ρ ts td o
  | [], [], _, _, hd => by
    obtain ⟨o, ho, he⟩ := hd (by simp [chooseReads, endingReads])
    exact ⟨o, by simpa [choose, ending] using ho, .otherwise he⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (c, b) :: cs, (tc, tb) :: ts, hl, h, hd => by
    obtain ⟨hc, hbr⟩ := h 0 (c, b) (tc, tb) rfl rfl
    obtain ⟨⟨o, ho, he⟩, hbool⟩ := hc (by simp [chooseReads])
    simp only [choose, branch]
    cases hco : (α c).outcome with
    | veto r =>
      rw [hco] at ho
      have : ∃ r', o = .veto r' := by cases ho <;> exact ⟨_, rfl⟩
      obtain ⟨r', rfl⟩ := this
      refine ⟨.veto r', ?_, .refused he⟩
      split_ifs <;> simpa [fixed, hco] using ho
    | value v =>
      obtain ⟨x, rfl⟩ := hbool v hco
      rw [hco] at ho
      have hox : o = .value (.boolean x) := by
        cases ho with
        | value hw => cases hw; rfl
      subst hox
      cases x with
      | true =>
        obtain ⟨o', ho', he'⟩ := hbr (by
          by_cases hs : (α c).Settled <;> simp [chooseReads, hco, hs])
        refine ⟨o', ?_, .yes he he'⟩
        split_ifs <;> simpa using ho'
      | false =>
        have hsub : ∀ x, (x, true) ∈ chooseReads α cs (some d) true →
            (x, true) ∈ chooseReads α ((c, b) :: cs) (some d) true := by
          intro x hx
          by_cases hs : (α c).Settled <;> simp [chooseReads, hco, hs, hx]
        obtain ⟨o', ho', he'⟩ := choose_means (cs := cs) (ts := ts) (by simpa using hl)
          (fun i c' t' hc' ht' => by
            obtain ⟨h1, h2⟩ := h (i + 1) c' t' (by simpa using hc') (by simpa using ht')
            exact ⟨fun hm => h1 (hsub _ hm), fun hm => h2 (hsub _ hm)⟩)
          fun hm => hd (hsub _ hm)
        refine ⟨o', ?_, .no he he'⟩
        split_ifs <;> simpa using ho'

end Combinators

/-! ## Primitives -/

theorem fits_iff_meaning {q : ℚ} : Fits q ↔ Meaning.Fits q := by
  unfold Specification.Fits Specification.Within Meaning.Fits
  rw [show exactBits = Meaning.bits from rfl]

theorem exact_means {κ : Place → Meaning.Key} {q : ℚ} :
    WrittenOut κ (Specification.exact .number q) (Meaning.exact q) := by
  unfold Specification.exact Meaning.exact
  by_cases h : Fits q
  · rw [ite_eq_left h, ite_eq_left (fits_iff_meaning.mp h)]
    exact .value .number
  · rw [ite_eq_right h, ite_eq_right fun h' => h (fits_iff_meaning.mpr h')]
    exact .computation .beyondExact

theorem holds_means {κ : Place → Meaning.Key} {b : Prop} [Decidable b] :
    WrittenOut κ (.value (.boolean (decide b))) (Meaning.holds b) := .value .boolean

/-- 8.2: a primitive on written values. -/
theorem apply_means {κ : Place → Meaning.Key} {op : Meaning.Operator} {vs : List Val}
    {ws : List Meaning.Value} (h : List.Forall₂ WrittenValue vs ws)
    (hne : applyBases (writtenOperator op) vs ≠ .veto (.missing ∅)) :
    ∃ o, Meaning.apply op ws = some o ∧ WrittenOut κ (applyBases (writtenOperator op) vs) o := by
  have hbase : ∀ {vs : List Val} {ws : List Meaning.Value}, List.Forall₂ WrittenValue vs ws →
      vs.map Specification.base = vs := by
    intro vs ws h
    induction h with
    | nil => rfl
    | cons hv _ ih => cases hv <;> simp [Specification.base, ih]
  have happ : applyBases (writtenOperator op) vs =
      (Specification.apply (writtenOperator op) vs).getD (.veto (.missing ∅)) := by
    unfold applyBases
    rw [hbase h]
    split_ifs <;> rfl
  rw [happ] at hne ⊢
  cases h with
  | nil =>
    cases op <;>
      simp [Specification.apply, writtenOperator, approximates, applyDates, applyPlain,
        applyIndex] at hne
  | cons h1 h =>
    cases h with
    | nil =>
      cases h1 <;> cases op <;>
        simp [Specification.apply, writtenOperator, approximates, applyDates, applyPlain,
          applyIndex, single, Meaning.apply] at hne ⊢
      exact .value .boolean
    | cons h2 h =>
      cases h with
      | nil =>
        cases h1 <;> cases h2 <;> cases op <;>
          simp [Specification.apply, writtenOperator, approximates, applyDates, applyPlain,
            applyIndex, Specification.arithmetic, Meaning.apply] at hne ⊢ <;>
          first
          | exact exact_means
          | exact holds_means
          | (unfold divided; split_ifs <;> first | exact .computation .divisionByZero | exact exact_means)
      | cons h3 h =>
        cases op <;>
          simp [Specification.apply, writtenOperator, approximates, applyDates, applyPlain,
            applyIndex] at hne

/-! ## Entries -/

section Entries

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer} {d : Definition}
  {D : Meaning.Definition} {σ : Meaning.Request} {κ : Place → Meaning.Key}

/-- A place that is read with demand has an earlier entry. -/
theorem demanded_entry (h : IsAnswer p request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {reads : List (Place × Bool)}
    (hr : readPlaces answer.entries.val e.reads.val = reads.map fun r => (some r.1, r.2))
    {q : Place} (hq : (q, true) ∈ reads) :
    ∃ j e', j < i ∧ answer.entries.val[j]? = some e' ∧ e'.place = q := by
  have hmem : (some q, true) ∈ readPlaces answer.entries.val e.reads.val := by
    rw [hr]
    exact List.mem_map.mpr ⟨_, hq, rfl⟩
  obtain ⟨r, hrm, hrq⟩ := List.mem_map.mp hmem
  obtain ⟨hp, -⟩ := Prod.mk.inj hrq
  obtain ⟨e', he', hq'⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  exact ⟨r.entry.val, e', h.before i hi r hrm, he', hq'⟩

/-- A place of a term of booleans that has an entry has booleans as its values. -/
theorem boolean_value (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) (hk : HasKind p e.place.term .Boolean) {v : Val}
    (hv : (analysisAt answer.entries.val e.place).outcome = .value v) : ∃ b, v = .boolean b := by
  rw [Provenance.analysisAt_entry h.isAnswer.once he] at hv
  obtain ⟨node, hn, hkind⟩ := hk
  cases ho : e.analysis.outcome with
  | Veto r => simp [reading, out, ho] at hv
  | Value w =>
    obtain ⟨i, rfl, hi⟩ := (h.typed he node hn w ho).kind hkind
    cases hi with
    | boolean => exact ⟨_, by simpa [reading, out, ho, val, item] using hv.symm⟩

theorem written_parameter (hD : WrittenDefinition p d D) {x : Usize} {parameter : Parameter}
    (hx : d.parameters.val[x.val]? = some parameter) : ∃ q, D.parameters[x.val]? = some q ∧
      WrittenParameter p d.parameters.val.length parameter q := by
  have hlen := hD.parameters.length_eq
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hx
  have := (List.forall₂_iff_get.mp hD.parameters).2 x.val hl (by omega)
  simp only [List.get_eq_getElem, he] at this
  exact ⟨_, List.getElem?_eq_getElem (by omega), this⟩

theorem written_result (hD : WrittenDefinition p d D) {r : Nat} {o : Outlet}
    (hx : d.outlets.val[r]? = some o) : ∃ q, D.results[r]? = some q ∧
      WrittenTerm p d.parameters.val.length o.body q.body := by
  have hlen := hD.results.length_eq
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hx
  have := (List.forall₂_iff_get.mp hD.results).2 r hl (by omega)
  simp only [List.get_eq_getElem, he] at this
  exact ⟨_, List.getElem?_eq_getElem (by omega), this.2⟩

/-- The frame is of the root instance, and its variables have these values. -/
structure InRoot (p : Program) (frames : List Frame) (d : Definition) (φ : Usize)
    (ρ : List Meaning.Value) (frame : Frame) : Prop where
  at' : frames[φ.val]? = some frame
  inst : frame.instance = 2#usize
  values : List.Forall₂ (fun b v => ∃ w, bound b = .ready w ∧ WrittenValue w v)
    frame.variables.val ρ
  own : φ = 2#usize ∨ ∃ d x, p.scopes.val[frame.scope.val]? = some (.Predicate d x)

/-- The root instance frame. -/
theorem root_frame (h : AnswerOf p limits request answer)
    (hd : p.definitions.val[p.root.val]? = some d) : ∃ frame,
    answer.frames.val[(2#usize : Usize).val]? = some frame ∧ frame.instance = 2#usize ∧
    frame.origin = .Root ∧ frame.part = some 1#usize ∧
    definitionAt p answer.frames.val 2#usize = some d ∧
    InRoot p answer.frames.val d 2#usize [] frame := by
  obtain ⟨definition, k, f, g, h1, -, -, h4, -, h6, -, h8, -, h10, -, h12, -, -, -, h16⟩ :=
    h.isAnswer.root.instance'.exists'
  rw [hd] at h1
  obtain rfl := Option.some.inj h1
  obtain ⟨⟨hs, -⟩, -⟩ := premises_definition h.premises hd
  refine ⟨g, h4, h8, h10, h12, definitionAt_of h4 ?_ hd, h4, h8, by rw [h16]; exact .nil, .inl rfl⟩
  unfold scopeAt
  rw [h6]
  exact hs

/-- 7.8: the request value of a parameter of the root, when the request gives one. -/
theorem given_means (h : AnswerOf p limits request answer)
    (hd : p.definitions.val[p.root.val]? = some d) {e : Entry} (he : e ∈ answer.entries.val)
    {x : Usize} {parameter : Parameter} (hx : d.parameters.val[x.val]? = some parameter)
    (hpl : e.place = ⟨2#usize, parameter.given⟩) :
    ∃ node reads, p.terms.val[parameter.given.val]? = some node ∧ node.term = .Given x ∧
      GivenRule p request answer.frames.val (analysisAt answer.entries.val) e.place x
        (analysisAt answer.entries.val ⟨2#usize, parameter.given⟩) reads := by
  obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hd
  obtain ⟨-, ⟨node, hn, -, hterm⟩, -⟩ := hparams x parameter hx
  obtain ⟨node', frame, hn', -, -, reads, -, hrule⟩ := h.isAnswer.ruled e he
  rw [hpl, hn] at hn'
  obtain rfl := Option.some.inj hn'
  rw [hterm] at hrule
  refine ⟨node, reads, hn, hterm, ?_⟩
  rw [← hpl, Provenance.analysisAt_entry h.isAnswer.once he]
  exact hrule

/-- What a read of a parameter gives does not depend on the variables. -/
theorem parameter_anywhere {ρ ρ' : List Meaning.Value} {x : Nat} {o : Meaning.Outcome}
    (h : Meaning.Evaluates D σ ρ (.parameter x) o) : Meaning.Evaluates D σ ρ' (.parameter x) o := by
  cases h with
  | given h1 h2 h3 h4 => exact .given h1 h2 h3 h4
  | default h1 h2 h3 h4 h5 h6 => exact .default h1 h2 h3 h4 h5 h6
  | noDefault h1 h2 h3 h4 => exact .noDefault h1 h2 h3 h4
  | missing h1 h2 h3 => exact .missing h1 h2 h3

/-- Every entry of the root instance, of a term that is written, has the outcome of that term. -/
theorem entry_means (h : AnswerOf p limits request answer)
    (hd : p.definitions.val[p.root.val]? = some d) (hD : WrittenDefinition p d D)
    (hσ : WrittenRequest request d σ) (hκ : ParameterKeys d κ) :
    ∀ (i : Nat) (e : Entry), answer.entries.val[i]? = some e →
      ∀ ρ φ, InRoot p answer.frames.val d e.place.frame ρ φ →
      ∀ t, WrittenTerm p d.parameters.val.length e.place.term t →
        Means κ D σ ρ (analysisAt answer.entries.val) e.place t := by
  obtain ⟨frame, hframe, hinst, horigin, hpart, hdef, hroot⟩ := root_frame h hd
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he ρ φ hφ t ht
    have hmem := List.mem_of_getElem? he
    obtain ⟨node, frame', hn, hf', hscope, reads, hreads, hrule⟩ := h.isAnswer.ruled e hmem
    rw [← Provenance.analysisAt_entry h.isAnswer.once hmem] at hrule
    rw [hφ.at'] at hf'
    obtain rfl := Option.some.inj hf'
    -- what is read with demand means what it is written for
    have hanywhere : ∀ (f : Usize) ρ' φ', InRoot p answer.frames.val d f ρ' φ' →
        ∀ (a : Usize) (t : Meaning.Term), ((⟨f, a⟩ : Place), true) ∈ reads →
        WrittenTerm p d.parameters.val.length a t →
        Means κ D σ ρ' (analysisAt answer.entries.val) ⟨f, a⟩ t := by
      intro f ρ' φ' hφ' a t hq hw
      obtain ⟨j, e', hj, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      have := ih j hj e' he' ρ' φ' (by rw [hp]; exact hφ') t (by rw [hp]; exact hw)
      rwa [hp] at this
    have hread := hanywhere e.place.frame ρ φ hφ
    have hreadRoot := hanywhere 2#usize [] frame hroot
    have hbool : ∀ (a : Usize), ((⟨e.place.frame, a⟩ : Place), true) ∈ reads →
        HasKind p a .Boolean → ∀ v,
        (analysisAt answer.entries.val ⟨e.place.frame, a⟩).outcome = .value v →
        ∃ b, v = .boolean b := by
      intro a hq hk v hv
      obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads hq
      refine boolean_value h (List.mem_of_getElem? he') (by rw [hp]; exact hk) ?_
      rw [hp]; exact hv
    have hty := (premises_term h.premises hn).2.2.2
    cases ht with
    | boolean hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      refine ⟨_, ?_, .boolean⟩
      rw [hrule.1]
      exact .value .boolean
    | number hn' hterm =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      refine ⟨_, ?_, .number⟩
      rw [hrule.1]
      exact .value .number
    | veto hn' hterm =>
      rename_i kind m
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      rw [Means, hrule.1]
      cases kind with
      | user => exact ⟨_, .user, .user⟩
      | computation => exact ⟨_, .computation .program, .computation⟩
    | isVeto hn' hterm hw =>
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      obtain ⟨o, ho, hev⟩ := hread _ _ (by rw [hr]; simp) hw
      rw [Means, ha]
      simp only [probe]
      generalize (analysisAt answer.entries.val _).outcome = out at ho
      cases ho with
      | value _ => exact ⟨_, .value .boolean, .isValue hev⟩
      | missing => exact ⟨_, .value .boolean, .isVeto hev⟩
      | computation _ => exact ⟨_, .value .boolean, .isVeto hev⟩
      | invalidData => exact ⟨_, .value .boolean, .isVeto hev⟩
      | user => exact ⟨_, .value .boolean, .isVeto hev⟩
    | parameter hn' hterm hl =>
      rename_i node' l
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', definition, f, hf', hdef', hfield, ha, hr⟩ := hrule
      rw [hφ.at'] at hf'
      obtain rfl := Option.some.inj hf'
      rw [hφ.inst, hdef] at hdef'
      obtain rfl := Option.some.inj hdef'
      have hx := List.getElem?_eq_getElem hl
      have hf : f = ((d.parameters.val[l.val]).label, (d.parameters.val[l.val]).declared,
          (d.parameters.val[l.val]).term) := by
        unfold fields at hfield
        rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, hx] at hfield
        exact (Option.some.inj hfield).symm
      subst hf
      obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hd
      obtain ⟨⟨node', hn', -, hterm'⟩, -⟩ := hparams l _ hx
      rw [hφ.inst] at ha hr
      obtain ⟨o, ho, hev⟩ := hreadRoot _ _ (by rw [hr]; simp) (.own hn' hterm')
      rw [Means, ha]
      exact ⟨o, ho, parameter_anywhere hev⟩
    | result hn' hterm hl =>
      rename_i node' l r
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', definition, f, hf', hdef', hfield, ha, hr⟩ := hrule
      rw [hφ.at'] at hf'
      obtain rfl := Option.some.inj hf'
      rw [hφ.inst, hdef] at hdef'
      obtain rfl := Option.some.inj hdef'
      unfold fields at hfield
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hfield
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hfield
      rw [List.length_map, hl, Nat.add_sub_cancel_left] at ho
      obtain ⟨q, hq, hw⟩ := written_result hD ho
      rw [hφ.inst] at ha hr
      obtain ⟨o', ho', hev⟩ := hreadRoot _ _ (by rw [hr]; simp) hw
      rw [Means, ha]
      exact ⟨o', ho', .result hq hev⟩
    | binder hn' hterm =>
      rename_i node' k
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨frame', b, hf', hb, hforce⟩ := hrule
      rw [hφ.at'] at hf'
      obtain rfl := Option.some.inj hf'
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hφ.values
      obtain ⟨hk, hbk⟩ := List.getElem?_eq_some_iff.mp hb
      obtain ⟨w, hw, hwv⟩ := hget k.val hk (by omega)
      simp only [List.get_eq_getElem] at hw hwv
      rw [hbk] at hw
      rw [hw] at hforce
      simp only [force, Prod.mk.injEq] at hforce
      rw [Means, hforce.1]
      exact ⟨_, .value hwv, .binder (List.getElem?_eq_getElem (by omega))⟩
    | own hn' hterm =>
      rename_i node' x
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      obtain ⟨scope, hsc, -, hsp⟩ := (premises_term h.premises hn).1
      rw [hterm] at hsp
      obtain ⟨parameter', hsp, hpt⟩ := hsp
      have hfr : e.place.frame = 2#usize := by
        rcases hφ.own with hfr | ⟨d', x', hs⟩
        · exact hfr
        · rw [hscope, hsc] at hs
          obtain rfl := Option.some.inj hs
          simp [scopeParameter] at hsp
      rw [hterm] at hrule
      obtain ⟨frame', definition, parameter, hf', hdef', hx, hrest⟩ := hrule
      rw [hfr] at hf' hdef'
      rw [hframe] at hf'
      obtain rfl := Option.some.inj hf'
      rw [hdef] at hdef'
      obtain rfl := Option.some.inj hdef'
      have hplace : e.place = ⟨2#usize, parameter.term⟩ := by
        have hsame : parameter' = parameter := by
          have hdef' := hdef
          have hsame := hφ.at'
          rw [hfr, hframe] at hsame
          obtain rfl := Option.some.inj hsame
          rw [← hscope] at hsc
          simp only [definitionAt, hframe, hsc, Option.bind_eq_bind, Option.bind_some] at hdef'
          cases scope with
          | Definition d' =>
            simp only [definitionOf, Option.bind_some] at hdef'
            simp only [scopeParameter, hdef', Option.bind_eq_bind, Option.bind_some, hx,
              Option.some.injEq] at hsp
            exact hsp.symm
          | _ => simp [scopeParameter] at hsp
        change (⟨e.place.frame, e.place.term⟩ : Place) = _
        rw [hfr, ← hpt, hsame]
      obtain ⟨q, hq, hw⟩ := written_parameter hD hx
      have hprov : provided request frame x = givenAt request x := by
        unfold provided givenAt
        rw [hpart]
        rfl
      have harg : argumentPlace p frame (2#usize) x = none := by
        unfold argumentPlace
        rw [horigin]
      have hmeasure : measureOf parameter.declared = none := by
        unfold measureOf
        rcases hw.declared.2 with hb | hb <;> rw [hb]
      have hkey : κ e.place = [.label q.label] := by
        rw [hplace, hκ x parameter hx, hw.label]
      have hgiven := hσ x parameter hx
      rw [hw.label] at hgiven
      have hsub : ∀ r ∈ (Specification.raw p request (analysisAt answer.entries.val) frame
          parameter e.place x).reads, r ∈ reads := by
        rcases hrest with ⟨-, -, hr⟩ | ⟨v, k, -, -, -, -, hr⟩
        · rw [hr]; exact fun _ h => h
        · rw [hr]; exact fun _ h => List.mem_append_left _ h
      -- what the parameter is before its predicates
      have hraw : ∃ o, WrittenOut κ (Specification.raw p request (analysisAt answer.entries.val)
            frame parameter e.place x).reading.outcome o ∧
          (∀ r, o = .veto r → Meaning.Evaluates D σ ρ (.parameter x.val) (.veto r)) ∧
          ∀ v, o = .value v → ∃ f : Nat → Meaning.Reason,
            (∀ m : Usize, WrittenOut κ (.veto (refusal e.place (Specification.raw p request
              (analysisAt answer.entries.val) frame parameter e.place x).provided m))
              (.veto (f m.val))) ∧
            ∀ os o', Meaning.Checks D σ f v q.predicates os →
              Meaning.Strict (fun _ => some (.value v)) os o' →
              Meaning.Evaluates D σ ρ (.parameter x.val) o' := by
        unfold Specification.raw at hsub ⊢
        simp only [hfr, harg, hprov] at hsub ⊢
        cases hg : givenAt request x with
        | some g =>
          rw [hg] at hgiven
          simp only [hg] at hsub ⊢
          cases hs : σ [.label q.label] with
          | none => rw [hs] at hgiven; exact absurd hgiven id
          | some v =>
            rw [hs] at hgiven
            obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads
              (q := ⟨2#usize, parameter.given⟩) (hsub _ (by simp))
            obtain ⟨-, reads', -, -, hgr⟩ := given_means h hd (List.mem_of_getElem? he') hx hp
            obtain ⟨frame', definition, parameter', hf', hdef', hx', hrule⟩ := hgr
            rw [hp] at hf' hdef'
            rw [hframe] at hf'
            obtain rfl := Option.some.inj hf'
            rw [hdef] at hdef'
            obtain rfl := Option.some.inj hdef'
            rw [hx] at hx'
            obtain rfl := Option.some.inj hx'
            rw [hprov, hg] at hrule
            refine ⟨.value v, ?_, fun r hr => by simp at hr, fun v' hv' => ?_⟩
            · cases hgiven with
              | boolean =>
                simp only [hmeasure] at hrule
                rw [hrule.1]
                exact .value .boolean
              | number =>
                simp only [hmeasure] at hrule
                rw [hrule.1]
                exact .value .number
            · cases hv'
              refine ⟨Meaning.ofData q.label, fun m => ?_, fun os o' hc hst => .given hq hs hc hst⟩
              simp only [refusal, ite_true, Meaning.ofData]
              rw [← hkey]
              exact .invalidData
        | none =>
          rw [hg] at hgiven
          simp only [hg] at hsub ⊢
          have hs : σ [.label q.label] = none := by
            cases hs : σ [.label q.label] with
            | none => rfl
            | some v => rw [hs] at hgiven; exact absurd hgiven id
          have hdefault := hw.default
          cases hdf : parameter.default with
          | some a =>
            rw [hdf] at hdefault
            simp only [hdf] at hsub ⊢
            cases hqd : q.default with
            | none => rw [hqd] at hdefault; exact absurd hdefault id
            | some t =>
              rw [hqd] at hdefault
              obtain ⟨o, ho, hev⟩ := hreadRoot _ _ (hsub _ (by simp)) hdefault
              refine ⟨o, ho, fun r hr => ?_, fun v hv => ?_⟩
              · subst hr
                exact .noDefault hq hs hqd hev
              · subst hv
                exact ⟨Meaning.ofComputation, fun m => .computation .program,
                  fun os o' hc hst => .default hq hs hqd hev hc hst⟩
          | none =>
            rw [hdf] at hdefault
            simp only [hdf] at hsub ⊢
            have hqd : q.default = none := by
              cases hqd : q.default with
              | none => rfl
              | some t => rw [hqd] at hdefault; exact absurd hdefault id
            obtain ⟨j, e', -, he', hp⟩ := demanded_entry h.isAnswer he hreads
              (q := ⟨2#usize, parameter.given⟩) (hsub _ (by simp))
            obtain ⟨-, reads', -, -, hgr⟩ := given_means h hd (List.mem_of_getElem? he') hx hp
            obtain ⟨frame', definition, parameter', hf', hdef', hx', hrule⟩ := hgr
            rw [hp] at hf' hdef'
            rw [hframe] at hf'
            obtain rfl := Option.some.inj hf'
            rw [hdef] at hdef'
            obtain rfl := Option.some.inj hdef'
            rw [hx] at hx'
            obtain rfl := Option.some.inj hx'
            rw [hprov, hg] at hrule
            simp only [hp, hw.declared.1, ite_true] at hrule
            refine ⟨.veto (.missing {[.label q.label]}), ?_, fun r hr => ?_,
              fun v hv => by simp at hv⟩
            · rw [hrule.2]
              have hm := WrittenOut.missing (κ := κ) (K := {(⟨2#usize, parameter.term⟩ : Place)})
              rw [Set.image_singleton, ← hplace, hkey, hplace] at hm
              exact hm
            · cases hr
              exact .missing hq hs hqd
      obtain ⟨o, ho, hveto, hvalue⟩ := hraw
      rcases hrest with ⟨hstop, ha, hr⟩ | ⟨v, k, hv, hne, hpred, ha, hr⟩
      · rw [Means, ha]
        refine ⟨o, ho, ?_⟩
        cases o with
        | veto r => exact hveto r rfl
        | value v =>
          obtain ⟨f, -, hdone⟩ := hvalue v rfl
          have hnone : parameter.predicates.val = [] := by
            refine hstop.resolve_left fun hno => ?_
            generalize (Specification.raw p request (analysisAt answer.entries.val) frame
              parameter e.place x).reading.outcome = out at ho hno
            cases ho with
            | value _ => exact hno _ rfl
          have hempty : q.predicates = [] := by
            have := hw.predicates.length_eq
            rw [hnone] at this
            exact List.length_eq_zero_iff.mp this.symm
          exact hdone [] (.value v) (by rw [hempty]; exact .all) (.value (vs := []) rfl)
      · rw [hv] at ho
        cases ho with
        | @value _ v' hvw =>
          obtain ⟨f, href, hdone⟩ := hvalue v' rfl
          obtain ⟨fk, caller, hfk, -, hks, hki, -, -, -, w, hkv, hkw⟩ := hpred
          obtain ⟨⟨-, -, -, -, -, hparams, -⟩, -⟩ := premises_definition h.premises hd
          obtain ⟨-, -, -, hkind, -, -⟩ := hparams x parameter hx
          have hk : InRoot p answer.frames.val d k [v'] fk :=
            { at' := hfk
              inst := by rw [hki, hfr]
              values := by
                rw [hkv]
                exact .cons ⟨v, by rw [bound, hkw], hvw⟩ .nil
              own := .inr ⟨_, _, by rw [hks]; exact hkind⟩ }
          obtain ⟨hplen, hpget⟩ := List.forall₂_iff_get.mp hw.predicates
          obtain ⟨os, o', hwalk, hst, ho'⟩ := strict_means (κ := κ)
            (checks_walk (D := D) (σ := σ) (f := f) (v := v'))
            (rs := parameter.predicates.val.map fun c => Specification.check
              (refusal e.place (Specification.raw p request (analysisAt answer.entries.val) frame
                parameter e.place x).provided c.message)
              (analysisAt answer.entries.val ⟨k, c.condition⟩))
            (ts := q.predicates) (by simpa using hplen)
            (fun i a c ha' hc hbefore => by
              rw [List.getElem?_map] at ha'
              obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp ha'
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc'
              obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hc
              obtain ⟨hm, hcond⟩ := hpget i hi hi'
              simp only [List.get_eq_getElem] at hm hcond
              have hdem := demanded_read (ps := parameter.predicates.val.map fun c =>
                (⟨k, c.condition⟩ : Place)) (by simp) (i := i)
                (by rw [List.getElem?_map, hc']; rfl) hbefore
              obtain ⟨oc, hoc, hev⟩ := hanywhere k [v'] fk hk _ _
                (by rw [hr]; exact List.mem_append_right _ hdem) hcond
              refine ⟨_, check_means (href _) hoc, oc, hev, ?_⟩
              rw [hm])
            (f := fun _ => .value v) (g := fun _ => some (.value v'))
            (fun _ _ _ _ => ⟨_, rfl, .value hvw⟩)
          rw [Means, ha, Provenance.dependent_outcome]
          exact ⟨o', ho', hdone os o' hwalk hst⟩
    | primitive hn' hterm hlen hw =>
      rename_i node' es op ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      have hne := h.named hmem
      rw [← Provenance.analysisAt_entry h.isAnswer.once hmem, ha] at hne
      obtain ⟨os, o, hwalk, hs, ho⟩ := strict_means (κ := κ)
        (walks_walk (D := D) (σ := σ) (ρ := ρ))
        (rs := (es.val.map (⟨e.place.frame, ·⟩)).map (analysisAt answer.entries.val)) (ts := ts)
        (by simpa using hlen)
        (fun i b t hb ht hbefore => by
          rw [List.getElem?_map] at hb
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
          have hdem := demanded_read (by simp) hq hbefore
          rw [List.getElem?_map] at hq
          obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.mp hq
          exact hread a t (by rw [hr]; exact hdem) (hw i a t ha' ht))
        (f := applyBases (writtenOperator op)) (g := Meaning.apply op)
        (fun vs ws hv hout => apply_means hv fun hmiss => hne (by
          unfold Specification.primitive
          rw [hout, hmiss]))
      rw [Means, ha]
      exact ⟨o, ho, .primitive hwalk hs⟩
    | junction hn' hterm hlen hw =>
      rename_i node' β es ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      simp only [Typed, hterm] at hty
      rw [Means, ha]
      refine junction_means (by simpa using hlen) (fun i q t hq ht hm => ?_) fun q hq hm => ?_
      · rw [List.getElem?_map] at hq
        obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.mp hq
        exact hread a t (by rw [hr]; exact hm) (hw i a t ha' ht)
      · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hq
        exact hbool a (by rw [hr]; exact hm) (hty.2 a ha')
    | choose hn' hterm hdw hlen hc hb =>
      rename_i node' df bs td ts
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hrule
      obtain ⟨ha, hr⟩ := hrule
      simp only [Typed, hterm] at hty
      rw [Means, ha]
      obtain ⟨o, ho, hch⟩ := choose_means (κ := κ) (D := D) (σ := σ) (ρ := ρ)
        (α := analysisAt answer.entries.val) (d := ⟨e.place.frame, df⟩) (td := td)
        (cs := (bs.val.map fun b =>
          ((⟨e.place.frame, b.condition⟩, ⟨e.place.frame, b.body⟩) : Place × Place)).reverse)
        (ts := ts.reverse) (by simpa using hlen)
        (fun i c t hci hti => by
          have hil := (List.getElem?_eq_some_iff.mp hci).1
          simp only [List.length_reverse, List.length_map] at hil
          rw [List.getElem?_reverse (by simpa using hil)] at hci
          rw [List.getElem?_reverse (by omega)] at hti
          rw [List.getElem?_map] at hci
          simp only [List.length_map] at hci
          obtain ⟨b, hbi, rfl⟩ := Option.map_eq_some_iff.mp hci
          rw [← hlen] at hti
          refine ⟨fun hm => ⟨?_, ?_⟩, fun hm => ?_⟩
          · exact hread _ _ (by rw [hr]; exact hm) (hc _ b t hbi hti)
          · exact hbool _ (by rw [hr]; exact hm) (hty.2 b (List.mem_of_getElem? hbi)).1
          · exact hread _ _ (by rw [hr]; exact hm) (hb _ b t hbi hti))
        fun hm => hread _ _ (by rw [hr]; exact hm) hdw
      exact ⟨o, ho, .choose hch⟩

end Entries

/-- The answers of `eval` have the meaning. -/
theorem eval_means : EvalMeans := by
  intro p rk limits plan request answer d D σ κ h hi ha hd hD hσ hκ r n hn
  have hA := eval_answer h hi ha
  obtain ⟨hlen, hout⟩ := hA.isAnswer.outlets d hd
  have hrl : r < d.outlets.val.length := by
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hn).1
  have ho := List.getElem?_eq_getElem hrl
  obtain ⟨n', hn', hpl⟩ := hout r _ ho
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨e, he, hpe⟩ := Option.map_eq_some_iff.mp hpl
  obtain ⟨q, hq, hw⟩ := written_result hD ho
  obtain ⟨frame, -, -, -, -, -, hroot⟩ := root_frame hA hd
  obtain ⟨o, hwo, hev⟩ := entry_means hA hd hD hσ hκ n.val e he [] frame
    (by rw [hpe]; exact hroot) q.body
    (by rw [hpe]; exact hw)
  rw [Provenance.analysisAt_entry hA.isAnswer.once (List.mem_of_getElem? he)] at hwo
  exact ⟨e, o, he, hwo, .result hq hev⟩

end Lemma.Proofs
